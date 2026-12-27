import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s35185 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359083) (lf 7969885257028256448574) (lf 90117)) (node (lf 855771900802187414) (lf 1008892084881145884) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 5033730115) (lf 1117002666804461640) (lf 5033730115) (lf 5033730115)) (node (lf 8121016361) (lf 7010501413119470108680) (lf 8121016361) (lf 8121016361))) (node (node (lf 9740205152082650513412) (lf 109960491499560) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 126455045701766) (lf 1026932871938015272) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912455614661) (lf 1130507969201946632) (lf 114912455614661) (lf 114912455614661)) (node (lf 811059) (lf 7305604284502109274124) (lf 811059) (lf 811059))) (node (node (lf 11879456905) (lf 102263910219834) (lf 11879456905) (lf 11879456905)) (node (lf 4228243495) (lf 8412724198492798189612) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 1130494776672829472) (lf 123709085556881) (lf 123709085556881)) (node (lf 3252619) (lf 828753600967917590) (lf 3252619) (lf 3252619))) (node (node (lf 972865490509791368) (lf 9329000538) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1414164371814629418) (lf 100062672404534) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 794711) (lf 1130514570432561222) (lf 794711) (lf 794711)) (node (lf 3522861) (lf 114361558663204) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 15100813469) (lf 1008900880973791272) (lf 15100813469) (lf 15100813469)) (node (lf 11953832472922519257092) (lf 1117004865827848268) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13355938164705535279146) (lf 828759097586614280) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 42334217805837) (lf 94561490010123) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831877675) (lf 1117015860944044072) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979623499) (lf 1130507969470382092) (lf 58829979623499) (lf 58829979623499)) (node (lf 958517) (lf 7010528436916257636364) (lf 958517) (lf 958517))) (node (node (lf 14161191059) (lf 1026926277485690944) (lf 14161191059) (lf 14161191059)) (node (lf 105564995944592) (lf 1035937872303685684) (lf 105564995944592) (lf 105564995944592)) (node (lf 14564237461) (lf 1130511269615927332) (lf 14564237461) (lf 14564237461)) (node (lf 3178765) (lf 7010483408616565243930) (lf 3178765) (lf 3178765))) (node (node (lf 102814874558611) (lf 126453166194790) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953559197) (lf 8265042167208377647162) (lf 12953559197) (lf 12953559197)) (node (lf 140752589619360) (lf 6272523563778688778248) (lf 140752589619360) (lf 140752589619360)) (node (lf 3473723) (lf 909828290939273254) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483101701) (lf 3473791) (lf 2483101701) (lf 2483101701)) (node (lf 15235080355) (lf 900819985864507432) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311429) (lf 1026943867054456922) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307430383788) (lf 7969876220142187741192) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 385041) (lf 100064886702132) (lf 385041) (lf 385041)) (node (lf 59926672416811) (lf 8486322023603420708908) (lf 59926672416811) (lf 59926672416811)) (node (lf 12249124504285601103884) (lf 1130514567077117972) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 141303956299993) (lf 6272586620770541846548) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1220741) (lf 1117002668079775816) (lf 1220741) (lf 1220741)) (node (lf 30239992635415) (lf 1117018059967332404) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549291054346977352) (lf 1130500274902138922) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3227927) (lf 936857584479551514) (lf 3227927) (lf 3227927))) (node (node (lf 10478164982626875818004) (lf 8264916049926136627228) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115691405495) (lf 9150611983537613340730) (lf 106115691405495) (lf 106115691405495)) (node (lf 6778560549) (lf 7305577260705321746440) (lf 6778560549) (lf 6778560549)) (node (lf 3342661) (lf 7305703380186586021930) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221798021) (lf 1035913685531148316) (lf 13221798021) (lf 13221798021)) (node (lf 1026915284114751620) (lf 105558888153128) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 927851487757353094) (lf 137998776573974) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040902862) (lf 7010429357724455305228) (lf 16040902862) (lf 16040902862))) (node (node (lf 1695879) (lf 864791193341919286) (lf 1695879) (lf 1695879)) (node (lf 103915728511117) (lf 900814490588217388) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731147) (lf 1130534358420930582) (lf 7449731147) (lf 7449731147)) (node (lf 1941693) (lf 936856484565254164) (lf 1941693) (lf 1941693))) (node (node (lf 12416458903) (lf 126453166162006) (lf 12416458903) (lf 12416458903)) (node (lf 135802505322647) (lf 900819986804178998) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241869851) (lf 1130534360165761072) (lf 6241869851) (lf 6241869851)) (node (lf 3195173) (lf 936857584882204704) (lf 3195173) (lf 3195173))) (node (node (lf 2214846491) (lf 864776896402423836) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389089) (lf 1035933474257322048) (lf 106115691389089) (lf 106115691389089)) (node (lf 127008828350631) (lf 5903651732698609958920) (lf 127008828350631) (lf 127008828350631)) (node (lf 3178841) (lf 7969885249331675054128) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286727) (lf 3506539) (lf 936857587298123844) (lf 286727)) (node (lf 53330676293661) (lf 1116978477548650524) (lf 53330676293661) (lf 53330676293661)) (node (lf 13356277955) (lf 1035940071327055948) (lf 13356277955) (lf 13356277955)) (node (lf 827433) (lf 6494001586253917896712) (lf 827433) (lf 827433))) (node (node (lf 1138699) (lf 123154362794024) (lf 1138699) (lf 1138699)) (node (lf 26940786663461) (lf 123151745466408) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455614601) (lf 138002669043720) (lf 114912455614601) (lf 114912455614601)) (node (lf 2023651) (lf 6272613637970259607564) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 1035930178205564986) (lf 14027202705) (lf 14027202705)) (node (lf 35737416622121) (lf 9150611975841031946284) (lf 35737416622121) (lf 35737416622121)) (node (lf 941365585509941392) (lf 1130507970812559392) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3318163) (lf 855785094336987158) (lf 3318163) (lf 3318163))) (node (node (lf 972878685320413320) (lf 1026943869671735392) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105016045559963) (lf 9150593966940080570422) (lf 105016045559963) (lf 105016045559963)) (node (lf 712783) (lf 138002669584458) (lf 712783) (lf 712783)) (node (lf 3260721) (lf 6494019617145101828134) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 1116987273641295912) (lf 1335331) (lf 1335331)) (node (lf 13490495683) (lf 7114276950) (lf 13490495683) (lf 13490495683)) (node (lf 7315742821) (lf 7969786148149640167432) (lf 7315742821) (lf 7315742821))) (node (node (lf 81000834017453136398098442) (lf 864785695783780396) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 90068884478223274941366282) (lf 126450951569448) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 138002669076492) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147447) (lf 7010555458514021908492) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 105560230330379) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 6040502324) (lf 3959857203) (lf 3959857203)) (node (lf 14094467220) (lf 1130534359360454692) (lf 14094467220) (lf 14094467220)) (node (lf 3162383) (lf 6272631660065350516762) (lf 3162383) (lf 3162383))) (node (node (lf 837755303000948874) (lf 136348770959466) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 35738356244527) (lf 1008908577555529786) (lf 35738356244527) (lf 35738356244527)) (node (lf 6913040483) (lf 7305541231908302716936) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 7305766428382346068006) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630618117) (lf 85771235426332) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 1026920777309929512) (lf 1351717) (lf 1351717)) (node (lf 47833655337027) (lf 125351439925338) (lf 47833655337027) (lf 47833655337027)) (node (lf 7449960527) (lf 8781541966586139164680) (lf 7449960527) (lf 7449960527))) (node (node (lf 385031) (lf 9060401204) (lf 385031) (lf 385031)) (node (lf 26941055082509) (lf 8412553061706957799468) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 1130491477466808342) (lf 130306155323589) (lf 130306155323589)) (node (lf 140754200477880) (lf 7010483405318030360596) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10256777031044682629126) (lf 1008918476045942860) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11437512784544503578646) (lf 837769592289312822) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101272265) (lf 1130512369530224682) (lf 15101272265) (lf 15101272265)) (node (lf 3162395) (lf 828753601639006240) (lf 3162395) (lf 3162395))) (node (node (lf 88521223397525) (lf 1008892084880834588) (lf 88521223397525) (lf 88521223397525)) (node (lf 105565935583414) (lf 8486403099391829803072) (lf 105565935583414) (lf 105565935583414)) (node (lf 129757741858980) (lf 5682272789415183171592) (lf 129757741858980) (lf 129757741858980)) (node (lf 3260743) (lf 8781505956480817807402) (lf 3260743) (lf 3260743)))) (node (node (node (lf 319495) (lf 1116978478823964700) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 1035933474257109032) (lf 1368103) (lf 1368103)) (node (lf 1035941177349128326) (lf 138004682154094) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040902862) (lf 936830095748923404) (lf 16040902862) (lf 16040902862))) (node (node (lf 1140957193) (lf 100064886964278) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488486564) (lf 8486421102795223040044) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448523) (lf 765696606900404250) (lf 14027448523) (lf 14027448523)) (node (lf 974911) (lf 972891878654148628) (lf 974911) (lf 974911))) (node (node (lf 14564139159) (lf 136348502523990) (lf 14564139159) (lf 14564139159)) (node (lf 9076626847213796245654) (lf 8265060179407863906358) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6107521051) (lf 13960151157) (lf 6107521051) (lf 6107521051)) (node (lf 3260711) (lf 828753601907441700) (lf 3260711) (lf 3260711))) (node (node (lf 2080595991) (lf 900805693153017884) (lf 2080595991) (lf 2080595991)) (node (lf 106115557105825) (lf 9150611986836148224064) (lf 106115557105825) (lf 106115557105825)) (node (lf 1108016365720846534) (lf 7010456377123196321800) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3440987) (lf 972881985465417790) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548875) (lf 3457393) (lf 8781560015069509140550) (lf 548875)) (node (lf 10805829789) (lf 9150611967044938924060) (lf 10805829789) (lf 10805829789)) (node (lf 13624729795) (lf 1117004865827717196) (lf 13624729795) (lf 13624729795)) (node (lf 598057) (lf 7453232278088559411208) (lf 598057) (lf 598057))) (node (node (lf 614411) (lf 125353654517800) (lf 614411) (lf 614411)) (node (lf 3288670247) (lf 136347495612456) (lf 3288670247) (lf 3288670247)) (node (lf 119310502109321) (lf 1130485979237498892) (lf 119310502109321) (lf 119310502109321)) (node (lf 2056403) (lf 6493992581253686394892) (lf 2056403) (lf 2056403))) (node (node (lf 1812111379) (lf 1116994971498381370) (lf 1812111379) (lf 1812111379)) (node (lf 4362477613) (lf 100061598367796) (lf 4362477613) (lf 4362477613)) (node (lf 1728595) (lf 138002669240352) (lf 1728595) (lf 1728595)) (node (lf 3482023) (lf 1071957876451164182) (lf 3482023) (lf 3482023))) (node (node (lf 50029725442067) (lf 123154631311456) (lf 50029725442067) (lf 50029725442067)) (node (lf 9224227824150620029082) (lf 864793388808405050) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321697) (lf 138004682899566) (lf 6510321697) (lf 6510321697)) (node (lf 3424565) (lf 936842192121839654) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 3422904355) (lf 5771788328) (lf 3422904355) (lf 3422904355)) (node (lf 13758963909) (lf 123152416637014) (lf 13758963909) (lf 13758963909)) (node (lf 893005) (lf 972878683709308936) (lf 893005) (lf 893005))) (node (node (lf 95118293049477) (lf 1008900880973791243) (lf 95118293049477) (lf 95118293049477)) (node (lf 837764100167843978) (lf 900814488306352172) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 927853687049044106) (lf 1130491477332590612) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7986798679) (lf 7453340366678639755276) (lf 7986798679) (lf 7986798679))) (node (node (lf 29139004465157) (lf 918844284206678088) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282388627) (lf 7114244148) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 1130507971215212582) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293455) (lf 828753601236353050) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236557) (lf 918820090991149084) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592311) (lf 1035930175722438714) (lf 4362592311) (lf 4362592311)) (node (lf 7181459491) (lf 8781280757807751200776) (lf 7181459491) (lf 7181459491)) (node (lf 3440961) (lf 7453376409769309945894) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000343173) (lf 900805696709787676) (lf 10000343173) (lf 10000343173)) (node (lf 55528894341157) (lf 864793387331960872) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 136347495776346) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909391) (lf 5534689831825006821388) (lf 909391) (lf 909391))) (node (node (lf 81605370723245044590002182) (lf 125353654517812) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11068532857727317475340) (lf 8265006130714777223212) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1062963875027697860) (lf 1130500273559961622) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056379) (lf 6272640663966070390804) (lf 2056379) (lf 2056379))) (node (node (lf 12282224791) (lf 9060434006) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091751) (lf 9150422830154240180278) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777865) (lf 138001058758704) (lf 1777865) (lf 1777865)) (node (lf 3293467) (lf 7305676353091263610912) (lf 3293467) (lf 3293467))) (node (node (lf 88521223348365) (lf 7084369465202851627036) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 9150503900445091135552) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 828744803935240200) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 114361558761520) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1368199) (lf 9328558120) (lf 1368199) (lf 1368199)) (node (lf 30239724199971) (lf 109957203165224) (lf 30239724199971) (lf 30239724199971)) (node (lf 40136939708425) (lf 1130488177992351752) (lf 40136939708425) (lf 40136939708425)) (node (lf 202317522370608) (lf 6272568601973985820684) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 3288473609) (lf 1035927979182309430) (lf 3288473609) (lf 3288473609)) (node (lf 8707709976289488437388) (lf 1008900880974135340) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714443) (lf 1130507970409906202) (lf 16040714443) (lf 16040714443)) (node (lf 17249018049) (lf 6125012669280108625942) (lf 17249018049) (lf 17249018049))) (node (node (lf 12416360585) (lf 123151745499147) (lf 12416360585) (lf 12416360585)) (node (lf 136902151184567) (lf 1008906378532274230) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869901) (lf 1130511271360757822) (lf 6241869901) (lf 6241869901)) (node (lf 3244331) (lf 7010528450110397169700) (lf 3244331) (lf 3244331))) (node (node (lf 253975) (lf 8265060165114212745244) (lf 253975) (lf 253975)) (node (lf 7121298999747529801888) (lf 8265060189303468556360) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1108016365720617126) (lf 6125039683181291503624) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3211615) (lf 972885284000301124) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 1071975472529522776) (lf 77978150488493595035746308)) (node (lf 15100813471) (lf 864785690750451752) (lf 15100813471) (lf 15100813471)) (node (lf 15235375299) (lf 9150593979034708475980) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 6494019600652427411464) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1663115) (lf 9329000488) (lf 1663115) (lf 1663115)) (node (lf 2751766537) (lf 7114276904) (lf 2751766537) (lf 2751766537)) (node (lf 972888033719779464) (lf 1130494775330652172) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1728691) (lf 7305658327697637818380) (lf 1728691) (lf 1728691))) (node (node (lf 5570256915) (lf 105559156588555) (lf 5570256915) (lf 5570256915)) (node (lf 106114751766673) (lf 1026926274868150324) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728707) (lf 1130496975964553252) (lf 1728707) (lf 1728707)) (node (lf 3227913) (lf 7969885235038023893014) (lf 3227913) (lf 3227913))) (node (node (lf 85232590831888008332066826) (lf 125353654567012) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559227) (lf 864793390150582330) (lf 12953559227) (lf 12953559227)) (node (lf 123709622460577) (lf 5682227753418909384712) (lf 123709622460577) (lf 123709622460577)) (node (lf 3408183) (lf 936845490656772134) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 126450682724392) (lf 12013838499) (lf 12013838499)) (node (lf 13490495621) (lf 1117018059967332438) (lf 13490495621) (lf 13490495621)) (node (lf 7315497005) (lf 936853185225015304) (lf 7315497005) (lf 7315497005))) (node (node (lf 7526974222789667537028) (lf 94567328989228) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 102266058326154) (lf 1116987273641361452) (lf 102266058326154) (lf 102266058326154)) (node (lf 1679437) (lf 1130500273425743892) (lf 1679437) (lf 1679437)) (node (lf 16712130743) (lf 8781559983183671934988) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220755) (lf 1035937874518523976) (lf 1220755) (lf 1220755)) (node (lf 1387172460461703188) (lf 7114276916) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332287348809) (lf 114360350318630) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195157) (lf 6494019610548032061466) (lf 3195157) (lf 3195157))) (node (node (lf 18143888187405) (lf 1035913683047612444) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576148511) (lf 8486511182484352008250) (lf 34638576148511) (lf 34638576148511)) (node (lf 15504007363) (lf 6493920521460625080328) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 972891879862108198) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 85771235803164) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565667) (lf 1035930175722176552) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 9150621013826612281444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076833839) (lf 6124985642184786214924) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695889) (lf 136347495333899) (lf 1695889) (lf 1695889)) (node (lf 95119232770189) (lf 9150449846254446313516) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027648652) (lf 1130512368188047382) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056429) (lf 7453232284685629177876) (lf 2056429) (lf 2056429))) (node (node (lf 10134659209) (lf 123154631229526) (lf 10134659209) (lf 10134659209)) (node (lf 135802102669463) (lf 8265006136212335362102) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711950553) (lf 1130514568956166192) (lf 16711950553) (lf 16711950553)) (node (lf 3178785) (lf 882806692772347936) (lf 3178785) (lf 3178785))) (node (node (lf 846764701413228684) (lf 7527109337371195686940) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 175926223028256) (lf 1035933474257289280) (lf 175926223028256) (lf 175926223028256)) (node (lf 56631493189671) (lf 7453160220494521352200) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342667) (lf 7453340386469849055280) (lf 3342667) (lf 3342667)))) (node (node (node (lf 40134926016521) (lf 105562176487464) (lf 40134926016521) (lf 40134926016521)) (node (lf 88859811120685952419553286) (lf 1117002666804314152) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973286981) (lf 1130494775062216712) (lf 5973286981) (lf 5973286981)) (node (lf 974947) (lf 6272586616372495335436) (lf 974947) (lf 974947))) (node (node (lf 10805715085) (lf 1116992772475125814) (lf 10805715085) (lf 10805715085)) (node (lf 7449485359) (lf 1026915279752085548) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573325) (lf 138002669191194) (lf 123709085573325) (lf 123709085573325)) (node (lf 3187075) (lf 7305631311597431685142) (lf 3187075) (lf 3187075))) (node (node (lf 14563942537) (lf 126450683035659) (lf 14563942537) (lf 14563942537)) (node (lf 1531963) (lf 1116992771199778870) (lf 1531963) (lf 1531963)) (node (lf 6241755165) (lf 1130522266477199422) (lf 6241755165) (lf 6241755165)) (node (lf 3391789) (lf 7305703376888051138596) (lf 3391789) (lf 3391789))) (node (node (lf 12819112095) (lf 1008892084881113116) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933327044768) (lf 1035937872303800392) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6913040425) (lf 6125057697579801018376) (lf 6913040425) (lf 6913040425)) (node (lf 3490145) (lf 118761215950936) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155653) (lf 3391851) (lf 8781541996272953114686) (lf 155653)) (node (lf 1318945) (lf 1026906483659063324) (lf 1318945) (lf 1318945)) (node (lf 5033746499) (lf 9150611991234194735176) (lf 5033746499) (lf 5033746499)) (node (lf 6912811049) (lf 7305649318299359805448) (lf 6912811049) (lf 6912811049))) (node (node (lf 9740205152083120300038) (lf 9060401192) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1035927981061849222) (lf 1035940071326973992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502125765) (lf 891787500862357512) (lf 119310502125765) (lf 119310502125765)) (node (lf 679987) (lf 7453178237092054122508) (lf 679987) (lf 679987))) (node (node (lf 14026940553) (lf 102260621656075) (lf 14026940553) (lf 14026940553)) (node (lf 7449468967) (lf 1008900881645305900) (lf 7449468967) (lf 7449468967)) (node (lf 123709085524113) (lf 1130496975696117792) (lf 123709085524113) (lf 123709085524113)) (node (lf 3260675) (lf 7010510428015306260502) (lf 3260675) (lf 3260675))) (node (node (lf 972878685320429716) (lf 136347495645191) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1414164371814629402) (lf 1116992771199811638) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 794703) (lf 138002669551686) (lf 794703) (lf 794703)) (node (lf 3178801) (lf 972878685588357156) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 123708011454621) (lf 1026915279751708712) (lf 123708011454621) (lf 123708011454621)) (node (lf 97926681079912863791333380) (lf 123151745499222) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13355929156955920744490) (lf 7010555456314998652936) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 80999653353768227677749252) (lf 819749693805658123) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831894059) (lf 1035953265466703912) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979639883) (lf 1130511268005314572) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023543) (lf 7305676342096147333132) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 1035933476472012864) (lf 10403111059) (lf 10403111059)) (node (lf 12886352016) (lf 109958276907060) (lf 12886352016) (lf 12886352016)) (node (lf 14497235140) (lf 1130512369127571492) (lf 14497235140) (lf 14497235140)) (node (lf 3195149) (lf 7305631313796454940698) (lf 3195149) (lf 3195149))) (node (node (lf 6862900449933387776138) (lf 1117019160485757030) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12684992669) (lf 900822187169611834) (lf 12684992669) (lf 12684992669)) (node (lf 140752589553824) (lf 6493884492663606050824) (lf 140752589553824) (lf 140752589553824)) (node (lf 3522875) (lf 114361558679590) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (node (lf 12013887651) (lf 100061329932328) (lf 12013887651) (lf 12013887651)) (node (lf 15369543813) (lf 1035951066443415642) (lf 15369543813) (lf 15369543813)) (node (lf 1957999) (lf 7453376393276635529224) (lf 1957999) (lf 1957999))) (node (node (lf 647185) (lf 105557411659787) (lf 647185) (lf 647185)) (node (lf 24741897609229) (lf 7084387488397454164012) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 138002669142036) (lf 114912724082885) (lf 114912724082885)) (node (lf 141303956299961) (lf 7010456383720266088468) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10537312389) (lf 112159246434380) (lf 10537312389) (lf 10537312389)) (node (lf 34638307581975) (lf 136347495776308) (lf 34638307581975) (lf 34638307581975)) (node (lf 1549304248956297302) (lf 138001058709546) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3277079) (lf 7305649331493499338784) (lf 3277079) (lf 3277079))) (node (node (lf 10478164982626875817996) (lf 900805692213329948) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115691372703) (lf 1035930175990972474) (lf 106115691372703) (lf 106115691372703)) (node (lf 107598678076771388835266596) (lf 936830095480487944) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162439) (lf 7453277332776530870314) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 85771235967004) (lf 1105927) (lf 1105927)) (node (lf 125355399856260) (lf 105559156588584) (lf 125355399856260) (lf 125355399856260)) (node (lf 8486430125394151096454) (lf 138000521404464) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958118) (lf 7231790286609372577804) (lf 1958118) (lf 1958118))) (node (node (lf 1695903) (lf 900819990092513334) (lf 1695903) (lf 1695903)) (node (lf 130304007577741) (lf 9150485875051465343020) (lf 130304007577741) (lf 130304007577741)) (node (lf 647239) (lf 1130491477735243802) (lf 647239) (lf 647239)) (node (lf 140754267504828) (lf 7969876226739257507860) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 14563942551) (lf 7114244107) (lf 14563942551) (lf 14563942551)) (node (lf 7010591510958326464662) (lf 8265042165009354391606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398212635) (lf 138001461477438) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162407) (lf 972891879459455008) (lf 3162407) (lf 3162407))) (node (node (lf 2214846487) (lf 8265006121918684200988) (lf 2214846487) (lf 2214846487)) (node (lf 106115691323553) (lf 105560230543424) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805726941383) (lf 6051225685288554807304) (lf 135805726941383) (lf 135805726941383)) (node (lf 3277145) (lf 972891880533196848) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548871) (lf 3539307) (lf 7969885260326791331908) (lf 548871)) (node (lf 10625612834976808796176) (lf 8412724189696705167388) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13624713411) (lf 1117004865827684428) (lf 13624713411) (lf 13624713411)) (node (lf 8120999977) (lf 828753600028393480) (lf 8120999977) (lf 8120999977))) (node (node (lf 106507) (lf 123151745089547) (lf 106507) (lf 106507)) (node (lf 22542605918217) (lf 125351037157416) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502125705) (lf 1130534357481406472) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023635) (lf 7010483400919983849484) (lf 2023635) (lf 2023635))) (node (node (lf 7674638256168252833928) (lf 102263910383674) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4362477615) (lf 1035922479409578028) (lf 4362477615) (lf 4362477615)) (node (lf 1008921229322190992) (lf 1130511269347491872) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3350935) (lf 891813891356016662) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 1035951068658057312) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 8486529194683838267446) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913153246644708950046) (lf 1130522267282505802) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3309873) (lf 828755801064947750) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 2617548835) (lf 100059182432296) (lf 2617548835) (lf 2617548835)) (node (lf 125907571876035) (lf 136347495645270) (lf 125907571876035) (lf 125907571876035)) (node (lf 7315742797) (lf 882806691161735176) (lf 7315742797) (lf 7315742797))) (node (node (lf 95118293082253) (lf 94563771711499) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884532267570048622602) (lf 1117019159478976552) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291233317385855918090) (lf 1130534357749841932) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974951) (lf 936845488911941644) (lf 974951) (lf 974951))) (node (node (lf 7748434236364146507923) (lf 105562445267008) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 123151745466420) (lf 3959873587) (lf 3959873587)) (node (lf 14497120404) (lf 1130496976098770982) (lf 14497120404) (lf 14497120404)) (node (lf 3211535) (lf 6493992588950267789338) (lf 3211535) (lf 3211535))) (node (node (lf 837756402512576650) (lf 85765396955164) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738356244511) (lf 102261695627322) (lf 35738356244511) (lf 35738356244511)) (node (lf 7181475939) (lf 7453115184498247565320) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 7453340380972290916390) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 85771235524636) (lf 4630683653) (lf 4630683653)) (node (lf 29140078370853) (lf 1035927976698888232) (lf 29140078370853) (lf 29140078370853)) (node (lf 47834058006599) (lf 1117018059967332442) (lf 47834058006599) (lf 47834058006599)) (node (lf 909415) (lf 936859782294880264) (lf 909415) (lf 909415))) (node (node (lf 385055) (lf 6040223755) (lf 385055) (lf 385055)) (node (lf 11068262641749675245580) (lf 837764095804915756) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724033677) (lf 1130493676490096662) (lf 114912724033677) (lf 114912724033677)) (node (lf 1153058410315055288) (lf 936836693355659284) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10256777044239291965446) (lf 1117004866834595916) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015777091763) (lf 8264979114614571089974) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711950553) (lf 1130514568553513002) (lf 16711950553) (lf 16711950553)) (node (lf 3195163) (lf 7305658338692754096160) (lf 3195163) (lf 3195163))) (node (node (lf 88521223397517) (lf 1026906483658752028) (lf 88521223397517) (lf 88521223397517)) (node (lf 105565935583390) (lf 900825485704495168) (lf 105565935583390) (lf 105565935583390)) (node (lf 125909249589412) (lf 6051207670890045292552) (lf 125909249589412) (lf 125909249589412)) (node (lf 3293511) (lf 936857585553293354) (lf 3293511) (lf 3293511)))) (node (node (node (lf 581639) (lf 94560953106443) (lf 581639) (lf 581639)) (node (lf 30239321546787) (lf 105560230330408) (lf 30239321546787) (lf 30239321546787)) (node (lf 1646665) (lf 1130480481410842632) (lf 1646665) (lf 1646665)) (node (lf 16040902862) (lf 7969660049559096819724) (lf 16040902862) (lf 16040902862))) (node (node (lf 2214731789) (lf 100064886997046) (lf 2214731789) (lf 2214731789)) (node (lf 8707655931444491223180) (lf 918828889097732140) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448519) (lf 1130496975293464602) (lf 14027448519) (lf 14027448519)) (node (lf 909375) (lf 1071971070456479764) (lf 909375) (lf 909375))) (node (node (lf 10805747849) (lf 136347495612427) (lf 10805747849) (lf 10805747849)) (node (lf 9076653869361651826838) (lf 8486421108292781178934) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 50033349713947) (lf 16846028984) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309863) (lf 7305658340891777351716) (lf 3309863) (lf 3309863))) (node (node (lf 4228112411) (lf 900805693421453340) (lf 4228112411) (lf 4228112411)) (node (lf 106115288670369) (lf 1116998268758081600) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108016365720846502) (lf 7305604282303086018568) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3473755) (lf 1071961177267748926) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 286739) (lf 3482023) (lf 972891882009591878) (lf 286739)) (node (lf 106113677910173) (lf 1035913683316555804) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161600707) (lf 8412724216084984234060) (lf 14161600707) (lf 14161600707)) (node (lf 8120770601) (lf 936839991085285384) (lf 8120770601) (lf 8120770601))) (node (node (lf 1155211) (lf 126452897726504) (lf 1155211) (lf 1155211)) (node (lf 2751782921) (lf 123151745499176) (lf 2751782921) (lf 2751782921)) (node (lf 119311039013001) (lf 1130488178260787212) (lf 119311039013001) (lf 119311039013001)) (node (lf 2056371) (lf 7010501415318493364236) (lf 2056371) (lf 2056371))) (node (node (lf 5570207763) (lf 900825487650652224) (lf 5570207763) (lf 5570207763)) (node (lf 4362477609) (lf 1026920777309929524) (lf 4362477609) (lf 4362477609)) (node (lf 6107619411) (lf 1130522264463933472) (lf 6107619411) (lf 6107619411)) (node (lf 3383707) (lf 7305766419586253045782) (lf 3383707) (lf 3383707))) (node (node (lf 50031738724379) (lf 1117015860944044043) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150619963546) (lf 864793389076840506) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510288929) (lf 1130534362850115672) (lf 6510288929) (lf 6510288929)) (node (lf 3473717) (lf 828759099599880230) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 6644129827) (lf 6040223784) (lf 6644129827) (lf 6644129827)) (node (lf 125907840344261) (lf 1117015860944044118) (lf 125907840344261) (lf 125907840344261)) (node (lf 892973) (lf 1071957875511640072) (lf 892973) (lf 892973))) (node (node (lf 112710479093893) (lf 1008900883859898412) (lf 112710479093893) (lf 112710479093893)) (node (lf 94569476931722) (lf 1008900880973856812) (lf 94569476931722) (lf 94569476931722)) (node (lf 113263389532298) (lf 1130493676355878932) (lf 113263389532298) (lf 113263389532298)) (node (lf 7986798647) (lf 8781505939988143390732) (lf 7986798647) (lf 7986798647))) (node (node (lf 1243008891726479364) (lf 109960223178824) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12550824099) (lf 136347495612468) (lf 12550824099) (lf 12550824099)) (node (lf 5839151127) (lf 1130511269750145062) (lf 5839151127) (lf 5839151127)) (node (lf 3326223) (lf 7010510430214329516058) (lf 3326223) (lf 3326223))) (node (node (lf 51129505521691) (lf 85767947091996) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362592303) (lf 102261695660090) (lf 4362592303) (lf 4362592303)) (node (lf 15504023779) (lf 5534689829625983565832) (lf 15504023779) (lf 15504023779)) (node (lf 3473729) (lf 936857585284857894) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074084997) (lf 918820095219302428) (lf 11074084997) (lf 11074084997)) (node (lf 55528894275589) (lf 102260353220648) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217785703672605851654) (lf 8486529217773582450784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909359) (lf 5682263784414951669772) (lf 909359) (lf 909359))) (node (node (lf 1187979) (lf 126453166161972) (lf 1187979) (lf 1187979)) (node (lf 11068532859376786243596) (lf 8412580083304722071596) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 936861435992506508) (lf 138001058545686) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 893021) (lf 6494001592850987663380) (lf 893021) (lf 893021))) (node (node (lf 100615985488019) (lf 9328869462) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091735) (lf 7527136373262611120182) (lf 105015777091735) (lf 105015777091735)) (node (lf 2040025) (lf 1130507971886301232) (lf 2040025) (lf 2040025)) (node (lf 3391773) (lf 936842191719186464) (lf 3391773) (lf 3391773))) (node (node (lf 103914654638221) (lf 819740900128636956) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356162593) (lf 105559156768832) (lf 35738356162593) (lf 35738356162593)) (node (lf 7449927751) (lf 7010438362724686807048) (lf 7449927751) (lf 7449927751)) (node (lf 3244363) (lf 972878686393663536) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1630343) (lf 100059182333963) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 1008916274136809512) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286983) (lf 1130491476527284232) (lf 5973286983) (lf 5973286983)) (node (lf 974965) (lf 7453160222693544607756) (lf 974965) (lf 974965))) (node (node (lf 3288604689) (lf 100064887128118) (lf 3288604689) (lf 3288604689)) (node (lf 3288719403) (lf 1035922479141011500) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 1130511268944838682) (lf 16040714439) (lf 16040714439)) (node (lf 17248821441) (lf 828747003898052630) (lf 17248821441) (lf 17248821441))) (node (node (lf 14563844233) (lf 123154631229530) (lf 14563844233) (lf 14563844233)) (node (lf 16711622839) (lf 1026920777310191670) (lf 16711622839) (lf 16711622839)) (node (lf 6241869853) (lf 1130512370872401982) (lf 6241869853) (lf 6241869853)) (node (lf 3260715) (lf 828759099465662500) (lf 3260715) (lf 3260715))) (node (node (lf 516127) (lf 8412634117704157593628) (lf 516127) (lf 516127)) (node (lf 9445602264933595545776) (lf 109957203279944) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870067985174806694) (lf 6493974564656153624584) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277151) (lf 114362498351174) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1106053) (lf 3539315) (lf 1106053) (lf 1106053)) (node (lf 123708011454623) (lf 900814488306286632) (lf 123708011454623) (lf 123708011454623)) (node (lf 8338874188302428700867) (lf 1026932872340865100) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 58830516477995) (lf 7010528434717234380808) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1155085) (lf 136348502523944) (lf 1155085) (lf 1155085)) (node (lf 3288670217) (lf 136347495645224) (lf 3288670217) (lf 3288670217)) (node (lf 972891882211819656) (lf 1130496974353940492) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1126035161941164210) (lf 7453232280287582666764) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10134659219) (lf 105562445135936) (lf 10134659219) (lf 10134659219)) (node (lf 105564995944592) (lf 105560230330420) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728659) (lf 1130500274499485732) (lf 1728659) (lf 1728659)) (node (lf 3260681) (lf 972891878788366358) (lf 3260681) (lf 3260681))) (node (node (lf 85232590957989897477251082) (lf 1117018060974129252) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12685107373) (lf 9150449853951027707962) (lf 12685107373) (lf 12685107373)) (node (lf 141302345375905) (lf 5903588682303826657288) (lf 141302345375905) (lf 141302345375905)) (node (lf 3424567) (lf 855785095410728998) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 15235063971) (lf 136347495333928) (lf 15235063971) (lf 15235063971)) (node (lf 125907571875973) (lf 126450951569494) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676941) (lf 8781505937789120135176) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046280383705464964) (lf 1116987273641295883) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1417261) (lf 819749696221659180) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 1130507970007253012) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781943) (lf 972891878117277708) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312403) (lf 1035937874786959432) (lf 10537312403) (lf 10537312403)) (node (lf 11363716796102272647188) (lf 136347495645236) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526963769431) (lf 138002669289510) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227925) (lf 828755800259641370) (lf 3227925) (lf 3227925))) (node (node (lf 51129505521685) (lf 1116978477548240924) (lf 51129505521685) (lf 51129505521685)) (node (lf 4228341815) (lf 1008908578226700346) (lf 4228341815) (lf 4228341815)) (node (lf 15504007331) (lf 828743704423596040) (lf 15504007331) (lf 15504007331)) (node (lf 3178821) (lf 1071971071664439334) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221601413) (lf 85767946993675) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565637) (lf 102261695397928) (lf 125905692565637) (lf 125905692565637)) (node (lf 113812943986883) (lf 1117018059967381604) (lf 113812943986883) (lf 113812943986883)) (node (lf 7449960495) (lf 6272559594774731063308) (lf 7449960495) (lf 7449960495))) (node (node (lf 1302667) (lf 136348770959412) (lf 1302667) (lf 1302667)) (node (lf 103915460059277) (lf 900814489246040108) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 1130514567211335702) (lf 1695823) (lf 1695823)) (node (lf 2056381) (lf 936845489448812564) (lf 2056381) (lf 2056381))) (node (node (lf 12416376981) (lf 125353386082390) (lf 12416376981) (lf 12416376981)) (node (lf 105015642841239) (lf 8486367065097252634678) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885001) (lf 114361021407280) (lf 16711885001) (lf 16711885001)) (node (lf 3211553) (lf 891813892027105312) (lf 3211553) (lf 3211553))) (node (node (lf 846763051944411276) (lf 837755298638151708) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 175926222913568) (lf 1116998268757917760) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029808136231) (lf 936831194992132104) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375437) (lf 936853187909369904) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9740061023700435124228) (lf 105557411561483) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88859811120685952352403462) (lf 112155958018088) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 1130496974085505032) (lf 48933166948361) (lf 48933166948361)) (node (lf 974931) (lf 6493947545257412608012) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 864793392365174842) (lf 11879456909) (lf 11879456909)) (node (lf 3154468903) (lf 1035922479141044268) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573321) (lf 1130522264061280282) (lf 123709085573321) (lf 123709085573321)) (node (lf 3195139) (lf 6125057705276382412822) (lf 3195139) (lf 3195139))) (node (node (lf 14564139169) (lf 126453166162010) (lf 14564139169) (lf 14564139169)) (node (lf 34638576115755) (lf 1008906378532306998) (lf 34638576115755) (lf 34638576115755)) (node (lf 12839366271999406604316) (lf 1130534361105285182) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3440941) (lf 7453277329477995986980) (lf 3440941) (lf 3440941))) (node (node (lf 10671579287) (lf 1026906483659030556) (lf 10671579287) (lf 10671579287)) (node (lf 9445602263833815416992) (lf 109958277021768) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 991335) (lf 6272631650169745866760) (lf 991335) (lf 991335)) (node (lf 3514795) (lf 130855843856494) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3441003) (lf 7969903271426765963326) (lf 286725)) (node (lf 35736342749213) (lf 1035913683048022044) (lf 35736342749213) (lf 35736342749213)) (node (lf 5570650179) (lf 112156226535500) (lf 5570650179) (lf 5570650179)) (node (lf 991333) (lf 936838891573641224) (lf 991333) (lf 991333))) (node (node (lf 13490069641) (lf 9328836648) (lf 13490069641) (lf 13490069641)) (node (lf 126456052375686) (lf 1117004865827602472) (lf 126456052375686) (lf 126456052375686)) (node (lf 110514274869385) (lf 1130512367248523272) (lf 110514274869385) (lf 110514274869385)) (node (lf 13651122103079349665842) (lf 936833394283855884) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 11879587985) (lf 102263910252602) (lf 11879587985) (lf 11879587985)) (node (lf 7449600047) (lf 8486529189186280128556) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322191048) (lf 1130500274231050272) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3285391) (lf 828755799991205910) (lf 3285391) (lf 3285391))) (node (node (lf 972878684649324680) (lf 136347495645195) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1414164371814563866) (lf 8412724203990356328502) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 794655) (lf 1130522267014070342) (lf 794655) (lf 794655)) (node (lf 3211569) (lf 936857585150640164) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1138823) (lf 3539321) (lf 1138823) (lf 1138823)) (node (lf 15101075617) (lf 1035922479140667432) (lf 15101075617) (lf 15101075617)) (node (lf 11953940559313576148996) (lf 125351037190230) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941613) (lf 7305703361494888349704) (lf 1941613) (lf 1941613))) (node (node (lf 81000833945388945089052676) (lf 819749699509993516) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831861283) (lf 125351439925288) (lf 58827831861283) (lf 58827831861283)) (node (lf 58829979607107) (lf 1130512367516958732) (lf 58829979607107) (lf 58829979607107)) (node (lf 991351) (lf 7453250294686092181516) (lf 991351) (lf 991351))) (node (node (lf 12013723795) (lf 1035933476740448320) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 1008918473160097844) (lf 1466419) (lf 1466419)) (node (lf 14497235092) (lf 1130514568150859812) (lf 14497235092) (lf 14497235092)) (node (lf 3244301) (lf 936836693758312474) (lf 3244301) (lf 3244301))) (node (node (lf 711654513434574986) (lf 1117019160754192486) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1564735) (lf 918836584605384762) (lf 1564735) (lf 1564735)) (node (lf 1153045214162190496) (lf 828739306377019400) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3244351) (lf 972878685722574886) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1409392645) (lf 9060401163) (lf 1409392645) (lf 1409392645)) (node (lf 15235113123) (lf 100061598367784) (lf 15235113123) (lf 15235113123)) (node (lf 8412634141899923931268) (lf 123152416637018) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449960551) (lf 936857583271591944) (lf 7449960551) (lf 7449960551))) (node (node (lf 253963) (lf 105562444922932) (lf 253963) (lf 253963)) (node (lf 59926403964965) (lf 837764094731173932) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082829) (lf 1130534358286712852) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303956054201) (lf 936833394820726804) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1237015) (lf 112156226453515) (lf 1237015) (lf 1237015)) (node (lf 65424633159703) (lf 7527109351664846848054) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549304248486510664) (lf 1130507971483648042) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3293463) (lf 936838893184253984) (lf 3293463) (lf 3293463))) (node (node (lf 10478164980977407000588) (lf 918820090991247388) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015911309471) (lf 1116994970223198266) (lf 105015911309471) (lf 105015911309471)) (node (lf 130307497435301) (lf 7969660047360073564168) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211591) (lf 855785095679164458) (lf 3211591) (lf 3211591)))) (node (node (node (lf 73735) (lf 1116978478555529244) (lf 73735) (lf 73735)) (node (lf 1026915284114751620) (lf 1008911876090232872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035937878814244998) (lf 138001460928574) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040902862) (lf 7305577262904345001996) (lf 16040902862) (lf 16040902862))) (node (node (lf 927828394321723526) (lf 918834388870463542) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 103915460010125) (lf 8265060173910305767468) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731143) (lf 1130493676758532122) (lf 7449731143) (lf 7449731143)) (node (lf 974959) (lf 936857584076898324) (lf 974959) (lf 974959))) (node (node (lf 12416376969) (lf 9329000534) (lf 12416376969) (lf 12416376969)) (node (lf 9076653869361651925158) (lf 8486403093894271664182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6107586635) (lf 138001998348358) (lf 6107586635) (lf 6107586635)) (node (lf 3211559) (lf 1071971071261786144) (lf 3211559) (lf 3211559))) (node (node (lf 4228128799) (lf 864776897476165660) (lf 4228128799) (lf 4228128799)) (node (lf 106115557171377) (lf 1116998268757950528) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805726941351) (lf 6125012661583527231496) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342681) (lf 891817192172601406) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 155659) (lf 3285391) (lf 972891881875374148) (lf 155659)) (node (lf 10625756950164884652048) (lf 8486511165991677591580) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161584323) (lf 1008918473160212556) (lf 14161584323) (lf 14161584323)) (node (lf 991305) (lf 7010510420318724866056) (lf 991305) (lf 991305))) (node (node (lf 221195) (lf 123154631229480) (lf 221195) (lf 221195)) (node (lf 2751782949) (lf 126450683002920) (lf 2751782949) (lf 2751782949)) (node (lf 119311039013061) (lf 666609718516678668) (lf 119311039013061) (lf 119311039013061)) (node (lf 2023603) (lf 7305631306099873546252) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 1116994971229945914) (lf 1204243) (lf 1204243)) (node (lf 35737416605737) (lf 9150620983040286703660) (lf 35737416605737) (lf 35737416605737)) (node (lf 1008921229322158224) (lf 1130512368859136032) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3416479) (lf 114361558548502) (lf 3416479) (lf 3416479))) (node (node (lf 32437673631771) (lf 1035951068926492768) (lf 32437673631771) (lf 32437673631771)) (node (lf 102816351084699) (lf 1035927976967716918) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 1130534361910591562) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 7010528451209908797478) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 2885984291) (lf 105557411659816) (lf 2885984291) (lf 2885984291)) (node (lf 13758931139) (lf 1026943867054456918) (lf 13758931139) (lf 13758931139)) (node (lf 7315742765) (lf 891813890416492552) (lf 7315742765) (lf 7315742765))) (node (node (lf 112710479126669) (lf 94564040146951) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884532267569981440010) (lf 819749693805723692) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385788735498) (lf 1130485979774369812) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974935) (lf 8781442889593360089100) (lf 974935) (lf 974935))) (node (node (lf 1220629) (lf 1116998269764829248) (lf 1220629) (lf 1220629)) (node (lf 12550856883) (lf 125351037157428) (lf 12550856883) (lf 12550856883)) (node (lf 5973401671) (lf 1130500274633703462) (lf 5973401671) (lf 5973401671)) (node (lf 3244303) (lf 828752501724708890) (lf 3244303) (lf 3244303))) (node (node (lf 1286173) (lf 819740897712603164) (lf 1286173) (lf 1286173)) (node (lf 4362592315) (lf 1116994970223034426) (lf 4362592315) (lf 4362592315)) (node (lf 7181492323) (lf 936825697433911304) (lf 7181492323) (lf 7181492323)) (node (lf 3375425) (lf 936853187238281254) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 819740903416971292) (lf 4630814725) (lf 4630814725)) (node (lf 55528357437477) (lf 100062672109608) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630151028807) (lf 126450951569498) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449927759) (lf 7969903241739952013320) (lf 7449927759) (lf 7449927759))) (node (node (lf 647199) (lf 9328869428) (lf 647199) (lf 647199)) (node (lf 11068532859376786292772) (lf 864785692227010604) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130306155323533) (lf 1130494776001740822) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905708208312) (lf 6125057704176870785044) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 84023517546408279781031942) (lf 1117004865827602443) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957927) (lf 8486340043499488362550) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843417) (lf 138002669322282) (lf 1843417) (lf 1843417)) (node (lf 3244315) (lf 7453232291282698944544) (lf 3244315) (lf 3244315))) (node (node (lf 86322065875085) (lf 85769020932124) (lf 86322065875085) (lf 86322065875085)) (node (lf 105565935550622) (lf 918839883140268096) (lf 105565935550622) (lf 105565935550622)) (node (lf 1062975421309026468) (lf 6124994647185017716744) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3342663) (lf 882806693846089776) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122439) (lf 94567328481320) (lf 1122439) (lf 1122439)) (node (lf 30239724216359) (lf 1116998268757737512) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964805) (lf 1130484879457419272) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449976881) (lf 8781316788803793485836) (lf 7449976881) (lf 7449976881))) (node (node (lf 3288473613) (lf 1008906378532012043) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488486540) (lf 9150503889449974857772) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040730831) (lf 1130500273828397082) (lf 16040730831) (lf 16040730831)) (node (lf 210014640652350) (lf 5903651740395191353366) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12416458901) (lf 136348770959446) (lf 12416458901) (lf 12416458901)) (node (lf 9076653868811560468630) (lf 9150503894947532996662) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765561280206010400794) (lf 138003206307928) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3162411) (lf 8781397866791225835556) (lf 3162411) (lf 3162411))) (node (node (lf 253979) (lf 8265042150715703230492) (lf 253979) (lf 253979)) (node (lf 141300197695665) (lf 918844280918343752) (lf 141300197695665) (lf 141300197695665)) (node (lf 1071983720075411622) (lf 7969687068957837836296) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490139) (lf 891820490707484740) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548883) (lf 3359091) (lf 1071971073811923014) (lf 548883)) (node (lf 123705863954589) (lf 819749693805658152) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235342531) (lf 8486511192379956658252) (lf 15235342531) (lf 15235342531)) (node (lf 59930565173291) (lf 7969741112153366380552) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1269899) (lf 126450682626059) (lf 1269899) (lf 1269899)) (node (lf 26940786647049) (lf 125351037190184) (lf 26940786647049) (lf 26940786647049)) (node (lf 972891882211819716) (lf 1130491476795719692) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1859795) (lf 6272640659568023879692) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 105562176667712) (lf 1812127763) (lf 1812127763)) (node (lf 4362477585) (lf 100062672109620) (lf 4362477585) (lf 4362477585)) (node (lf 6107586627) (lf 1130534359092019232) (lf 6107586627) (lf 6107586627)) (node (lf 3178761) (lf 7969849206241004863510) (lf 3178761) (lf 3178761))) (node (node (lf 50031738707987) (lf 1117015862219309152) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224218816401005428890) (lf 8265006138411358617658) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401323098144) (lf 5460866824533992112136) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3522869) (lf 7010555472807673069606) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 123151745187880) (lf 11208532131) (lf 11208532131)) (node (lf 112713432342661) (lf 1035953265466703958) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693645) (lf 7305766411889671651336) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552966797) (lf 1026915282369413164) (lf 112711552966797) (lf 112711552966797)) (node (lf 102266125508746) (lf 1026915279751774252) (lf 102266125508746) (lf 102266125508746)) (node (lf 112163810721930) (lf 1130494775867523092) (lf 112163810721930) (lf 112163810721930)) (node (lf 7986667575) (lf 7453376395475658784780) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836931262867980292) (lf 109960491614280) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12550824083) (lf 123151745499188) (lf 12550824083) (lf 12550824083)) (node (lf 5839052823) (lf 1130512369261789222) (lf 5839052823) (lf 5839052823)) (node (lf 3457297) (lf 7305658335394219212826) (lf 3457297) (lf 3457297))) (node (node (lf 15944730714125) (lf 1008892084880736284) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592287) (lf 1116994970223067194) (lf 4362592287) (lf 4362592287)) (node (lf 15369789635) (lf 6051198663690790535176) (lf 15369789635) (lf 15369789635)) (node (lf 3506497) (lf 7969885243834116915238) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221568645) (lf 85770967367708) (lf 13221568645) (lf 13221568645)) (node (lf 88253503491431971867082756) (lf 102260621656104) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 1026943867457142880) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449960551) (lf 5903624713299868942348) (lf 7449960551) (lf 7449960551))) (node (node (lf 1187975) (lf 7113965579) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 8486367059599694495788) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027697804) (lf 1130507970141470742) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 208914994790492) (lf 828753600833699860) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 819742003734659206) (lf 123154362794070) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802505339063) (lf 864791189785149494) (lf 135802505339063) (lf 135802505339063)) (node (lf 136904298930377) (lf 1130511270421233712) (lf 136904298930377) (lf 136904298930377)) (node (lf 3490077) (lf 7305703374689027883040) (lf 3490077) (lf 3490077))) (node (node (lf 720662262378037388) (lf 8264961085922410414108) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1441187619047604256) (lf 1008911876090413120) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7449927719) (lf 7231799291609604079624) (lf 7449927719) (lf 7449927719)) (node (lf 3260747) (lf 1071957878195994672) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1122313) (lf 100064886702120) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 1026930672914726952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166964745) (lf 1130493675550572552) (lf 48933166964745) (lf 48933166964745)) (node (lf 958563) (lf 6051225687487578062860) (lf 958563) (lf 958563))) (node (node (lf 10035244966473436856328) (lf 1116992772206690358) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 3288719399) (lf 1116987273641639980) (lf 3288719399) (lf 3288719399)) (node (lf 1071971074416656582) (lf 1130512368456482842) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 141303889002688) (lf 7010456384819777716246) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14564139157) (lf 125351037190155) (lf 14564139157) (lf 14564139157)) (node (lf 16711688377) (lf 1035927976699150390) (lf 16711688377) (lf 16711688377)) (node (lf 6510321741) (lf 1130514569895690302) (lf 6510321741) (lf 6510321741)) (node (lf 3309867) (lf 7010555471708161441828) (lf 3309867) (lf 3309867))) (node (node (lf 10805829787) (lf 9150503880653881835548) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595545760) (lf 1008916274136924232) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 843877) (lf 7305631303900850290696) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 972886383511928902) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 10805813393) (lf 94563771711528) (lf 10805813393) (lf 10805813393)) (node (lf 1613893) (lf 9150611993433217990732) (lf 1613893) (lf 1613893)) (node (lf 13355938164705535475786) (lf 7305676339897124077576) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 24740957921293) (lf 136347495235595) (lf 24740957921293) (lf 24740957921293)) (node (lf 1400875) (lf 1026943867054456872) (lf 1400875) (lf 1400875)) (node (lf 972891882211803272) (lf 1130500272888872972) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 991349) (lf 6494019602851450667020) (lf 991349) (lf 991349))) (node (node (lf 10403094675) (lf 1008911876090232843) (lf 10403094675) (lf 10403094675)) (node (lf 12886352044) (lf 918844280247222324) (lf 12886352044) (lf 12886352044)) (node (lf 14564352197) (lf 138001058660388) (lf 14564352197) (lf 14564352197)) (node (lf 3293449) (lf 6125039693076896153626) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897410068490) (lf 1117018059967332363) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685107357) (lf 900822185827434554) (lf 12685107357) (lf 12685107357)) (node (lf 140752589619408) (lf 6051162634893771505672) (lf 140752589619408) (lf 140752589619408)) (node (lf 3359035) (lf 882806693175001126) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (node (lf 11476983971) (lf 837769590141796392) (lf 11476983971) (lf 11476983971)) (node (lf 15369609413) (lf 1117019159478976598) (lf 15369609413) (lf 15369609413)) (node (lf 15906676909) (lf 7305793433487435923464) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046286980976582794) (lf 1116987274916986924) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 8264961094718503436332) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124504285601153036) (lf 1130511268542185492) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2039929) (lf 5682272796012252938260) (lf 2039929) (lf 2039929))) (node (node (lf 10537312389) (lf 109960223342664) (lf 10537312389) (lf 10537312389)) (node (lf 1387172460461588500) (lf 1026943867054456884) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526426882121) (lf 1130522264866586662) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162391) (lf 7010555466210603302938) (lf 3162391) (lf 3162391))) (node (node (lf 51129505521677) (lf 774704903586414620) (lf 51129505521677) (lf 51129505521677)) (node (lf 4228341807) (lf 9150593969139103825978) (lf 4228341807) (lf 4228341807)) (node (lf 1876069) (lf 7010429355525432049672) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 8781623047872106397734) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 85771235835932) (lf 11074183301) (lf 11074183301)) (node (lf 94569074278532) (lf 1116994970222805032) (lf 94569074278532) (lf 94569074278532)) (node (lf 127007083520195) (lf 1117019159479009382) (lf 127007083520195) (lf 127007083520195)) (node (lf 7449927759) (lf 6493920523659648335884) (lf 7449927759) (lf 7449927759))) (node (node (lf 1695883) (lf 837769595577647158) (lf 1695883) (lf 1695883)) (node (lf 97318390243469) (lf 900814489514475564) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 138002669158422) (lf 5302214727) (lf 5302214727)) (node (lf 2105581) (lf 891813891221798932) (lf 2105581) (lf 2105581))) (node (node (lf 14563860629) (lf 125353654517846) (lf 14563860629) (lf 14563860629)) (node (lf 100617327796375) (lf 864791191127326774) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869907) (lf 138002669371440) (lf 6241869907) (lf 6241869907)) (node (lf 3244321) (lf 7305766425083811184672) (lf 3244321) (lf 3244321))) (node (node (lf 846764701413179532) (lf 837755299711893532) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691421881) (lf 1008911876090445888) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407143526599) (lf 7969669054559328321544) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457357) (lf 8781505959779352690736) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9740205138888510980100) (lf 105562444922920) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 127005875298467) (lf 112156226453544) (lf 127005875298467) (lf 127005875298467)) (node (lf 4899512329) (lf 1130500272620437512) (lf 4899512329) (lf 4899512329)) (node (lf 974899) (lf 828747003226963980) (lf 974899) (lf 974899))) (node (node (lf 14026940557) (lf 918836587893719098) (lf 14026940557) (lf 14026940557)) (node (lf 4228243499) (lf 94565114265644) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556937) (lf 1130534358689366042) (lf 123709085556937) (lf 123709085556937)) (node (lf 3219847) (lf 6493992586751244533782) (lf 3219847) (lf 3219847))) (node (node (lf 14564139145) (lf 7114276871) (lf 14564139145) (lf 14564139145)) (node (lf 34638576050203) (lf 1026920777310224438) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510305367) (lf 138002669535300) (lf 6510305367) (lf 6510305367)) (node (lf 3457325) (lf 936845490522554404) (lf 3457325) (lf 3457325))) (node (node (lf 12819095707) (lf 1035913683047989276) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 1117002666804428872) (lf 1597507) (lf 1597507)) (node (lf 843849) (lf 6493992579054663139336) (lf 843849) (lf 843849)) (node (lf 3424613) (lf 1071975470918910040) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 548869) (lf 3457387) (lf 972891881472720958) (lf 548869)) (node (lf 35736342732817) (lf 85769021243420) (lf 35736342732817) (lf 35736342732817)) (node (lf 6644392003) (lf 1008918473160179788) (lf 6644392003) (lf 6644392003)) (node (lf 827465) (lf 6272640657369000624136) (lf 827465) (lf 827465))) (node (node (lf 900799099506311300) (lf 9328869416) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1035927981061849222) (lf 6040502312) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311039013063) (lf 1130514566271811592) (lf 119311039013063) (lf 119311039013063)) (node (lf 2056439) (lf 8781343810401557757964) (lf 2056439) (lf 2056439))) (node (node (lf 14027071633) (lf 1026922978950807610) (lf 14027071633) (lf 14027071633)) (node (lf 1450033) (lf 1026915280154820652) (lf 1450033) (lf 1450033)) (node (lf 8265082710607389065360) (lf 138001058627616) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3293443) (lf 936845489583030294) (lf 3293443) (lf 3293443))) (node (node (lf 972878685320429704) (lf 136348770959450) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1414162721943142426) (lf 8486511180285328752694) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 745559) (lf 1130534361642156102) (lf 745559) (lf 745559)) (node (lf 3244337) (lf 972891879727890468) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 8265006124671624773776) (lf 94565113888808) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 112713432342723) (lf 126450683035734) (lf 112713432342723) (lf 112713432342723)) (node (lf 893035) (lf 936845488643506184) (lf 893035) (lf 893035))) (node (node (lf 81000834017446539126980612) (lf 864785690750451723) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 1117018059967332392) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99739700883462732043010058) (lf 1130514566540247052) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147479) (lf 8781415867995595816972) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 105560230330375) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 1026932871938015284) (lf 3691421747) (lf 3691421747)) (node (lf 118761350267028) (lf 138002669273124) (lf 118761350267028) (lf 118761350267028)) (node (lf 3260685) (lf 6125057707475405668378) (lf 3260685) (lf 3260685))) (node (node (lf 837756402579759242) (lf 136347495776267) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 35738356244535) (lf 102260621885498) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 7010393326728413020168) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 1071957877524906022) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483134469) (lf 136348770959367) (lf 2483134469) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 1008906378532012072) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 1117015860944044122) (lf 1630279) (lf 1630279)) (node (lf 909419) (lf 7969885227341442498568) (lf 909419) (lf 909419))) (node (node (lf 385035) (lf 109960223064116) (lf 385035) (lf 385035)) (node (lf 59926403964941) (lf 8264979109117012951084) (lf 59926403964941) (lf 59926403964941)) (node (lf 112713566560397) (lf 1130488178931875862) (lf 112713566560397) (lf 112713566560397)) (node (lf 140754200477912) (lf 6272613642368306118676) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 10256632915856606773254) (lf 112159514902604) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512784544503578662) (lf 837769592020877366) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1549304248956297288) (lf 1130511270018580522) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3326231) (lf 6272640670563140157472) (lf 3326231) (lf 3326231))) (node (node (lf 10478164982626875768844) (lf 85767947190300) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 864796144299327646) (lf 900825484362317888) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 129757741859012) (lf 8781316786604770230280) (lf 129757741859012) (lf 129757741859012)) (node (lf 3227975) (lf 909828291207708714) (lf 3227975) (lf 3227975)))) (node (node (node (lf 188423) (lf 1116978477548142603) (lf 188423) (lf 188423)) (node (lf 125355869642884) (lf 1026926274868150312) (lf 125355869642884) (lf 125355869642884)) (node (lf 1035941177416278150) (lf 16846028917) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1958094) (lf 7453151215494289850380) (lf 1958094) (lf 1958094))) (node (node (lf 1187857) (lf 100064618528822) (lf 1187857) (lf 1187857)) (node (lf 6936768500368374268044) (lf 8412634126500250615852) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 909391) (lf 1130494776270176282) (lf 909391) (lf 909391)) (node (lf 7986864191) (lf 7969885233938512265236) (lf 7986864191) (lf 7986864191))) (node (node (lf 14563860617) (lf 136347495612423) (lf 14563860617) (lf 14563860617)) (node (lf 9076653869361651925142) (lf 918834385582129206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6107586587) (lf 138002266783818) (lf 6107586587) (lf 6107586587)) (node (lf 3227943) (lf 6494001601647080685604) (lf 3227943) (lf 3227943))) (node (node (lf 270367) (lf 7527172387765978988572) (lf 270367) (lf 270367)) (node (lf 106115557171361) (lf 8486529200181396406336) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407143297191) (lf 6493947543058389352456) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359067) (lf 114361961480254) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286731) (lf 3408241) (lf 7969903275824812474438) (lf 286731)) (node (lf 10625756967207516225552) (lf 9150593952646429409308) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235326147) (lf 1035940071327088716) (lf 15235326147) (lf 15235326147)) (node (lf 991273) (lf 7305658325498614562824) (lf 991273) (lf 991273))) (node (node (lf 352267) (lf 125353386082344) (lf 352267) (lf 352267)) (node (lf 26940786663433) (lf 7114244136) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455598217) (lf 1130484879725854732) (lf 114912455598217) (lf 114912455598217)) (node (lf 2056419) (lf 936836692818788364) (lf 2056419) (lf 2056419))) (node (node (lf 1543675923) (lf 1116994970222805003) (lf 1543675923) (lf 1543675923)) (node (lf 3288703017) (lf 1116987273641803820) (lf 3288703017) (lf 3288703017)) (node (lf 1008921229187940496) (lf 1130514567882424352) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3449251) (lf 972878684648833046) (lf 3449251) (lf 3449251))) (node (node (lf 32437539397651) (lf 123152416636939) (lf 32437539397651) (lf 32437539397651)) (node (lf 9224227824150620029098) (lf 7527136375461634375738) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321753) (lf 138003206504536) (lf 6510321753) (lf 6510321753)) (node (lf 3391797) (lf 7453250308979743342630) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 2886000675) (lf 109955995041832) (lf 2886000675) (lf 2886000675)) (node (lf 15369543875) (lf 1035951066443415638) (lf 15369543875) (lf 15369543875)) (node (lf 893029) (lf 114361558433800) (lf 893029) (lf 893029))) (node (node (lf 112711552868493) (lf 94567328858156) (lf 112711552868493) (lf 112711552868493)) (node (lf 102815948431523) (lf 864785690750517292) (lf 102815948431523) (lf 102815948431523)) (node (lf 927853687049044106) (lf 1130488178797658132) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974903) (lf 909828289194442764) (lf 974903) (lf 974903))) (node (node (lf 29139004465171) (lf 1116998270033264704) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388643) (lf 126450683002932) (lf 12282388643) (lf 12282388643)) (node (lf 5973401623) (lf 138001058676774) (lf 5973401623) (lf 5973401623)) (node (lf 3260687) (lf 6272640667264605274138) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236565) (lf 837755296490520604) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356211759) (lf 1008908577555562554) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181459523) (lf 7969624018563054534664) (lf 7181459523) (lf 7181459523)) (node (lf 3408193) (lf 8781505954281794551846) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9463472261) (lf 900805696441352220) (lf 9463472261) (lf 9463472261)) (node (lf 55528894308389) (lf 1116992771199516712) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687899719) (lf 1117019159478976602) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927727) (lf 972891877848842248) (lf 7449927727) (lf 7449927727))) (node (node (lf 647215) (lf 125351036878859) (lf 647215) (lf 647215)) (node (lf 11068532859376786292748) (lf 864785692495446060) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 130305886822541) (lf 1130496975025029142) (lf 130305886822541) (lf 130305886822541)) (node (lf 140754200232120) (lf 6493992585651732906004) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 12282159251) (lf 1117004867103031372) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957911) (lf 837769593363054646) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711885001) (lf 1130534359763107882) (lf 16711885001) (lf 16711885001)) (node (lf 3277083) (lf 936839992695898144) (lf 3277083) (lf 3277083))) (node (node (lf 103914386186381) (lf 1116978477548339228) (lf 103914386186381) (lf 103914386186381)) (node (lf 105015844192414) (lf 8265060184905422045248) (lf 105015844192414) (lf 105015844192414)) (node (lf 129757741613220) (lf 6493929528659879837704) (lf 129757741613220) (lf 129757741613220)) (node (lf 3162443) (lf 891813893100847152) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1237127) (lf 3489988619) (lf 1237127) (lf 1237127)) (node (lf 56628540153895) (lf 109956934729768) (lf 56628540153895) (lf 56628540153895)) (node (lf 4899528773) (lf 1130485978969063432) (lf 4899528773) (lf 4899528773)) (node (lf 909361) (lf 5682272791614206427148) (lf 909361) (lf 909361))) (node (node (lf 2214731785) (lf 1008906381418037302) (lf 2214731785) (lf 2214731785)) (node (lf 8707709974640019669132) (lf 94564040491052) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198023) (lf 138001058578458) (lf 13893198023) (lf 13893198023)) (node (lf 17249018081) (lf 6051225692985136201750) (lf 17249018081) (lf 17249018081))) (node (node (lf 14563942549) (lf 123151745499143) (lf 14563942549) (lf 14563942549)) (node (lf 12953526455) (lf 100061598629942) (lf 12953526455) (lf 12953526455)) (node (lf 6510321755) (lf 138004682702958) (lf 6510321755) (lf 6510321755)) (node (lf 3195179) (lf 6494019616045590200356) (lf 3195179) (lf 3195179))) (node (node (lf 4228112407) (lf 918820091930968092) (lf 4228112407) (lf 4228112407)) (node (lf 141300197630113) (lf 918844281186779208) (lf 141300197630113) (lf 141300197630113)) (node (lf 1108012517094375590) (lf 8781343808202534502408) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3277149) (lf 114362364133444) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 548899) (lf 3391859) (lf 8781623065464292442182) (lf 548899)) (node (lf 12953329823) (lf 837764092583575592) (lf 12953329823) (lf 12953329823)) (node (lf 14161633475) (lf 1008918473831350348) (lf 14161633475) (lf 14161633475)) (node (lf 59930564976683) (lf 8781397851398063046664) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1400971) (lf 126453166161960) (lf 1400971) (lf 1400971)) (node (lf 3288670245) (lf 126450683035688) (lf 3288670245) (lf 3288670245)) (node (lf 7969930299079227113608) (lf 1130493675819008012) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1859763) (lf 828753600296828940) (lf 1859763) (lf 1859763))) (node (node (lf 3422773267) (lf 105558888153099) (lf 3422773267) (lf 3422773267)) (node (lf 91880723694654925561987088) (lf 1008908577555300404) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6107586579) (lf 1130494776941264932) (lf 6107586579) (lf 6107586579)) (node (lf 3211529) (lf 936857584211116054) (lf 3211529) (lf 3211529))) (node (node (lf 85231410240267290920763402) (lf 1035953267949748324) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9224227823600260169882) (lf 8486367067296275890234) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345441489) (lf 5534653800828964536328) (lf 141302345441489) (lf 141302345441489)) (node (lf 3359031) (lf 7305703377987562766374) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 125351036878888) (lf 11476967587) (lf 11476967587)) (node (lf 15369576645) (lf 125351439925334) (lf 15369576645) (lf 15369576645)) (node (lf 7315693613) (lf 7453340364479616499720) (lf 7315693613) (lf 7315693613))) (node (node (lf 6346382602072256233604) (lf 1035922481624170540) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 837764100167843978) (lf 94565113954348) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 113263322349706) (lf 1130496974890811412) (lf 113263322349706) (lf 113263322349706)) (node (lf 16712130791) (lf 936857583540027404) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312403) (lf 1026930675263766600) (lf 10537312403) (lf 10537312403)) (node (lf 1387172460461703204) (lf 125351037190196) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1777753) (lf 1130514568285077542) (lf 1777753) (lf 1777753)) (node (lf 3178773) (lf 7453232287984164061210) (lf 3178773) (lf 3178773))) (node (node (lf 51129237069837) (lf 1026906483658653724) (lf 51129237069837) (lf 51129237069837)) (node (lf 34638576148527) (lf 8412724206189379584058) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369789603) (lf 6124985639985762959368) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 8781559997477323096102) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000375941) (lf 85767678558219) (lf 10000375941) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 1008908577555300392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768226848774) (lf 9150621011627589025888) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076833871) (lf 6051198665889813790732) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1302673) (lf 136348502523956) (lf 1302673) (lf 1302673)) (node (lf 97318390292621) (lf 864785693569187884) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062962225558880396) (lf 1130511268676403222) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2105595) (lf 7305658332095684329492) (lf 2105595) (lf 2105595))) (node (node (lf 10805764245) (lf 123151745466379) (lf 10805764245) (lf 10805764245)) (node (lf 101717107859607) (lf 864791190053584950) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272265) (lf 1130512369932877872) (lf 15101272265) (lf 15101272265)) (node (lf 3522845) (lf 936845490254118944) (lf 3522845) (lf 3522845))) (node (node (lf 846764701413228692) (lf 8412535038512355262492) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 175926223028272) (lf 1026926274868330560) (lf 175926223028272) (lf 175926223028272)) (node (lf 6912794663) (lf 7305586267904576503816) (lf 6912794663) (lf 6912794663)) (node (lf 3293515) (lf 7305766433879904206896) (lf 3293515) (lf 3293515)))) (node (node (node (lf 40134925950981) (lf 102263909990440) (lf 40134925950981) (lf 40134925950981)) (node (lf 88859811120682653817520134) (lf 1035937872303685672) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4899528713) (lf 747672312786239496) (lf 4899528713) (lf 4899528713)) (node (lf 958547) (lf 6125012663782550487052) (lf 958547) (lf 958547))) (node (node (lf 9731940489) (lf 1116992771199516683) (lf 9731940489) (lf 9731940489)) (node (lf 4228259887) (lf 1008900880974168108) (lf 4228259887) (lf 4228259887)) (node (lf 114912858317001) (lf 1130514567479771162) (lf 114912858317001) (lf 114912858317001)) (node (lf 3162371) (lf 828750302432985110) (lf 3162371) (lf 3162371))) (node (node (lf 12416458889) (lf 125353654517850) (lf 12416458889) (lf 12416458889)) (node (lf 136352328261814) (lf 100062672371766) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321693) (lf 138002669486142) (lf 6510321693) (lf 6510321693)) (node (lf 3375405) (lf 7231916400593078714404) (lf 3375405) (lf 3375405))) (node (node (lf 10805829783) (lf 85767947468828) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933595480224) (lf 1026930672914841672) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8121016421) (lf 936836692550352904) (lf 8121016421) (lf 8121016421)) (node (lf 3342687) (lf 1071965575314260038) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 12953329821) (lf 94564040146984) (lf 12953329821) (lf 12953329821)) (node (lf 55530505183301) (lf 1035940071595622476) (lf 55530505183301) (lf 55530505183301)) (node (lf 13355938164705535475754) (lf 8781415865796572561416) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 42333143932933) (lf 136348770959400) (lf 42333143932933) (lf 42333143932933)) (node (lf 58827026571307) (lf 1035951066443415592) (lf 58827026571307) (lf 58827026571307)) (node (lf 1663051) (lf 138001058463756) (lf 1663051) (lf 1663051)) (node (lf 958565) (lf 828755799320117260) (lf 958565) (lf 958565))) (node (node (lf 12013707411) (lf 1026926277217255488) (lf 12013707411) (lf 12013707411)) (node (lf 11879678096) (lf 109956934729780) (lf 11879678096) (lf 11879678096)) (node (lf 14161584277) (lf 1130507971080994852) (lf 14161584277) (lf 14161584277)) (node (lf 3326217) (lf 6272613645666841002010) (lf 3326217) (lf 3326217))) (node (node (lf 102815008792731) (lf 1117018061242564708) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953559213) (lf 900822186095870010) (lf 12953559213) (lf 12953559213)) (node (lf 123709555343520) (lf 6124949611188743929864) (lf 123709555343520) (lf 123709555343520)) (node (lf 3391803) (lf 891813892429758502) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3441023) (lf 1409359877) (lf 1409359877)) (node (lf 12013854883) (lf 864791188308672552) (lf 12013854883) (lf 12013854883)) (node (lf 13758931077) (lf 136347495776342) (lf 13758931077) (lf 13758931077)) (node (lf 15906480301) (lf 936856483759947784) (lf 15906480301) (lf 15906480301))) (node (node (lf 253969) (lf 100059182432267) (lf 253969) (lf 253969)) (node (lf 26941055131661) (lf 8412535047308448284716) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939107644646129676) (lf 1130512368053829652) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1693419988264583256) (lf 6125012668180596998164) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1286293) (lf 1117002667811340360) (lf 1286293) (lf 1286293)) (node (lf 1499191) (lf 1035953265466703924) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 1130534359494672422) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211543) (lf 7969849208440028119066) (lf 3211543) (lf 3211543))) (node (node (lf 51129237020685) (lf 774704903854850076) (lf 51129237020685) (lf 51129237020685)) (node (lf 96111964126363120197550110) (lf 1026922976736215098) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7315693605) (lf 7231790284410349322248) (lf 7315693605) (lf 7315693605)) (node (lf 3227973) (lf 7010555475006696325162) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 1026906486276390940) (lf 13221666949) (lf 13221666949)) (node (lf 125355869642914) (lf 900825483422728232) (lf 125355869642914) (lf 125355869642914)) (node (lf 127007486189767) (lf 137997837049864) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449927727) (lf 828743704692031500) (lf 7449927727) (lf 7449927727))) (node (node (lf 1302663) (lf 864791188308672523) (lf 1302663) (lf 1302663)) (node (lf 130304007577765) (lf 8486403088396713525292) (lf 130304007577765) (lf 130304007577765)) (node (lf 647243) (lf 1130522263792844822) (lf 647243) (lf 647243)) (node (lf 2105533) (lf 7305766418486741418004) (lf 2105533) (lf 2105533))) (node (node (lf 10805764233) (lf 126450683002891) (lf 10805764233) (lf 10805764233)) (node (lf 105015642742935) (lf 9150449851752004452406) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241869899) (lf 1130522265537675312) (lf 6241869899) (lf 6241869899)) (node (lf 3277089) (lf 7305793446681575456800) (lf 3277089) (lf 3277089))) (node (node (lf 1302559) (lf 9150422815860589019164) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 1026926274868363328) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143526567) (lf 8781325793804024987656) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490125) (lf 936857585955946544) (lf 3490125) (lf 3490125)))) (node (node (node (lf 79791760605864921497911300) (lf 109960223064104) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100066766635142) (lf 1008918473160097832) (lf 100066766635142) (lf 100066766635142)) (node (lf 5973286921) (lf 138001058430984) (lf 5973286921) (lf 5973286921)) (node (lf 811091) (lf 7010456379322219577356) (lf 811091) (lf 811091))) (node (node (lf 10805715081) (lf 102260353220619) (lf 10805715081) (lf 10805715081)) (node (lf 7449468971) (lf 1116987273641672748) (lf 7449468971) (lf 7449468971)) (node (lf 114912724066449) (lf 1130493677161185312) (lf 114912724066449) (lf 114912724066449)) (node (lf 3227907) (lf 6494001593950499291158) (lf 3227907) (lf 3227907))) (node (node (lf 828750302433935496) (lf 7114276875) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 32439015923739) (lf 1035927976699183158) (lf 32439015923739) (lf 32439015923739)) (node (lf 794715) (lf 1130534361507938372) (lf 794715) (lf 794715)) (node (lf 3506477) (lf 7969786163542802956324) (lf 3506477) (lf 3506477))) (node (node (lf 12819095703) (lf 1116978477548617756) (lf 12819095703) (lf 12819095703)) (node (lf 4765294659) (lf 1008916274136957000) (lf 4765294659) (lf 4765294659)) (node (lf 843817) (lf 828752500516749320) (lf 843817) (lf 843817)) (node (lf 3457381) (lf 936857586895470654) (lf 3457381) (lf 3457381)))))))
set_option maxRecDepth 524288 in
private def p35185 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d485e90f18db61b64877c6d105da0bc4876c09721dd0c6609a86db0db21b4406980d707960c6487682ed05e243be11b82b8a1db03f46c850eb898a3642874c8270f85439e0cc80d10e964396414872a801706643a5874f0dfa1c1439587d501a2002c25350e383f21b441f183ca826b04d46b750e18e9e20343ea50df8eb20832867c11500ce433a86ec6d1079603941e884db21b7082c06890a90eb1436636890d7812a069a852d0a50362024c65550d58da20f3a869c6930d0e01bc0388369161904d636890c7026a35841ef83cb219b035c18d50cb8df21c5403d50c78da207e41f083ca826b42ec6a78135057a34a415f8cab00b2024c17986d11a2a42c48658c8b219a06b405b80d715d2069c19f835306a233f46708d3f022a08bc86350cd80ca03cc85882f3011e43340ff81fd19c233f485090d1822a0344867c7290e561cb437c86fd0e021d643a58741041a06642be8148a19b0bcc04786d1079e0f2c1a883d11a7e08bc22650cb80b2024c36d80f704ba02dc019817103ae43260fe908c889b0a3c07990b100d2082c3ac875d0df21c0439487630e32034413a808300f6174422680431b0e364481f8d7ea18f01a414790c5828e09cc861c743101a1da2860c14700f6429e39e89bd904e1c522b3c8290e7104d64de8d6f07be358409a8aed0ace1b4412f8d29051234fc1a883ce937b04d436883ca826b26f4457813501ae07fc0fe81f919c233f408a90a71b1a41946c3853515dd42fe1f08d6ea17b0f7c6b750bb8da242e604b82b4a16f13142595093821a045484950b58e121daa4dec6db0dae035c06d80e303fa07e467e8d150b0e15fc2b490a51b1a12cc4de8af103b213142d150b3907a200e4178802a15b1dac06887090e611e1636890ac84cf1b4415a4135a162345409a8cfd03d233842b08d6e84bf097c01082668ac31b441a983e1079104d68588d1503be031405f85670ac21b4404a81a7035607240d681cb003e00cc0868cc51956011405187230e4a1bf438087850e7642cc1308d29049e04d2859d0b11a2a077c06580bf0da20f2c1e883e3062e3582858c1df0da207840f18cfd19c242be04a90ac938308bc13945678ace2c344e050ad824606aa855c31701a21e0c854c8270e51429e67e8d15214a428404686db0ad226fc0cc81d903ae1d3c02b80bb0e0a12e43ea84a7080235fc2658d90a14b06b40d781b1198a32ac851c057016d428627184df213f361c8328d8c961b1b4406f83ce9383159c36883c9079e07f40fc89c119162bb46b783df1ac20a3c14a8d3f16172b7c6944aed943e161c50e49c19ade345467e86db0dae05f40b88d930b4233140eb8593035e2702574c6d101ae0f3a571c07115bf08d413f45678ace1b5c3438ac986e61b22408c071046a0a02388c7111021286e0848d908c070fec1e545678ace180c30686d90d1e171c34385fb159217a42418a1a95932b7c45b8b0b15f610cc2158ac915d1180e34786d90b8e1a1c5768ae31452180c5868b050bd52bb645e8aff161e10cc2158aec8acf1b6436b868f0d0e364c2b390910b92171c363806115c611fc6c8903d19154276039840908c9426e0119099806e097284bc055207942562c38af4a127423467e48398dda1c4e41c8713105720ac36a4aed95da2b2625a84a11b19159e5648566a1231a44847c4370a4542363688615812a06aa2b3cb051b261a3c3438ce10bd614bc5798601143915862b0856716121854582c3511add2b261a98d6e8c2b1a3c34385eb0bf62c122b3c6150a96158436b868706e61b2a2b0c5610ace2c2230acaf90afe2c022b3c6d107920dd46b74561916a2c1c57c86d115922afc1d286af0dda20e4389882b107a1c3440b832b0da20ad41e78d4f03fa33f42b085670c29422e1c1879d0f3e1c4c386878d0f320cdc1468346a0f741ec3ce5089847e090434d50878a9e1b1a056c0ad09b14216417878ea10710c42915081847200e283fc7130f591e5e3d6879190761e5a387c79107b21c3c3d8507d907241ee41d878ca0f30ce4828c6d520a21e4283bc69d0d7d4056325844f202941d6193826f068d206640c86848fcf20ec3f3507390461e42838c245056541be31d843d09a141b6344850f8a961bbc36345058a0a0364287506b8d5e0ec41a34a1b8c1a183c50d5069a0ba419e04b8237056512be20884aea0cb02642778411096d41868308e4ea0c71bbc367506188e6391282fc763104e1e0a1cac6d107360e5282ec6d10729416e1cf86e2a0b301cc23050578f9241564068742a0a703740708038a0a3208c4184239847208ec34d504f80e613bc230504d80e61b1c35b8468a0971bc436750498d6e1b32823c5550d9d41160368101010d410e08283eb064512be04c84ef095d166e2cd86e2a08315a464350398132102c81c503f89d601cc240840908c540d62759034a07b01b4081848f010d40ee03684eb0912118a81cc4c309d212ba81bc4eb0912118281ac4890a1940ce36a83d7105a20bc3d746158d3a1aa436a86150d0940c641d882aa05f18ac2508620a05b0b34815c6d50efa204c41950298ae212842b6501b8bce406a281c4fb0a060392813c83b1071409637783730ab21b2a811c1290349408634e86a90d7d407e28c851b0071407619583a70701406e11e828696c72d8c5b0853f16e12d8e29d853d16c5) (ReplayFast.packedGroup 6 0x1d04870c81d0e591c16382872e8c07180c005823500b2024c5828071026a1b6c36b86d1079603941fd90ff21c20a046a880710d1e1a1c2f484eb08be021c14d8c888f171c243c55105800e114a870c23500e21a3c34391051a9a13ac8705105a20a41942758d89222633e2882c23500e21a3c34390e18bd20a02004c2f9062e42ac3c1800900ce01ac37c8ccf19b21db483282a90c32336a386c08d011e33aa22ec0f11911002e0498b0500e204d436d86d90dae1b44349869105d2002c22e83cb079e0f441a8835f0c060fec07290ff0e1a439c09590e11a86334c6a88cef05fe07a404684db01261a443478067215603c46b58c7f009e13a427580bb20a6132c20d50e19aa2438468e50e78126074485150e1857a350a55bc8270e791c3636883cf06a2441c027910488bb002c36d86d901262c141748071026a1a4434780d703be07fc0fe81f90e1a023c17f911521c209fc140835121ce013c04380bb016e075c09b8039084e11742e6841b098a2adc15e8d5c956f445c1278647156d445e3238b06a22b346c6658ce519fe03cc27390d1012606b40d780b700ae32ca870c13501262c14005870d05fe023c0fc81fd03fe077c06b86db0db20ba48708d0519da3344273911118fa013c05d8d5d098a3564889c6190ad22a62868c06721a14446033804101de443e03d910d81a242a68548714a1c304d40498b0500161c3411681f903fa07fc0ef80e30db61b641748071057a22b4870510b8a6a0532884ccd300ce139c06850e18126334c6b580670dfa42dc6b34d2180e222b61a8827e8e1b01c413f83511a85002e36d86d901262c141748135004200cc01b90c90e1a441c06b80e303be07e405d80b7096e075c25c81ad001607fc456400b8066432411486db0db22c14174808f05fe3484033800b221233b46ac811509ce15a430c84ab21c206623a7c80d0e9d442614a82bd0dfa359c0b88c868dfb0bfc04784e10c322bf4154876f0dfa1cac06880f30ad2338a005cd1b19ca33fc692811501e6002a883c6db0db2024c58282e90dae1b441e583cf06a2180c1fd821f016d441668e90e79aa20a5463f4d218db61b6458282e90da2296c1e7835106be334a52dc033219200dc07181ff096e33446658cc719b60af430c856915f922b68738cce8e1b1b6c36c8093160a0ba409a870d06a209f44568a5b149a350a301c6db0dae1b4406b80f90c05296e3258aa894b3348463a84711a45293636882a10caa2962456ca270caa2892386c033219200dc01086db0db2024c58282e904d21b441d283c915d20f3c1e880bb016e038c0ef81ff03f212e40d684b70e1a33446678cc91996331c66d82f9011e03cc2738569057a22b4855470d80ce439c52d86190e1a293252dc2ff011e35646928d0f057a03cc27390aa8e1b1b4430c8a5b15320cac35783470f321c343cf85690705439e6818d4119d6352c07982f9011a0454005c4e70ad2002a582c6d1220d04d636d86d90da204d48738093160a0c6488282e9220f08f415c5105863242c46b750fd89021112862c5d108b142fe1e8820aa1631b441ef835107910c665828d291a7e0a345828d291a7e08ac034813505761b4418c80bf0196077c8588d1521c635841e783cb217b0cfc1e8905e863334fc85f8d61063204d487382d71a9e0bec04780690da24284068872d0e021d9c4e0833f21790c6669f813521ce42fc6b082d71a9e0bec582868f0d26091c8718d151a5208ac04983190da203bc6458d91009e43f40ff81fd19c233f408a90c5217b42f41e450c580d20cfc86251018ed21c163828743028d43f603686d10d261a443478687079e0f2c07283df09d213ac81e83690836053c82950bf960a34a469f822b21ce024c09a82bb0db61b64368830705d20ae401990c919fa0234850909301e634548638d6ea1270bd403486d101a242ac39683d10e020f243b3833f04e52c16873813505761b4416c82dd1a9e358404782f32126077c0ff81fd03f2338467e8d152142019c07980d10e5a1c043b38b051a7e42fc85589c121e70f4419f83c8a17f03cc1478c8b1ade42fc86749bd937a1d8a85fc17702e234540d78cc4960b01c411a8b0504fd424e873813505ba358487e8c8b217e424c1478b051a7d424e87390f31a2a43fc67e90bf067e43f46458065026a0b746b082d91a9e0bcc88086f90e7a1d8c4e08d3f06be3384849910383d2051a880d0e7026a0b746b090fd191603c416c8d4f05e60aec3688783062e0f441e550ff8396436285fd0f31a2a1b4485f83c8a1fb43cc68a81771add43ee22f85e8a0bf0c5c82f8272a1f3209c3b150f38406439c09a82dd0db61b5c36883cf07960dbc1fd50e7a1ce036c87c50e7995604d487890e31a2a03ac04590f31a9e439c87c80df03fe07f46708cfd0362045403390a12162433c06882fb1a7e09fc19f81470e7a1cfc37c86fd0eb21d2c106857f033143e609a90f10da243e2873c13521e21b4487390f9a17a0f2a873ccab026a43c48718d150066432467e81b121e6353c36d86d905de08d469f82fb00d200dc07590b10116038c0ff84b719c2363485081150ad2439a87bc8290e9543ce655813521e2438c68a80eb2162022c15d86d105aa0ae46948033006e011c8648cfd0362028c39086f90e9243cc1e580e303fe12dc6708d8d022a43d62b48198a1e7)) (q (ReplayFast.packedGroup 6 0x473a8efc6eb19c1477616e831ea3b71b5440f882f1059476621e85cca1530344854807ca3af007c02781dd03512dde1dd8b769a7b1b5c2d08ccd1a0234f429785931861475636d86d702b6055c1fa51d38a9a14928e7c0e30dd645a63338ce08f3b1e7458ac6d1162a2eca86ac6d107be0f2258ac58717551e763ce8b14a1171a84194824b22d12c568e78b808f3b2c54368832b0f3a092484583c918ca45a458d508ba116358c86a81fd19dd422e3578a8f06ea30fc8458b30a39b025436881ab034e1b6c019801f023a473412e51d18b2614bc2d08c30a39b0b740ee4b398ac234b23cec32b151e2cc435083830f3a20ec3c68337049e1a3c36c85c91892161c61b4b319672161c598508b8d3a0cac8454b15951e2c5419591cc987f31442c38c3ea39f161c5bb4b15951e2c5419491cd87061e7441d87ad23970c4c1eb51c986de0d9a8e3c8231041471639880d0a38733c43018cd4a383438c87851bf8c0633ba547ca990b0e2a3a8dec6a106520ce28ddc4b71ae946ce15c8d44977f1b445e28bbf0bee2f0a5aec3d10da22d748d94ad78da246ea565c6d115960eb456b51bb96ba2e628dccce719e21a4c34386d1198e0db41a18b5d169d46de1ef8cee96bb0eec1d68b5ca36b0e0c83fc3d720fe1e728d9c3b1169d46c689386618ba219828d7c329066d46b66ba84e11af5099e04a8266a35707f41e751a983ea43fa301c1fb0c05469604a86d12349469e04a86d1007a00fc6508cbb234b04740e681a8a1cf03e4873509589da199a820cceb0c3233da576d04118e1289e5138aed0d0e1b5c364860f212a2bfa8d1c4ed01c9442e17982f51a55296e0338d4914b607c488551a1a3260f3a8b7c4e309be45ba8cfc6d103fe0d4c1e7519d852a345a8cdc0f7227d465608e90c8944f0c1c51391950ac1466611a825ca147035c06d90a2a32f465c8cc8c8f035e324a8ccc1b9036232ba8cbccb119c606d464a518782fa461a8c7c6d1231d4636350918c944f289c8cac6d1231e464e0718666a323136c333518f879e0dbc1e5518d865245a28aed15d198e0784664518b8c8e04d2513c291144d46260be8691230f05c42925185828e04540878caea2e301a4397876901a2197413d4a27944e04d23b6c8270ed945668b891591935460e6a590651a911c0603482f901a21cb438087670c96449a8c0c6471551424e04b86d1056a0ae415d8229212545fe2599163097200f4052517d903a1d9a8bdc147199d45e607880ed18d5289e3238a26a2ef0a241478c74a2e30b2415f8d18a2d71d748aac81d0e311be6034828f22a9158609a82f900161b448b8916b223a1be40ff860306a6158467383c91a020f440f0816502b631e465a8065035e436a37cc00b223a45ac66681f10df144763688089011a023c6738d2b03fa44728b5c0f322d6340237cc00b199a4594033813522e20be436880d10e521cb437c87010eb21d048bb8d0107c20f2419f8146a2ef459403386d1028e052419f83c907a2160410751758c3234da8b9c1ad041545c627084e522df34dc8328d34a2db019c0689107029945ae078817718f14596086811522c945a619b907b0705459e41d879ca2cb43246735163813241942598ca5098a360a8b0c0f301e231ca8afc17718f545760f181e919c5456e2978c28a2b30af464b51578c962e328aac03f00f5454e36886930d0e07e48638369079d454669b85db1b01453e4148722a29b0cfc4e0514b99ce33dc2ed906519e940c634286d5206220528a4c0fd228f016405b514590521dba870d0e10ecd450e0f081b101a202948a0c729104e1c8289fc093009e02da89ec6d10c8e2f0a89dc6db02be44e60ac81d6a26f1b6c027805103b542de27490b6a20b13842728d808e171f34068870b0e651c263b1876b0df21c2438a87cb220944d638091338e5a0342898c0d10e521cb437c87010e2a1f1c882d10500fd44be06884530e5a44b640e87c6a25701a40358d34a25308a415c5127845e09d285bc093216d449636d86d70da21a4c343836907f60f22891cd572243100c88fc53508b14476846911b80660ae288cd0ff1a09444e27084e5137f35648328d568f0b186420185690959180e04a87848013023c15f80ed0011002e00590f1217604d430189bf1a8544263a0814694b7043408a90c919d526fe09a800b0c061b6c36b86d1011e26fc52d83fb07920f2c19f835f03be07f48844a5b937e04d4005860321e21b440fc83cb079e0cfc1af8a5b193d354603d8003028d296e669807114b607a408a806701da0afc17f808f1aa2444c07284db01a21cb43808741029a35ac27585351ac9444e0838d6a9aa3026445c86191acd296e677821f21b126fe09a800b0c063542456c0990dfb13a40724603a1e242ec03886db0da20d4486383cf04fe036c07181df03fa00dc114823503b212dc30186fd1a0a33b464e8d1b1a8235640d88569058626fa37ec0670e1a22b452d86fd057a0afc64b4a5b85f2343c6538cf701e606c427390d0915b1b6c0ec8c9b1a3233ac6818d4b059206c42b489be8c0707fc06d90bb14b6333a005c071001608d445681350db61b5c368860303be07fc0fe81f907f60f2419f9112a22f441c06847058e0a034288ac81d0e81444e0498b050e1a44246a84a6b8c8e29aa884c2f919a6341c6778067022a03cc0a39109220f) (ReplayFast.packedGroup 6 0x486490d91fea253447c0ef921306023542860c0db0da2270413991291a0535460328d510fea1dac1398013000a4302880d10123cd3546032871d0e8a3542880d20924260c0488f81f503be019407780e9192a46948f68cb11a06043c88089c0a3cf48249098301223e077c071806523ce2034397876904e609e40079200a43b139c85051e7a412484c88f921d2432479a870d0e104f1479e0fa80e323cd4876904911f0c0607f4349868704d20db45225213a23e07f40fa81df01b6019436891a71a1203bc03d87150e32209c40e873d0eba051c0a5810d0b02484a90dc6d1075a2d2290cc75f0e86077c06d80650da2051c0a5810d0afa484e0d481ad0419482606b832303ea0a2c8ee80e307a2482490992190cce1bac69452199a42038c33392178dd6353a90acd031a4233fa8eec0d701de03a467f91dd1929484e88f818b0c2607d40ef80e300ca195c40687430ebe479c8ffc1df01b6019436891fea413447c0c5861303ea07f40ef80e301b601943688d091a3e03bc6908d450cae20343a1875f23ff051c105810d2411447e0c5861303ea07f40ef80e301b601948e7834323fe3424147828b04da09bc0778d531a3e34846a2808f0cce35ec273861901a235d43969065096e20746b983fd0f8e447a8e7c60303fa473c66a521187a2483e15d831aa41b47b4648520b89be138c66d906519b147fe0fa81fd01b601943688343234e3424077807b0e2a1c5c41388290e521cf439191ff018e0bd417d8d531a8a099c8f682b90576328401980a3241306b40d451ff83fa07d468480ef03be01948ff8cbb021e052429a8d7320ca35d4048920789be03428ffc1fd03ea342407781df01c6036c03286d1234a047465081a9011606b406884df09c645fc6ba51ab9aa60d0c66850bf83be035c36d86d905de33fc85f831a8caf0bec117808f0e5e1da4068827b0ba2195c8ff49e581ce03bc0748ce319260fac4f24b998da246aa5aecb5d1731439600c80d121ca1bea876c7f50ee9346e3688d1b21da3502901c22f24060efc1be92058dd6199c67e52038f4a1ea440e87f50ece1cc413d920181a2174427391ff8cd242828fdd1fb19f9348611b8d20a3fb12dc69251fb86fa353a8fcc4b71ab11efe40e87bea3ef08dc17647cd8f561f328fac0fb23da34ac17e8d3123e70f7c19151ed81261b4416b82b4a3d3199c69f5141a28203428e6c72b01a146a607780e91a0246a464c51c18222043c67386031999456604b8b04a19306b40d891e1193d3486368809705aa0ada659c2351a412fae02e9198974701940748ba2979700f401f8cb3191e478465c4ba3814601f45a1d1550e492c8e08a814696370df41534a8f8da220860fe83ca8f1f199c6b046bf811e0a9a309c6930d0e2a3c3ce87730c0645648f991c10536184c1b681fd239a0a4c6964613951e1e745f5877322b247cc86491c1168601d48ca836f053647bc13186d90d1e171c352869d0c06025436880710c261e3c35f85370302047401c842b17462f2c8f48b228f1f207c410882f10461e3c3d88b1b07ae1b441d6843717452c6e3688b99235e2c6a8e0c603012a1b6c34986870db207d487f91c123da0d9a8f9d1590ee602548f981f5211a43fc0198bc4a3e72fac3b986031996456404a879d067e2a3c03280750db61a4c34386d91686465467f80ef03c647dc1b68b0505de4694659803f021e051c39e88270e2a184c03e515997d61dcc3ce8a8f00ea47cc8ac919506de47d28fbc1fd231d47d60d3829b1a35069e04a86db0da20c6c06b80fb034e423408e81dca2b31dcc5f591f304ce0254547879d0da207d40d390ff1a3a087c10e91f51a3e2b2c8ac831b1a3547d687183511a360a3c68b51f38ee61e748f7825d2193180c3498687006608d4864836ca3e30c341ed51ef812a1b6c368801f00ba01640d481ab03ea07728f6c36d160a410c1764beb85322a3a5e2c6db0db21b4415c82ee96871dcc3ce8075178a46541b98b42978b1e743b98075232a0dcc1b78a8f0da22fac5e291e9875a47a28f5c4370b8d47a6194918d07060a5483f51958c061a4c343817f232a0d9a8f3c6eb23c7199c68a479f905e1e7a8eac73d104e1cdc09951c980ca03bc0f1820b028e44543ae4c7181ae0c8a3b9c773195e47248ea8c70a3932a3c8e4829b19d947560b88ceea3a31b5c8e851c9a3c646dc8f1879d0d261a1c8e491e30ee6475465751e580e613ac2048460a3c70c8c0848cf8a37333948c2c0fb13cb0b7418d47738f3a2a3c677836f0ee605dc638829b19da273608283228ee733bc3ce8ce30ee607948ae835319e11dce8f18ced0db604b40eb8cef0f3a0dbc4e6919723c2339407d8093067e279467891b906ae331c582831b00ce4614675870d05761d0c17e822d101a1dca8dcc79d19de0dbc5478ce723720a2c8dac16518e127968f18ced0db604b40eb8cef0f3a0dbc4e6919723c2339407d833f06a20d4c6738cc7063601a4115918505760b5c3a18ceb0e1a203417d87738ee60aa24e6c6d1139a27944ee8329075a46d28f1c12d0d2214940968ce301e61e74677837306de0cfc547816902fa331c8ae8c7100ce461401f828f0e7a339c41383510e2a33c403e83d30c1a2faa8f0c09301f60b748a351c7a1c633b25bbc2250b492c568e387b08f3b1e7458a83bb1702161c5bb51cf8c06))) (q (q (ReplayFast.packedGroup 6 0x6b40d88827101a296438a872f0ed246e484c83df236546e6032828b008201ea8d9cc9f23c234728d4d1550f0d0ebe36883d1075e0cfc1e4911ea34f035c06d803b007a010c65090bf1ae1461606d86d1045208bc8d9511f8406051414f8200a17f132c05c43af87a203bc14f81df01ae01941d78a5919ce0234591873d0e86209c40687210e2a1cbc8b780d1223e345c020807b052a34b4697831b23ea0aec85f8c98a23f03bc06b80db00ca447c03d803b007a32648f080b71a5a0b64885511f853e339c04683d101de035c1848d2d23c20c6c64c82bb221300f485f4a59853e077c06b90f514b20c8c6764a5983be43d452c80ef00ca0234591873d0e86209c40687150e5e1da46388c9d213200f4145807aa1eb03bc14782f51aa142fe0d880a2996b353c6908d2894b303bc0ef80d700ca29640468b230e7a1d0c413880d0e2a1cbc3b48cb5051e0a2c191909983be038c68d822f05f6034413d91130ba2195e3358d60875f0f44101829f0db607641d78a59011a1b6c101829f03b201940ef8a5916461d0440e874d022a06b487a8656996b03bc0ef80e300ca354403d82f505f60c0c00280411a3609dc8f685d10cd6353a52cc0ef053e077c52c8d5105ea0bec67691ed19d5296614f828f051632d232bc29f03be019432b880d0e862c8c0a58cf720ca14d467a4657840603bc38d8a590cad32d68dc8cec94b31da436d8203053e076407180db0086296425990b7098e35f252cc041000a349465a828f14b132d607781df01c601946a8827706020c0c2e88d750cd60c6232bc6db053e07640eb806500ea01ec03e828f0516195c6928a59a30a356232bc05701c6036c83284b3096e131c52c80b521310ebe36d8203053e07640d681df00ca339c046811516461d0440e874d033215a469b90b71a750a7e0ef80e301b61a4c34386d10c0607f40fa8657239e0ebc14f836d235234c46809225242634ac13382b9057600cc01b81a9096e06b469b8091196a0f4c90d8d2d243247b44068c990e4e028a65ad2252352082c8e4875f2382203465a8727234a028c64c429f81c645645d19209053d2e8e047808b0122326c6a590b71a990a7e8ac83af239e07d40fe81df00ca0a7c6a28d0301de42fc068872d174620740019108a17f456407183050cce353a5d1d1cf03ea456468180ef03fa35141d781df01ae036c03286d10e521cb4413881d0e421d643a0814723fe04341e883d3035235040d6831b23de0aec051429f97460ebc8e781fd03be019414f8003234e051c17e9116853f2e8c1d791cf03fa077c07180df01b60194368829f035200cc01a810d096e051c3a1880d0e5e1f2406882fd05fe0a046ba8d7b0ba2179c8908d72974703a485f429f83ea01d414f911f03fa0a7c91481ad075e473c0fa81df00ca0344394872d23de209c40e8ba30eb21d0415f814b243e3412914c2fd05e6354a14fc1ad03fa077c0718065053e42fc8f780d105fa0bfc913c6671af547be1d791cf03ea077c03287290e5a209c40e87590e82051c0a5810f23de487e2c0820ca3df32548d28cb0a17f062c30981f501c603bc6888c95216e487c687429f835a45640c5861303ea077c032809b01d22e8c15d829f0586034439488270eb242fc11a91ef04b92e8e07483af239e07f40ef80e301be01940518ba30e4a1c8c235881d10521d04395814b01a214d417e82ff1ae635ec2f384669617179c33543af8cae07d40fe81df01c6036c03286d1161646a46988d0122de48949098d2b04ce0ae415d8033006e08dc0d484b71a2e06b469b8091075e20a439180a3193247b469683d305ee0a5485543af8e561d6c06883af0415484e32b916f03fa34c48d4818b0c26077c0718065011e0bf4068872d103a1f1c9098d370c3247a2912c03d007e32648d28cb4a4470194021847d00f9484e32b916f239e038c06d806520ca12dc69a83fd081614d422884711a652c2e0718b0b2413139c33390a0961707d40fe806516161f0c41387152426010490492231a114826909804116161f0c413871522b207d403292091a06488e077829900f548861828d4ea4132c2c3e3881d0e5a062c30981f503be038c032808f05fa03440779209243f18648f1521396161f1c40e872d067e07d40fe81df00ca48048628d1f19fe023c17e80ef01a1348e07180db00ca01d46929065096e348c1fe840b0a6a296422850c5a2b2480468c4b0b96164822143c0e301be036c6ba9065096e35cc01b83fd0a6a43141435209a2b20cfc0fa81fd03be038c06f80db00ca1b4413f8033006e06a425b81ad1a1e35d46a580ef011e0bf40688729104e1d641d8820a9617456419f91cf0316184c0fa81fd03be024458586191a8a340c18292011a320a64888520181be2b7a585c33f239e037c03292012412484c2e891211616179c56f8d2296170cfc06f8b0aa427038c06f82870cd608d46945209812245648e781f503fa077c07192130cd602448ac80650ba244842f38d731a1a48246a452139af634546a7920985fa4442900c0df00ca09fc14282350ba2448490082991a5148062f382991a45479e2388452a2531744140510187a20c8a32bd1cf03ea01d48808657223f03bc8b08d048caf440488f860303fa1a4c343826906da062c30981f503be038c0329129051e0a2c6a98d051a36195c40687430ebe) (ReplayFast.packedGroup 6 0x209c67a83458e2a0d12135c4e7043600240fb81df00ca02340688729104e1c5403b826b1a0246e490a426b89ce086c0ef8065011a034403b8729104e1c8400481ff0dd6023406d86d11a8a0ad48f682bb2212328203bc4e70436077c032808d01a21cb440e87670f8e1cac41487d10ede1d2c39488270e4200240fb81ff01c6036c1359065096612dc25c83fd075e102c85b83d50e0e01dc65281b122fd1c1e0468d331932010c0d880a480ef023403285db224e114c03b84712286328a1eac0651a02343468585db23cd0ebe00481ff0dd635da135c08d09ce077c36882150dd634c48c28c651aea15a430c8bb3055212ac256837f0dca09aa10ac6d1042a342210dc00903ee07fc14f86d101de03c40748ce31a1234546828c951a2247b485b8d03042b343c1be86190ad22eca004c009053e077c06d80650da2331c666808d042a482c10d8ccf057200dc11b8ccb0516464c6708303075e0d0407880e9241a33421d7c0e301be17442ed846919b10d0685682748437002407191690012333417d920b042a0a7c663808d18c2077c03286d10436336c2b4861917661b94375837f19aa454c66480ef01a21cac414874b0ede1f4415484ab095a09ae31c8015080a101c81881b30331086e07180db00ca419425984b719b212e41fe840b0bb6335c021847108a61f0c41387bb0841085606d86d1045208bc15c8cce80131a4c343814504d60ebc1a08009074a0db410a8707074a051414f8201022a0d0c18080e301b6019436883d506fa086c13c82730ba208a433582b9242d086e0ef876b0fea1d140a685810b0e158410d8b7a8e0f0a7c330c0e3240908561a18301053e077c0718065051e0a2c10a8ce319de33b467283eb1a42279446f920319d50856145828f06860c040ef80e300ca023410a8d0523ba4854117837d077e1e943d3881d101a1d9c8b8827b0cc2345210ac28b051e0d0c1ea837d1a361c1c1f58561032615fc4e8821516b11c1e6a18d211a390f56368873d169100261d7826b0e0e3424004828f1ac6354c1f583d480130a7c3838cf104d634241d78145068242fc6b180090ed2464c6bd4769853e33c40469185028a077c032830309ce084c8d5876904ea1dac3fa87310f96034440b80e91aea32842b491ed17c6296630c8d448ed3176c6b990651aea15a453142138606019407880d10e5a20743b3864b04e9002614f8cf1011a077c06b80db00ca1b4410983eb235603c417a91931af6139c85582bb056a351400482bd1942451c68f4707828a09ac1d7829f22a6338c38390c1053e338c04681df01c6341c1ef8d0501e2478c68284e721261c04681470781ae0a3c68391f31a090d061358145053e1da41a08cf122a6338a1a0c76907a20ebc135814501ae0d0414783d522a629621eac0d70646354a1a0c26b0ed20f441d780e32182433c1a08d76868b118c235807e868342fc1a28341230a0454032870704ea1dac3fa87cb102e35d426f856907a9205e07180db20ca12dc6b983fd0a6a138c22c470781c6174433585d51af50f56632808d03be019439887070ea203440cc80f1035a469c1ea80190f5e1014203882f102e1a1285fd18503be019487a90bf04e543d607190cf8606489a860c3af04d6051407186d122a60f2419f90c10606478a860c06503be430485fc76b0fea1d145914769875e05143498687074a0db43b44d6d875a28f267dc2bb054d29661918d048f1320743a08b228ed30d0c3b447878b32121c2864769a4360eb439ec6d10b0e2d1a38cc3b1168d19361d8921a875f038c1d791e88ac31b445ab83bb172511362c38b90875f09ac680814522a609b63758d3084d70ebc88f826b04da113419f90d51a5d113613683af223e09ac8b79165223a0a7c67380ef03be038c0328b2323921d0c0d8880d19321cbc8f680d11a560bfc8f4426da23e0ebc1358203028a038c69691250cce1582135c0ef053e077c07180db00ca29646b687870e7a1d743af881d101a1bfc38c87410ece1cbc3c4844d00f60a3c136826b19da023408a80d10032137c1fe91f8889b03bc0ef80e300ca0004001803d02921134147826d01a214d426f91631ab1113607780e301be0194041846b089a346c17d91270a6a17442338d56889b00f40028001007603bc0ef80e300ca0bd487a80d104ea06b4326866708991cf66b68a5901de077c032820b035a33ec39e8743104e203438a87830e5e1da4867807b00760004002803d008642fc87ac1df01c6035c06d82f5062e034413a82bb0c9a02dc3338caaa17f035c06d8c9d1aaa42fc6ae50cf81de0a7c0ef8065051e09b4676808d01a2357488990951ac133ee0ef80ef041e1b5c3688a59067e0f2436d82031ada0fec14f8065219e164c2c08cfb0292043c0ba8cae8f0f1b446b680ef053e077c06d8065051646e438a8719104e207439e875d0f0e083c8678ced05ea0c5c15d82bd056a33aa867c1df022a16040a450998576428a6b6ca59067e03bc14f81df01c6037c03290d519de023408a90991a3a010411591b90e2a209c37b873d003205241fe85350a5e35946b68d6b090e118284cc29f19de023407781df01c6036c0328d212192350c10590cf05f61d7c068880d09be138c393917f1acd296614f81df21ea42646768cef07be296284cc1df21ea03bc032808d022a2c8c8e4873d0e86)) (q (ReplayFast.packedGroup 6 0x464c32b90a89a331a4c3438adf19ff410c1b34cbd89c6464c004829f01c6037c06d8a6b096e158c2058cf28f4f00248ac9193242e1e9c14f800922b21c3427181df00ca464c32b80d10e5620a43b7874b00ee035c1be819700260a9c652c2bb063d2f2e25c84b28f4f0a7c00491590e1a138c0ef80652326195c068872b10521dbc3a5807701ae037c06d81ad17961e9c8cb8c6106fa2b5c0ce801302220a9c65e82bb00b602da630cd03035e32da3d3cbcb035a15ac14f800922b21c3427181df00ca464c32b80d10e5e20343d3872b10521dbc3a5807701ae036c652837d18c2067467f80131a020a9c15d80b7195132962b58009192f45646a64bcb835a0a7c00491590e1a138c0ef80652326195c068872f101a1e9c39588290ede01dc183819318c233fc652800500822f2c68c8c9721320a9a67dcccf1922332c851822d19f542fe032814899ff06c46818cff045a0b0c1534ca5a326138c14f800922b21c340ef80650cae03442b58193032206b439588290ede1bec1d280e301be036c36c8691040232940d781b1215a046c680815d2142148c21684b70072135411490a300320aec20182a71a9542b63758cc4a143038c06b80db096602e42b48ca69a0300248ac91930cae138c03b829f0e1a077c06b80df00be015c64d8ad71945329600491592326195c1d284e300ee0a7c38681df01c6035c06f80db1a2a340c56b82151a16318e20584b698c300248ac865703be035c06f823518c515ae00491592326485c8c9856b14d60a7c00491590e1a138c0ef80650cae034439588290ede0df465282a705763182652d1930ad629ac1be829f0012456438684e303be019432b80d10e5e20343d3807701ae037c11491590cae318e13f833f22020efa630c07701ae0c7a56bc06501a21cbc40687a70e5a20743e3872b10521dbc23883ff08a61744140828504520cfc1539211077d29ae0049159053e2796309878fa08233f2373c6190959195e17e92208ad7138c8c9829f0012456438681df01c6037c06d8065096612dc261856b1a9e351c182856301a115ae2719193053e00248ac870d03be037c03282fd01a2158c3758d7e8ac71cb440e87c707fa00dc03284712252114a156ccf3008611c403e4233867e09fa118d0b119a501de004829f03be038c032807719da08c46a981ff001633443358b0b022a17446ab847709c614d40a4905708ad08c603b80e30462444c3c742318012456403b8d4105fa0a7c676837d18c61c340ef80e300ca1b44068872b10521d2c3b787d10cae355c8328d59102e2c2c6b0861917660ab415584a90dce158c2b582330462274631c9030902f0bf41be8015002e067425282ac8caf0a7c00491590e1a01dc6a082fd03be0194068872d103a1f1c07180db08ee195c22983fd080647e232bc0e30ba2174c32b407781c6199c03b43d5853611dc160c065226101de004915900160ebc1ea829f0e1a077c07180db00ca01dc1608cfd1a2a47ec0fb8ce1022a4284068872b0e5a20a440e874b0f8e06742b48d8d20ca12dc6c383fd081614d422884711afd0b06032829f00120f540059159075e1bac03bd1590e1a077c6848cf118ca35ec6a281f700ee335406881150e5620a43a5876f0fa20a1c30c8569095a10140cc84ab002e067420385790dca0aa41bf82c120610a1e0ef807701a21cb440e87c71aea0a1c832833f1ae61e2629a916c8e0f00248ac8d45053e1c3407180db00ca0104116801905520ff430c91ba87ab0024071866700160f541e9866f1af50f5600480e30cce002c36b86db04060fdc40b9159075e0a7c36c86d107aa274467e8d4f0e0e0ba411a800922b20a7c8fd8cfd03be037c032827f1ade0cfc1ab83bf19c21e243d249d1853e00248ac870d03be038c06f80db00ca1944855829513a209fc8628ad7006e08d430c91fc93a30a7c00491590e1a077c032865101a21cbc40687a70e52209c3ac833f077e191c3b98be30326082a1eac29f0012456438681df00ca33c46bd865101a20f54855481781c6199c188830f102e29ac6bd4817861e0c443688a51061e0c440718667053e00248ac8a6b23f50f5614a872d1a3e0f5440e920119aa1d0419f8b228f8744146c384dd1b191da639480d08e7b42dc6ba470787a60df456143d59a3e358c1ab9200875f48a417b8d448013038c333800884db1c34675822f068101de26f84e31aea41946b94009801207fc03b821b84360c0c1828d30843734fc1808d7a80ef086c00481f703fe0a7c0ef80db00ca1b4403b8d3f19fa34546bd90a1011a034439488270e2a09b46a782b9046e46e4694426d853e33f404681df00ca4284068872b10521dbc3a580e301ae036c1be822f054e0aec85281970336000c2b48d8d096612e48a1826b995642dc6c84077843600240ff826b00ee0ebc136870707aa0a3c1458d1a8e0f07fc375918487ab139c0ef8065011a07fc1a085db0dd6174407180df01b61b446b98d45057200dc23443af801207fc14f82138dd633c203bc26b09ce0a7c0ef808f00ee339c676822f051e084a135c4e704360a7c0ef80e301b60194135861319ce0ebc3868ceb2082034430c9065096e1cb48a58cf507fa102c40e8cf30f8e479a1d7c29f03be038c06f80db00ca1b4415c91ed1a4200dc1148c9319ca022c01e828b01a20d0439485d10bb6) (q (ReplayFast.packedGroup 6 0x1b440c8c097057200dc27884b680ef0264072400981c60a7c03b80e90012324c67c90b70cce29aa004c0090ac601dc07480e30f0a458c0c881f90da21e1c5d98c630dd608c2631c5630da21e1c0718667032207dc6708d91174e14bc2c08d930b322eba3c3c00901c601dc3c286670ac603a48b1819103f207dc1be8cd51af635d430c878722b635e23c3c19103f2038c3c2800906fa35dc3c38d728013038c0048667032207e48ac87328f0f035c3c349d18b3214323c2c19103f207dc03b80e90012456436891930ac61ccc372837d17662e9c39e861908c2101a39ec53519c11b9666a8d7b1aee328429a90b7046230a22b1d193032207e403b80e906fe11842b4840688c31bac13544078dd636321bfcd77194215a439e4215993635342b490b71a95065629a8ba6832301dc07880ef001234140c890b11a0d064603b80ef01d2325468890b7001245646819193042a345203bc009053e038c0ca807719ea41945858a6a80ef065414f800922b21c340ef80e300ca064403b81f703f21e1463180d10e5620a43a5876f0fa2348c585837f033234042b1437f9a4641943998d1908c204540ce837d06fe31946ba86190dce12ac00b8405080e15e437289d1055134666708d191af5348e66c8d491ae6346608a837d033934060cc819b022a0df466a446199aa336c40b86e680ef00248ac84612326038c0ca8785026a0bfc03b90b11a8511868c9800900ee06546318191053e456438681df00ca034468090b1026a348c68c9065053e00248ac870d03be0194068872b10521f4439488270e2a064423086e71acd118607180df00ca0ff4003846108d601f2691c1951ac9346600491591a85340639588290fa21dbc3a5870d03be34040cd8199002a1ccc1be8d731af641943738d749a03077c06b80db035a1ccc67d86eb1ae6342483281af036235d465d8ca10c32015c25584b9017133ee68a8d7b214a0df415d819d00260a9a399d2171a891c1e39980d0832306540c881f90e0d335e2b48cda998315a484f4cbd8dd6361a651cce109c2336a3c2c78505fa0bfc6b98b0b1af51e168ac8d451a922c2c32b42ab8cae33ea0c8c191001245640ca8287053e1e141008ca3026a0bfc631870d03be15a415590651a1e434466d42ab832a0a7c00491590e1a077c68690d119b106460c981ad053e00248ac870d00ee065463181df00ca0a1c3c28201194604d417f80d10e5a20743a087c70e5620a43b78569032241946878cdb035e06c46608ca723c2428c15d82aa832306440ef8cd90b0e42fa651c07700120a7c10090b1032a038c5858d6498c7038c9044785832a07fc383d1930ad615a4375909e8ad735cc83285691ae90a1e2b49182832b0a7c00491590e1a077c032919309c6065467e8ceb197a0bfc06842318c3235d20cac231032a1b441438bb30f0a464c14f918b04010a1e118878509c6464c14f800922b21c340ef8065040204d414380d105fe335c2b1c115199d0a1e14382310ac50a1e118878509c6464c0c88cd718c508c63c2856b232600248ac81f91a8a35ec3838cd50a6a35d430c856918510656143878509c6464c14f800922b21c340ef8065032a08c40688201194604d2118c7850ad601dc14f800922b21c340ef872b10521d2c0cc8115046233520cac2870f0a138c8c9829f0012456438681df00ca06542b18cd701a133ee6a282ff1af5335e0049159053e077c07180db00ca080409a82ff199e14d42b490bf1a961d0c25b880d07fa102c3e4845108e2351a2b1c72d103a1d0439488270eb21e1403b8009053e077c03286d1040242c46838563041643cc59145638f0a138c00480e301be036c2b48cdb096e158c2058cd68f0b15ac2719193053e00248ac870d03be01940ff8d451af60bfc068872b10521f4438387851ae91c1e14f800922b21c3427181df00ca15ac8c98d7b1a8a0bfc06880e301be036c25b8563081635c2143c56b23260a7c00491590e1a01940c9818f0e0e07dc0fc8cd51a8a35ec29a82ff185218641434707a3261c1c09a81ff001245646318ca385fe333c29a865b1851318e38381ff00ee002485884e3053e456438681df00ca0344396881d0e82334c3d3c535217d1c1e0d6856b09c6464c03b829f0012456438681df00ca35146bd8d0905fe06bc0d880d11976328439591e1214620a468f82bb0df61dbc383456b89c6464c03b829f0012456438681df01be01941d2865701a21cac414874b0ede32f43d381f7194615ac6318197242e004c0888115054e32b415d8d1921ce332c1618c9098c700248ac829f18c5328e3868c63033a04548ef4c638dd647ea2b5c1ad053e00248ac870d09c6077c03291930cae034465e87a703ee15ac396881d0f8e1cac414876f00ee064c90b8c631946340467d8d2305760a9c155822d1995348e07180d701b61b6405b80bd0046016c25b84d09a03478467dc6eb1955328e0da90ac98c7037c06b81df00120a7c8ac870d00ee138c8c9865700ca034465e87a703ee485c56b856b0e5a20743e3872b10521dbc1d280e301b61b6468c8d7d1a0233ec85082ab0576428c6518c6309a90aae14f800922b21c3415382ab045a34a430c8d229afb037c004807723260a7c8ac870d09c6077c32b803d01ae485c56b856b213211d46c785211af9426614f800922b21c3427181df00ca) (ReplayFast.packedGroup 6 0x11826b2cd8f094d06de2ec81b70da200241e583df21a608548608d651a760424143866701ca34dc09a8097130218646954d65836e08548608667026a1b4400483cb07be434c8648d651ad641940848d6701ca025c4c086191a85432686081b70da200241e583df21a608543478687088e199c09a85f30bb635ac4bd810901c943060f681b70da200241e583df218235942758d6aa18b002436883cb07be438c68350c1a18206dc09a86d100120f2c1ef8d2f001206dc36883cf067e0f2c1ef83d121c6023403283030bb6034463087290516209c6838d1d0eb2432410550c1801206dc36883cb07be13b46b54c61a1c203420dbc1b71aee042410a800918c2199c6bd8cbd1ae601cc832909f9aea29640724cfb8af240c252cc09714b2260265ecd7b1a621a3c3438447218931860db8d771a620854347868709d613b48658d72836f06dc2ecd191243906de630866721a207ac046806518c2199c10d80d1036e111c37585d8902f042487945d983d6023403280d10e5620a43e8876f0e9608543688d9108c2427c084837d045e205c253890503360a9c25c80a1035a0aec05e8caa836f086c10a868f0d0e17cc65e90c10e5620a43b7874b03d6085404686d118d23644230810906fa08bc5d9819b033a0a9c5d886e919f6044408c8117057618b42ec9031198a06dc8738caa98c3318410d9100a20b1bac6c851018dd607ac046806501a21cac41487d10ede1d2c10a86d118d2364423084e9080e0df440b8bb30336067425386170c361ba46c7c5790232045c8184c6183d60854046800900ca13c427684f31b1234ec6c1840306020344395872d105220743a587c71a3244842298cdd08ea363c0b18c60a1eb20a43e850f3812e0392259c099096543ae03280d10e52209c38a807f000a0d02868c6eb1a7d433e69890c11af5432e6bd90c58be643062ed8647189942fe65091ed1a89318607086930d0e31840aa816906c931860f580dd011a1b44019810d02360ae40ce819906fa3182858c6671af542b606891070291429604c84b6a143434c0724d339a1e472466d4d0185f20c0c6964cb580e203925e5cca923da3532535cd4f23da32aa52dc0d9063d1c0603285db05160d02230c729104e1c546a78097160a34fc8dc8cb486ff0d0c6a8434585ee0c04696426ba12a362210aca6b00120d1410a870104d6118407780e906fe2eac0054461842a29ac1a2870104d635ec17f8099243a07b4046806501a21ca4413872108c2002c6a98d7717960dfa3c2c2bf14b511865358215068a1c041358009050e35dc8588d6a84d707b404684610f0a1bac90e82fd00ca034439488270e42358404c826b1b222f2e15f84e914b72f2c6c947858dd61e12230c0e908c11c061a2800914b61c0407780f101d20dfc8528bab850e438c6884701842a29ac52d8d7b05fe0d14832921d03da023403280d10e5a20746998bab0e012ce659c8d2e97571d9c17f8099175640e427484b707fa192c68047019af634d43808d569a6729ac90e808d03da085452d8d7b05fe0194068872d103a1d9c1a2906500120a1c5d58d82850f02641434bab85fe002403286d11a7635dc11785db079e0cfc13d4a5b94d60d1410a81ed011a0df43758a5b01d209aa52dcd3f045e0bf48328099243a019406887290e56209c41487150ede0a9c3c28d6121420afc2058cab098e12d23c2c09900123644143c4e902121e1425b4215868a29ac90e81ed011a00243688d331af6296c8ac82871a8a0f3c1e5800b042a0cfc1af83d121c6333c68181150a6a47248b681930cb62eaa52dca5b14d634cc6bd834500121b4410a90ad04360be418183cb1a5a0f7c69750ad81321b4415c8037096a12e425b84e9056a0aec34390650d1e17cc90e81ed011a01940688729104e1c846c98ca9016a42a6323864b227a064c5094d7b826a35ea52dcd33068a4194535921d03da02340328d4f1a5635141818215226a1d0400486d1079e0cfc52d8ccf233e350a852cc9d216e3572850c0651a7e361c6b08d7f051e010c238807e9a670d1453582151a6642668ac9216842b026400486d101ce03c40748215057200a407284e91aba47b46544d3394d60e9410d8345243a07b4046806501a21ca441387210dd634ca6c9c03d014d34ce04c808d0da2353c15a82b9057600dc11b84b51a5212e48758041014e32aa1a2ca6b0ad2363490e81ed011a002403286d1068a352c17f86eb1aea0f3c19f8c6301a21cb440e87410ece34cc6c94c6381de03c46318d0e9afb0364191434594d615a46c6921d03da023484c8d7d0689426607880e91ab247b46534701851e1c026c9c2ff00121b4469b86eb1aea0f3c1e5833f1b250d1603286d1012e2c1415c8d37005200dc114823706063494068828b00821ca41a088270ba20d148a84d9380ca27041478d6707be35626bec0dd14d615a46c6921d03da023403286d1160a0ae469b823706063494068828b0082432c3944d55a2aa1dc26a3c0f109ba0f52699c35f1646335a68cc5d10cc5327607880e91939340603287c70ece114c2388d331aaa08bc1478274992b03c427185d707a93196147834098c7438c6ac429f8da2025c15c8029053d29ae84a8a6a853f1b6c36c86d1012e0ad415c80e5046e0a7a535c5630f0f15a46c44785805603922b1c4f10ccd0a7e07e82f08463))))) (q (q (q (ReplayFast.packedGroup 6 0x1c46348ad701d215841438d7521961f4c40e87c701de1b942018d0900ca01e422881630a5a35e227dc6e706fa002410a8013054e158407384ab0da2241465a8a55002608543688079173e13ec5d744ab8dce085400980e9054e15842558ca11af634c485b91091ae91d2e6988d7b0d1e1a1c2f98d730bb63132255c6eb0da20854373837d054e12ac69f473182c20db2373c01301e20a9c6b2801301d242fc00980e9054e1bac5354561a20a35da153d095054d12ae1498a5487ab43dc3e242a7802603a407882150da235746bb8bcb06fa295400982150dae1b4403c8b9f175e066e2ab859c822f0f4c5c940bd8c9a1582009c013243a4644009c117042a438400980bd026a002c59c819a836f41942f9419b8c8e2a6208cc065051e286a05ec01300121b441e790e1017a0bcc0cd9095067e023469d835f0cce337408c811503d21e220cdd0e1017a0bcc00480130da20f3c19f808d00ca0a3c4e0876b0fea1cc40f680d0817b4384009909500121b441e7833f07960f440328d4d012e2c1485d82b91a760aec114828f05ea417a009d0e1022e0854046806503da06dc8ac83af01a21cac414874b0ede1f441ea87830336004c6bb8d7b1ae641946ba8a590c321b9c2558015002e12e40cc82a9035a0aec15f8ca101fa02f2009c3af03da0234009419b8f060f540f6808d00ca438408b81b722b20ebc068872b10521f4439488270e4208540cd8d771af6432c6ba8099216e13a43c28ca083371e0c1ea81ed011a01948708117036e45641d780d10e5620a43b7874b042a004e368837d120a06740cd8013022206b415382bb057e0af463386eb198a32ac694805d1afd319e3688bb30c8e36423c1c3d521c206dc8ac866f1a9d0f560f6808d00ca438408b81b722b20ebc068872b10521dbc3a5878318ce35dc276866b161617441ea8d7298cf085404686d106fa24140ce819b002604440d682a705760afc15e9095198632a4693866700ba036405b4783a2b23534276866b161617441ea8d48836f07b48708215011a01940db821b01a21ca4395872d104e20a440e87150e961dbc3e88767192a1e0c6338d771ae634c46bd9065051e35d489386e70ba2100481f8d7098cf0854633821b03da0234368837d1766067400982a7057e458c86791751a7d433e0f6808d042a0df40ce800300ca0a3c03d4783992a07b40468065036e086c0688729104e1c5487087831aee35cc56b8d3100e60a3c68b903f1ae2010c8674d178d1e1a1c2f54783836e43440f681b70436345c3c150cf80fe11ac2334783836e485a15bc09701a21ca441387830da231841a0833f0452193415b82bb062d345e04b90e10da2345a6bfc0fd016d325634381b70d1e111c2f98215219e06dc86881b703da086c0468c9521c1345e15c8d7f056906de0f69101036e045c91490e1042a023403286d101a21cac414874b0ede444c698837d120a06740cd8013035a0a9c15d82bf057a32648a48d16a2271cb440e876709da019414791b0836f438410a86d11a7606dc6bb5101a12a4402885c4b90a11440687086d11a7635346bb8301012e0ae415a81eb1aff08a415d8d7ea1c3045c10a80091aba44048708d61001634b468d8d57137e0a7e275829f1a82442630c82931531346e0058d2d1ac21b6c34786870db21b4422385db0be631345d88a970516346c14e86190542356457d90b705d9440608b8d6521c3045c84a8d5ca13f0df41a18b48836f0a3c0db4b39851e2ce26bfc08d00ca0344396881d0ece085414790ab04e60cfc3264d659aa61bac6b04d018a6a334267dc21b1a020c6250dc0dd0da20ae415a82290576417a2ecd10b05f634b20dbc37d14a9045e2ec81ed036e45640388215011a062c00480650db61b4408b8a1b21c60f2c1e783d1067e0d7c6b28667026a35fc17f80d10e5a20743a08cfb02120a1c07280931302076430c885d1a1e06c46534d7f801235346818ccf0212045407291c9012606c464d4d65811a0194230865b05fe0344396881d0e8233ec27590e099f701945918cdc9437045c0db915900e208540048c670cce31a450d873298d335dc6bd8109050e427a50dc6d11435319e32d86eb15af35dc2758d728cb704646c884eb1b0d11866a684eb1a91046627684f31b05045e10a80090da2045c1e7833f0232199c2304119822e06dc00486d1079e0d7c19f90e322b2085408c8461826a118408b81b700121b441e7835f22b20854046806519ba333c14382ff19b6034486590f50e55118604681150a6a30a432d916c8233023436b84ed0b46353466e8baf022a14d461482a322d9045e0db9159042a02340048065022e199c15580d10e5620a43e88119011a01940db9159022e199c15580d100e2085400486d108c2286e1be89050dd6286c0724117836e456410a808d0012019463382ab01a21cac41487d1022e04666a28d771af60a1c8658d74822f023403280d10e5620a43e8876f0e9603640db8071042a1b44230837d17662b5c0ce819b0dd61ba46bf80150026046408b8c691b2240e415384070c5a186c67d84a698cf023436884f109da36246bb8c671a9a100c17e837d01a22ecc39586170c361ba4414874b0fa206746b2819aa1c32c8c66c50cb88061b9a864cc45218316046144baf8da22ebc2c08ba69b1f14d40a44d6b9852195422b44618dd6) (ReplayFast.packedGroup 6 0x129430182d9138226fa16cc21504360a1c14f803b0c061a4c343836d0cb6137c13382bb01221b4404a80090356043486c81ad094a180c03280d10e521cb4413881d0e421c543a087890e02193491280a3193201ec16c919c8c9b024403280d10e5a20743b38729104e1c8415d80130c260a3c85586450c9a0d0413c84a1000a08ac1a180a719960b64648470180ca33443b78d2c8cb71c0432d403b802633f42308ced19ee33d4673809109c207cc14780f10026184c03280d10e52209c38a803b198e0d0c3228c6080770a3c07880130076046c37c8cae807701cc04b801300ca46e403d8ce50076010c11b8039081233ca14fc215050e004c309829f22b2118430184a50f0a195c23086d1012a00240d5810d0c06111c3e180130c26019439e809101a21cb440e87410f4e1e0e3c18ce08e7b01946a58cdb011e14d485646e79ab2350430c8d60853f07cc10a821b050e0a9c04a8603094a1b4400481ab021a111c3e1806514360344396881d0e821cf410a828704360a9c3018a1b0da2025400481ab021a129422387c3053e279413382bb0dcd286e34384470d1e17cc0488d8d19b6454429a895e8dcf0a3c22386870d1e17cc03286e72156176c89e83a718c127966ac91ab19a23404048916c853f0a9c25284470f86019414f92170cb63564047822f22a2319210ac2150ccd15962b2855f2061270669b8cdb051e0dfa252c00901de03c488c8c9c853f100c26e8091068a1b4404a800903560434301806501a21ca4395872d104e20a440e87150df61d043b3829f094a1cf66c78ccc894b1b4404a800903560474086860300ca08bc00c803f197232b4147834313810a7e3688095001206ac08e8d41196e1be46954215850e002403286d101ba038426d84ed09e612940f9829f0c0606ac019810d023a0ae41d782151aae360466c8cbf01220344394872d104e207438a87410df2051c1198d34842b0a1c36880dd00120a7c0d5803305720ebc0f984ed01c2085414085d10e790ebe91483af1a811cf66a68d891aba023c6a342158da203740048287053e06ac01982b9023a043430181f309da129426d8065068a085404780d10e52209c38a84a51a76330c37c8d5c853f004c2768cf8850f004c30980090da20a7c1438cf11af602540d580350e7a18646ba84b709d235da39ec28709f51c063688095001206ac08686030026184c032809109c218646958ccf0686051c3a1880d0e5e034407780e91a0643fc64d465b83e61b4404a80090356043430180651a9e1e24047921d0e862034397865b01a10a1e14f8287001212ac15346e78da2025400481ab021a180c0f98ce10e7a34fc1a1916d0cb703bc07486e689571b6c36884aa88c3004c4f24287853e004c309800903e61c048ac8657050e196c230861914d636042758d88850f038414f91591436180c36880dd001206ac019810d21b206b426d86930d0e09fc19f8367160a0a1c2528cdd1a9a14d4047916c960b0364009861320860c8c1e88a59160a18646994b0599c2472468a4a59999e47246814a1b8026184c0048cf919fa0a1c8204701802607cc06e829f0c260024368821b0e02196c52c8603035600cc08682b908c2186450d8a6ba0ca0a1c6c14a1b943612942758d8094b333e42758cf48e030a7c0048701050e4412380c01303e60a7c10d80dd0c26002436887010c0606ac019810d0572286c07780e9242e1b9c30c8d0f21fe329a380c4db01ba004c30986d119fa339c67b9041012234848f682b919ca324c11480e90e01286e26d80130c26019410a808f01a21cb440e87410f12186469b876f19b51e260328ce10ede34fa10ac4db01ba019410a8d2b199e02441a180d1220e45ea3c2c1ef19c2336c3c1c619199d1dbe1a181468dcf345487f8caa877b160461342a780261bac67e429fa12a35dc333829f212a129400980090da2037426d84f103e60a9c67c8d890c0606ac0488cdd021a14d45d383bd0dcd0a9e00981f309e6136c07080dd212a129400480650da20a9c67a808f05fa180c0d580d119b20434396881d0e82051c3b783431a691b9e1dd916c853f425414f8d768957025486c81ab004e047437380e4853f4254252829f0ccd1296009800901de03a46888ca921fe33e214fc01303e613cc26d80e101ba0a7c17e808f212a002403286d101a21cb440e8741094a1dbc67c8603035612ac66e476f8026002403286d119ea180c0d58cd9006604343b5c233028d12ae0868d8e894b0a7c04782fd03e6136c03280d10e5620a437d84f309e2037484a84a509563622252c08f0026184c00480650da233d469a8d81035608bc252810d023a006401f8cbe853f425464b829e8dcf03ec08281dc8ac343a438a44fb802600243688cf11a8a01e604a8078853f199c27d80dd09e213cc14f82a7042a07cc18084aa89f703a45e544ab8122136c009806501a21cb440e87c719f23464301912119b90a9e00980090da233d403c8d48853f004c00486d119ce01e46954215802600243688cf71a9601e688d81aa8027002410a801301ce03bc0788079054e32746828d5d012642dc63184ab026a002c68d8d2d053e355a255c4ed218e4282153c079002603bc8624079802603c41538d650dce002410a82a70ac20a1c27d8d7b1aea186454c808d042a004c06186e7054e13ec6bd80090956)) (q (ReplayFast.packedGroup 6 0x32c14f82a7050e0dec6408d751af6040430c8d6302ee11860048c81088e01cc2b58d770912021c028804f226e465c503437b880e0df4349868706da1b441bd856917661e0c30c83431a7d0dee1be86d10ad22d22143c2a701960a7c1438d751af6186416cc5690e950a1e34380cb0d1e17cc153829f0d26004c1b686d106fa0a1c69b8cdb1b1a45441a18b4c850f0a9c0658287053d0a9e39980cba12a032c67c426d8dd20dec2b240cb8026032c136807309e64254349868706da1b6408c810101ca024c26a8d770da20df446e8905121623f466b84a1068634da136d0950d261a1c1b68d77212a1b441be826d054e335c2b48d371b020d0c29a8b46854f02f41128bae84db1b5c2d18787175d0466349868706da00243688c7918de3204576909e81974254349868706da002436c8c7b1a8a352c6958ccf00da04041a180cb09e6039404988f311d6135425088e48197333c6a485350ad22dba009c0cb00260a7c136815f0196004c14f82a7088e09b416c8d751a1215ac6bd86191aee122489d8119140e06c465042d9853e1bac1be84470da234546608d91091244ec08c89db036232aa153c26d02be1a1c34785f304da1b6c36882a71aea34c46b98d7b197a176c30c8bc3032644e450942a7880e0a1e37586870d1e17cc6c38569050d0a7e3c78772850f1b441be86eb1762175c69f426d80121b446408c8719160df430c8aed1765004e009815f0467425410a40138026199a10dc569175d08560048c888197032c3994119809e04040378086819742546a64013a12a35340098d7c807715a46b34013a12a1b5c2d180090db60fd48da800900260594640401380120df40b28aed175d002636880090076085400983cf06be032c871826d22b9032e0658013053e00ea065c03b0bb2004e01d82870466026410d8215017e032c01d801300121b446738ced054e33ac1e583cf05720f4419f8037023212da153c21b002633b4673828f0466419424f803b0c261a3c3438563026a17cc8a58a4d144a43c485b8cf8846708cc01d82878c06454c136c603042a07c40f38cc88467086c10a80bf019600ec009800900ca1b446738ced051e118404b90bb05720aec1e583cf045242f210ac03b050e09b410a8233053f158c005423380760a1c136821500121b441e7835f067e0f2c1e891590132438c14f90d9035608cc25581ad021a13c452c82ff02690a7e0048287007609b416c821484db00ec00480ef054e2eac2524215850e026400486d1043608540d58035096e136c2788cfb053d0856143821b20ca00ec00980650d1e1a1c6738cf519da0a3c17a8215026a17cc27285db04da2254849428780760a1c2ecc0090da20f3c1a883cb22b21b6c36b846121b2176410f83fa8bb31b44230800900760f3c03a90e323291186009846109f7425467c42338da2025400481ab021a00cc86c81ad00760f3c1af833f07960f448ac807100ca438c2558a5901b2136c04790dd01a208cc66442d98da20f3c1a8801319dd0a1e01d86930d0e0a1c1538603094a0ab65478b9907be0da2153c0f101de00ec00991c719c50a1e01d80090d261a1c368828707960f3c1e8833f054e025430190d90356454c1b481ad006604341ef82b90bb22962153c6d1007600241e5801319ce0bd48db8cec850f0a1c01d80130c260a9c3248134854f4644143c287053f1b4404a80090356043401990d9035a180c01d806507960f3c8a982b907a20cfc52c808f01a21ca43968827103a1d643a0820b028e3322143c21b00760e940098ced19ee339c14384db09c242c2143c28f002633dc048803b0012019436880d121261cb4675881d0ece45341e7421b8076004c00486930d0e1b441e583cf07be46fc1b4403b8026002403286d1050e00ec67891c3012a180c0d584a5006600d4086821b1aea419425b8d7309b613c427484fb05720aac04781f1055a034210dc0130076470c67886d1012a00240d5810d004e00cc14384a50c26024410d8d3122b235141d786191af60a7c0f880650466034214fc4db09ba2c2c6b9421b802600ec8e181f1050e00ec6a9801319e21b4404a80090356047465d84a50df21c54413872905ea0244032920680770a1c01d821b22b20ebc2b181f320ca026400980090da20a7c67a81ab006a12dc2748d82853f026400480650da20a9c14f81ab094a00d408684b709b613a41568ba301a10ab6032872d103a1d046c78cdc853f004c0328ced198e1c3467e80f109ca0344396881d0f8e0a7c85283fd081633cc238853508a10a9e00980650c0633b43868cfd01e213940688729104e1c5414f90a508160ab214fc01309d233e210dc28700760d1410a809900121b4410d81ab006a12dc274910484370d141538215a0ca004c004806509e208c48528035081642346798ced19ea339c675804308e203c4147807f0e2a209c3b191b08077004c30982150076456423086030f0a085401d915908c21b4404a8009035604340198287094a180c32b80650436336c6a5808f053e4874068429f80e208ce032872d103a1d043b5421b842a00ec8ac84610da2025400481ab023a04340198287094a180c00986130dce195c0328091240e004c309915900e20194396881d0e82086c30c823322f5086e39488270e2a0194662803f053601ea01dc1f3050e085414f821b0076) (q (ReplayFast.packedGroup 6 0x40436d86d7042613d2153c4a104350a7e1a18d2e84370a9c5a94213a31200ea0cac06700d2333201dc00904661292009c03b0026456408bc4fb053d00ee01d8d63007612dc08b41198c92320201dc117023206540bb815f0d261a1c1b3803b0179065608b811904261cca08cc11906fa084c009915900121b6c36c86d118fa12ac10d82ab14aa2e4c1868ac518fe0ba411a819485570024576421b80261b6c36b83f322b2002463e86db0db21b440ca823518ea0ba415e8aed15890656004856b190a01c4368827f06ae31bc57681948427045c3498687056a046410d815f02ee0d9c6b782ab0426359a155c117043605dc6b3801300e2045c8ac811904361a4c34386db05561b6422682ef009e057c082817706ce09fc1148285010e024c10f8217017232d425c84db08be101a226c105063d086e082821b06450aae0bb82aa856b045c15a8232880f045c17e81eb00264564386821f227e0aec58d87750fea1d443eb85691a46100c25342b58d2205e40b58524855701c4349868715be057c1b3421b80120fac63f41198026045c004915918f605dc6a141178232117436b86db02320fdc0099159022e35646878d4b07a60df422641178dae1b6c08c83f7002601c408b821b080e040c84c837d0556196c00981190dae1b6c1fb821b080e426408b837d0556040c8ac80710d1e1a1c36c903d010e124c2f485c70d0e1b5c363837d056a2efc373861907a63452230c23504c1101e10d910485571b643688051009e44dc02a919709ae276c4ee84a113b1045e8ac811684d734440758ca88233004c8ac870d00e200240f68119190235d46a28d090202137c2b482b71af60aac30c897d08c235cc86587d30fa2207441487c70e5603440758ca10dca013c043816708d635e42968d6a8233046413584068233004c10d84ab02020c8c08091590db61b5c36c83f50232441430982ef063d184e08080710d1e1a1c027808706de12242f482848437004c84a86d70b46456410d8d4c8ad713cc585411980e20dbc56f4013802604646768cf9212a19bc67e44b7801205dc64041198232004c22ec2b71af619bc6a942d980da014c04342b7a12a35da153c3ad05b1084e368837d0ad50466109811900120a9a08cc1190426004c34986870ad212dc39880bc82331b5c00986db07e60464109817709550ad6368864c84270464203801302321b5c36d83f70cae12aa08cc0090426464c08c82a78dd2321a08cc6d90db6004c08c80970da20ad415c823705e2084c07c8029068a07ac046919101ca13b4279912b0e02184c3688097057208dc0048c7915da11748bb8d19056d084e08c86d1012e0ae411b82b50576004c1a281eb011a084c69b8d591a4a343c034828907a603cc8c890aa8427004c08c91930db21b6c04b86d1056a0ae411b82f1045200a415d9191068a07ac046874b0ec603dc07284ed09e644ac69d86d70db60fdc3498687054e0db410942a7811a07ac1a282a70e5a20743b38d1904ea0a240b28d1c8ec7002463c8c7322c245dc03483d321551d2e0048c7d01ee1cf607284ed1ab9196e24480868233004c0048119190e196c374c1771acd196e6a5837d1ab21b6c36b83f71a1e0f4c226c6d1089a2e4a08cc0130cb61ba430981188e671b6c36b817707e50466009800902322bb40b084b68e0300243098c7c8dd315a425b800922bd198639780d08cb71b5c36d801307ee045c32bc6930d0e15a425b80bd02ca0db208bc0090da231ec63e8c7315da0df408b464d8ad22e4a309c56902ee12de36d86930d0e1b5c1b283f301790a9e6ae8d1101e6481a143d139227d004e00982870cc233c2143c01301b6002434786870da20a9c1438c81096e184c6a282b9006e17ac81d8d768c270a1c25b8d7b002635d415386190c26002464082010c9305dc6b1461381ae07dc23045d9890a148a2b5c61916b913d61fa8322896f464c009437b8aae169216cc6d1169e2d242508b4484370df410d42a7811a004c071912b0cce1f0c1438d751a6235ec6b991850806176c1538cd5022a0b6430c8d45217e348468f8047096d0b66071866705b10a9e69880e30cce35ec6b985db0d0e1a3c2f986db03ee34242b4874b0c32351485f91ed03620764502428780260a1c0718667080d0a1e3498687050e0db400982010ad2085c05e42878d0e004c07186670db61a4c36b81f7095605941b283f5042715a405e401380260a9c1098cfc80271b440098097057200a4004837b190204040728287088e2b5a143c013053a0dec85f8d211a3e011c6988069054e46b46bd8d75011a1b4404b82b9045235cc20185db050e335408a84b780321bec41487c522410a1e004828719010dee15386d10026025c15c8029004247b43498687096e159410a8101050e03941b6856b1b121b6426a8cdd1b220dec27a864522ad15ae080845f010d159608484eb01c90a1e00980970da20a1c15c44f596fe2e342508b6a896f1b440098097057200a415384ab0202039427a86910042021c81e84930a4512ae00484a58dd6322a153d09519f2199c27990951aee425400980970da20ae410a82871b121a1c349836d0cce036484a86d1012e0ae4014802119ba15a404382a706f70d0c69d42a796de14d429785811b0a155c5bd4287806600a4349868702ca0d940aa40cba282029a009c0090026) (ReplayFast.packedGroup 6 0x350c30c8667063106562c08aee822f004c87186db0d261a1c36b819506d206ac08b91ed03b205648cb81670d96084c2b48cee842726cc3078a08822f06ac00986870d2606541b48213022e099a135d0a90c963132133d0e30ee61b6c0ec8159232e15a450342138202004c343869306d2434c87186db050e004c0ff81010126039402790e30db61a4c347869105ba0564043824703ae053c01c80b908b6109c20d4117822e004c87181ab0d0e1a4c0ca836904261b6c0ec856910ba05648cb42138026438c1098d030c320c6484a8d1084371eac3ec421383da15a400986870d2606541b481ff21a606ac08080e50db6438c0ec80910da2350c30c8319212a13cc135912b02b2465c4ed82a321b906ae15b819580261b441ef8c71079503460048c730ee61b6c0ec8c6b0362281a01dc8270e91004e10d8d670026086c6b140138026180c10d821303ea1a4c343836700761b4404a81ab017b009c248403b8026062c34986870c06086c1b3879d0dae00ec36d83f3017a128c10982670da202540fa81ab021a436487f80910db2065414f8345054e135426b8179091e07cc365822119a6051c3a1880d0e5e034413680ed193d09b66af852f16c62de2109c0130076086c15b818b0d261a1c30183670f3a1b5c36d83f304da358c10983f522b20eba1fac0130076086c15b826d08ba01b40c586930d0e180c1b3879d0dae1b6c1f980950db21b4405e84a30426456425b908d0352035c13f8087046a0ba405d81dd02e60fd42558d06896f01b4248c03304fd09b6009845d00da086c30186d90922035c04384b7234a09b40c144b78db2135481e84d68923004c22e806d0436180c04a86db0db21b4486c81ab023a07740c180f7010e09b6249849109a1086e01d80130012086c0bb8c871902099e04881f521b207240d690ff0c06002463e8c6f22f231ac63682f700ce07bc022826701461c8c414872b240d099e00482bb057e099c63d421b8076004c0c58009043645641d7826d238632046ba8d091aa6019c0f18171012203cc65d810f02fa35e426f84b684db1b5c36d803b07ee004c301800904da321c6ac8d0f19b60f4c0be8d8b0b4214bc2c98bd484db00ec10d9159075e01c436b86db07ee004c136845d02e205f41fa806703de13d406b808708d6137c2558cb11a26043c297861289571b5c2d081ef22b209b427d80f307a6019c04880950da212ac0d481ad21b513ee3688d5f0a5e164c5ea83ad175112ae033809100e200cc086827f05020cfc2e881470e86203439787c901a212ac0798489224513d6009803b0dae1b6c1fb9159075e09b41fa81ef00ce117403880950da243640d581dd021a03dc043846b09f613d42b5861382921d0c406872f0f9212ac81e84891a16343420084508ad714bc68944fb80e2136c07244f5802643640d6803b0dae1b6c1fb9159075e09b41fa81ef00ce024427a80f307a6436a27ac0130db643640ee80f7012a00ec8ac8d5f09ea1b9c8e844f580e21cf21fac091007645641d786d70db60fdc0098603199233441e984f507ea1374651856b19b113d68ac806b124e33642b5878284db0244301800918fa45846378c7300ce07bc1e9826d18da043c26f80d10e521cb4413881d0eb21d04107814702920cfc2be80bc84db002463d8c7d18be1b6c36c86d1234a31ac17682bf15962b3c56186170c3609b210dc0090436462464044b78a5e42b210dc0090d22086c8c38c868437004c01d86030d261a1c1b686d70db60fdc10d817d0d8e0dda255c09101a235740798d1087eb180c6648cd103ca03cc1e980d10e52209c3ac820f0b26337a10dc0bd03161e742518091068a180c0ca809500121b4463c8c7d22c231bc639834303de0f4c06887290e5a209c40e87590e82069c636811d22e606a20d3c10f028d00ee01d80710026180c04a86930d0e1b440d381f5035600cc67f827e834f00ec00981a71aea358c0c58009190201c408091591a8a04643ce827f0c3200cc6bd91932119069e01d915900e2004c30186db0d261a1c36b86d904360fd41b381a715be101e177823381f60c8a10dc03b00e2004c0c5868f0d0e086c3ce827f050a00dc1198407206e113684a85e8880f004c01d8071043609fc019908d0c06062c3ce823302fa038c36886d70b46101c6878cdb1b16164c2978b7107762ea2203d1590cce101a119c03b22b200246438c7b04661864645421b84360ad6080811884370854084811986de0c8a01dc013012a1b4401d81f5035600cc08c86d105710466009803b0c061a4c343836d00120464368809503ea06ac00f80270066436408290ff03161e74301868f0d0e1b6410d82b7010e087c14f84ab089a40f424485c709ae17ac90b8263056a2f146928d8d194e45441618ac0889b1b6426a844c8957062c3ce86d9212a13546c482a7854e02f214fc29f19a50ade0048c7e84370fac0bb80bd00121b6463c8c8718de31ec1a184a10c32086c645909509a900ee009803b1aea002464080950db61b4415b91ed057200cc0d481dd02e2358a15bc18b0c061a4c343836d0f3a351430c82b71af5084e10980bc894b0404191445d80a2025436d86d123ad0ad605e878309420ad410d444d9b1202f43c184a11b22086c30c83431a55101e6a686191b210ad61a18d2b0c3234fa109c4a119a60a7c10d403b8076)))) (q (q (ReplayFast.packedGroup 6 0x3f225d4c3c1065a0e3a5d3c0b503b92e8e5d18a3b0c122d025d1c60f0c0a28da5cfc55920c52e6611285a0972715642d04b8d8de21b8a5b5c11d03452d8e32386ec96bb10c42954b4f8c5e20aa5a4c523168f1a542e341c58e82071259cc0fd01752c8e36386890b9129661938749066d25e63148a5892bf257c4bc46218c4e188258dc3ad07092c5621b852a86930c9c1d88348961b1b9c398862292bf161c4af46218c8e18823edc72b0fb52c2e2db8038960b18c425e4aed828614a2574c5b70b6a00e2535c57714d52b7e353907715af2c541ec4acb827e1492562c311059d2b0e1cd86e295831cc43734a9986520e1a52cc091011e2962547d1db20ed29ae046808b0412070a52cc5ab0c45293603487cb225a42d4899800f04e9289600f825c8907102424190589437016c05c4a1380ba098a502c1ed03e607c477a49e581d203c475549dd880611dc4edc4530ac201fa0a6c0670a6a1dac82b814c93b306e405149c185ee0f4c1df49bf808603c414d847d00fd26f617b83d3238a06ac1df497d81da12ec02480a6924f010c23884530ac201f247ec04f0171239631f84d6912b036433347f781461fdc106483b83de0d0c0a3483782120c7a2eec5dd0bc61a6a20ac41508261a6a41ac9bd04e909b61a1826d218609ca419c5990a0920c68618146905f0f7c41343ef86460fa61f783e90dc520b627584628f470b8c3d14829890e4162413c1090645208e03781ff01c920761ef831a90370f9437148199686029240ac79707ad204e0ff83df06a60f1a3ffc3cb079a0e743ff480d8ade1b92403c1090a1120061e687ff865a41723fec3ff08a1046e08d81548ff707fc03791a28ff3083405287f7a29e1d6a3fac32907011fce01e807a8fdf06d409947ed89d641623f2c337210a1ebc1eb47e38292430c13d47df8292415400c47dd89d6141a3ecc0d707951f5e8b3882a8fa3102482c47cf806e11123e3c149156e1cda3e1c53502991f063ab90de8f7b1e1c899479d8f3a08323dcc40904cd1ede014825c8f570de41e347a9855a1e9e01f83f28f4b13ac13347a3899a02ea175c4f301c90b9e17586e105cd1e763c3875c8f370fcc03e478f808a1e3a3cac0fd099602ea3c7c0a30f131c943c3c73b02651e1636a840f8ea20f62206c40f081a1a6a3c1c07b214e186a3c0c3370efb0d1c3c8878c86d7041c283436386c61a341b540cb8116032a1a0c06906811de60348c608eeb02446a3470980d61c223b9c1e322211dbe0478b1a8ed7137c89041a783c6069a2b2c0730ac91da60458d9280ff019403f407b80ca01ea040c065010101f6032807c8107019404145c38d3e170a139c06904e5029e04580a68553023c1544199811a06620cec08d03391156035845488a701ac22940a38116028a254c09109511146035845088b301ac22c445780d6115a13bc06904ed09ee034827a84eb01a413a427980d209e20a6c0670299052603381488297019c0a5414780ce051a253c091094d029604580a48153022c054433b8d420cea19cc6a106710cf6350833c866f1a8419b44ad812212b23b3c82310311d8e411879a8ec3208c3fe46e9905e1ba23afc82f0ef11d4e41787528caf207432b473b903a1cea3abc8270ed1192641386488eab209c3e747518f721eda3a5c7b90f451d263dc87948e871ee43c047418f721d5a39ec7fb0ff11ce63fd87ec8e6b1fec3ef47338ff61d5207ac81301e91cc640988068e5f204c3ee472d90261ffa32dc83b0cb51cae41d88008e531eac3fb47238f561f92386c7ab0f8115ee406857a8e0720343f94701901a1f8a37fc80d0ebd1936414864c8df720a43de46f990521d8236ac8370da91bde41a86d48dd320b436a46e790661b52372c8310da91a1640d86848cb72054342457b8fde15ea07ac73501e9006638180188caf1bfc00c464d8df60062324c6f70031186e08a80672205065e0f081968c2f1a848d746138d6e421a301c09720e115ae039903689f7040c81a40bb812602ea27ac071203509fe038827e8963026425844b5813212d2141c07105050a060388280850b01c414242b9812e0ae2158c09705610ace04b82b287231b441c8446380e6118a0aac06f02a902e604980b8816f024c05b408780da021a1cbc6d1072d0e4e3688392871f1b441c744b7812a408a0d2c0950349068e04a81a2835302540d4446580e61192233c07308cd034624f80d08957104482744a380a64112248c009190d11a60048c8488bb002463e4427801231ea20dc00918dd0fe60048c6c87eb002463543f38e2e20a439c813287e318ec3714197811a04440d78196875f132c28443458f260c66409877c855b03c437c42a7899a166a14fc2f701e60f4c18b42878c7e1342136c1eb00d20d0c591426b836206d47a6816d1db1099e0398468842744543d241ab8fea1ea208bc3f90dbe0fc2068c0130d261a1c06886030559034600990e30db61b4408b83cf01c603448f681d90cce04d468b81ab04d61dca0d5c013022e1b441e780e30cce462a068c11703560344133801321aa1b441e781ff17020adc0278b0d15d2438c0438a990426345c626826f1a7a124c69d4267835615a43b940d183561dcc00990e30db61b5c0ec80d10ad2281c8cb81730b424322068c00915da0342109c0130da246820d5c1170026435436883cf01c6) (ReplayFast.packedGroup 6 0x2ea61cc8ba892cb01bc036822503012566379905a8f4b12643d2849c9277153c841490183f243ca477c5b30b8d1cbe31c80a109831b9c39784c091d31b7426c85970a45191632285ad0c3910ee1d1863f016a0bb2215c42b087600e2466c3b107b122e63508cda9123382c7ce84711f3d22363228fa690a726942ff889e843f087c42988638c1e17ec44b4853843e334c429889f112e1bc42fe88851102411c2c0888c90a7334c30885ff134a24ec2ad904a843f087c66980dd01b6214c35b83cf112223e41dd88631351224606e860f10ea0eec44c88638cce191c7f54853813a214c302860f0c1a2244428888090a7334c1c3809d113e1824308899f1282214631e884b8b6647aa41ac6b7070d087e43b821f0c1e24421c3c6f10aa61b2a04ec09d070e3384488453f886e12621dcc83500fd0e1e04e821f843e0b1e1638900843f152c669904a813b334c10f83870de602741dc854b0d9622e406e80db0d6e22dc33583cf0caa0eec7f543b999a6339406d80970772218c15083cf07763f121dcccd30772064c29f82a10b0e259229fc097012a3cea1dcccd319920ee415089808773036c04b83cf1f8902761c3821f013a261c45e863319ca21a419581930ae633c44d44387858e254c2bf8958858f161c2c08972848b00bc13f421f843e23ac12288ee843f334c4758ce5109a064c10f88a4813b334c6868cd7013a21344758193043f025c04a8f3b054223ca04eccd119a6343404e8cd70d52087c1c382c712e618cc466809901260ee468484d7087a18144bb43b98d3a1b543748749103e46f483b812d0a6e08940c142c78d3a024c04b802f012a15cc0c9832b1e7639f477982c70daa1d2c1c1834304fe3cc21c3cd0d19a2334c66b821f06561a74049801d012a18941dc857303261b541c38e7d1de61d2c16183831e5a0d0c8cc8f30877302744b982250dc21b74677421f90ba0ee46698099012e14fc429821f10c514fe31d8d068773217404c809310960ee42b8885309ae10f468343b987720cac354869d0daa1ba43a4881f0c2e0ce44289077049204b442f85370a4a1a542e443b787762eaa10fc2a109423f1a04ec093012a087c686809d076e1a7442e856f07721b543a4853f10be212c428c2510c2d14fe42e856f0d3a0ee4374881f0daa1d2442586a9237a41dc09685370a7e2c5442843b98c5a218a1dbc58d109a0e8465d409d813a23ac122c57d11d102766688cd31a1a1aa42bb869d0132024c0448097012a18cc374881f20ee14ec4b2832b0aee0a841228f3b1e0a3a7c7e383b9076e027426f8c9c99a733b41ba8cd319b23414686c60f10d9342e19c8749104a41da682cd0519e534262bc8573128d341e302885e9a0b34141f6839f0c7a1b8a3ebcccd195a0df43eb4d05873e340e049809705da0b9c31e8cc29a0315242914cff864e0ce266cc37519a633646704cfb8126025409f81da99cb0e84049809519c93386307887699771a7465d88c111de33848de87490daa15bc4754cf38c1e181444841c5838a1b523ebc093012a1f5c6564ce985860af47544cdba0a2185a66cc37519a6335c66c8cf30326183c4434cd9857600740178cd919d233ec12e8cda99b30aec0698093012e025473c8cd91e520b2418f8f3899f7024c04a82c3057a39ea67cce93057e3dd2679c60f10912346468824b04a22242468c871049a2342678c2a1070d33be06d80d3063e0f3c1fb4ccd812e333467781b1036a3b1a677cccd0126025c72d81af1d1133b606d8099079e004a674c2bb195d339611181d8843f087c09f81d499c7128430e4ce18126025409681da99a724446688cd319ae21a466fc193130d3376049809503b1336e0498097012a39d479482bf1e55335e1d08093012a087c0ec4cd399ae334c44f908b11b5335e66988f9005e025466d827f113e335c12588da99b70aec66cc01d005e0972669c8f9117a0eec6694cd79e4e0d0c77747d78fae0d0c75e8eed037239ba66ac609113d334e1cf8093012e227c46d918d0492093c177863d133d334606d802d02a9333e35088da8faf024c04a8f1d1d7e06e473b4387812e02541c38ce90fad33360498097012a39e478f81b91d81332e398861e99930eec4754cc785da3316069832293bb13744ee4cc3803a00bc1314cc19582187a65fc6e7197b1c443384cad81260254655ccad19563b240da8e8a995b32b47904cbb8c5a23ca65cc50d09a932de1949078968700f43b4c07d16861da2658c1b9035e3a12657c0d3063d32b676181b91cfd32ae0d781b11cc132a611e82808703429c0a342458c5a0a8441591670701090e12182450d35329e04782f32389328e06b850a994304242854c9f820a0fac18d4c9d822a31ca64dc09109be1d5a64cc30103e644ca12ac28b0456095264bc1fd192b0e2c0d14c938d561bb2648c4f308cd322e16a82b1846e0ac2644c5ab0b85321e1889032990b1c8c38f4c81820e03e47344c7f8ad2129a63ec74f0e4e029239ec73d0ded31ee02581328f3711ec3cd4c79821e04547294c75899a142a639c067215931be6aa86be98db0afc635c22f0d7d31a6030803898cf16e4632c6bb0d35318e27285d308a531860fd812302a9317e0f19117029531360fe838b078d2f2e1c582b0978b187c5e1c3a5053a0e3a5dfc2e3176303ec05d4bafa0e61ec25d5c2a10c8e)) (q (ReplayFast.packedGroup 6 0xfb46a743898b1a01b4039806f1bae078c234820d071206e46bc8da8993f06e464f464d811e08bc3264c9f81d6029239dc07300da131c0bd8e46898f01b4039806f0a6e04b406f80270e7636a42638deb034a072c0c044c780da01cc0378dd7025a1cec6d48537021e03840f481490e7e43dc64f885512a214ac0c984c719e2390a64fc06d00e601bc6eb810f03d2052439f856721ee1cec6d480e1035a04cc0cc804b1c7a131c3e3c5691c851cee036807300de375c087873b1bd607a43e387ee8e770114036807300de375c08780711c1e037c01381a50c2a06b409987370e762adc392883b029238d405f81e30716028c6fa8e1d05760afc64f8e2487bb01b4039806f1bae0f742978e468fdf01143f7475b8e761d321eec54d10890e26036807300de375c0f1810f00e2383c06f80631aee08343ae875b222a43dc0d3883b067e38d41ee83c706f20e240cb8dea9aef01cc03681b91b52037c06a807300da009c00d81ad035e35dc05b47f983721fe26c0c68b0a4935ce022878981d61e22422c46b01c2035428688448be3171c1f4c6950a51032e23580e101aa032c28685f100da38bc2f883e89abb01cc0368d5d1c890fa66b983e8819715340654d798b2e1b8c6bac0e101aa1334284441b81c2037c037806d0056009c20d90a5211a14d415589508be3032c2a685f09ae705d406540a78592029a68dc5991a35141e2a685069acb36dc2ed8dc6903734a41f6c3ed1035317e115827292ab192c1d88c928b3715346b043e78e920cf21f2c6a720ed032e03683e5019635e42cd83e71c9e2114036852d110625540b68c5e908b01cc0368e4487cf01cc03783e71aca35cc78b8fdf0a5e21126b9c0732025220e0b6859e87cf01c403784751f723c6c4418fe28197032c23b80cb00e601c41f3847f1f690f9e065807300de0f9c68fc47f1e310f9e1f280cb00e60f9c1fcc47f1fc10f9e17a80cb051e03c40f883f91ac235441bf833f07ce01cc77390011aea037c37983cc922b03c414782f50eae31cc38a800300f50fe6065807307ca01c403783f91fea3c3c7d28fd3110714d4422c28f11050fe6039807100de11d47858f9f1a3e0f9e297888281970f9423580e101aa01cc038806f00da0f9c7108e2d1c16374471884e30a5a11b417a81f11c56358428484cb1b4a061c25c884500c6089448a8311062a032c0018c7287cf3584039806d07ce391c0378ddd0a6a01c470a83e51c520a4444143e787ce0fe42358d831ae611cc039806f00da11a46eb86e30a5e1bbc6c04d8380e601b469bc47308f238f21fcc6df1ae90f9e1f2846b00e601bc03683f91b7237046dd8db31b8a14d42368dbf1ae60f9c69b888287cf038406a850d0de61b8c1f385a087cb11ac07080d500e601b424883e50b36360c6e08dc508da36fc4138d731b0a14326c1c3e50b36124423580d51b0611c423a8ee31a36209c6b98d8592b20c7a6c1c59b00e601bc0368edd03020fac413459b80e60fa477284751dd10fa60368dc287cb166c1f483e51af1317e2c98df687cb0f9469443e98dbe1b84248846b01c2035428685a107d2209a2cdc49108d6038406a807300de01b462f8d791b0638b4718846d1c56166c2864d839af2124423580e101aa01cc037806d0a1a360c7fa847b0b363fb26c1cd7908d601bc036847108ea3fc42cdcd730b36061a6bcc0731af23fcc23a8ff898bf317c1f68d289b0318344b44d7f88fa11fc8054c5f82da1684694846b1a360f7c6bf8c5f08e601b47274c5f89c601c4037806308ea3d8c7dc8f1b200e03bc29a884518bd35fe2358d1b00e6358c039806f00da37d472385931bae14bc4aa4d7b845e0d026b9c0e101aa35ca6bcc06d1c5d35de6f5839b0345345e1448d169aeb05b42d04d73899214226b8c0d5063d1246070807100da00ac85280d181a212426b7c67d067135ae40f908519fd359e1a18ffe9acb01cc0388fb29ac711fc8094d6188d6346a6afc7c9225a4154899800d029135762378e3e9ab316cc2e44d5786020dfa2f8c5f108d6038406a807308ee11fc23e8d570a1a404a6abc0e101aa01cc290850d201117c623b85f09aab421419e45f188d6038406a80731aa917b62f886890bd935562868ee48f1306e43c44d539aa63c8c0da8e8c9aa706e40d78e809a9f0b8418d4c5f86860c0462f4d4d8c7e02d426c4c9d83d232726a5c81f210a0cda6a4cd491b3606d46f04d49837206bc6cc47898f1202924edc017000a276a211c4231a8f1bec38b4d458d720dc41c347e5864e1f926a1c31307b535062988efa924f0ffc4934d3f9ed60a547cb4d3d87fe108269dc3ff0e2e1bec2104d378626245269ac0e100e601c435b8d338cce17c2561c6d1158534c61eb8d2d8ea2210a5d3c3a3174d34ae1488dfc9a5303541914d27851e0a2c7b94d258c7a173a691c07300e234862d985ee9a3f01cc0368e2d051e3f3a68ec01b0052098a68dc0e101aa14324e0c1e51381345e17a83408e131c2413a4d1587360e42689c3ff08da11424fdc9fb0a76282a688c30304e9149e011802b006200dc80f852688c713cc2314d0f81b219a2263c4c7081612c2686c111036a0662684c2f901da44ca683d08904fd34161ce86e299e315a40ce4cef88321a6a670c2fb04f53366093815499af03dc0434cc98dce1cc430e47eb8e621faa65dc72b0f19) (q (ReplayFast.packedGroup 6 0x1652397c5790e5d1fde07587f687db03cc1f641a781d6069a674cce919f133d60458d08993301a464c47ef81de08320a6c1f1029909b6180826c8c071a5c30140a782221fba023c047014d1936034864c99e311dc6bf4ceb83da33c263ac0fd18e92e4e1108b9284ab010412a49d9808a27623b7c2fd0edd1dae035876a993f011464f4c898c523222673c375070d338631386448f4703f43d146878dde411a118c08d012233dc8328cf5011e33ac8ac8ce7046233f4347868719c111a636881a9006a435c07190a503fa004a20dc06d00e6106c2344cd7809e335a676c6d119d9345e20585289a2319fc2b64a99811a023c54c4ce18bb617cc4af4ca7825a14a2636c9630afa25fa560c6a11581235681582ce91430cb41b2486f90de23541878c6d1141235646a886f18da228431280910116023c167877718df1cac3104c6d8c7a1824467460387220e5c1cd860298d708d414149db93b609da626c6970bdd300e34c8368977f0ffc22a48fd8236062241dc2bd053d206e278866a8e13276c38447f9845e33823dec6270c6218bc60d473b8c0e1cea3dbc6bb0b6617a23c4c5fb0c1e29da3b2d06108ee358a39ec73b1806183c53a473b8c22183455347298252185232bc0f711f9192611b82608b371a6c20685078b7600e2267c3cf079a0e6482e4491847a0aca224cd3f051e1cea1fcc08d022a07a487243f3864e40c2156c5db1a2100ae1f9802b055a11dc037806d08e637721f9c2ad08ee01b4015806f0a9a35846ed43ed83720fca1f5c71500f50ebe070866684e3072c05c41a7808a1fe2065c22b1a2d018e3b2827480570ab406583eb0e520fe42cd844b0f6e11ac0bd806d0056006c0d384450a9a018c13883af1c9637dc6d684cf021e01b41f6881b1c4d0fb626e80910cad0ebe235817b034e15340318271021e01b41d78dab07da366a138c07100da384c1d78d9e80c7006c235802b088a12e4087807100da011403187891be1018e00d846b0056111425c80e101aa01b403184490a1a37da0d3c17b021e01c403680630f7a022c02285071c96384c6fb84dd0806078c0dc80eb0266124439b8ab70c9209c40d3450788d610f428345958e7a1652224c0450116043c0f180eb0892327a3dec17b021e11ac038806d0f7a0ebc6d58d9b1b3e0fb604884dd07da195c6d147bd82f601b46fb8dad0f7a389c3db801b087a2efc40d47bd80da392c26e809100e2384c087865785ea14d43d3444b8056038485244498e4a453c88a844b0292033c22486568f4f078c0798c728b371ca42cd87a68f6f037c8c780128f53165c371444b8e7e112c8e647a787f235723c3c6bf21da329a3b8c33f1899124608787bc8897112c0a443ed88d605ec07080d50a1214346b885970ab218fc24880df01aa01b401383ed0dc60c841d182e10736068c6a4860d10c9141e07080d50a0d1ca61fc872908e60ab2394c0cb025a01bc036818100da393c15680cb08d6038406a850d021e037c06a806d004e006c2c681f109c614d41c4874704421ca442a858b034a37b40da85691b5e393426280b887d701b41fc83eb1c5d195e022808b021e078c64f80eb0e4a1c8488a86570eae09c40a343af81c203541d743f988ee0ab21f5c7b708d6038406a89d100da032c09683dd80de06121c4c1f105c714d40a442ad871201cc15682e308d6346c7f94389819601bc156806d025a0612156c2e3071201cc1ee877107f21dc41f580cb07121e1c0398d63207211fc078807300e2018c7da900f05ea0ab438a81f119351e1e039806f1a3d1dc60bd82e287e70b2405143eb85c60e24065807307e605ec1f544c786220f6a1f9c12d08d6346c29543eba02611ec80443dd87d634a21dfc1ef1aad0b8e1c480cb00e6131c7ad87a71eaa0efc6b882e31ae90efe039806f1df2043c0388f4b007e3a3407483bf0ee21c9405182bb07ba3d0c1f991b88ee30efc039806f1df2043c01f8786877f01cc74680e900de3be408780711e9600fc06f80d5004e06b46a981a306f21ea47ae81ef06020d0c41d837f0e8a0a2c0d58f43077e0f4418d82bb05aa1dc47a847a9804e037c0d1837901aa01cc1ef8c971ea2483c3b8c07100e63d2c11782fb01d21afc3b89155052601ea3d3c0cb00e601bc2638ef9021e01c47a5838901be009c15682f50e2a1db455b883b1eba1e9c0d687a91d1a354c64b81a31ea20de463647a981960e2426380730f4e06b406a801b017211f47b084cb1ebd1e9e039806f1df2043c03887a91e95131e2638c6b18de0e24065807300e201bc7d98f171fbe1e9c1564c6f98d6131c1c480cb00e601c40378ff31f663c5c0878d2907a20f7c6b391c88f4f043c3d34c6b898e0e2406580ef01be0354039807100de009c00d81ad037206bc7d98f171d6e3d040f180b703460aec1bc8c6b23c20b5c7c28fcb237208ac17d8c6e98d7009c06f81a306f201bc0398f1700e23ecc7ef8d4f055a0a3c1bf87151ffe1db464b8c6b1f9535d6039806d08d2206a6a7c073004e0bd418082fb1fae325c7e048458a9a16923dbc0cb025a05fe037806d02fd131e23580e101aa131c286473b85163de2263c0cb025a01bc036854d03010f7600d87b6871301cc0368469019611ac06a806f1c5a375c08783dd098e391c39d8df503c6052488a875d108a39141c480eb01e636a47128d791aea) (ReplayFast.packedGroup 6 0x41621dec63b1b1d0cee6c983b11a6102ee19d80bb032b15fc0ca433b8176419458386a1093e18b419d8b89096613c46c2857f082e15d437387310c8a0ef220bc58118090cee58380bb083218b4350849f08961b9c36a87310e92191c5c4861d096a169c3408417081614a4096833b0492172a225c44b0aea15bc5c484b518322d9c01b8023082e102c35283271b8e14a429b812d1a15106631686a1093e106445083a50ac61bd4373882b0e6219e237ac56f20ca3614316849f1dce0ef220ccb25065a18b41ce86d1093e1bd4371863b096a00dc20b82b31c2a0e3c1d28ee70afe0ef205dc761160e02ec592862d104a1a8441587e7204e1b543a486e70e620e7424f8803064e207c193863b087a106471e85cc9007200c5bd4825960e02ec592844b20ca0e7435086d1093e20945c6863b096612d427484f1006e008c6bf8dc70a9e2da419386af19c2308c621901517fd33862b88ce118292da65bd857116d12096412824b1ace2a4a756c23904b9209658380bb164a359c6238b7b0d4a0c9c19b8749104a41dc306853717fe04fc58a4d678ae22e2468bc587180d2e261ce8b8899c333842d688050aba1d9a592cba9164a3afc25a4b899e2e106634a8418964b10f431d8d67175102ee05d876195ee161c57840bb873a1a8424f862d01761b9c4158731204e1f9c3b08bdd1007191c31083210c3a0a741d2867f0726062c2b64761893e1a8431680bb0dce1cc44159027073a1d844018ead06411d8635086d50e921b4437a87610dc60c9c31d881f867212d409684171a2d200e24f88a1074a0c823b0c6a10dce1cc4368849f0dea1b8c31d84b5082e102c3b08b251c2a2e2205dc62d073a1b4424f80bb17aa0c444018ead103e0f5a401c31120ca200c450c6b9065a0e744504803893e0e941eb85630f5e1eb46c28803204e33846178efb8c8e1ab43764bd597ba161c5ea4ead87622dec6aac58716e12f362a98efa903f1ebc3d688030cf3409c190c6470c3a19e437640bb8896127c37a86e30c76306425984b5179a1a9406c84f1006e008c20b840b0c8e0c4405d83211b8e14a440f8ead0a6e04b41618d549e43156c8244f1f84963a02714c6a91c513c763748f1b8f5e0f6a618c633161d22861c7849111412bae318863315d52c1e576857f21812bb66188c44939318cc3178b068fcb09443f24419887a14a431d844b0d2e16dc20c89c9214a047407184e915da069278cc057016d3c5e21e8f058c76171a61bcc3718913bee09f852a9b5715fc6d548a186e6228277cc251049e288260ccef90ae215bc60c4ef9988e15d46084ef5827e14a26b7c251049e28a2619c5870afe30ca507cd6f188e15cc5074d6f8ade15dc5044aed81322bb401c840b09b2073429449c9856641724e3c9c7139215cc59a49c78ade15dc4e34ca78d3a2a3a5e6cbcd179e15c45ee4bcd8ade15d45e64b0b8ade26ca4f1c9e10ade278a40fc6d30a4614a429b812d20ee2c2c40f47618d3a1b9483985230a5214dc0968d6f1c51170e83987610676329c2e14ef384962a72653c41d194d2ad659380a11569315e62b89f50aea283a62bc5790aee3062592c64518ad27ce59285750aee27ca609c57913692c9660985791415233610488cc938b27145928579139127162ba857713893bbe3508a589ddb0ec48194ee78caa19148598c929dc71b4419686b90d35359e6b382b29dbb1a342f74ed9865a0e5a764c3b10fc93b1e12787e4943309441278a189acf16dc6b34ec384fe17ba760c58718593afe01b82b29d7b08246c444bf836a12fa75bc26f1ed920060d28801072532ee65d83369d570cb45d483c10d720dc424883649ba30c9c359865a961742144018dd1067111062e785c908822c2a749cd311b253a3634b90689d170cb4744c6bb06d1352e6a590209a0b1b446824e8584a23a06193833699df105c67743e787ce1b52573c62915cd296652c86d49cf70e6419683c10721306e60d86370c6a2baa60dcb070c72306a573c62d0c562b9a73ac059017139be10487849b130ec46c44c1d8c5618a460e4e4d81fa02e271ec249066d38a63508a8e9c2b1b441968c66881f103c4214801834a20026a5c3271a9533262d58629199137d620b812920a642926f8c4c309d2148c28c90a49bdb13a42864de181b242926aacd5520ed374634086229b8f026480f85230a4a102c6e2c13b007136fe85284e909b136ee07183cc9b5f00d48524dab8b02309261bc57d186d2bb621f8aec9b531a7434f8b4099ef00ac49f49138056244a353c6a719ed36460718d909b4b13fc0724d9b8dde1b8a6ccc30707b5364e35783b10dd9344610880e4996f106485247f5a0f61fd2586c6a1196d1fae58686750cee188c3f5856c961b20ac58687e71a21364615c80372149363e21988ee9b1b07ec09181a49b17041c2864d898e1e33fa6c2c5b31af130c62c38c309b0708240e34d7f9a8a09fc2f64d798d6e17a26bbc78d066d35566aa881e9aeb161c6174d7199fe2ebc1ed4d6b8046098a47ec8fd030d359e11b85cc9ac7018426c4435886a13626b0cd6b2041357631086471aa71cc442086ec9a9f11046a4c25b0b9934fe3258c929a5307d40724d1f875a4632463c02b118d213e015884e9a131a7c6844d1b847a0ae2684c6290b562c3267ec6a5151d33e63178c5a99ef14ec54745958412)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x391c7204fdf8a6a3fd27ebc68b0d1a04aa5e2c39d012a025c06d87ff17893f2e2da842f0b8d3f2687b87168bcb179434d4fc78d7617ba7e2c5b704b217227dac1f50c290cc619886149f2f00e40d08aee9f0b08847b8c54d0b4111760fc8cb8859b0a841664427810e06021fac45d084e0fd2513c329144d336e2ba8cda9edb10bc28c85289ed7025404b905c9ec71b7c0ee4ce999d23efc75082c91ee13d8604c8f60944f0eb41c14427a176289c15f8426944b00cc5124f61881600e27afc10f02913d7630c82a89eab15342954f5198663d366158581188d1c3e387833686931abc1a44c9d8a6a327279cc3ad07b1391e2378e469e5b0684095816303ad3aae345844a96bf1aec755869a914322845af4f29807e01f26b6c63905a5349e77d8d6d147d2d465a88dff1a4e3da2791c24b0c2d3aae1978f22966b01c459a479580b61e525a8ceab16a13c8e19880389df70ec41dd8a50973700ac43f491580d224525afcb9b07762d7a755c2950512382a749d01f007204ec292421183ba076c10886149d0b02d426a4d2d8d320d9238cc3ad0e313446110859e96a33e4c6938e2091430ec41d68b5082431d8c41f411f823e048434d46a58d4a228265dc6b70bdd087610e8d1099132cac7c982931c411fd630b83ad0fe930a67918d92980f09bc8354bd5875a34fa59ac06f01be0f2c1b14b2b85220a6c7054b0f8a9a148a578c51915db10b42914abd81ae0f32510c2210b491a1635d85ea8abb094434f86af1dde3a1419387490aba1a12450c6ad0d5e2de2402cd2d0dd91f9635b87878dde155436344f987621c4c69f437b89fa0dea0cac50109f2039205dc195017610140ca8f388e5b15fc6124721864e1c8471446a78d3a1a9a390c5370a4a04b440f41958c0a0652381c6950a32112a283c5b90a0d065638181951866311a381c6050afe065432dc6091535170e31b8629161d16263aa87208af70bcc3c344059d8231020cac195017610146208405032a02ec760455f8762191c7494405832a1014576441f8cc21c0c2c544058b5618a434f81950abe3aac202841f0b0e2bc45b88b2b180e094435783270ae21b942e19030883f16ac34f8b3515ee308c5bd82510d5a0c9c19b87930f1a1cb432d8c890a22107420f854f0a4510160ca84050c122a22202c1950abe3aac25c85870b5618a434f81ad166a2bdc6118b7b04a21ab419386470fca15ec61487d5100a187419b85890f1a129c202865a8fcb1a7c61486e48abf06543f288a1074a2f547968abd1df6157c3048a208abf094431483110c8e3ca4376855f0cfa32ec1904efb95663bec1888d309e5b18245324bd597aa2af42c38af10c521a7c6434efb9df62caa55ecaf71e9a0c443238f288fcb16ac34f8bd50fca2acc57b8af1157a191c2898d931e5a20fa3f2c3110fca191c7948d931aa93ca63148f288fcb2cd45bd8f430fc93d3677d8c229e870ec45bd441f981a107c5ff4c29864e1a7c79685c38a22170a0cacc2903293cb619386b50ecd3afe0c581d69853339c3458ee6832b02ec0ca8daa882f0c3469841958afe02ec7968ebf15ce06542ba8416832b30a40ca4f418dd23cee3d784c69e5b3cb479cc0bb1b553cb62bf85811c7a181c5f94c298d3e160461486471b7d3ca665e88409e4741f47404f178d720dcc2a986cc9dcf04fc2a985249d7f15fc19d4d539aa6187e2d5861e9d1b191c30f49c98c4e272246ac31111a9332e37385ab19952ebe5d783389c7b10c43224da589e233bc8524c1b89ee3692175c07305d52b9e5738c1a9c2b10541334a418c1e290267ec69d19f9371e188830f14c537162b387c49b7f0c4465f4d8f8ab635fe1ba904a9acf0c4c50f4d178c8e364a685c3730d9933861a8838e99730f341c84ad199722b441898a2099730c441878a6498cb0c9c40f4c178b66172a581c5b318c92a3e36a8749066e19f45474ae5960618ac3168ae49607305c31c8b0298630c341eb4c058126026406980dd19712f1604a802515dd2e3619a838e817702ec5b4cb6916492e2629186dd168d2da62c0857f16512c9659a8587165528be306860f145d2c1e31d813f0be12bbe1c88393012e0cd2575c095012e0e4a19ac333066a00e2412c21d03ba03dc0c0481f8d4241e2407cdbf09ad200e07e850c839b154c1ba86ce817702ec0e6857f0b0210dc5f98611150d1c463068bee8ce316b432a8bc5192502ee0e680bb0afe189c3198afc8b4f189c61840bb9006073405d85810d4243043238c0515de15d437387110ce20c3c54340bb817618ec26b8093016616044a885a6900715fc0e6467f8de2184a33cc62715d5191609f85510a550cee2c08bd2839b2bb431381cd15ee191c33c843717fe1834623833b17ba3aac5bd83270c8a19fc40746458c8a19c23b0c68b0a3a1b1a33cc679179a311a19dcaf706221d8419d8b7a8ec32bdc1888c230d5a22841d286f59a621bb233fd085066e092c54946798c1e2a4a2d3c5a70b8d19161878a928b4f1a542db85b51b8a14a20e6c1cd087a2bb431386a1073a191421e85a6839b2bb405d81cd0c4e1a841ce85a70c8b1b9c4158731204e1f9c68b8647094240bc190861d053a0e9433f8393031640a22d3c5711a2d073631d84d7073a19140e685a68c8b171c74685ce8b4f18ec2f845638b663c5a24fc27d089717bc2f5841989e6) (ReplayFast.packedGroup 6 0x34c049801d012e00bc04a8087215a156c6c783cd0646099434686b70fa60e5c0bb817103aa098c44c8ccd10c2217c2fc884884cb034c00e80870f0e111413247d38d6e418c13247c7848a3354253c6b901a60074043855b1a15099613285f5131215fc4bb4265931a15fc4bd4245894e091406d82650f8e26944848d45079624941d6801d005e0a0444b82631c1a0a3470047c784ca129c12287c70bae1f4c2fc889f01b600bc6a283cb050221dc6fd8e0c8fa7036c017899f120e35141e58921075a0a047064265894e09143e3801d012e00bc04a832d072a09943e985d7116e22d446882811bf122de3e385d7003a00bc13282450bf200bc140887110da09446fc47d3803a00bc04b8095065a0e541328ba901a6265c46988b704a20a0444b831b0abb34ac6fc44a7848a1f1c06d87d30c32175c4cb89a511e2268431485ab094e157467383cc8abb234c6d088b70aba25ea253c0db079e129a30cc0dd0cd218623eac37d11f60ec446e4619805e0a0c04c8e11012e186470b85d313411f4e346802f0506036c04b8095099e0e5c25388f31342242c2eb83bb1c19129e668802f0506037404b866b094e1f4c30c85d711e20eec48446199c0e186470b47d39c36186471d44a7805e0a0c04c8e371bb2384462c834311e1091612287c70a6a2214304895c888b0374699426183620832122c261048a037406d802d02aa1aec1af8d3284c317443e38099012602546e48d971bb215a427181ed0806098425387d30faa44b43a7845908a63434296846f1b6637742908dd484c302646ec80951b9215a46ed8987013237640498d9701ba034c018801d097212ec6ea84450fca142a122ccd504c21adc06e82451a651dae0f481150a6a40c43b542618d6e03740698093003a025c01780951a8a3b641b986c90dba1b7c333832305da098444c8e1b0dd6387a6fdc01d005e098c04b8095075a2484462887d049e378c1be8dfa9333025c04a89989b43025c04a839b072526661cc839287ab1dac1ea8cea9133024c04b82e7113218244cc88b50542241a44cc89920960a8443b4cd599aa267a164cda11bf60b2470c4e3586fa38d23e3c0951bd6025c70e80991c8603743338e490f8e4372870c32305cd437e2508986a1bb18644c050db9c92175470750d981ba199a86bc0971c3a02647218e490c3226a46c289a0888318ec22050d58a9e2d721f4c43d07d2402a869c62b0af21ba24f1c9e30aee15cc5ee50d1927610c428c880e9a9318f42218d4881f70bbc07d80b8a19f16dc12c900a9df318f421e80b5101e04fc7b64805875a201479c4ef38aee1ba216bc2d7233509de115828b04ed2ace51a8b3d049a2aca580cef91de62c02865d0e90fc115862b09042a1930bd413a50c78996286a862c0fd01ee126a85fc5ab07e542f615783948f9f00843e750bb8c7a172285bc43d0a4540861379020a16703bc7ab50b1806e00bc0148021073a2e32849c23514254236846829521251e7608781e30f3941fe02f8522a03b18ec2e74d2d837206bc73b4b979fca175c7cd4b5b860209e2389c68b1a5919ce5cb83bb16b5108e02184010976108c074807e8643189c33987310c3a0c8433a87128ce7210437386730dd9262e359826f1315404627584669f6f40741d3907e9f633ec414b828d1f253ec67b982911ed1316662c8fb10ba63eda62cc5d70baa40425a0c7ed157f008c0434aab957e316455385f5155528ee5538a3b04a228a2589c24b049a2d0255fc60f0c0a17ec5514aad955a2c4c1258abe955b093c1268aac9d5b014c7564c598c1217fc62c50ad848a0392846c041211942ae14d8082a15300c422250a1807a028a84fc1150291426611c8a12a12746a418b508d852a01ea845c823030d41f62988540a0f312048f25077880613742295071807a01f2834c0d701c61422830c01f20c10e0e19583829cf3023c0468e7880c70bec0315061806a111282fcf9f06863f9282dc05304c6097431e85c6a0af1bbc2d25053a3c20b5c1235051847a09fa277c4ef0822099a827c1091a6312240434c21949a114c008c011002e0d023f8cd3f062634c2326cd7d0cd1018e32680628b17162c0cc90f70fe1307634f8cca8dfb01d4644421b8ad23cc20c9cc1d18b618d461040a983ea025408386fc809b100c26e806b012207a438391cd043645148a784a70d7e064c05440198802013400c504b812e024c173886c9f9300fc08881af01de06647e4807ca08f07c42978f5ea08b138c689504389ba100c2285041822207840cc503d8172008c258479b807e1e6a81bc1e902911f0e0f887c2a06b182c49b50318f9241540a450259fd6176c7f2502386520e0a810c32b068d25461d785810afe254280dc5811265405629a8f9e911301c403786970d120da21d7c3af1111262e19583a7068d0ebe1d7898a997716cc03980711975262e4c5807100e617b24c5c5ff1315403e2f3828087db01141f646f1816a239230fc6290c3d073637881cc9a9f18fc6a7500b8c764762023c0ed008d2e4e3778b9293b303ac4ec4fc58c7a3f126d4c6a11b51361e35c9024826b361c09a906500250fce35083f28e0b019c3824b998de62e624dec1e513790fbe07e83ee9abf019c6af500983c63d7a7fac5710dc93fc62a485a0975f2ebc79c4fe18c4e18c46104e478126026426b4e4199e2)) (q (ReplayFast.packedGroup 6 0xb0a152c02501b6037406990ad043e007401783cd054a3684161c31b04ba063a152c21f004a036c06e80d3215a0a4c1e68099012e02541528f2f1f1e3e342b4890512360e9c47542a5843e009406d80dd01a642b41498cd1012a0f3450280650132024c04482a51e6e3cd473b8ef11e66137c23b80e90a6a0bf43859042854b334410f80db079a0a4c01280dd01a642b404c87d51f563c0c7d485690a6a254a135c02501b6037406990ad013200b404a826b02aa19ac15282931e023e847988f9f1f4e174c3b542a5910e161c44242a381ba009406980930062007404b80950dba1b7c377866715de0c8c17686fd054321f443b889910d909ae35b8444843f351410f80db1a8a025c04a8999099e1a34673418f85260a6c14c8f66831b024c00e8097005e0b9c1638262813f037406d802501a6025c04a809f031a33941d0818f122202ec1648395215a1f4c429418f813e06346728995113e26a40268299005e063c14086270c1218444cf8941077a236c4a786a119b5063e026889f052626a40c6818f113e214c35d86091a42267a0c7c37900ca037406d802501a602640498097012a42b46688cd31f423a5c7988f9f1f163c04074803d09ba100c15282a307f10636026889f031e24bc04f889f1352013414d829300ca034c04c80930112025c017809504d63b64488818d063622f41508f891f863f0474e8fbf050211dc26e840301d20eac1d485d1225d0636069832307460632135c09f01b6025c04a87fe831b024c04b82ed0c7a335204fc04d113e0a6414d829301a6007404b802f012a027c488818d04d63b64132831b04ba3d9c1a88f7284d7013444f82930532027c488818d031f037406d802501a642b41bb83230df9063646d80951cf6266447c83a5064e1abc3c0409f913e26a4026829905360a4c004802f013e0a0413f8cd50f6e06341358283117a18b4166877b20e6063a141c63d12b109ae49788db048b185c84287af0fea347c1be83d6831b21a40c68994831f185c46d418d8aee26a466786270c8632fa08ac2091e39027e434804d013e06340c781150126025c04a8f2f1d2a06c40da8f4702da3b420c7c0990126025474d826b1e6d063604980951d323cd40d881b51e9605b476b4115809a024c04a8477022a337c73b4115854203a401e90df0ed1027e03280990126022404b80951f423a5c7988f9f1f1603a401e818d031e137420182a3054a4392026c09f022a013412288530d72143c2538d4501ba1994141863b070d0a0e017828101ba034c2858283112e24941898e2685070b0c1418e16870f30142198e4685930cb47b542c38baa174c7d942838bae392208ac09f022a0132132c097012a0cb41ca411581a60c8c6a28852813f013412290d90f6d0136132804d195e013404f8097012a045410f8da1072a0f7c3e3868d070e269208accc50099027e069801d010e0c8c6c78852809b0914026809f022a0b0c16380db01a6007404383cd005e007412e828301ba363c33488f91352236c45e89a5113e092c32a8eb6822b013408a82c2858f024c04b863d10bd0b0e06d821f078d045604f804d048a037406d8093012e02541e684cf0cd21f1c1cc868d21ae269430c838707c2225c66e829110c2368c6f381b11be5027e026802f04fe036c04b80950fa6133a04ec093012e0b2404e8d9d057a368a04ec2bf058637f2026c2450132024c0448097012a02741638859108e23e44d4892f114a0edc66889110fae0e9c6f48e1b1b4e38dc7118dd305460a8415280ed09ba100c0f48115009a198487284a10e9e027c0cc43b7812e02541c986030dc20eda452c245135224bc47c8097005e02544d28283114a22bc48883970726368446d86970dc20e7445e85c910d218b44c382490ae62962457c7d7074e175c7064859848a0b1c04e8859115e1f1c49248af805e16cc35b8ec2914b320c2eb8c768b2b15dc2ca4859848a0b1c42688590f8f0374335802f05061f1c86d485981ba19ac47889a10c8e0ec471d484d81ba199c6c247d7812e025470e8e351bd51f1e2eb8618876f2b8c6ac42c78f8e0edc16388af075a21343eb885890bb024c04b8ce890b3025c47982a11f7e0c3443a484d876e0b1c1d68093012e2164452863d05ce0bb4460824907460ca468f870f109a06c486c8ea90cde3aca42cc8af0faf334406e80db004a034c049801d012a021c856855b0d9e05dc0b881d50fae21642c3885c915f037404980970dba1b7c37782ed0cce2264454c8b30afe22ba44cc3ad012e2eac4c8857f13010b1e44c88a90dde0b1a454c89901a6007404388770ab617fc36386b712110ede44c809d076e23ea44cc097012a0e4c6d086e10dbe22d21dbc09d11c22264454892b01ba025c33383b6916b034c00e802f010e156c12e8b229133238419580d30126025c31e82e705da231412482d90dbe21f419b90870f1a1a8c35b87910776408449247c7813a1f1c497409d8126025c4cc809d0c7a0e7c17647c7913e23e41e8889912220e9c3e34899804a036c06e80d3215a33b404b8095072e36841bb86990d1a3ab47d847c787a2009406d80dd01a642b413289a506ee2e5a132c0d3004a036c06e90ad0cce17b2122c2450f8e099242fc39b05d909961328cd48fa71a346264603812e02541cb86031db917e672b85c11cc5099606e80db004a) (q (ReplayFast.packedGroup 6 0xa1472b82971cbe0ad472e44559b2a0a6472b8e5f15c60d444684007a01e3994479827f02a2394429a827f02a2394419f82810ba2077c0a5874720aa1f3438d86651b2a11dc040800708a923ce140900f1cca09fc19f85d103be39ac23981511ca214c40a5874720aa1f3438d8455177e001c73180811cd2425c6ca48f184ce3992470c4130a51237627284e11cca39a473388db890e12aa22bc53508ad0fe6321833f01ae09fc8288285046a396c72b808f05fe23441fc848b1b29234e55b86fc91a322f4462d1931cd90af66ca8e6107a60bdc0778ae31cae423415d82bd0922396a460d051011e396a45ec6eb1cc122de16a831e916b0cfc13f482395c60f14645481d80e61fd601280e487f307e41fc8e54891708f411a85bb006e00bc01087c7010e22d4732848b08be121441185cb0bf2060c3fa881d0fa922d6010808708d608f472d8e6d05fe09f401985d109ca22d422b88b71132394245bc7c71caa05140f18d5f01e639747348493104e0f7c0c148b58066226429a8e50916719946ca48af9166179c45748b3806e1114457c5351cc922a617988a590da397244cc1ff02a91da601288971cc222643b48e5a913f0464828489785ee0c1444b489985e60bfc44bce5d1cda04242768cb4910f11dc14985d713b522168288e5a8233040408c8e5e9103122455f903a90fb19bc72e47e3801a003c3f1487783c6079443ace5106be3982438c87110c23652438c22d0492179c73285d101ce03640208477053201fc4ee87171cce21b437c8e5d057a095c2fc840b1cd2130c258486d821239a23ffc5350ffd21a623580e71cd2040c8558d9490c7397c6598e5690c3040c7344017802a005c0a490c304e915ae2b58e6890bf01b408080e490bb396c42cc2d50639140e1bc81ad034501de03b81690a06205e0b08e5e82d305a472f407782ce01da1b0c2f505f6397440b8e5a80ef323c0af8e6900ee39841ad83610a7a138c732453d882a15aa281c18906a6398473480779caa05440378e6b00ee034c08481031cba36540c483d306ae0dbc1b98e59051e29b4530853b0a7a29942818a5e80ef0544037833f0186136c64786171b2a06241ab8359069e396403b8e651c2a10542e887ed0902398c91182930e2a43e45ad407789b6137403b8e6690a710442b548499cbe0d5c72c4847881a31a2402c3571ca11ffe0aa8e508feb008411e823505ce413c7344241846a395c1208021010e1f5e2448e688fab396c72b8e5d05ce0af43eb4241848208f472d824901b2040472e82e7057a1f5424285cb0bf21f5e14b8a228fab00dc82c448b8916416406c80868fa7344c84b8e628f8f05dc72f478186ae397a3b9c08105260a6472c876b95c6395a3b4d0510e170d4472f46fd8c36394a364c485058519ce0478d7a87d709e43bc90f900020faa332c17d1cbd0ee6000800f07710dfe1bf8e508cab397c0b281691b2a11d4735461982c239540f08c611ca5185e0b28e5e81570e8c05581dc8c0714945658b6a8bb319cc1d883ad169915765ac83bb1729133e077820a87570e6c1d544a783c614c40a5446181d22d0a222c4f304cd0fe62738772878f005422843b7876e0a4c1468dfe876f3da414c8e0a87570e540fe838e875308642cf4387875a0ec45a5418f870e063c2ae4393945a28645334387852e0a641468e0886730404161c055010d009601282c319e50b2633387b685870b0c19c80250c1e0074017825d10c60b2444042c38c7a0e1c163855105850e1e01283390c1e220219cc60d00490b2621b8c16854318ec15041c18dee1ccc0e042c7886e2d1c68042c3886e037406980310542142c477826709290a8621e8e46813b152458a404d809a25242b78946809b15c42ba8972804b0b0c0128987132a15f44b64025809a0374018826701ba00c402690590cfe036c16486130796024c36e854f21b21adc36686df009a0374161802501a6007404b802f06e60c8c85682ed0bd6097415088a90d2a0b1c2ec809c8593436416486df0c250b2635b8097005e0254164905d0d2e0a92161c04d01ba00c416190590fca099a195c69f19910b0e4b68587130d0a9613f85ea85471a3434b85e884d718cc643421f8aee39ba04fc329175d013602680d3013e087c152826b0646340a135c2a304d6087c069831b05320a6c03280990126022400e8097005e025412e82c31ee63dec7958f791d223dbc140835706a21374201847701d2174477e8f7508a607a417e870a854b09ac35c86df15910a8e135821f05460dcc35c80db0d920f2c36f82c88547087c43e826b0d7203740698093003a025c01780951db221dc1b986c90dba1b7c15183ad0646199c14083a905da3614230426b843e036c13582a510fa21d41c38849065621dc19c83cd0762024c04b8095072e0e4c655868d0dbe05ec363432b854a087c1c3884910ea21f406d837906560e9c1e383ab04920edc19c8cac876f21f4101870f10e10eae10f80db06f20f1c152887d10ea0e9c069832307510e1e19c8386875321748254339825a21d443e802501b6037406990ad10e20c9c19c878d204e1e446c9906b0c8617542f68896870f21d443e802501b6037406990ad012600c400e809503aa080c4388327178a1abc77d887707b220143d886430ec617b483585d5112d0b1e0698323031d0b0e069801d005e) (ReplayFast.packedGroup 6 0x416423583b921d50f3e093831a8247048c6ca8241806a15aa091c12306360cfc019827f05263962091c2410186136c01a8122848339a401a84db021a033405e8e510e2a2adc0a49059090e09021d4c03506ba099a18dc31b06bb13ac734431b806a41641ae90550e361f5c6ca831b1cba0b1473484812446398a1aec0bd1ca2001c1ae81e31caa320440e435d817a39440868146863700b4159c00703d715947344127806622d2091c08308d6416205ec1eb017a36bc73340bd86ba39941d48e6d09c20c6c0168027000e07ac07280e7024e398405e8e590246394c10c810d006a099c2e882b286bb0ea473680bd1cb2176c1ae43a983d6199a1aec31b005a009c00381eb01ca039c05e8e590246394c10c84dd06ba07841becc811ca90d7632a8c20856701a404681ed0ef2198419f874f05660f3a18dc02d004e001c0f580e5024e398405e8e590522397472f835307be2af20f5c1271cc202f472c8123024a03641ae81eb06fa0a4472e8e5f10260f7c1ca831a86fb39a41ae81eb1cb6136c06c81271cc202f472c81231ca6086401684eb0ff6399473685db03da19ca1aec1271cc202f472c8123072e39a41ae8e531cd213a4733856909d639b42f68e591cd213ac73285db152d0d761488e5d105e397a0f5c1271cc207ac72f83530c3107ae0f584e91cd107ae0918e53011a086426d80bd1cb201a4330874f021a00cc0f542b386f233aa0f5ce6706ba33aa093c1231ca604940868033074a085c1d4874f024e13c47338ceb06fa0aca093c217072e048c72983a5017a39640938125005a00cc64783f90ba217747328441056607ac10c80350ce613748528e668883001c14882931cba217c6ca43f98cd2085a1d4c035024a049c10b871b0246394c0f5808d043202f472c8069072e19840168027000e136c0728c8f09c639a473281090bba118c4348e5c872f009c016800701ce0e061b080e48567396c15c8d15056502f63c080bc86bb0de415c42d99cd204240818e5d1b2a11dc855421985b200cc13f82d906ba39b4182821886bb0d741b0c4ed1cd10d7616c8027005a00cc00380e506ba0ae472d82fd1cc20a04438886286bb00b401382d9006a007c0198c8f066a0d7414085df0bc90d7601a837905b2043409381291ca242947298e670cd617442f383d51cc90b8e68a8491072d0b6672c80271cd20c0c736800709da0d8215ac1f103ce3944136c8171ca9077e003802510bd071e08091f2833b03bc03e416585fe3d720a9c66f1cd9001e0038e6882331d1c3918540800f001c72c80d7023236543e38e5502a60a3472f8e5702fa0b640b28e6b091206747288e650f92415415a4153823236543e38e5503be39ac0e3874704da394415a8e650912054a15ac0071cb2129c15a835c84db046430b8d9483bf046445941c78f9a054c0cec1191b2a001c72c846b092612242478e6b1cca398c2eb852d177d054e08c8d9501ae021c011801f05b2425c2fc8e6301c6037c06d850d20d2110453a84790e7615647354119800e3964149815301de39540fb81f503f239447298e6106860464136874520aa001485a871b038e17445ad415385c6001c72c829303be054c73285d708ee30841808e61056a429c041415387524194733809105c6038c1c08e6b02a6488c2418e6282a702440038e5900d2077c07180d70e2a1c6c8aa8ab70076326c37f8c9905f60bd473081f903fe07f40a98e551ca2394c2868c790ad216340ce8fb7041d0e060038e59052611fc1c043a9a0ca399c04880071cb20a4c171846b090e39ac1c0c0830e2a455455b8c991cc207fc0fe8e511ca614bc63c903685c7138c1718e6486bb0d0c73042e381c6137c733841121490b1607980f11caa1f1c6ca42b583be07fc0fe8e5118f20b8a0e3c08108fa11dc7348e63207e399208cc1f703ea04620a9c1ff03fa046637e8e50800f001c08c8d950f02115208cc119000e07dc72a80ef03f6394c0ff8e61056a035c03d87150e3a1db43c5815304fe414411482351cb6395c41d876f194a39720a9c781000d046600380df01b6323c02080431cae398c11a828104fe1aec1ae8153108d001e15a8e51000e39b408c83f9038d08663858e60838f394415a81df1b2a086407783811cd609040a590550e3611fc0414007856a001c0e381198cca04620e3c1c71ca2080c1c08180843339540fc8e61056a071c00382178dd639b20e3ce5503f239840fa8e53056a038c06f80db191a08fc11a823d1cae396c1cb837d0432087410b8a57135e29442bb81c70e821ccc36a87b5058a285c6cc82e68703365415a80ef070239b400382351cae010403d8715156e23440ef81fd115e31e40a443819b2a03bc15a81df11ba0fe41c08001000601043828e5705f20bfc4688e5d1046396a1c0c2b507f203bc0ef83a900f600341c043a980ca0ad40ef80ef07f21e0c8878e53060a07f473042418a5e39aa08cc455056a0ea412080071cda046443e43a98f8e39ac7288455067e395415a8e650a62129c3a387cd09c6164c3e983a91511115615a905104fe08fc1208e6508aa394472f817d1cd614c452183f91189115672d81ff03f6059c7308e53072e39ac1be852d14a50ad624582b508a9122e8c9827f01ae11541428e6d091622f215ac2b504fa046472e82971cae014c13185b320b6425c73442b59022)))) (q (q (ReplayFast.packedGroup 6 0x395c11b814b028e1c5487c815315c639620a9c34304e5052e0b28d95051e09fc72c414780fe039c0b2807b1b29051609380771ca239840b28d95052a051472c834310e5051646081279cc201fc4528127011a394c006833f00ee39440f7807f02ca36540088007190239541e9814723921d140d681ab0295049e19f80771ca207bc03f80e702ca3654032875722661d6488a80771ca207bc03f80e702ca36540328011000e39a464081091caa397430d83d3137a394c28184ce824708d442340cd851e229203bc011000e055442480cd1cca175c0868e5d05ea05946ca828f019a3994008800702aa01dc03f80e70caa1c22086c86d00fd03360b48011000e055403b833f00fe039c06c81651b2a323c7348c81021239540c48e5d06ae0d4c1ac834f1cb2398470a828f05ea07942e883ea80ff39a403f8e6500e60432061c1e31ca901fe03f80cd024501fe0618e590bae05946ca807f051e0bd409182c50e1211d473581e71caa058c0f88e50824701fc0618e5905ea05946ca828f058a048c2e884e30425048e03f80c31cb20bd40b28d95051e0b1403281231cda176c272895f057a0d02091c07f0186396417a81651b2a175c3ba881b1ccd030e03880071cd222b4733812301863992091ce6900e2043600384eb0fe9030e734807100fe05946ca8007004a03942768e6d0ba60be415a877480ff39740b28d950022001c01280c30ba2077c0868e5902a620440918e5700820d7473285d308ee39b403f84f10e2a399c87490431cbe14d440287fe821b030c01280070baa175c73682eb1cc9030e72f810d23e605946ca80711cb20a4c03780c31cc20c040a2410d82ca36540e3810d05260a6472c8e571cbe32cc10b8e60821b071c7368025000e04340f58e58821b071c736802502ca36540038cb509b6090473284771cd213a43b48e67080604343e6871f024e2b8c72b80410101049e0b28d95012211dc0f982c1024e030a120c02505650866844828083d70394181802502ca365400384db0246084c0f58e64842711dc384412382ca365409180c2838f00940e341df82ca365414982991cb2204472b41c7800e009c734416582ca39b4012806d000e21841c0416582ca17442e98e651cd2068e081888082cb39a40d18e6509ca425c731846f07fe114c3e590b502ca396418181df0cde397430b8e5f1ca20d0c0e38e6083bf040c13c87f905220a3472d8e5d116e395a0b2c1df12be068c73284e51cd2425c731846f07fe114c3e6810300d61f1c72a8ca91cb60bfc14288770e0e0b1472e8811050205947e2831e83bf068c321802500da00442f681df00a608d401c85b90bd21aec57141df8c86068c2f68e69212e305c0b2889f10f9059673490970bf2395c0d18e6509ca398c23783ff08a61f148a28103004a001c72d87d5045a32d42748e67063e0aec0b241a386ba077c43e414b8296068a0f9c1f103e621d20a9c00710da32d20a5c3791381051672881ef06fd049e1af88bc824703bc13640c3804a0b1472e8e69000e159473280ef1caa394406185311cd605ec72f40c39ca200941628e5d1cd2001c2b28e6508ee030c05f81270246115c03885d71cb1049e23b87c90f9a415438f814b07120cfc00187728247001c0738e69004a0b1472e91a31cda15940728e6509d204342018e66821b11dc63140bd83ce326a033c4e31cca137c733841109b620a40a28180804f04248d140118246399427180330022396445a80111cb2019c05e8e5103e2048c7328535004e394c10c810d024e45b40478e5b029b0e2c68d412780660532033c0111cb200cc0938067029b05342e8828080cf39840918e65021a02f4728812703e214d410c916d00ce085a093c011024e3962008c0bd1ca2054c1a180111cc1054e0918e65042639b42ed80bd1ca207c429a8219021a05343f1916c8023004472e8007067e054c72f4213817a39440f881231cca14d410c810d072e31cc033c0350481004605e8e5103e2048c73285350432043416280111b2a1f1c72a8c730066023c72d82b9004e394c0918e65017a39440868379071639841a187c304262702008c2c5017a39440f881231cca14d410c8035051e00442ed8e6d00ce09060488e6709e24292033c0bd1ca208640f881231cca14d40868c72802329340088458804f048c73280bd1ca2086404680271cba0b142718c9c804f009c016800700ce21b4072406780ce0d847364067824639940338e590bb602f4728810d004e00b400382a30482039c162814d01ca39a472e834309d2398472f8e6707be1eac1ea4241848221f215ec005221d090605e8e5100ce39641208e5f06863984151800702a50a8e0918e6509ca019c72c85db017a39440f4808d0432043419f8705029b048c73280bd1ca20434013802d000e039c0728e6909d20534733406780660a0401980670e1609fa120c1231cca139405e8e51011a07a408682190e09019e0c581231cca02f47288027005a001c120839700ce136c0728e6919020b6408481031caa1c5472e8ab70c360cfc15e4067817a048c0c58241072e39440f4808d1cca019c10c810d0cc2415409387c284833f5c15185e90d2a04aa091c0bd1ca207c405e8e5106360f3c72c8e5f0686398419f8007024639740a9c3df0799048e1208d9502460ea42e88219006a0b14147815309e6) (ReplayFast.packedGroup 6 0x37c1e680e100561e023c1d05f1e251e063c0807300e2238c49b83b119762e5c49c47819a6a00ac2fa89388ef3098c5a847758d0e2542070c9511226155c3ba80e10ef224b2382c7051e29038648980e100e601c43f28555124619a432590170bae3ef23bac7810eea24b23c0c5370ef3244c039806d0c0a126421b891e8eeb244c3f289230bfe21e2349c6970d1a1a4c34c8d070bdd0f7603683dc8be318ec21e85f08ee710dc2a78b890d8d1dc635c8ac88edf03fc0bc82c30a551dae345854f211d1da608f851f06b91d662db82350b911d5e02880868e9f2c04559473d8e7a06d40d88eca8e7b00040d78e8e8ce7025469446618b0e2b6a30fc61f0c0a1cf230fc73b0e7a182453c400b8016004a029c053046a187c04380d9102219843e886728cc3014c30f8087112a08d4029827f0cc220423a2c08b01223a0a190c64706411c2e1cd838e8e1315242954707a03e14a2382c5350a5e400230fc61f10211bf611081448c3f187c11a867380a6098c2d9905a82571a5409541278c7e049a332c1f9044d198611a87b704c51956514831114d9187e0298235086e098a30dc5751825186629783588c2f035c071850c87330e641c745f98a62410a03dc03f01de01ea2f9c6dd14411796047808b1d45103e2078d3e8bbf14b42978f128bbb1a3434b85ea8b8702d431f880e8b83170c584862d18b5167613685f28ad7284430489ba8a0715445ae427984f20f6227ac3a7102a262a1c1ccff20f60e0a270c3131d8d136e2048522899f007485444a79b12080c2d0448b8c4e207a241c6bd06ed11be07487f2836706cc1ec412b8256141a1c1c3a70705118e7ab866f1ec90c063178a8085fb0c0417e8f8a88af06bc79c4125824a226222aca930b022a1a229c139028200e2130c1e104c111060f08fc8884b189c74642cd8c5a0b3220ac109054510461b9814a87eb43c41fa440d81e242ca1fcc0e920e10fde2969044870306bc820403180620e020e2c1d10389071e0e481c687d7022c73c43e583f642ba1f0c5ef09e6199a1efc0fd218d0f561ce8f96879f18a46a943b98d422a3a1d4c6331b7d0e8635b85ea872f15345cc4381803a2f121bfc57516090df65f9858117fd0dae25591e509a90d9607c8a1a86c31a743508b3a86bf12043ee427181f209c21aec05d21010986075826086b307a484f43578b4a1b742684355857e42821a9c1fd21e50d3e3458c028697152c377859c8277050c09d85068683102487e43318aa22c5218dc0bb0c7e3412181c49d0f72126a17dc3731e410bae13e82468237336408d852485c710a429142d98a9a2b2a162c36506ce363417142c1825a3afa15ec5b320150ad631f8ac28567191c3258c5c854713b42864299814215e481582d2845f16641b5414786e6051a031c22f00c509e63cb834684ef14ec1f241d583ba07541ce872884eb10cc80e426d882a4162120c6470c3d085e27185930a5a1144865854084270a642e080811a8e10920f9c1110f3507be26f8c7e83d7038c65141e581a6036c11341e3823a06920efc0571c99071e08e81f50349071607c81ab80ae02e20ccc71916a905a60b485f50bfa29d20b4ca770c0e2a8a0b2c04901d606c463e819882a718a460e414d8d4240ca0a5c55b028f1ae436641458746075a093c4fd09b1048e613858118850436196833082171a2c34c8366819f18fc28440cd80e2048a061c68b211d02ae1d88c3080ff1494246852880ef18fc05d40678dba004626884d7000f03f405b40058c7e3a12001c3a107ed0006001833f000e3964000807f11522212001c0071cb201dc72881651b2a0014000807f01ce00440868e5d05e60bdc0018e5b1cc2399411e84772156019c469871480cf325c0558bca800f397c0b28d9500fe039c0338e5723721c5c37c800105ea39741808e6107be0c7415d822b000e010412b85f9157a05946ca807f01ce019c72b91b90e2a43e400083011cc2033c06c8c8f067e0d541a58277110e10342e888f080cf00041808e6105ea39741ef82fb10b9001e00081651b2a001c72c82f506020bec1458e5d1cc2396c72b8e5f07be2162003c00100fe034c00380c31cc2225c734400380020bdc73082f31cb60be473682f51cb21c2c27a400180fe32040008165021a01fc085807700ce3942000c1270002396400180c38e1601fc0b28d9515c6395c14a88a4800701dc728800301860016640807e8007049c0008e59000a01dc728807f01ce05946ca8065221e000c02087051cae0cfc5714005811e023472d814d1ca50006066812700ee394403f80e702ca36540328c8d021a39740a283d100021c5438d871d028e1bfc3c58e55062e078c267820f0c661d5c2bb808d03890006066807f01ce05946ca807b056a0004002414787c2397a0a2c0cd024e01dc728807f028a00140f1837c800b043472e80cd00ee394403f80e701b205946ca80650eae44cc88789150e2a45f4002808304ea11ac22785d108ce39920a2c0771ca201fc07381651b2a023c04680c51cb6394c3b88d50819b01fc0b280cd1b29049e03f88a5024e05946ca8145052a0a3c0a58e57046a39620a2c07f01ce05946ca80771ca239840f781451aae39620a2c12702ca36540a280410ed5051603b8e511cc207bc0b28d9500ca01fc073910f024e398403b8e51011e00040078e5b028a)) (q (ReplayFast.packedGroup 6 0x18421b83510aa212721a8c5b30b961aec0298d210f5617aa030c7cb0b661aec01280610c7a3f1485d85c71f9610f4225881f00a612d41a842118b661aec01285c9182e1b64221842f093e1fe2030c8230f960184414906701c6171431d86e10c4a16cc35d8a252136112c13e8beb04ba0164295853707ea084467e860d0ed120a684d82c887eb2ea41fa48238f96305c21787cb00c2305c36c85b30d760094225827d103f16cc22187f885934164164402b8b661aec3ac802b09e63482030c7cb1ab216cc2e380610d76097484d881e8b9f1f2c2e7863d109616cc31e85c70f6f10f428245cf8f96208c2d985cf077a142c44a87c30f6e121c24085cb17d62c52411c4eb09da1eda2e7c5050c7635642d98f0500c2097401582a3912a0a8a1aec45323a5007e00f844306ba173a40fc759089520765588b1d0e5e270a1aecfcb004a171c34a868f0d120d721d7c025075e17dc2e3481b886e191240bc4370aa22d22140c17502e21e920a7c0250502053c2fb481594de14ec53948139cea0bb2140c6970501173e01285cf0b92110c2fb42818d120a041b445f1804a3f2c21e85f10b8e16dc22942818eb20a02402c0d901c6089a400cab513950d8e0ab83628fff016c0ee43f581762002068c0d107e91fe616f86008feb10e424e80510a550d460098351056d1fce20484188fc71f5c2928523085a114a3ebc51905be114c21f852a8b7316ec2dc413b8d2a04ec29245b98d2a16e422985248fab1aec2258fc709b7146426d4529a0fe14921aec35d0a511f2e30287ca8c7304740d442998c720a623e9c6311fe91f2e3078a8b0c1e161c54a47c784fa3f1a3c8c58115151de63c887790aee183c3cd87c58d4e2a2a3e1c6bb0bd63f1c3d5c45f0ccd0f0e1e180e48f37183c3138aa48f23183c54e47798c1e26da3bac7790eea27aa1bec37d0afe161c5fa41d9874602d40ec40038de6088c001436d9b1a0db23c1c57117e11e0616f85248ef315cc2bc8bee8eeb15c44f347698ed215e42bb8bf08ed327b42ba89e68e0f149428d8210880f101c174459d8d2a1a642ce448b864e122a00dc01b0ed11bc600d87068ce7006c339412b803604aa1aec01b06b9114e00d84528277006c09d435380360d4a283c01b0a0d1a1600d88ac8c6b006c42340278036009a300c01b16bd17de00d8ae88b37006c5c6453f803642b2054c01b01510f5600d83d4843b006c10e448380363d82215c01b1d25065600d81948837006c60d433580360cd21eec01b0b350ebe00d842a873f006c4804375803643ca072c01b01c900e600d803885bf006c80f42638412350a112c01b016a2e9c6a686f10152076a06ac24f0b520c9c6e88d7680e70e9c10f40718cde0f5a037c01b012600e480f8aec80db00cc1578fb4805709f4342401b803600ac1ba801b00de254200dc01b11362e6c0398605111d006e00d860f19ed00a63158ce280372544015822506de00ac379841b00e201b400d802901aa0e7c371863d04c61de206ac0d500e201b400d8029063e09745a8426380e201b416f83b6844b0894131437b9da636e41458ece84c7183c47a42258aae00ac379822512ca0dec096813f0c1e235c4a58865064e18c41d7406f8ab200ac037806d044a061a070c28b1dfd037e287854b1b01027e7d785d7200500ae04f80df06e6038401582631136223c2fb889284c700a400d802b04c60354038806d090500ae039802a81c3037c35d8d23013e037c1b980e11336183c44740e18c12027c06f83730c0a226a015c09f01be0dcc67b802b10fe0384300893881c300ac35d8d232069037e1ee802b01be24fc43f80d500e201b407084838646063a070c02b11c6231c193887f01c2006c014824904c63a0465d878d12721e4460343dd80e634741ee807380e601b42a8853e87bb027c06a807100da0c8c0c7888f0bea0ddc69a8892875f15e440f417f874602d431f82f0817f02fc03e40df8906027e04f817f01be0354037806d0aa20f740c3813f044d027e070809f0d3a05fc038806f00da155c0c3820304420ebc3ba8363069e0e94291908310aa0f6421b89430ea2256c2bc86350da91dd61d788c900da01bc0bf8557030e0f74101812d01c2362447343af82fe155c03983af0a5e3f7a1d7c07300de3c2c2968f0e84ef10dc555409f82fe1dd4037806d0aa20f740c3812d040625a43ba88d701c209dc04f88f5121a01c403783631d160e9420789a284ef038406f833f07620f343c0417f81c209dc3c183af02fe00ac039806f027e213c49982091dee14d47ad478380de01b42a6818684ef080c015827711c61f143d583dc84ef09dc20e807100de0d3c58780df01aa1e0a13bc0e10eea33dc015807100de1f0c1b1834f074a1f1c10187cb126e24cc3cd83af15ae09da3cdc20323a604b446383d90f5e42143cd833c8f9703843ba87c30f8e080c037807106c60e941a78cf70d3a00ac49987cb07ba14dc56f47cb840600ac070816f027e42dc427893107b21ebc869893c8f8f01bc036817f030e1534290813f075e3d64104884e8f8701bc03687c3030e00ac471820300de01b40c287c5825a0384038806d118e35c45958b9a8f8700ac3d5c54d20360eba3cdc24f17351e0603787811e1214c47f447839dea089a3bac07100de1dd41a788891dc62cd23c0c07300e201bc3c147758eea) (q (ReplayFast.packedGroup 6 0x33e22aec4a10fd5125e24b84d0870f0e1c2ae47c59e862f723d5d05d0f56078a3e1c38f079a1eae1c781fd20b91c0e292868b0e051e6e0fb811a8f2b1e541dd83b1171d1e565a283ad16a51e264028d8a8e3337b426b45d38baa174c7d4419983320eec38c8b9081f703ec17443638aee303208bc363022d1e0e7868fe706863e8a3bcc0a11ad91c86390847f08f238fa3bace4119e234da3a2cdb5051236da396c4eb0a191c86806847d1c9d1a7634e8ff88e231c442ea85d71fed1c467cf85d31f4d1c260118464800300fc01e80008de303bc10746bd9872161c625469d9c5e11d47f940998132134a1f4c69d07d11aa659c859e86d30da4607856f18291a9e2ba85710af2280234ec2a1087a18ec7b6880f00b21bc486780b701b203f4852906e8cf315cc2b889f08cc328342b98c428c9326d42b98a928c530a541de4457944e115c8de460593aa15cc5bd45f785420fa48058139028217da301c0970126331a2fdc3e9087a433c12d86f08be7025c04982ee8b97335c70545b7988215cc5054427827e0e6c7b5842708a5169615090cf0fae42da24bc4ef092d16761cd84268b37189c374442786660abc82e83ab03c5075e0eb83318dbe3e120ebc221027e153419881d70a5631842218825084d162e02e8648857b092415e4483861e2b32002cd4d090600122abca190726093455744bf8f1227ba25ec465080b104c291435581d20d521adc08d0e8904961ad8124877b019488743b98c5242fa109c041042507b60f6858a86af1ca430143518d42374200cc09100310b76575859a85931a2c2ce42c7896e32e213ac56f0aee280a09dcacb0c8a04ec34584850bdd051609f8144824304845b1401f8f96007c40d82c8813b1b7436f82e880c30b745d8401f84ea018400f82c90d7a02745d1414f8aae053a13ac27500c20b2400f82c70c1e181404e84bc858f15242188b5d093a1254832816b06ad09d6030860f0592181400f802b0d3a0274524879b154a26dc63287210be620ac37b812d0a222a043f387350e122a5420e84a1097e40a204ec549058e027421b86dd093a05ac2d2414f8de62dda030c0611662189c3bc85f1138a183c51a86a71461018630785fb059200ac0a784050be20d440308274829f101416484370b66172c12483bd10a219e430785b7059210dc307802b0772053c52343b98592183c198812d0d3a0ee419e853b20e629ec3e98a86880b00ac1648605080a183c33086a90be62922354c6050c4e1e0a330c02b05921814202860f0f7a1f1454e45f18c7617c22dbc3bd0e59101633089f284eb10dc0a78a4a803f1014164871108663c142db82750c761aa400f47118e22183c396c72d0eea26c23c4c56f13e11dd62b889b28e5b15e42b98a7c8e231aa433c8405059210dc388814f0c1e28c42c38a328e23183c0158a430b0e29120a7c69d0daa38a419387490a6e053c19b44058d520b2401589c90c0a101427e87110cc319844e5857716791986396855116ba04b46b0866113f51cb65c2857713ad1c463c487110be738a429b877518c91016302860f080a12f64db857915011016354860513921a7437b8735080a2cc45938801097a128459b4405880a0b2434e86a90c0a2724307802b0e5a319409685f30e111cb65b9858716f910163548605139200ac20245f3883a17ca202c7891c521cb42024789970a15fc5be46a985921f2c35482c90ef218f440b47798c0a1de2396c53b0e591e0e61b8c548eeb04b45ae4711967a160459646a98c7a0b1a330c5770ae631022eec6990d1a341c2ee461b85be0b8e2a885250aa20b8c229425d9b561012091c1230afe35d200fc01f04b9173e30d8a7f0aee26c21a8c9b90af22a0a164c2c906a117161d18f2c87eb10f458343698ae215d4621435d90260ba2164c0250c1a0b241b4863d1f8a16cc85d8fcb1a920b7c1ae8249145e0fd42e240f981f20bb21facd4b0c1e2052164c6bd0c3e173c30686bd0c3e158c16483f48b9f173c33042c985921e0c5ff43f58e221aa430683f50c1e205465346618c1a1af430f85630eea19823b4c12d23a5198630683f50e221aa435e861f194e14dc3c487690cc22b723c4c5b3182e14ac2918beb21363aaa3b4c69d0c1a1af430f8563083a2074306869d07ea1b543a48f1f0e5f29c42c38a6e8e2318342e245cf8b6600942a685cf05b23f2c6ac801f0d1610ac11a844a8b9f153409f85cf0a5517ce51189b70e5e2a022e7c6e1044217cc3ca81dc8b8b00ac52043f58c4e18cc57043698d7a187a1a7c5b31a42102422542c98aea15bc3884211885e207a0a7c2490b9d030e196867080c3189c3188c1e80571f2c030802b06a2027421b85491a02173c06186990a321e94029815902e20da2015c7cb00c215342d980250056084419884371a0205040a782de842318f42d982110faa17145f5852a805700944258fcb003e0b24015828185be0d720a7c27d0f850186140806106a21f2c0a781710661053e14083f500c20d443e58053086e15440a780c321223ab41988159069d0ebe01b83ae8b9f172c34a8522850301841a887cb07ea173c21b8551169218f4198909b0501173e1fa87cb00c20d4421b8551029e426c3d243f58f9601841a884370b961a542a88522829f18f412d814f0b8d0ebe01a8023213618f41d743518c1a1e22030c7cb0b9e) (ReplayFast.packedGroup 6 0x19406b80bd05ee0bcc7cd8f8b0742082c0d681b11e62047464a43a182120c2c7c943478e2e453c0dc83ed13b20d541a38f688733419c7c543719f3e057638a83c702ba3c021a2c1071e92079c07e8e970206382c27381091f260d147ce806519ea45544df43479f160aec8334345a0f23e7c27281091f260be40818e0b01fa3a5c01e808b01ce0d1414d83bc868b041c0f38f4886731d6413f42dd8d3e2d3a127c6b30762192c37a4189849e0622166c3e10bd50ade1888ec881a31adc36340138d1e18f485d85c70866004c2658cd70429004e36d8013067243ba009c2cd0026034465982b6859b130c10a42c989420c82160c20305810a9631f841b086a0012151c6331e3e092c3c98319102d0a6661e8587189d09a607787c0848b007c450421d8bbe1c12052c401097607bc2c480a483db15a40f64213842628ea0a1c14305bd084e1098b131ade2ae2109caa716262c22108c587026b04d45fc85ff14dd04d609a8bf70c1229ba0f2c24f107505ae187816a826b2c7c2d981e515b618f485d8fc50b8e29bc1248135126a084c5fe8d45178e084441d8b9c84231b441084213805604d20f2ca6f026a18cc58f86a10d760c3c125860f17fa35145e38245173a0cb42b18bed053227a41ce81e504d62f0c81641e58aea143c5fa4135826a190c5b081e515b618cc537830f163e3c7c65e879283cb29bc31e85b30b8e3f143078bfd0d6e09fc1a7418986263b2209aca6f03122f1c5fd8b1f003e18245fe8bf7106a0dc435b85b31b0a2d842f58447064e09a48288647026a04841d283bb173a17741cc41218d5e04841a3418997f6189c58f8313003e2ff435b860917ee16cc2f5826903ca06245ce883b02d6092485d8ada83cb2c7c3508b610a1e0c9c35783b117ea40cc2c8827883132fec3238313003e2ff43048bf71b0a111c09a86b707a20cb41368d7d06e63f520b5c24b059a0d1479141518762105c68b406d957a0c8a00ec55300da0b240f2801d0406054430990d50dba1b7c29584110e0e10e44e6861b042605ac412823701f105ae573825d0d3e1b543a48b690c12349c40d878507260cda0a8c2c906fa0b2428c86950d1605443f68d8b09da17a20a8c1510312154c164806d0d1605ac36f86c682d705dc2a986990d221a2c383880504da1d920a8c06d0592154c00e86990d221a2c1b9877102a20df436f87e302d61c1c282880504da1a72036cf170aa6007428d869900da0a8c1cd845d03ea06945e6821d0f860abc3f182a50d2a1a2c87d42a583ca1a2c34a87cf05490b1e3c88a9c854701b434c8695074212443e186df0c260b240f2837d0c0e0972036c01d0592154c151837d0a321a6430986df0a5610e416f9193079a0b1c65c82dd00da02ea151c2c9099e11ac34c86910d1636948c982a3112a135403b8226899f11ac0c485530a321064164850502ee1d920c4c5530a3605ac0c442c98d16143a0f2c01d0aa6036e28c868b0d2a04ec225851b0d321a44363852b0dba03346ac401d8d321a4434580dd003a04ec136884c803b037406d80d30d221a2c00e87e50dde152c365866705920dcc29f401d803a00bc0f28cfb179a154c37086df0c261f5c26748519b3a368c1448d9e88af1d443a4874b08ad213e427829b05263e52427ce2305223832424c06b01221374899484785ea0a2462f45578dba13621c9c55707262c641258ad2905b1b7c36e831d18e20dd417741b79b4a06da3bac721105a1dd241dc313048920be12488b887cf1a841f341dd827e0cc411081dc8fab04fc7aa44e38a922d72224c5531dce1a2c36643c7956e43a429a84e3078e0e22070c0e1089220bc14487d50a623732417ce030a62372a224c449052a0a3c6a040e1905e14c477e80e11b9d120e2418a1d06222982241c3130905117622e8d14905f1f547bc466989da19a2414c2af05d520964e682f08e7b1cf4792873d19623b12411c523085e114a11cc6951a920b7a07cc0f906b903ee11c80fa903f153414082df085e148a40ec13f087a3d523ffc57318951dce3508a368ed338f419887728e3314443b44497a336125a353ce3d1831135e38c8504897f33bc25a43fb83960bb21b5c6dd0dc20fea1b1c4ab06d6135a07dc24301f5084e35384bf04260d8a2abc5bd0aad125615790b0850f125414344fb89f6134a3b9c5490c8a04fc21c87fe816702cc6b14435816610d2056c10301591dbe01b8d6a858346f416090228ed713f40cd46058c0a15dc3b546498c9215dc585476b8ade274a33cc4390a5512fe35384be844b0e8c11242eb8b760baa109c56f0cf104ee3b5877280df154409d405780ae01ba06ac6a101a905ae0b5876e83c311f4109416583c2059240dc327065228f214cc30f0531205e18782d2902b425c409c1710a5520062d990ba8fff088435481dc8de704f43ff45a38de6168a175c32f05d51fe62e4868f0dc5171619a842b05be00e429085c48e273e0c71882951fa506260c4818503ee05521b6c36d1a29054613e8e890e2605441e546979952338232ac6970ca91f9e04b809301a643823ebcb5d180a0b7a3eac4491c1e0a24712469786261a5a3e9c609161101863048a8480b301640304697861e2b62180c631060116de52e8609178113be2778a090ae227d2277c5790ae63042095c69702551256277849484eb09d42db47cb8c4e))))) (q (q (q (ReplayFast.packedGroup 6 0x6760c18fa5008e3e8401e8ed5022215a422083811c161d3488a81671e020e24158418382e6079c01e8ed50b260dc401f819d22d61fba0b9c03d1daa06b40dc83df1d2d05be01e82030305059625d8d7282bb019423d80ef221a057207ec1111e6103ae07580ef0b963a5a023c1ab1f46236c0b78e9702ca3d2401e8ed503723e8c0b98f9d009606ac07e84b9008e382c448835e82df07147d181651e9203f40d54165835600ec0b78e971f4613a4262816482df05cc0d5817902de11ac255889082df00f40d581731daa07cc79881b502f2382c7ce804b06be12e40b741f381523e8a0e3c3890a6a1d1c3e687fc82e73e8c0d584e9091a05ca0e2c4c51f4506c601d86c8835700f47d190390a55065e01e8ed503ee07ec0cb8f4882e7130c07e822f1e9105be01e8ed51e6206d470580e900763e740f98fa31f4a13a40b2c5990a15046678090792029014601e8ed5021e06e402291d52011011e25c84c3098a01447ce8e970e4a1c9c88a86ff008e3cc44298118808f00f476a811104c205942be8359008d05668048f0082333e7c01e8ed50076079c0218f5f1e0207ec34240fd89d200ec07e8e0b0926142207ec4e9007a3b5401d80ef01fa1c6c37f8119035a06e481e8e96823313a401d850b0b1a079c10640fd81de00f476a803f09d200ec03e846b0a11014601e8ed50972131464f8e9680930fdc6e28c7a808714b429a80471f4900f6024803d00a23c0402181570b3d010e0ac8f9f01fa3e7401e813f1a5e13ac08c85230d161a6429e826d1c1611ac02182be823305647cf84eb023241640ac8f9f01fa00f42024119807604fc02484fd03563a5c38d86ff00a23c042c681571e9209846c68f3080a303f47ce803d1f4a00ec028846b08f605ba028c0511e6200f47d280490b1a14bc08c861880a3071c01e8fa50a5e05647cf80fd1f3a01242c6803b1e92167c0288e0b02ba1c6c380854080a30144698415d808606720acc0fd1f3a00f47d280490b1a11b40ac8f0120fa0f1c3f04159809203f401e8f9d1f4a11b409f858d0076055c6c68f491e620564705804301de01f438b871b0df61bfc69e82610972071207ecfa3014a3e7c01e8fa5212e382c23a8fa3212e382c09f83df1d2e02947cf83f90e361c0401e8fa5009216342968540814b41e47d1403d81fa0b9402481731c160b6c74b803d01d216347d185991e92079c0ae8fa1014a3cc40d886f107a204fc0f181fd1f360f4c8668f92836303a43ae9155244502960d880a482bb05741d084aa85cb3e8c15d803b009204fc0b98e0b05b63a5c01e815d0b1a16642cb84eb090e3d2406781e70fee2b0c0d886391e610b6e01d8049027e05cc7058d2f1e3206ac31f82e51ed201047d18599098a1ea47a48fa105c20b6c07781e709be02447c98f8b05e618a2172c049007604fc0d58f190c7e34bc17287a91f4505767d180fd009216647a481731c1603bc7cf84710086057403e43a18a9201221b8d0971c150d7e1fc80e910310afe705808107f232241db91e11d2d05268748ab708a200540a441c583563a5a0b7c7571c1501267d1803b02de07147ce80490fba0afc0b9889106f90afe7cf83471f4901260e28f9d057e3e84200816f007611ac2a88fa5027e06ac74b8049097610843dd870d21d21c7c1fc8e0b091205647cf85f91e010afe0b7803b057d07160b7803b038a0afe274850a838b0dc42478e0b08d605bc01d835f1f3e14847d28fa1080614b410b82bf1e92071474b437182de14121aac01f1ea10afe23a82be868b11d429882bf8ac20fe20b7c4b9068a05bc15f8f48868b3e9457883451f3a0d5423583710912382c02183a102ae3d242c9819d0e361c041ddc01f0a8d0e867d28f01030e071c798852f06b21d1c391839886e33e9457883451f3a0d542358f9f07fe0dc47808531078e1f841ccc01f0a890dc60ab82171e910d563f68f9f068f11b42968134868b2bc47d284cb0862130c7d0834502b21fb47d28f9f08e63c047d28f9f0a6204d21a2ce971c161fb47cf8475080613741fc871521d214b422842bf807605cc2908e0b1f3a03bc15f83450e5a22421a2c0ef057e010c03e87170df634f42108f9f07fa1fb215fc04308d6121c03e8d3b1f3d0ac683c8f9e8417193c7d3419788823cc207ec5211f3900ee01d8fa2808f059c780403b821203f40818f931d2e382c01d829b08dd00ee0818e0b020e3d2407e8e9702123e4c01d847f1f4a0d1c76a804720f211f47ce40478a42224201dc1071e92079c38d86ff0e2e453c38a803b0206382c0838f4901fa3a5c0848f9301ce011c76a81b907da276410583551ed20aec1e98f8b056208dc7cd83791796065c798404782123e4c07e8e970206382c38b914f068a011c25c80d90965011e230804705760afc1cc8f68868b1c5c8a781031c1603f474b81091f263e841b88f9f068a12046448f9d097625f4211804705760afc2de8f690b163e2a1a2cfa106e20d147cf437186e23e9438a90e90a5a410a1a2cfa106e21c6c37f8717229e040c70581071e9203f474b81091f260a6c1a2858d0de20c444be90791f390d167d283451f4e324409a85e30d9a29cc29d8a7886e30dc41d08fa086e304247c980fd1d2e041c7a481031c160d1c76a88db06e10e860838f4903ce039c0848f9301fa3a5c0818e0b068e3b5438d86ff0e2a) (ReplayFast.packedGroup 6 0x2e541c384e1162d024e5a58b950b662eec68b8151107a2b1c8428093217502962fa8bb8812709247408b1681031b441ce8d9b017501ee1cd80c280cb08446004059865a0db2028c5b50b99012e5568a2b142a0944524404987d210f431d854d02822bc42d28011901e02dc6f08010808f38cc1478fd48087007c02187d31451010e18e865504be084c30f8f7306ee17040248047008501265d18da90daa40b445c803f0ea21d0c3a4829d0b6e09ac26382d3067a0cb41d281b9071e0e742b54047808e18240248769137501262b98a9a808f1ffc3b48a1080871a9c507403f94da18245f4403d9bc63c9c1478f2a807718046834027863e0daa011c64b2301006600c804b1f390066011846b007a3b540248e0b007e009c00c8f49008e3e8469784011f4613ac0f08f6900761c5c1fc8081057e3a5c64481d307de01641538c74807700f476a80491c16011c7d08401004600fc23581e11ed200647a4803b0df6159c21084b909763a5c73a81ad039603f463d402380463e8c028804b1f3a012470580191e9200ec23d89d11f49008e7d1802700a24164011803d1daa012470580191e9200ec69780651e520fe40788e971f26010c1f74065808e3e84032802700a2416401a804b1f3a100400c8f490e2a1d540f78f3103ea0694110837c80cb3e8c013803b0125014601384eb1f45012e05280268093009c0d88049007a14aa024c01902f23d22013c04900323d2401380471f423e7c0af8e0b02c63e9423a90430f921c041cc40499f3e012400c8f4902c6009e7cf80191e923c0402580270a6205e47d240279f3e011c7d0840309ba3c0402884591a323e7c0238fa108061374780802700a21164032873f21ea2234254406b87160ae2032cf9f1e0200f476a810f0711014601e8ed5021e1f2482a838880973c047cf80471f4200f476a8e0b007e012c03280512085019670584771f3d012e80a8f00804f00f476a8f01021e011c7d08f9f09ba12e40138f9d09763a5c0258891038d01463e487cd20aa1c7c05f8f5e809700f476a810f008e3e8426e80191e92013c32b827102f206b47988fa503d211b42988c7b02921cda013cf011f4612e47cf80271d2e07c400c8f490096382c0bc8fa50a6200f476a80471f423d7c3a387cd08e6410a025c0471f42012c1a28fa4809700640288f48804f3c047d184b9008e3e847cf84dd00323d2401e8ed51a5e0f7c0e58f3103d2009c7c990971c1600fc078804b1f4a01462468832809711d4298807d02921c52013c05b0f460fba00ccfa303ce011c7d0803d1daa02f47ce804b00320144013846b0926121c7058f9f01de01f48aa8848808713340678b38804f00f476a80bd1f3a012c0238fa100863cc408881af0ad2009c099404380a202f47ce81e7008e3e8401e8ed51a5e010c2c680c11d2e019407780f31c163e4c02787a30f520b8403d4065808601440358f0102ce0192060c4bb034d01962c68019008e3e8426f81e70122382c0328269035a3632035c0510086165c2c68019007a3b5405e8f9d0096011c7d084df03ce024401d810f0f3a059463981ad1d2e14d47cf87ed006a008c0d480b9056a02da021c0510032011c7d080bd1f3a100401e8ed50096137c0f380910076141428684b909d63e7c03580eb226644543df84211122059c021815880f7073c8cd40519f4a02f47ce80471f4200f476a80511e6203040b7807b08f204d2060c0471f42024405e8f9d09be079c00c815d1c1610042358489042e3e7a049c4eb221501ee0fd8d2f0a5a31847cf84eb0fda119c209810d18cd014608881af0ad231ec013c75b0701006601d8019004e382c028804316823e7a028c48909263e7c024c52d1f49009e060803d1daa02f47ce804b008e3e8426f807b00a211ac03e871501263e7c49383c71e0204640248f93004a009c388409388d600f476a803b090e13ac7d29047004a3c0402480e480a302f401e8f9d00a23e7c47087ec80a303040238fa109be249c2e88669041501260238fa103f6086c0cb4019818202f47ce80191c16012423e8134809300f476a80bd1f3a012c0238fa109be11ac03e87150e3643a438087fd1f3e121c7d285930a8100660238fa1017a3e74200801908d612242498f9f042e3e9200cc0511e0204647c980bd1f3a00f476a801902223cc404a81fb0aca3e7c09a846d033900660288f0102323e4c2518f690192030405e8f9d03ce011c7d0803d1daa00ec0248f8b05fa0bfc1168f9b1f4e00643fd84150dfe0254049858d1a5a0832024c0511e0204647c980bd1f3a00f476a809702e63e9c1828f9b03fe15947cf8183009206760b38fa4830700f476a81ad03720b5c74b4173808e3e8426f803d1daa009c20a81fb0b1a3cc40d781ec823300ec17b82f305f23e6c7c58fa7012e1fea028c0bd1f3a00f476a900900f6382c0288e9719ae00f476a810f008e3e8426f846b0912071c7cf407ba0aa1c6c88a875d018200f476a80bd1f3a012c0f3803b00ea01f403d889108d613ac286858d0232083a05ec0bd212e382c23b82b082330f4418488271f2502f60b981831f4a06747988095023207ec05e81671c1502f60238fa109be079c01e8ed50076019401f80ef00fa1c5438d90e90eaa02f437f820d01ca13b42758fa71f3e100c82190770afa1964256411983063e9424681190269)) (q (ReplayFast.packedGroup 6 0x344358079000a003400788b114d61ccc3da8262801f01ac377800d000a361c2ac88a310d60c4c035824f039d003603c800d001e080c104888b00d61bbc7b8400f862201e478d808d0116023c3a9875f03861b4c167400d80f20234045808f061a003402e82cf0da6070c39987b523e10036006824b00f20824592806b0dde0034124824b049a15644378b23119d003603c800d001d017618c87b323e1003e186808b011e0b2c18c87b3001e02ac45f400f80f201ac045808f01d61dfc3998a6b00ba01dc006800e80ef01ac125800e80bb361c445400d8d420c44045808f01d60c643d983db0ef641cc19e81bb0019003e6c38b24800b003c0fb806b0dde01e40468091011e02a4405874b0112001403b857300b901de001808d0122023c48c8975163634244818579056a2512002c07900d61bbc05488090e6a202c3a5800503a6000c046808f015a246458d8077120625141cd83f0815b01e405488090e720224395808d012215cc2b686770c4e20aa054c091011e1884044c97f0b0e258a03cc00510b6161c42b400f801e00142bf885a801f15dc0078a6b0e8215fc46586a10daa189c4bf400f8006003a03bc091011615e4582406b800a033a02ec6270fd500160028985000a161c4b5400d8116023c006400580062e4c002400d8c662352002c0050176003201ac91d001f160448b400d800a003445885811155003600680a50b0223fa006c005001a003c046808f070a1e7c3d787a10e620c643a5805d006a022c04780eb12510176048808f0b220f643108928806b0244047862d0c4619d436a400f800a07f42c0800d811a022c047891d012607a4458400580ba07ec01a835b011602440478ea5000a003475887d906a500360488035011607ec0f981fb0116024401a800506b62084758805d07ca39cc0fe85351d6a19ac0458091001e003406280c70ba2179c74d8343106209ea02ec00503f600d4045809106b60f9473988211d62017427980791d690176048808b03e500d6002803501c613c41e5806b00ed00d600281fb00ba0fac045808f10423a84044843b18e200d2044c08f01160fac1f28e71095e179403cc53503f900d630a8035023a27345d384b080ef07ec1f580051042022c0fd808f1d4e1bac750405d800a064402e83cb00d701e40fd808d011607ba02ecd91000b07ec0e3800500d601dc06b80e3214a102c86881c4800b07ec0e383a3000a07640ed808d011605b473e400583f600141c5820b0799001624a81a103f6071c1d1831b00ee01746a680050166017c099405d8112068415286d100d60c6c03b84c309d202a434280ad044a04240bf843b00ba0e342e18cb71bea33bc77186c30d8223f2035c0770122022c04784d51d4a0d6c157806b212a3ac40f9c6eb1d71071e0fd8091011607cc0e383731d5d071e0f98091011607ec0478ea5055e0d6c0358eb1038e24741d888ec83e71b440f9420b8116023c1b98e9e83fb245c1d688fe83f702d40e381f792e2161c4ab41f383ee071e0f981c718d907de0468091011e24744c7862110161cc43a588411636345c05288ed0d720cb425f41f38afe251203ccd9100f107be73f86eb1d0d07b6377876a83d303ac3bb91671635073e068895e8007073c00181e18a9635fa0e9c4690461000e00180cf90ce023404889850ae6033c39c81d30ad9033e4d38091011e20243104003934e236400183a50122023c067899d12f2202c3a58a99121e0f0447b86af1ab9033e067808d0122023c77c81b1130a25342b887ea819f22ec4d3889d11b218b4045808f0496033c3bb82d0819f02440478c6e800723640e781e1121e1b440018283113a18244ce4003839e000c11180ce83c32a643d08731011e024431089a683a7144c4b541cf839e07342bf8984839f07344c941c78122022c047837f0fb618820b2c1651649071605a84d71a99042608485050c7e135a0dfd1f705e106f601c8335217906e624a80ba83631f2c7f08ef90b4d015629580550f0106be35886b5149506ae232909d0a4d069e3b2909d0e4106762648504805b00b48304197a02640642ed8fb8830718bc6324179861e1de20b9c69f0ee505be2d2881d00232bc41f4843d0c76050400841678faa07742658d1082cb46f4052416386f61d1414a828f1d99057e01e8de7051237920a1c143148d0436096810c82bb408c0d791bc81db27940768dac805b00cc01687e282b312dc2924151864e1df467f40c98dd220f43d786e50ec60ec477683d9062a03220a4c44f2025050e51f8209135904ce36e88251ec504661d7876e822316ec3e3410d854217ea02dc05b0d5103f63eb852481e705f440a40ef869a1a5a075c6331589039602182210faa07742a68331103a1bcc35440cf906e168a064c3271b263bbc83584e703ce032a014c5ad0051030e2af8b308183050c0ed40bf817e18dc128831105a61a84060833d037206fc7a040c18e92421436a87af037a131a05fc2510c6e1a843bd8743063241cc3d9833d098e06ec36a40bd886213f42a4876b0aae439c2cf40b79afa201a049ca57017e02f452b8b95062602fc5a58093049e2ee2052ca57016e02945db40b78186030409d8bbc814b02fc061860b177a029433f80b6817f00ac5de80c3017e04ec5db40c394ae18445d040c18c1e295a05fc60914ad02f65db80b79696) (q (ReplayFast.packedGroup 6 0x24e0068d87012217fc522409180d20ec4047800d01220f5c3d7908519fe04b406f4091811e01dc03481790d5e0ec4193800d0ab21bbc1898315012225546c986510b42080c13c83d90e1e1ec404b876303e20d22048c0690762023c41e8843210a1d4467f83d9037626ca047c06914660c4c006801f1676361c0618b1080d3004c5318013001a007c5f285590dde03440344077801a01dc04785591b0e1bbc00980d100ba18cc55d8acf049e2bea047c01f0c662bfa03bc01f001a01dc377862718a101de03b8625158501de00f800d002601dc5f2855901a201a45314077803e01dc5da801f011e0a6459d81911411023e00f8987001a18bc62585b30c6230446a790cf103d01de03b862f0c4e312203bc00d0ab20344318807714662a5c52a8191136501de006855901a2361c189807703422d9a03bc00d0ab2169202cc7e3006600845788427055e06f41d58158802f0244001400d80b2005c02c800d0b022ca2006c00d00b201dc2c089f680ef01dc104808f0c4a189c3188bb30b020ca41d681910e1e09246128d590bee303a047c6a1041215dc0638ef30f5e098c52a4077841215dc350862f018e182452a4059964a004c006809317ba280402c8b7b00563c5c623405988ae210c68b8c44801b0164054800d15262c940098bdd00ee31043e284e080ef2c9403b8e811e3e092457b88010bfe310a03bc01317ba42143d787c52395003603b80a916d2003400b40698bfe2f8200bc0130675003619386a10d5e15dc009820907623af40068581119a05e420782790e1e04c409787b10f661eb4312862f0b061614034822b04921d8c81383491b2602b4329866d011e005c073828b01ea026c055839b06460bc2055caf91ab22bea054c07700b2004c5888b570c0a2dec52286a104c61ebc2cd8b8080ef016400989e113660c4c4e9855f140d0166015805900ee282435c8373065a0b1203bc059074a281c009864713c227dc35686f5062626ca02cc013005605ac5b486a100ee2f944f18acf00b20e945f186a10026189c32388390d5a2f4a02cc32d00261c2c02c8be3053a2f7c3138647199501de015816b065a01dc6238af70d7202a468a8d8d038902a603b80a918822da41d28c450c5e25bc350864701de1e14190814d1072081c102830b0d5a137c05540ef8c8e308c35686f506261922054c02b02d601dc57b8973188e2da4350832d0da201641d28c450c4e191c0548c43000b02cc00240a98d561fc4324883880ef2da4350802b02d6004c19685770412070c0e381cf074a0ed41d98d150e16062c14e80591306314431386471982070403b85af0b6204c409783150b0602a202cc32d0e160abc68a8d8d0c7a09941cd86d10d7201641b380ef1ab22c0c47781290c69073e10f86272181071e1048577038e0f6c3d7859b15f9071e009805c8387070c57c8609143d070e10485770d420cb40e1862f05ba1e1439583a51a2a1c2c6c6829d0482314435c81c586e60d9a0e1c5770d4231242cd87af04c62a520b5c16b1e2e2cea0b5c0130d423c5c5f2800d188d004e00981cd00560e5c7a6410d82d62a6a009c1cd003e004c050c65b1895004e0e6801f16762e0c504801315fe2a6c151809b0142304431d843d0bee426c4074013839a007c0098c110c6213bc31e8b3b17060c9c1b086e520e62a6c19b82490bfe356414c4013821a073400f8013141e2e0c59d848b18a106865d284f5181d02f605e84e280e31e3484290270f5e01c4376417f8bfa183414c40a591720292063c3ad0f090196032837d03c205fc1be80c700c905fe0bf8bc9038601941be86ef02fe152c0d0868b0d7214945b2812d076233fc84287af07b2080c7b841a1834201920e1c06502fe2c8435b81a18a1e0df2089cc290cda3b22048c69f0daa1d24374883d0f321aac2d483f31b2633fc1d883490f0a3bb4089865f0cba14cc048419197aa115c421417f8bfe1cba032c01f00c905e635084f9000504d635991cb0f2e41d208ac209135504264e78b0d13bd03ae21884d281cb0874028809f8ba6027a067c1f90799032e3b08ee6811f07c4047408b87362014339822708ba0f141c84051819230ec0678c3501ca18f47e5805104b2096c4b0808b050230ba045c0eb181218ac0288249165e1a842ba86e520e6154c740814716e9014607280cf186a258408484430116032c4fe83a30c7a01447e287f90d8a10aa065c0cf186a032c5ec8b2f0d4203ac60480e512c23f1485d906d187630bc31585950a6e0232084c0cf186a3494072408b819e30d40728553011642ea075c0cf0be230d2072c0cb17b22bcc07280c91b0e2dd45468b2f04960ada072c0c9185e2bcc0728b75151a18cc59786a11e3e41cc4068c2681cb2a3420886110269033e3048a8c8197073414c860f1519032600f8298818f1adc2874051885e0142062c0e5017502ce12c88288027004c141400380060322056c0030fbd02ae001841e8153000c87240978006032a048c0030f4d023e0018c72811b08e4411852481171a243664089849605e203cc57f1aa901de623811517c901ae0dc83d480bb371c6b38ace801b18cc104800c806b025c1cf908a801f314c54e826f170900367798f3a800b08e45814003803e0034001887b001a000c461800f11be0014453808b0545003e0358003001a361c01a400d800a) (ReplayFast.packedGroup 6 0x48c04484810026027c214848d01de0094054842b072e04440a78089000e182400f807b002d02a6009809f02460224240814f01de009430d8111009218241cb8016813f01c4091800d0c1202f42be80a88027004c064808d002609da038c4370f6d004e03880130c1217d478b8a4a802701c4009809f086e046c2ff82c682373c5c5c5409f8026027a038c01300e2027e02c8505087a05a2038c013207e123c246843700e217d43048d7f067e001c0f583cd14d20cfc1d8805102360872038cd7f067e001c0f583cd036619a419f8827050a01c455183b1109d01c61d8809e8027004c2468437034e01c40d581b083672f9c2ff8a6683632cfc2ff8a36835718242fa8a3880e32aac3c386a300e2037c09681e10dde06ac0d8878d19fd06c62ff81e1204e255453341ab894e2f9a038c0df025a078430485f500e1069e009843715561e1c35c81a18342292c3048b8a834317fc2fa8a488027004c0f0850f01be1a8c35c812d0342023402c8a4a8343023402c8071947229a467f83b100e101f6235807c810711ac041419388d60e620c8c46b07750626235845080cb11d4032417f88ee01920bcc47b00c905be239806482d711f4032416788f201920b2c47f00c905662b882c8819f0f8c06740ed860e03b201dc03b0431055e1cd845c829f049c06541498ae2157208bc42517862d8a024c049022d05063048122826b04d409140f58d76127a024c00700ca1cec02480f5000e01940a0856302fd050609180f5026b001c0444131807e0ec4521412f9fb215a479e4129834e0192050ce4b09ba391204cc7a500d1005e04c80170141049e2c3800c80c3001c032860707ea048a00fc01f00c1048e00f86bc822f007c2774113803e1952086c01f0565042e00f81928213007c61940f5803e315a077c01f0f9503ae00f896681cf007c2a140e5803e2de206ac01f1759032e00f8b32818b007c5b640c3803e302a05fc01f17a102f600f8aa08167007c4ef40af803e2972056c01f150902ae00f8af48153007c54840a1803e29b204cc01f149d025e00f89fe8127007c61f40918afe0032047c01f1fc101ee2b8800c80f3007c0d84077861e0c4c56a40698eea019202ec42d00b9019e66187e680b708842a687d503ba059c02d405d887e1712002c265065a1b4400240579aca370201fc057007e2f5a02bca61002204ec02c403f8c122982008c01f17b5001e00381ed0021001e0088431179a001a015c3c901ca06642be8386800f004449d85110276001c0158f21007e00345b4825d02460b742d4835100f100fe00686050ade271c13a864901aa1982015c01121aa153c6bf893b0a321a6434a868b000e10c40b6815b02e21b1c3d2849d0dba1b7c723802b079218e4100841a80571eac21384910599009e1f38c65009500461aa801109fa001c0a783c906ee09147f340119c7a10c41aa854909c602f468081270b3a146c02b400788621544291850302822bc43228011005600fc27f84f7000e37c440780670ee2010c1b7802702ae042c01283c2807f15442188645002200ac12f85230d321a54348868b0a06050401f805d04fa0bac0db80eb00ce428c30984b7008639ec85c405d95e204e42298057013100fe015855108621914008803f0dba1dc4555403f8aa22bc42188645092e203a015c03f005610c42a88286805700ac27e8f171ea100fe01584310aa22bc431f880f015e026c72387e30a06148c34c84270c8a004434a86910d1604b413e81b720a6134427b84fd00ba0bec6d487cb141e042437286f7007e41cc3998d8302c901761b783c3022d00462d28010809b0d8c2758802802705fc032400d80d20134009807b123601dc02e8065001a154c7738bcd03ae04fc5e9843d17ba036c0d585390a0a05245f0407b80d201345ef805d011101a60e6801280bb004c09d80131b1e0174026860914c5017602680131b1e2f7a026c04d00ba01943088a3280bb013402e8069166d0176026860914650136009804d001a032c5e6404d8026013402e86ef0312115200bc6a1002d017602e804d0c12004c6c3845480bb01343048a44809b003409f8013179a3b9c2a98077009a2dbc03d88eb027610f40eb80db00ca14145bd8b7f213a14e40a4404d801a004c5c9825d001a04fc0098bcd1dce154c09d843d00ca017402680db0bfa0da202ec3b10d4200340bc826b0c4a044c31882491ab2017477c8c0f026a29f202ec3d115f60174127408d8bfa019203dcb7d00ef004c0068373089101a609d8013803e028454d80130c7a17fc30882991096019202cc61100c9004e57f805900262ed202cc00d01760e5c062800c802731440868b3a801b023c048801f00262e0c4c38a0900d201dc0068c510a9a016462580bf15fe30ac35a807b09de1f8c046812d0b3a33fc5da9085074e0e0c3d781b2811b140c044c60700c901ee632871907710166006801f0122023c0098b8300ee1534034816f09de05e2009c091003e3144048801f00b2312c0348a09011e01dc350801309de1b5422b8bb510561cac81387431822261c006807b15fe022454d407b8a9a0234059807b05310166048801f0cb5004e00f80911536261c00680130a9a1f8c1978093176a05bc02c80428127007c0488a09011e01a40c881e510760a6415e8c4a812300346c380910ab21bbc04980d116fd)))) (q (q (ReplayFast.packedGroup 6 0xc5c35a862700e605444d540278536009a059c00506e60122013c0050a9e002403a8049093a126c1b9806100c6147c2148027050a1ee42228dbb1f761bac7d64027800a153c3fa813b000e1adc3f286130dba1b7c1808139027e017403c85cf004d0106020822b108e09540c1825680c70014031813b001a037c2c380b70c1202ca05bc57f185902ce2bf8a8880c7012405d806301663b6c0308d7d0fa1018e0248ee500c605bc05b40b3809202cc05dcee102d6059c6e180b782fa3ba2059c7f30cde3baa043c13b0009012600280b3000a021c7908048816b01f4642819280930014043814b000a01840438687023202d46308c6b1e1a006405b8fd10c9a31c47fd83cd0baa1e0c02440b7800a021c3378ffb0ab611147fc8ff30bae010a05ac00500c2021c2ad8f21028e02d4124811918d6006405b8fd1052219bc7fd84451fe6175c51c8a691852292a05bc00500c2021c790855b028e02d463580190d9a1a3418e864d05aa31c47fd8395079617542ec8fe6816b0014059c0870ab61b3c36e86cd0d12051c5cf8ff91e4235a47c085c9034202cc146807a8167018416385bf0bea28e45348a9f0b1e000a043c0050aa600148248ff9016a021c0598e2e810f021c0808d0f1fa219bc7fd4087816a1c2404340b59fe605bc7fc40b382f242747f740af866a0abc38540ad8aa60012055c54b0009027e5e68004812f427425e4093815a0b8a03ccb69012600142a586ef01a201e2049c00501222c943778ff1011f01fc002816d173d01fe06f800480f70a1400c4079811a016451c40718b0e15fc4fc4061839a0012005c005001623ba02dcf110a5e3ff2026c0510bfe2a22024c0510b022e1a021c53100a100fe4db8a67153a292475e8a36807705c40944031800a1b1c35b8128800b010c01d80af000a049c03d80c2800b00fc01d80050062049c06a4031807e023c0a786a10dd220f4018863d075a20bc6ac807e807f02d4006805b008600fc038804d0751010e0038031011a158c064403f8b0e02aa018c00d0b0e00fc021803101de003409a8123018602ac06a80cb0ae2018445c403f829e01e4077800d007e00ec00280b5001a161c0244079874600ec002814f001a04d403c80718ae201c203cc0ef001a02d4091869f00f2024a024c3ad01a900fe01d80050092048c34f86e9007e20f404b809f0127161c06a403f8076161c01f404d8c8e024a021c03b0086001409a804902461a7c085882b204e02d40a78097009a048c34f84570da9027e36a874b0dca41cc0ae8784812f00ec002809701661ab41d6809e816b00ec057c127007d01560df8054808700ec02140ad8aa2146416f84530cf102a628c8522813f2d8c049407f819204346494079875a1b5406387490e960b02026c609015d00b630180cd047a101a014c04d0a0900462c38050800b0014091809301de004419686470b561a7c014804907360aec1bc814f0dce20ac37486e50656054c39890270f5e41cc14e81170e1619f435683a5066e00fc075814d07b208b426f83150059004600280ef002100160a780290d4201241cd809300f20044374882b065a001441e872b0ce2032203cc627012500460a7802900921a84374883d0126004400640639b8605fc772405d8be603ec01c40118022161c03f40118b0e004202dc6a100b900c602d803080c3094402ec5870195016e014805a806300a405d402d83ce15ea014c093024e00a41d2800d02b20184061402980f200340cf818b005a0e5c018802902460174289862f0126018c196870b053a02a40a480c280c700b41cb800d00ba144c04986470052048c01f85150a2e1a0c33d80e5076218242fa83cf0242053c031825318510176016839700f200340c580310052048c1ce80ad071e42c434c8325065a1a9402e80930d3e16ac3b387e9107e40a404f405d816a0ad402e88e8815b00b41cb8079001a067c0c580310052048c14e809301de16ac0548e8d10121ce4814807081530abc31f80b5032a017426c409f8c8e02fc6c980c480ff345c0724079805a0b6434c802d072e00c41ce8395055e030405882de805b00342bf80bd028200a6006803b01263be403c839d0052191c0a7863d005a15c425086a11fea20ac839872b0c3a40bc340829d066e0924203402d817e00b42af8005018900a6006814f01263be403c80c9021a01c40148571158101c62c380c2807700341cb8108805b02fc18980ac80173c5c0128071085e110c21b802d0d6e0d3c0058ae31001002e2d9802520b212ac20c834f14b6002c01d40718a3e147406d402d8d6e34842d9869306721b6436e87610d35005e00980170d6e143c0388017003e3b9c00980170d6e1a5483c844c803f005c00986b7005a120400f86950899007e0168013002e007c2468481085201fc06886d70d6e00940a3861b0b721a4c84c803b0486091a016d079002e004c35b90970a1e027c00680a9005a07343c440a9a0720aaa016c01f002e004c35b90970a1e00942a98147005a1a4c30b815507ba147c0c0409f802e004c35b850f0a0a067430b801f034a00cc08e855301f9007e00b80130d6e143c21c843f0a09005e00b84390886187a00bc09f072e004c00b85b3085e10dc04f8025003e0ddc07a8280803f005c21b843d016e425c217809f004a15341408fc502263f4c0b28e20802f) (ReplayFast.packedGroup 6 0x291c02e8a7f0ae2000a020c0891d81002600380ad001100660568018806b0e6c06a402d8dbe1b748288ae3027500660638053003214b4016809d018a012427580a88033010405b802d018a012400c8051027200d47e782850346198c64480231fa900d606285d700f500b602f801981a6006408d804f019623f200cc019005a013c06880c51912198c0674019805a0064630807107362bac1c88333012500b600c8c61009e044406f812500ea00d41ca4019809e006408880df00ea0e6c016818d0186061c1ba8185018e01840e481d1026e04f417682e7037a18f43b74019803203143314019818a00640548019009e03640718043022e016a021c4eb01e9006602780d1003203140218085008d016e03988fc808f016c3758046810b03440628085009e046c09080c106ea022a02dc02300b604c2060c11b020a23f2045c70b0d1a0102042c01900861c4407840439e1240947f280431fd1013e077808500e2030436e86df05e203dc0278007022e02e2042c071000e030436f8d0300e2021404582370125022e06086df0dba045c1ae407180e2035c063808a81af01dc0604071818a031c03840cf8046033a068c0d101a702dc02040d1818a0a12067c11f1fd5030e0fc81ff030d01de0908076813b3f3c02480c50cd219bc7fb408b813a022a03cca7f062601e204ec09d19ae014c06180d301a2033a069c4ab09f5034666b834700923f34081852d0a1a04e427488e4819f0274061805302ce3fb2061c2c30013034c00487e2813b0314038c04900a640440098070811714140244053818a014a03bc1010946335c09a405380a6044c02440538116014406180cf00a620443894053811601440678ca901863f4c03b8053013a0302067cfd301860a4400c40c38b022a7a045c6630c963ff2040c0bd0b4101c60388e2d02f23fb2038c34700ca38aa034c07501be04441cf80cf02320fec04540639c723ffc032900680130034031812d00d2040c004406380d2018c08180f70a4a035c0ea84b70e7a0394038402f806e00bc01080af010206e4068864080d3030c01b8069002e04a2068c50101c9030e059802f0066008428380d9006e416433385e880c700dc06c9059020e03fc06c8667006600bc01081290a0e034201fc0bd1089002e3a78141004d0026024800900c605c40ba816d01ca00c4005800900b1002e004804900361b74031804b027e00ec044800b007d003e06188828013018c02481710012018c00781491bb5003e004800f00c6048c0418e4f028e37dc29785931511048e05e819a801f002403181230106050c007814701c9003e0a48ddb028e003c6fb414982b60122007c0831c9e384c024800f001a0044297859304de012c5b8400f9c260854043804901920a3436e86df001e3812054c2670f7202a20a3c16d0091050e03181710091048e024806302e2018c00480872126381409182971c4d048e04380492126012c142905101921b7436f805f02460bba030c0610cc905060308ad0807f018401f413180c204c209dc061080d019e030806680ef018403b400597260012015c06100550206040800481170184045413980c2120a099c061026504d6030882c803b0014030801c82470184119412180c235f208fc0611a4d046e0308c70823301840ab41178892001208ac0610c05044e0308826822301846dd410d80c20e1a085c0610331042603087c281fb01843ca40fb80c2201207ac34b000903c603085d881df018425240eb8a1e0012072d0570009037e0308abc81b71d8400240d580c232e2068cd79000903366cd8004819701844e640c98c260012063d0630009031682480048187155400240c18d9e001205fc6c7000902f6377800481771b0c00240b78d720012059c6b70009020e2a7800480f301845e7407580c20f22039c061044d01b603083cc80bf018418e405d80c22992020c6cd0009006e3628004801f0014509876f198608ec0ba849d0dc61b0c00d400980c20014007800900ea018c024855b093a126c02f840900821b7436f86c3063a001c09d813f0272147c84c805c808300140308d7d209900b6030806c801f0184002802d001e002403a806300923e6401282930166156c0ad816d093a126c783840d00be10241df8fdb1b760f2482683350d86017c09c851f07ba1ee2016c063001e0104059802c80970dcc002402d800a01840048075050a09fc35b8033047e421c2ad86dd0dbe0c74016849c8083002403a80b3050a001403087e50d6e00946ad8049210e1b7436f86c5093a126c7f1805f0812178408f8039046a08fc01687591efa0e4c4e4874f0096163c776402780c20c7412f8f7c801f0014013828f01e2018c024854f001e020c0b6871b0e0201047c38f450b260642020c005004e0a3c024813b00c60dcc09f854f02da415c00385cf01e2020c38a90f90e2e1be4030828f007e01e41288040801f001409d804900c6097c15d8a13046e08a4124854f000e009c14782f501e2020c1b9816d027e1c5438e90570b9e1db487c878b04e6432418b85d1060201cc2fa800e80e705cc0398f531dde0452039c6bf00e617d44db4027800a018407880630092153c09d80271426424c12f8229046e34e47dc82bb1f220bcc14d808306e605b409f87150e361c7482b8f4f0eda1c043c5829f02860aa435f81910326)) (q (ReplayFast.packedGroup 5 0x14ac24e811303be06fa004c0050dbe009436e801b0006045400485b9001e00b426d844a8013002436e86df0006045400d8129003201dc66b8054801f1b7436f800500060454012801b0b7200b42f740098dba1b7c0028003022a02f400d804702261414014800f15e2002401681bf0a1a132c27685ed013100560598013815a02fa007c0ad0fc500060058437085210e400f85250a36001401e800300ce00e401d800f053a08dc157823d0196004c00a8001031e047c0118fdc802b0144078884f00462a8c55481af079d000600e801f0a4a000c21c851b085210dc0338039001e08f411b8007002a000200ec01f0a4a000c21c851b085210dc0338039001e00ec00282af047a010c006800b090201fc0154015819600f413883650dfa063c2fa82c68003007c29280030872146c214843700ce00e4007803b055e032c11e8237000e003425a82290576010c01e800b0002099c06d807f0dbe04cc07d400181da0054000807d0e2e453c2b3801d1d76161c05a401d81da028c0d681a9003a161c027401d82c6029c00e401581da028402b804b002a06b40da81a91bde00740114015808a028c3c78725002a043c896917d1bba37346ef8dd703120384156404b9b622144011400f803e1494345804b001e1b7405f404f8bea2a2a025c03b003e14940018043000a1a64006800b0902036c03f86df005a0424015400f8852001c00f800d0a4a1a2c0018439086e00f400286990d221074005804f009612d43de80670016033414282e905da01a407c806b0492026c138800e809f0484181404b8dbe02fa01dc00b0cc5006601d8018809305ec00c404781e60062021c161003101060b88018807b05dc00c40258176006200dc01b0031007e0b68018803b00f414a815e801700640bd800a802707e4036400b800a02cc05f8003005a0064005816d0a561494381801d000e0d92005c0cb016602fc0018005005a00640b68003016602fc36f86dd022a058400581cb016204ac166400f801e15bc009801f0afa042a00fc84f02e61302009c0fd109e15f453d400f821a003c097857100f1003e0528b24801702cc05f86df00061b7408a800505da41442dc82cc800b012c00c4003803202b400180870016001403f80eb001e1a2c00f85228017000c043825f000e0244056805f02821d3c7bf8191004a1c04049871b0042004c0138dfd00162ce41a08e911eee03a4911400b8006021c048800a804f006405684851025004e00180910282021c3a78027003202b407980170931000e0068019015a000c03f80eb02da1a2c05980e50026148a001c0190096024459280410be22b943508059011a) (q (ReplayFast.packedGroup 4 0x2405f868d016e001c00081eb001f00d4001400d800a020c2918429001202fc05b85250a52001c043800b0002025408e803903d6142c0d280df005d002e0028049003e1492002c0090d16004a000c0050122000408680170002023c086400180ea049c00080190022002c055879b012e003400580ab001d003600f800d0a56149481c801d004200f400d4021a00a15a479f401d83ea1ca200dc0e70fc22adc00d80651e26411c76f401b9ba6411c6de40198022005e05580808023049c0048015009900060938009010e03240288011000200fc2fa8c2c8003020c00040118106002405f868b002e148a007c097007a018a004c0030012006c00780018002007c295400f8012003c00380bd003600640088ca101de126a008c01900121b7436f811501260084002802d001e001c05e801b037e431405c850b093600340378663003a02f4011801b0022164c0cb40238b0e013200ec66308c5006600486dd0dbe045404980370042001c002801b01b2038c0888121015e06fc1ab81450171003e0048007000a1b7c36e801b003202a406e80d901c6044409084eb08b61fd40018093004e00cc0df80af001e286c30a80010289006636f86dd0032045400140198006002422f8005004a006c2dc802d0cce17aa007c009000e1b7c36e801b013e) (ReplayFast.packedGroup 2 0x480150002002c00b4001800a000405680410a4900060038001001202b40018031056a1412003c0050002002404180bf0a4614a429280b70852001c0068302800f001404185230852002405f80b70a4a14a40008007001b0374071811100d6078c0418009017e02dc071868d001e0002003c00d0106)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35185 : (runProg 6 (evenMask 217) (s35185,get4 s35185 0) p35185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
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
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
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
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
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
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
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
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h47 h52 h56 h63 h64 h76 h84 h87 h90 h106 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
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
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35185 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3801,Z7778,(R u1 Z4 1)⟩,⟨(R Z754 u111 111),(R Z5029 u109 109),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u1 Z1666 1),(R Z5685 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2675 52),Z6797,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R Z165 u12 12),(R Z4144 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5142 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1845,Z5996,Z1845,Z1845⟩,⟨(R u57 Z2946 57),Z6925,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4388 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),Z5292,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,Z6300,Z2071,Z2071⟩,⟨Z3322,(R Z7217 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4636 u109 109) u117 117),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5484 u109 109) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u63 (R u47 Z2407 47) 63),Z6632,(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨Z3534,(R (R Z7526 u28 28) u40 40),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z797 76),(R Z5066 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1734 u42 42),(R Z5748 u117 117),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2743 u61 61),(R Z6829 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z267,(R Z4191 u90 90),Z267,Z267⟩,⟨Z1032,(R Z5176 u84 84),Z1032,Z1032⟩,⟨Z1879,Z6068,Z1879,Z1879⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6973,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4448,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5358 u90 90),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u106 Z2177 106),Z6372,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3372,Z7298,Z3372,Z3372⟩⟩,⟨⟨Z631,(R Z4696 u117 117),Z631,Z631⟩,⟨(R u126 Z1542 126),Z5525,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2503 u110 110) u111 111),Z6719,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3594,(R Z7591 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z853 65),(R Z5090 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1757,(R Z5817 u109 109),Z1757,Z1757⟩,⟨(R (R Z2821 u117 117) u120 120),Z6859,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4256 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1080,Z5217,Z1080,Z1080⟩,⟨(R Z1950 u40 40),Z6148,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z3103,Z7056,Z3103,Z3103⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z4508,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1355,(R Z5406 u90 90),Z1355,Z1355⟩,⟨(R (R Z2264 u12 12) u42 42),Z6452,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3425,(R Z7378 u40 40),Z3425,Z3425⟩⟩,⟨⟨(R Z675 u30 30),Z4930,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1580,Z5575,Z1580,Z1580⟩,⟨(R u52 Z2576 52),Z6741,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3641,Z7636,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4104,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z913 u84 84),(R (R Z5118 u84 84) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1813 u107 107),Z5886,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6892,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4320,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1116,(R Z5254 u117 117),Z1116,Z1116⟩,⟨(R u7 Z1993 7),Z6232,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3208 126),(R Z7147 u40 40),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4604 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1386,(R Z5445 u107 107),Z1386,Z1386⟩,⟨(R u47 Z2299 47),Z6532,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3489,(R Z7469 u40 40),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z707 7),(R Z4983 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1638,(R Z5627 u109 109),Z1638,Z1638⟩,⟨Z2655,Z6764,Z2655,Z2655⟩,⟨Z3725,Z7714,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3808,(R Z7798 u40 40),(R u1 Z10 1)⟩,⟨Z774,(R Z5034 u109 109),Z774,Z774⟩,⟨(R u65 Z1689 65),(R Z5720 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 (R u52 Z2679 52) 56),Z6807,(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩⟩,⟨⟨Z194,(R Z4162 u84 84),Z194,Z194⟩,⟨Z971,(R (R Z5158 u84 84) u107 107),Z971,Z971⟩,⟨Z1851,(R Z6012 u40 40),Z1851,Z1851⟩,⟨(R u121 Z2955 121),Z6934,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4404,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1187,Z5301,Z1187,Z1187⟩,⟨(R Z2079 u120 120),Z6316,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3326,(R Z7248 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z598 76),Z4652,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1476,Z5492,Z1476,Z1476⟩,⟨(R u63 (R u47 Z2418 47) 63),(R Z6656 u40 40),(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,⟨Z3548,Z7567,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z811,(R Z5071 u84 84),Z811,Z811⟩,⟨(R u106 Z1740 106),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u62 Z2777 62),Z6835,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z271,Z4204,Z271,Z271⟩,⟨Z1046,(R (R Z5183 u84 84) u117 117),Z1046,Z1046⟩,⟨Z1894,(R Z6084 u40 40),Z1894,Z1894⟩,⟨(R u57 Z3022 57),Z6983,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4455 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6400,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3382,Z7308,Z3382,Z3382⟩⟩,⟨⟨(R Z650 u109 109),(R Z4716 u117 117),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1555,(R Z5552 u107 107),Z1555,Z1555⟩,⟨(R u57 Z2509 57),Z6724,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,Z7598,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4052 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z864,(R Z5096 u84 84),Z864,Z864⟩,⟨Z1767,(R (R Z5824 u109 109) u117 117),Z1767,Z1767⟩,⟨(R u56 Z2828 56),Z6868,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4278 u90 90) u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1088,Z5229,Z1088,Z1088⟩,⟨Z1962,Z6176,Z1962,Z1962⟩,⟨(R (R Z3119 u116 116) u122 122),Z7073,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R Z515 u12 12),Z4528,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1364 u28 28),(R Z5423 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u106 Z2279 106),Z6468,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3441,(R Z7413 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z679,(R Z4945 u90 90),Z679,Z679⟩,⟨(R (R Z1601 u87 87) u127 127),Z5593,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6748,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3647,Z7659,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4116,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z917,(R Z5122 u84 84),Z917,Z917⟩,⟨(R Z1817 u107 107),Z5950,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6896 u40 40),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4336 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1124,Z5263,Z1124,Z1124⟩,⟨(R u71 Z2007 71),Z6245,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 (R u47 Z3230 47) 63),(R Z7163 u40 40),(R u63 (R u47 Z3230 47) 63),(R u63 (R u47 Z3230 47) 63)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4614 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1391,Z5457,Z1391,Z1391⟩,⟨(R u47 Z2310 47),(R (R Z6549 u28 28) u40 40),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3503,(R Z7491 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z716 7),(R Z4993 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1646,Z5641,Z1646,Z1646⟩,⟨(R Z2660 u116 116),Z6770,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3737,(R Z7737 u28 28),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3829,Z7822,(R u1 Z14 1)⟩,⟨(R u76 Z785 76),Z5045,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1698 65),(R Z5730 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 (R u52 Z2685 52) 56),Z6812,(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4168 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u52 Z977 52),(R (R Z5163 u84 84) u107 107),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1859,Z6036,Z1859,Z1859⟩,⟨(R u121 Z2959 121),Z6948,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4416,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u56 Z1197 56),(R (R Z5319 u90 90) u109 109),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2083,(R Z6332 u40 40),Z2083,Z2083⟩,⟨Z3335,(R Z7256 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z606,(R Z4660 u117 117),Z606,Z606⟩,⟨Z1496,(R Z5512 u107 107),Z1496,Z1496⟩,⟨(R u47 Z2458 47),(R Z6688 u40 40),(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3566,(R Z7573 u40 40),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z828 1),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u106 Z1749 106),(R (R Z5798 u107 107) u117 117),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6844 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z290,Z4227,Z290,Z290⟩,⟨(R Z1070 u87 87),(R Z5196 u90 90),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z1920 u117 117),Z6112,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3032 57),Z7003,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z457,Z4470,Z457,Z457⟩,⟨(R u121 Z1277 121),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,Z6416,Z2198,Z2198⟩,⟨Z3388,(R Z7322 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z654,(R Z4910 u84 84),Z654,Z654⟩,⟨(R u63 Z1560 63),(R Z5561 u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2525 57),Z6730,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3616,Z7612,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4076,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z882,(R Z5102 u84 84),Z882,Z882⟩,⟨Z1787,(R (R Z5833 u109 109) u117 117),Z1787,Z1787⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6884,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4292 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1101 u30 30),Z5240,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1971 u110 110),Z6192,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7095,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4590 u107 107) u109 109),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1372,Z5429,Z1372,Z1372⟩,⟨(R u106 (R u76 Z2283 76) 106),(R Z6496 u28 28),(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3447,Z7427,Z3447,Z3447⟩⟩,⟨⟨Z689,Z4953,Z689,Z689⟩,⟨Z1606,Z5606,Z1606,Z1606⟩,⟨Z2613,(R Z6754 u28 28),Z2613,Z2613⟩,⟨Z3663,(R (R Z7692 u28 28) u40 40),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4128 u84 84) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z928,(R (R Z5130 u84 84) u109 109),Z928,Z928⟩,⟨Z1822,Z5968,Z1822,Z1822⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),Z6905,(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4352,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1128,(R Z5278 u107 107),Z1128,Z1128⟩,⟨(R u71 Z2019 71),Z6260,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3303 126),Z7175,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4623 u109 109),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1427,(R Z5474 u107 107),Z1427,Z1427⟩,⟨(R u62 Z2356 62),Z6572,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3521,Z7503,Z3521,Z3521⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),Z5005,(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨Z1653,Z5656,Z1653,Z1653⟩,⟨(R Z2664 u116 116),Z6780,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3752,(R Z7744 u28 28),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R Z7845 u40 40),(R u1 Z18 1)⟩,⟨(R u76 Z791 76),(R Z5060 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1704 65),Z5736,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,Z6818,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4176 u84 84) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u52 Z986 52),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R Z1868 u116 116),Z6052,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2963 121),Z6964,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4439 u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1222,(R Z5346 u90 90),Z1222,Z1222⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6356,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3353,Z7274,Z3353,Z3353⟩⟩,⟨⟨Z621,(R Z4680 u117 117),Z621,Z621⟩,⟨(R u126 Z1530 126),(R Z5517 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2498,Z6715,Z2498,Z2498⟩,⟨Z3574,(R Z7583 u40 40),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z845 65),(R (R Z5083 u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1753 106),(R Z5805 u107 107),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u62 Z2792 62),(R Z6851 u40 40),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z295,(R Z4240 u117 117),Z295,Z295⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5206 u90 90),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z1924,Z6128,Z1924,Z1924⟩,⟨(R u121 Z3048 121),Z7026,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z4494,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5393 u90 90) u109 109) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2247,(R Z6429 u40 40),Z2247,Z2247⟩,⟨Z3413,Z7332,Z3413,Z3413⟩⟩,⟨⟨Z663,(R Z4916 u84 84),Z663,Z663⟩,⟨Z1565,Z5567,Z1565,Z1565⟩,⟨(R u121 Z2547 121),Z6737,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,(R Z7623 u40 40),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4088 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z897,(R Z5110 u84 84),Z897,Z897⟩,⟨Z1791,Z5855,Z1791,Z1791⟩,⟨Z2838,Z6888,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z322 71),(R Z4307 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1108,Z5245,Z1108,Z1108⟩,⟨(R Z1976 u110 110),Z6208,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 Z3197 126),Z7101,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4596 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1377,Z5436,Z1377,Z1377⟩,⟨(R u76 Z2287 76),Z6512,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3469,(R Z7445 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z702 u110 110),Z4968,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5620 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2629,Z6758,Z2629,Z2629⟩,⟨Z3670,Z7699,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z160,(R Z4138 u84 84),Z160,Z160⟩,⟨Z942,(R Z5136 u84 84),Z942,Z942⟩,⟨(R u52 Z1832 52),Z5980,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u57 Z2939 57),Z6920,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4364,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),(R Z5286 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2058,(R Z6276 u40 40),Z2058,Z2058⟩,⟨Z3318,Z7195,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z590 76),(R Z4631 u109 109),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1447,(R Z5479 u107 107),Z1447,Z1447⟩,⟨(R u62 Z2368 62),Z6588,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3528,Z7515,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z739 71),(R Z5022 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1657,(R Z5675 u107 107),Z1657,Z1657⟩,⟨(R u52 Z2670 52),Z6793,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3762,(R (R Z7759 u28 28) u40 40),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,Z7781,(R u1 Z5 1)⟩,⟨Z758,(R Z5030 u109 109),Z758,Z758⟩,⟨(R u1 Z1672 1),Z5696,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2676 52),Z6799,(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨(R Z166 u12 12),(R (R Z4154 u84 84) u107 107),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z967 u84 84),(R Z5143 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1846,Z6001,Z1846,Z1846⟩,⟨(R u57 Z2947 57),Z6926,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4391 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1148 7),(R Z5294 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2074,Z6304,Z2074,Z2074⟩,⟨Z3323,Z7218,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z595 76),(R Z4641 u109 109),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5486 u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u63 (R u47 Z2409 47) 63),(R Z6636 u40 40),(R u63 (R u47 Z2409 47) 63),(R u63 (R u47 Z2409 47) 63)⟩,⟨Z3545,(R Z7527 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z800,(R Z5067 u84 84),Z800,Z800⟩,⟨Z1735,(R (R Z5789 u107 107) u109 109),Z1735,Z1735⟩,⟨(R Z2744 u61 61),Z6830,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z268,Z4195,Z268,Z268⟩,⟨Z1038,(R Z5178 u84 84),Z1038,Z1038⟩,⟨Z1885,Z6072,Z1885,Z1885⟩,⟨Z3018,Z6975,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),Z4450,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5359 u90 90) u117 117),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6376,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3373,Z7300,Z3373,Z3373⟩⟩,⟨⟨Z646,Z4702,Z646,Z646⟩,⟨(R u126 Z1546 126),(R Z5528 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2504 u110 110) u111 111),Z6720,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3596,(R (R Z7592 u28 28) u40 40),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),(R (R Z5093 u84 84) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1758 106),(R Z5818 u109 109),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2825,Z6863,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z306 7),(R Z4263 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1082,Z5222,Z1082,Z1082⟩,⟨Z1951,(R Z6152 u40 40),Z1951,Z1951⟩,⟨Z3104,Z7059,Z3104,Z3104⟩⟩,⟨⟨(R u106 Z484 106),(R Z4518 u107 107),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1358,(R (R Z5413 u90 90) u117 117),Z1358,Z1358⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z6456 u28 28),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3427,Z7404,Z3427,Z3427⟩⟩,⟨⟨(R Z676 u30 30),(R Z4940 u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1585,(R Z5577 u117 117),Z1585,Z1585⟩,⟨Z2585,(R Z6743 u40 40),Z2585,Z2585⟩,⟨Z3642,Z7637,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,(R Z4108 u117 117),Z88,Z88⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5119 u84 84) u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1814,Z5910,Z1814,Z1814⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6893,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4322,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1118,Z5256,Z1118,Z1118⟩,⟨(R u47 (R u7 Z1995 7) 47),Z6236,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z7148,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4607 u107 107) u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1388,Z5447,Z1388,Z1388⟩,⟨Z2304,(R Z6536 u28 28),Z2304,Z2304⟩,⟨Z3498,(R Z7479 u40 40),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z710 7),Z4984,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1640,(R (R Z5628 u109 109) u117 117),Z1640,Z1640⟩,⟨Z2656,Z6765,Z2656,Z2656⟩,⟨Z3729,(R Z7723 u40 40),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3809,Z7799,(R u1 Z11 1)⟩,⟨(R Z779 u12 12),Z5036,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1692 65),(R Z5723 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2681 52),(R Z6808 u28 28),(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4163 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z973,(R (R Z5159 u84 84) u107 107),Z973,Z973⟩,⟨Z1853,Z6028,Z1853,Z1853⟩,⟨(R u121 Z2956 121),Z6937,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z386,(R Z4408 u117 117),Z386,Z386⟩,⟨(R u56 Z1191 56),(R Z5303 u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2080 u120 120),Z6320,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3328,(R Z7250 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z599,Z4654,Z599,Z599⟩,⟨Z1487,Z5494,Z1487,Z1487⟩,⟨(R u47 Z2423 47),Z6660,(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3550,(R Z7568 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z814 1),(R (R Z5073 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1741,(R (R Z5794 u107 107) u109 109),Z1741,Z1741⟩,⟨(R u62 Z2780 62),(R Z6840 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z287,(R Z4219 u107 107),Z287,Z287⟩,⟨Z1047,(R Z5185 u84 84),Z1047,Z1047⟩,⟨Z1895,Z6100,Z1895,Z1895⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6987 u40 40),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z436,(R Z4456 u117 117),Z436,Z436⟩,⟨(R u57 Z1248 57),(R (R Z5383 u90 90) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6404,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3384,Z7309,Z3384,Z3384⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4905 u84 84) u90 90),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1556,(R (R Z5555 u107 107) u117 117),Z1556,Z1556⟩,⟨(R u57 Z2512 57),Z6725,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,Z7599,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4060 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z875,(R Z5097 u84 84),Z875,Z875⟩,⟨Z1770,(R Z5826 u109 109),Z1770,Z1770⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6869 u40 40),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4283 u90 90) u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1097 u30 30),(R Z5231 u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1963,Z6180,Z1963,Z1963⟩,⟨(R Z3120 u122 122),(R Z7077 u40 40),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z518 u12 12),Z4546,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1368,Z5424,Z1368,Z1368⟩,⟨(R u106 Z2280 106),Z6472,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3443,Z7416,Z3443,Z3443⟩⟩,⟨⟨Z680,(R Z4946 u90 90),Z680,Z680⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5594 u117 117),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6750,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3649,(R Z7668 u40 40),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4123 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z919,(R (R Z5123 u84 84) u117 117),Z919,Z919⟩,⟨Z1818,Z5956,Z1818,Z1818⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6897,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4340 u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1125,(R Z5264 u117 117),Z1125,Z1125⟩,⟨(R u71 Z2010 71),Z6248,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u63 (R u47 Z3231 47) 63),(R Z7166 u40 40),(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4615 u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1392,Z5459,Z1392,Z1392⟩,⟨Z2313,(R (R Z6552 u28 28) u40 40),Z2313,Z2313⟩,⟨Z3505,Z7494,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z719 7),(R Z4994 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1649,(R Z5648 u117 117),Z1649,Z1649⟩,⟨(R Z2661 u116 116),Z6772,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3738,(R Z7740 u28 28),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R Z7823 u40 40),(R u1 Z15 1)⟩,⟨Z787,(R Z5047 u117 117),Z787,Z787⟩,⟨(R u65 Z1700 65),Z5732,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2686 52),(R Z6813 u40 40),(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4170 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u52 Z980 52),(R (R Z5165 u84 84) u109 109),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1862,Z6040,Z1862,Z1862⟩,⟨(R u121 Z2960 121),Z6950,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4422,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u56 Z1200 56),(R Z5321 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u57 Z2095 57),Z6336,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3341,Z7258,Z3341,Z3341⟩⟩,⟨⟨Z609,Z4667,Z609,Z609⟩,⟨Z1497,(R Z5513 u109 109),Z1497,Z1497⟩,⟨(R u47 Z2461 47),Z6700,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3568,(R Z7578 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z830 1),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1750,(R Z5800 u107 107),Z1750,Z1750⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6847 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z291,Z4228,Z291,Z291⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5201 u90 90),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6116,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z3033 57),Z7008,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4478 u107 107),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u121 Z1279 121),(R (R Z5388 u90 90) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u47 Z2202 47),Z6420,(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨Z3390,Z7323,Z3390,Z3390⟩⟩,⟨⟨Z656,(R (R Z4913 u84 84) u109 109),Z656,Z656⟩,⟨(R u63 Z1562 63),(R (R Z5562 u109 109) u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u121 Z2535 121),Z6731,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3617,(R Z7613 u40 40),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4080,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z884,(R (R Z5106 u84 84) u107 107),Z884,Z884⟩,⟨Z1788,Z5838,Z1788,Z1788⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6885,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4296 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1102 u30 30),Z5241,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1972 u110 110),(R Z6196 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u62 Z3191 62),Z7096,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z531,(R (R Z4592 u107 107) u109 109),Z531,Z531⟩,⟨Z1373,Z5432,Z1373,Z1373⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6500,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3452,(R Z7429 u40 40),Z3452,Z3452⟩⟩,⟨⟨Z692,(R Z4958 u109 109),Z692,Z692⟩,⟨Z1614,(R (R Z5617 u107 107) u109 109),Z1614,Z1614⟩,⟨(R u52 Z2619 52),Z6755,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3665,(R Z7693 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4131 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z938,(R Z5131 u84 84),Z938,Z938⟩,⟨(R u52 Z1826 52),Z5972,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u57 Z2933 57),Z6911,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4356 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),(R Z5280 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),Z6264,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3306 126),(R Z7178 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4624 u109 109),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u76 Z1430 76),(R Z5475 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 Z2358 62),Z6576,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3522,(R Z7512 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),Z5006,(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨Z1654,(R (R Z5672 u107 107) u109 109),Z1654,Z1654⟩,⟨Z2665,Z6782,Z2665,Z2665⟩,⟨Z3754,(R (R Z7749 u28 28) u40 40),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3841,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z794,(R Z5061 u84 84),Z794,Z794⟩,⟨Z1706,(R Z5739 u117 117),Z1706,Z1706⟩,⟨Z2738,Z6820,Z2738,Z2738⟩⟩,⟨⟨Z247,(R Z4182 u84 84),Z247,Z247⟩,⟨(R u52 Z989 52),(R (R Z5170 u84 84) u109 109),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R Z1869 u116 116),Z6056,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6965,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4440 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5348 u90 90) u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6360,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3355,(R Z7283 u40 40),Z3355,Z3355⟩⟩,⟨⟨Z623,Z4686,Z623,Z623⟩,⟨(R u126 Z1535 126),Z5519,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2500,Z6716,Z2500,Z2500⟩,⟨Z3575,(R Z7588 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨(R u65 Z847 65),(R (R Z5086 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1754,(R (R Z5807 u107 107) u117 117),Z1754,Z1754⟩,⟨(R u126 Z2815 126),Z6855,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z296,Z4247,Z296,Z296⟩,⟨Z1076,(R Z5214 u109 109),Z1076,Z1076⟩,⟨Z1931,Z6136,Z1931,Z1931⟩,⟨(R u121 Z3059 121),(R Z7027 u40 40),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u106 Z473 106),Z4496,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1312 u28 28),(R (R Z5395 u90 90) u109 109),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2248,(R Z6432 u40 40),Z2248,Z2248⟩,⟨Z3415,(R Z7333 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z665,(R Z4919 u84 84),Z665,Z665⟩,⟨(R u63 Z1566 63),(R Z5568 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2548 121),(R Z6738 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3632,(R Z7626 u40 40),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4091 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z909,(R (R Z5111 u84 84) u117 117),Z909,Z909⟩,⟨Z1792,(R Z5858 u117 117),Z1792,Z1792⟩,⟨(R u63 Z2840 63),Z6889,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4308 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1110,(R Z5249 u107 107),Z1110,Z1110⟩,⟨Z1977,Z6212,Z1977,Z1977⟩,⟨(R u126 Z3199 126),(R Z7123 u40 40),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4598 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1379,Z5438,Z1379,Z1379⟩,⟨(R u76 Z2288 76),(R Z6513 u40 40),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3470,(R Z7446 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R Z703 u110 110),(R Z4971 u109 109),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5623 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2632,(R Z6759 u40 40),Z2632,Z2632⟩,⟨Z3671,(R Z7700 u40 40),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4139 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z943,(R (R Z5139 u84 84) u107 107),Z943,Z943⟩,⟨Z1833,Z5984,Z1833,Z1833⟩,⟨(R u57 Z2940 57),Z6921,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4372,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),(R Z5287 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2061,Z6280,Z2061,Z2061⟩,⟨Z3319,Z7202,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z591 76),(R Z4632 u109 109),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1458,(R Z5481 u109 109),Z1458,Z1458⟩,⟨(R Z2370 u42 42),Z6600,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3530,Z7516,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z742 71),(R Z5023 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1658,(R (R Z5676 u107 107) u117 117),Z1658,Z1658⟩,⟨(R u56 (R u52 Z2671 52) 56),Z6794,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩,⟨Z3763,(R (R Z7762 u28 28) u40 40),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3805,Z7783,(R u1 Z6 1)⟩,⟨Z761,(R Z5031 u109 109),Z761,Z761⟩,⟨(R u1 Z1677 1),(R (R Z5717 u107 107) u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u56 (R u52 Z2677 52) 56),(R Z6801 u40 40),(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z4156 u84 84) u107 107),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5146 u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1848,Z6004,Z1848,Z1848⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6927 u40 40),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4392 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1149 7),Z5298,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2077 u120 120),Z6308,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3324,(R Z7228 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z596 76),(R Z4643 u109 109),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5488,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u63 (R u47 Z2411 47) 63),Z6640,(R u63 (R u47 Z2411 47) 63),(R u63 (R u47 Z2411 47) 63)⟩,⟨Z3546,(R Z7547 u40 40),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3864,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u76 Z803 76),(R Z5068 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1736 u42 42),(R (R Z5790 u107 107) u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2772,Z6832,Z2772,Z2772⟩⟩,⟨⟨Z269,Z4196,Z269,Z269⟩,⟨Z1041,(R (R Z5179 u84 84) u117 117),Z1041,Z1041⟩,⟨Z1888,Z6076,Z1888,Z1888⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6976,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z427 65),Z4452,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R Z5366 u90 90),Z1235,Z1235⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6380,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3375,(R Z7302 u40 40),Z3375,Z3375⟩⟩,⟨⟨(R Z647 u109 109),Z4704,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1553,(R Z5534 u109 109),Z1553,Z1553⟩,⟨(R Z2506 u110 110),(R Z6721 u28 28),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3609,(R Z7593 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3939 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),(R (R Z5094 u84 84) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1761,(R (R Z5819 u109 109) u117 117),Z1761,Z1761⟩,⟨(R u56 Z2826 56),(R Z6864 u40 40),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4264 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1083,(R Z5227 u109 109),Z1083,Z1083⟩,⟨Z1954,Z6168,Z1954,Z1954⟩,⟨Z3116,(R Z7063 u40 40),Z3116,Z3116⟩⟩,⟨⟨Z493,(R Z4523 u109 109),Z493,Z493⟩,⟨Z1361,Z5420,Z1361,Z1361⟩,⟨(R (R Z2266 u12 12) u42 42),Z6460,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3428,(R Z7406 u40 40),Z3428,Z3428⟩⟩,⟨⟨(R Z677 u30 30),(R Z4941 u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1591,(R Z5582 u117 117),Z1591,Z1591⟩,⟨Z2605,Z6744,Z2605,Z2605⟩,⟨Z3644,(R Z7643 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4114,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z915 u90 90),(R Z5120 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1815 u107 107),Z5918,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6894,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4328,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1119,Z5261,Z1119,Z1119⟩,⟨(R u7 Z1996 7),Z6240,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u47 Z3228 47) 63),(R Z7153 u40 40),(R u63 (R u47 Z3228 47) 63),(R u63 (R u47 Z3228 47) 63)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4608 u107 107) u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1389,Z5449,Z1389,Z1389⟩,⟨(R u47 Z2306 47),(R Z6544 u28 28),(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3500,(R Z7482 u40 40),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z713 7),(R Z4987 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1643,(R Z5630 u109 109),Z1643,Z1643⟩,⟨Z2657,Z6766,Z2657,Z2657⟩,⟨Z3732,(R Z7734 u28 28),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R Z7808 u40 40),(R u1 Z12 1)⟩,⟨(R Z780 u12 12),Z5037,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1694 65),(R Z5725 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 (R u52 Z2683 52) 56),Z6809,(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4164 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u52 Z974 52),(R (R Z5160 u84 84) u107 107),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1855,Z6029,Z1855,Z1855⟩,⟨(R u121 Z2957 121),Z6939,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,Z4414,Z387,Z387⟩,⟨Z1193,Z5305,Z1193,Z1193⟩,⟨(R Z2081 u120 120),Z6324,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3331,(R (R Z7252 u28 28) u40 40),Z3331,Z3331⟩⟩,⟨⟨Z602,Z4656,Z602,Z602⟩,⟨Z1490,(R Z5499 u117 117),Z1490,Z1490⟩,⟨Z2454,Z6672,Z2454,Z2454⟩,⟨Z3563,Z7569,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R (R Z5075 u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1743 106),(R Z5796 u107 107),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u62 Z2781 62),(R Z6841 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z288,(R Z4221 u109 109),Z288,Z288⟩,⟨Z1049,(R Z5193 u90 90),Z1049,Z1049⟩,⟨Z1897,Z6104,Z1897,Z1897⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6991,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z440,Z4462,Z440,Z440⟩,⟨(R u121 Z1274 121),(R (R Z5384 u90 90) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u47 Z2194 47),Z6408,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3385,(R Z7310 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z652,(R Z4906 u84 84),Z652,Z652⟩,⟨(R u63 Z1557 63),(R Z5557 u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u57 Z2518 57),(R Z6726 u40 40),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3614,(R Z7600 u40 40),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4064,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z877,(R (R Z5098 u84 84) u117 117),Z877,Z877⟩,⟨Z1771,(R (R Z5828 u109 109) u117 117),Z1771,Z1771⟩,⟨(R u56 Z2831 56),Z6870,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4284 u90 90) u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1098 u30 30),(R Z5238 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1966,Z6184,Z1966,Z1966⟩,⟨(R (R Z3121 u116 116) u122 122),Z7082,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z519,Z4547,Z519,Z519⟩,⟨Z1369,Z5426,Z1369,Z1369⟩,⟨(R u106 (R u76 Z2281 76) 106),(R Z6476 u40 40),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3445,Z7417,Z3445,Z3445⟩⟩,⟨⟨Z683,(R (R Z4948 u90 90) u117 117),Z683,Z683⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5600 u109 109),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2611 u122 122),Z6751,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3651,(R Z7689 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4124 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z922,(R Z5125 u84 84),Z922,Z922⟩,⟨Z1820,Z5960,Z1820,Z1820⟩,⟨(R u56 Z2882 56),Z6900,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u7 Z337 7),Z4343,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1126,Z5266,Z1126,Z1126⟩,⟨(R u71 Z2013 71),Z6252,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7173,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4616 u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1393,Z5462,Z1393,Z1393⟩,⟨(R Z2320 u61 61),(R Z6556 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3517,Z7500,Z3517,Z3517⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),Z4995,(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨Z1650,(R Z5654 u107 107),Z1650,Z1650⟩,⟨(R Z2662 u116 116),Z6775,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3739,(R Z7741 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R Z7826 u40 40),(R u1 Z16 1)⟩,⟨Z788,(R Z5058 u84 84),Z788,Z788⟩,⟨(R u65 Z1701 65),Z5733,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2726,Z6814,Z2726,Z2726⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4171 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z982,(R (R Z5166 u84 84) u109 109),Z982,Z982⟩,⟨(R Z1865 u116 116),Z6044,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u121 Z2961 121),Z6959,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4434 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u56 Z1202 56),(R (R Z5323 u90 90) u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u57 Z2100 57),Z6348,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3351,Z7261,Z3351,Z3351⟩⟩,⟨⟨Z618,Z4668,Z618,Z618⟩,⟨Z1498,Z5514,Z1498,Z1498⟩,⟨(R (R Z2480 u40 40) u64 64),Z6713,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3570,Z7579,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),(R (R Z5081 u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1751,(R Z5802 u107 107),Z1751,Z1751⟩,⟨(R u62 Z2789 62),Z6849,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z293,Z4232,Z293,Z293⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5202 u90 90),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6120,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z3034 57),Z7016,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z465 u42 42),(R Z4480 u107 107),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u121 Z1280 121),(R (R Z5390 u90 90) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2207 47),Z6424,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3395,Z7325,Z3395,Z3395⟩⟩,⟨⟨Z657,(R Z4914 u84 84),Z657,Z657⟩,⟨(R u63 Z1563 63),(R Z5564 u109 109),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u121 Z2541 121),Z6734,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3618,Z7614,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4086 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z885,(R (R Z5107 u84 84) u109 109),Z885,Z885⟩,⟨Z1789,(R Z5839 u117 117),Z1789,Z1789⟩,⟨(R u63 Z2836 63),Z6886,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4299 u90 90) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1103,Z5242,Z1103,Z1103⟩,⟨(R Z1974 u110 110),Z6200,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z7097 u28 28),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4594 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1374,(R Z5434 u107 107),Z1374,Z1374⟩,⟨Z2285,Z6504,Z2285,Z2285⟩,⟨Z3456,Z7437,Z3456,Z3456⟩⟩,⟨⟨(R Z700 u110 110),Z4959,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5618 u107 107),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u52 Z2620 52),Z6756,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3666,(R Z7696 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z141,(R Z4132 u84 84),Z141,Z141⟩,⟨Z940,(R Z5132 u84 84),Z940,Z940⟩,⟨Z1827,Z5976,Z1827,Z1827⟩,⟨(R u57 Z2935 57),Z6918,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z360 u40 40),Z4362,(R Z360 u40 40),(R Z360 u40 40)⟩,⟨(R u7 Z1135 7),(R Z5283 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2024 u111 111),Z6268,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7179,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4627 u109 109),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u76 Z1439 76),(R Z5476 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2362 62),Z6580,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3524,Z7513,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z733 71),Z5010,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1655,(R Z5673 u107 107),Z1655,Z1655⟩,⟨(R u56 (R u52 Z2667 52) 56),Z6786,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩,⟨Z3756,(R Z7750 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z795 76),(R (R Z5064 u84 84) u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1712,Z5741,Z1712,Z1712⟩,⟨(R Z2740 u61 61),Z6822,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z261,(R Z4183 u84 84),Z261,Z261⟩,⟨Z1023,(R Z5172 u84 84),Z1023,Z1023⟩,⟨(R Z1870 u116 116),Z6060,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6971,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4443,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5352 u90 90),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u106 Z2164 106),(R Z6364 u28 28),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3357,Z7294,Z3357,Z3357⟩⟩,⟨⟨Z625,Z4687,Z625,Z625⟩,⟨(R u126 Z1536 126),(R Z5523 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2501 u110 110) u111 111),Z6717,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3589,(R Z7589 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z849 65),(R Z5088 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1755 106),(R Z5809 u107 107),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u126 Z2816 126),Z6856,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z297,Z4248,Z297,Z297⟩,⟨Z1077,Z5215,Z1077,Z1077⟩,⟨(R Z1948 u40 40),Z6140,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z3071,Z7037,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z477 76),(R Z4498 u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5397 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2250,Z6436,Z2250,Z2250⟩,⟨Z3422,Z7344,Z3422,Z3422⟩⟩,⟨⟨Z667,(R Z4928 u107 107),Z667,Z667⟩,⟨(R u63 Z1568 63),Z5570,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2560,Z6739,Z2560,Z2560⟩,⟨Z3633,Z7629,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4092 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5113 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1794,(R Z5864 u117 117),Z1794,Z1794⟩,⟨(R u63 Z2842 63),Z6890,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z326 71),Z4316,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1114,(R Z5250 u109 109),Z1114,Z1114⟩,⟨(R u7 Z1990 7),(R Z6216 u40 40),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3201 126),(R Z7130 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4600 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1381,(R Z5439 u117 117),Z1381,Z1381⟩,⟨(R u47 Z2296 47),(R Z6516 u40 40),(R u47 Z2296 47),(R u47 Z2296 47)⟩,⟨Z3471,Z7454,Z3471,Z3471⟩⟩,⟨⟨(R Z704 u110 110),(R Z4975 u117 117),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1633,(R Z5625 u109 109),Z1633,Z1633⟩,⟨Z2651,Z6760,Z2651,Z2651⟩,⟨Z3675,Z7704,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4140 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z958,(R (R Z5140 u84 84) u109 109),Z958,Z958⟩,⟨(R u52 Z1834 52),Z5988,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u57 Z2941 57),(R Z6922 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4380,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1143 7),(R (R Z5288 u109 109) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2067,Z6292,Z2067,Z2067⟩,⟨Z3320,Z7204,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4633 u109 109) u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1461,(R Z5482 u109 109),Z1461,Z1461⟩,⟨(R u47 Z2402 47),(R Z6612 u40 40),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3531,(R Z7517 u40 40),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z745 71),(R Z5024 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,(R Z5678 u107 107),Z1659,Z1659⟩,⟨(R u56 (R u52 Z2672 52) 56),Z6795,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩,⟨Z3778,(R Z7765 u28 28),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3806,(R Z7787 u40 40),(R u1 Z7 1)⟩,⟨Z772,(R (R Z5032 u109 109) u117 117),Z772,Z772⟩,⟨(R u1 Z1678 1),(R Z5718 u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u56 (R u52 Z2678 52) 56),Z6806,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4160 u84 84) u109 109),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z969 u87 87),(R (R (R Z5157 u84 84) u107 107) u109 109),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1849,Z6008,Z1849,Z1849⟩,⟨(R u121 Z2954 121),Z6931,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4400,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1182,(R Z5299 u117 117),Z1182,Z1182⟩,⟨Z2078,(R Z6312 u28 28),Z2078,Z2078⟩,⟨Z3325,(R Z7243 u40 40),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z597 76),(R Z4644 u109 109),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5489,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u63 (R u47 Z2413 47) 63),Z6652,(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨Z3547,(R Z7557 u40 40),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z808,(R (R Z5069 u84 84) u117 117),Z808,Z808⟩,⟨Z1739,(R (R Z5791 u107 107) u109 109),Z1739,Z1739⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6834 u40 40),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z270,Z4203,Z270,Z270⟩,⟨Z1044,(R Z5181 u84 84),Z1044,Z1044⟩,⟨Z1893,Z6080,Z1893,Z1893⟩,⟨(R u57 Z3021 57),Z6981,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4453 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R Z5367 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6384 u40 40),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3376,Z7307,Z3376,Z3376⟩⟩,⟨⟨(R Z649 u109 109),(R Z4715 u117 117),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1554,(R (R Z5551 u107 107) u109 109),Z1554,Z1554⟩,⟨Z2507,Z6722,Z2507,Z2507⟩,⟨Z3610,(R Z7596 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3966,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z859,(R Z5095 u84 84),Z859,Z859⟩,⟨Z1765,(R Z5821 u109 109),Z1765,Z1765⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6865,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4266 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1086,Z5228,Z1086,Z1086⟩,⟨Z1957,Z6172,Z1957,Z1957⟩,⟨(R (R Z3118 u116 116) u122 122),Z7070,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4524 u109 109),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1363 u28 28),(R Z5422 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2268 u12 12) u42 42),Z6464,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3430,Z7411,Z3430,Z3430⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4944 u90 90) u109 109),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1600 u87 87),(R Z5589 u107 107),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6747,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3645,(R Z7646 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4115,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5121 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1816 u107 107),(R Z5934 u40 40),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6895,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z334,(R Z4334 u107 107),Z334,Z334⟩,⟨Z1123,Z5262,Z1123,Z1123⟩,⟨(R u47 (R u7 Z1997 7) 47),Z6244,(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R u63 Z3229 63),Z7154,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4613 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1390,(R Z5456 u109 109),Z1390,Z1390⟩,⟨(R u47 Z2308 47),(R Z6548 u28 28),(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3501,Z7490,Z3501,Z3501⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),Z4991,(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨Z1644,Z5638,Z1644,Z1644⟩,⟨Z2658,Z6768,Z2658,Z2658⟩,⟨Z3733,(R (R Z7736 u28 28) u40 40),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3827,Z7819,(R u1 Z13 1)⟩,⟨(R Z783 u12 12),Z5040,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1695 65),(R Z5727 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 (R u52 Z2684 52) 56),Z6811,(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4166 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z976,(R (R (R Z5161 u84 84) u107 107) u117 117),Z976,Z976⟩,⟨Z1857,Z6032,Z1857,Z1857⟩,⟨(R u121 Z2958 121),(R Z6941 u40 40),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4415,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u56 Z1195 56),(R Z5308 u117 117),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2082 u120 120),Z6328,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3333,(R Z7253 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z605,(R Z4659 u117 117),Z605,Z605⟩,⟨Z1495,Z5510,Z1495,Z1495⟩,⟨(R u47 Z2455 47),(R Z6676 u40 40),(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3564,Z7572,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R (R Z5076 u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1746 106),(R Z5797 u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R (R Z6843 u28 28) u40 40),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z289,(R Z4224 u109 109),Z289,Z289⟩,⟨Z1054,(R Z5195 u90 90),Z1054,Z1054⟩,⟨(R Z1919 u109 109),Z6108,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6995 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z446,Z4464,Z446,Z446⟩,⟨(R u121 Z1276 121),(R (R Z5385 u90 90) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u47 Z2196 47),(R Z6412 u28 28),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3386,Z7320,Z3386,Z3386⟩⟩,⟨⟨Z653,(R Z4907 u84 84),Z653,Z653⟩,⟨Z1558,(R Z5559 u109 109),Z1558,Z1558⟩,⟨(R u57 Z2524 57),Z6727,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3615,Z7604,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4074,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z879,(R Z5100 u84 84),Z879,Z879⟩,⟨Z1773,(R Z5830 u109 109),Z1773,Z1773⟩,⟨(R u56 Z2832 56),(R Z6874 u40 40),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4291 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1100 u30 30),(R Z5239 u109 109),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1969,Z6188,Z1969,Z1969⟩,⟨(R (R Z3123 u116 116) u122 122),Z7084,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u76 Z522 76),Z4548,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1370,(R Z5427 u117 117),Z1370,Z1370⟩,⟨(R u106 Z2282 106),Z6492,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3446,(R Z7418 u40 40),Z3446,Z3446⟩⟩,⟨⟨Z686,(R Z4950 u90 90),Z686,Z686⟩,⟨(R (R Z1605 u87 87) u127 127),Z5601,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R (R Z2612 u116 116) u122 122),Z6753,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3661,(R Z7690 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4127 u84 84) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z926,(R (R Z5129 u84 84) u107 107),Z926,Z926⟩,⟨(R u52 Z1821 52),Z5964,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u56 (R u52 Z2885 52) 56),Z6901,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨(R u7 Z339 7),Z4344,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1127,(R (R Z5277 u107 107) u109 109),Z1127,Z1127⟩,⟨(R u71 Z2016 71),(R Z6256 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3302 126),Z7174,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4621 u109 109),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u76 Z1426 76),(R (R Z5473 u107 107) u109 109),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u62 Z2351 62),(R Z6568 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3519,Z7501,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z722 7),(R Z5004 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1652,(R Z5655 u109 109),Z1652,Z1652⟩,⟨(R Z2663 u116 116),Z6778,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3746,(R (R Z7743 u28 28) u40 40),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3835,Z7829,(R u1 Z17 1)⟩,⟨(R u76 Z790 76),(R Z5059 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1703 65),(R Z5734 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2729,Z6817,Z2729,Z2729⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4172 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u52 Z983 52),(R (R Z5167 u84 84) u109 109),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1866,Z6048,Z1866,Z1866⟩,⟨(R u121 Z2962 121),(R Z6961 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4435 u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1203,(R Z5333 u90 90),Z1203,Z1203⟩,⟨(R u57 Z2102 57),Z6352,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3352,(R Z7273 u40 40),Z3352,Z3352⟩⟩,⟨⟨Z620,Z4676,Z620,Z620⟩,⟨Z1499,Z5516,Z1499,Z1499⟩,⟨Z2497,Z6714,Z2497,Z2497⟩,⟨Z3572,Z7581,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R (R Z5082 u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1752 106),(R (R Z5803 u107 107) u117 117),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u62 Z2790 62),Z6850,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z294,Z4236,Z294,Z294⟩,⟨(R Z1074 u117 117),(R (R Z5204 u90 90) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6124,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z3046 121),(R Z7017 u40 40),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4490,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5391 u90 90) u109 109),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2242,Z6428,Z2242,Z2242⟩,⟨Z3412,Z7326,Z3412,Z3412⟩⟩,⟨⟨Z661,(R Z4915 u84 84),Z661,Z661⟩,⟨Z1564,Z5566,Z1564,Z1564⟩,⟨(R u121 Z2542 121),Z6735,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,Z7622,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4087 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z887,(R Z5108 u84 84),Z887,Z887⟩,⟨Z1790,Z5845,Z1790,Z1790⟩,⟨Z2837,Z6887,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z320 71),(R Z4306 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1105,(R Z5243 u117 117),Z1105,Z1105⟩,⟨(R Z1975 u110 110),Z6204,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3195 126),Z7100,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4595 u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1375,(R Z5435 u109 109),Z1375,Z1375⟩,⟨(R u76 Z2286 76),Z6508,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3458,(R Z7439 u40 40),Z3458,Z3458⟩⟩,⟨⟨(R Z701 u110 110),Z4960,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5619 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2623 52),Z6757,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3668,Z7698,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z157,(R Z4136 u84 84),Z157,Z157⟩,⟨Z941,(R Z5133 u84 84),Z941,Z941⟩,⟨(R u52 Z1828 52),Z5977,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u57 Z2936 57),Z6919,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4363,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),(R Z5285 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2057,Z6272,Z2057,Z2057⟩,⟨Z3317,(R Z7192 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z589 76),(R Z4628 u109 109),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5477 u107 107) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2364 62),(R Z6584 u40 40),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3527,Z7514,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5021 u107 107) u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1656,(R Z5674 u107 107),Z1656,Z1656⟩,⟨(R u52 Z2668 52),(R Z6788 u40 40),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3757,(R Z7753 u28 28),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z796 76),(R (R Z5065 u84 84) u109 109),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1724,(R Z5743 u117 117),Z1724,Z1724⟩,⟨(R Z2741 u61 61),Z6828,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z265,(R Z4184 u84 84),Z265,Z265⟩,⟨Z1027,(R Z5173 u84 84),Z1027,Z1027⟩,⟨Z1871,(R Z6064 u28 28),Z1871,Z1871⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6972 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4446,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5354 u90 90) u107 107),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u106 Z2171 106),Z6368,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3359,Z7295,Z3359,Z3359⟩⟩,⟨⟨Z628,Z4688,Z628,Z628⟩,⟨(R u126 Z1541 126),(R Z5524 u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2502 u110 110) u111 111),Z6718,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3591,(R Z7590 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z851 65),(R Z5089 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1756 106),(R (R Z5812 u107 107) u117 117),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u126 Z2818 126),(R Z6858 u40 40),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4255 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1079,Z5216,Z1079,Z1079⟩,⟨Z1949,Z6144,Z1949,Z1949⟩,⟨(R (R Z3094 u28 28) u64 64),Z7055,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z4506,(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1341,(R Z5403 u90 90),Z1341,Z1341⟩,⟨Z2259,Z6448,Z2259,Z2259⟩,⟨Z3424,Z7366,Z3424,Z3424⟩⟩,⟨⟨Z670,(R Z4929 u109 109),Z670,Z670⟩,⟨Z1574,(R Z5573 u117 117),Z1574,Z1574⟩,⟨(R u52 Z2573 52),Z6740,(R u52 Z2573 52),(R u52 Z2573 52)⟩,⟨Z3635,Z7634,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4100,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5115 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1797,Z5874,Z1797,Z1797⟩,⟨(R u63 Z2843 63),(R Z6891 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z327 71),Z4319,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1115,Z5253,Z1115,Z1115⟩,⟨(R u47 (R u7 Z1992 7) 47),Z6220,(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨(R u126 Z3203 126),Z7138,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4603 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1384,Z5441,Z1384,Z1384⟩,⟨(R u47 Z2297 47),Z6520,(R u47 Z2297 47),(R u47 Z2297 47)⟩,⟨Z3472,Z7461,Z3472,Z3472⟩⟩,⟨⟨Z705,Z4977,Z705,Z705⟩,⟨Z1637,(R Z5626 u109 109),Z1637,Z1637⟩,⟨Z2652,Z6763,Z2652,Z2652⟩,⟨Z3677,(R Z7713 u40 40),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z164,(R Z4142 u84 84),Z164,Z164⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5141 u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u52 Z1838 52),(R Z5992 u28 28),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u57 Z2945 57),Z6923,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4387 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),(R Z5290 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2069,Z6296,Z2069,Z2069⟩,⟨Z3321,Z7216,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4635 u109 109) u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1464,(R Z5483 u109 109),Z1464,Z1464⟩,⟨(R u63 (R u47 Z2404 47) 63),Z6628,(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,⟨Z3533,Z7518,Z3533,Z3533⟩⟩,⟨⟨(R u71 Z748 71),(R Z5027 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1663 1),(R Z5680 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 (R u52 Z2673 52) 56),(R Z6796 u28 28),(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩,⟨Z3780,(R Z7777 u40 40),Z3780,Z3780⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35185 ok35185)
