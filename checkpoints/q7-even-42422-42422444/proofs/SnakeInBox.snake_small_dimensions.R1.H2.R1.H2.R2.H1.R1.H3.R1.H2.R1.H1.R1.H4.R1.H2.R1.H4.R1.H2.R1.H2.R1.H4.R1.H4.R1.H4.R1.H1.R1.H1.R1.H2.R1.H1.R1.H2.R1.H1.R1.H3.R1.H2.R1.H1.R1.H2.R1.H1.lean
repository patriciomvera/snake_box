import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s38332 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506557) (lf 7674728322658879438870) (lf 90117)) (node (lf 11611185315) (lf 1116998268757737496) (lf 11611185315) (lf 11611185315)) (node (lf 100344827939109294114897932) (lf 105560632983610) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315693645) (lf 1130525566220091472) (lf 7315693645) (lf 7315693645))) (node (node (lf 1138699) (lf 14630871130) (lf 936849888703545382) (lf 1138699)) (node (lf 1450033) (lf 8265042150715703230492) (lf 1450033) (lf 1450033)) (node (lf 5704933395) (lf 1035937872975020104) (lf 5704933395) (lf 5704933395)) (node (lf 2056411) (lf 765686708141637640) (lf 2056411) (lf 2056411))) (node (node (lf 14026940553) (lf 7114014731) (lf 8560172060188781084734) (lf 14026940553)) (node (lf 11584834533905444192282) (lf 119859653066816) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6510321741) (lf 1130484879457419272) (lf 6510321741) (lf 6510321741)) (node (lf 3293463) (lf 7231799293808627335180) (lf 3293463) (lf 3293463))) (node (node (lf 8043492070650799079562) (lf 123152819290123) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117111478853765) (lf 7822284272944942678060) (lf 117111478853765) (lf 117111478853765)) (node (lf 130307766132901) (lf 138004682457114) (lf 130307766132901) (lf 130307766132901)) (node (lf 3342667) (lf 6493992585651732906004) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1138823) (lf 136348502523915) (lf 6494019610548032061466) (lf 1138823)) (node (lf 127005875298467) (lf 123152819290136) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854109071898132676) (lf 116555749425210) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657386792527724592) (lf 8190984947447971807240) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 81000834017453136196747268) (lf 819749699509993516) (lf 7010555475006696325162) (lf 81000834017453136196747268)) (node (lf 1466515) (lf 8412724189696705167388) (lf 1466515) (lf 1466515)) (node (lf 102762974726246480931749908) (lf 1008918473831350348) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 25636552766) (lf 1044936277747367944) (lf 25636552766) (lf 25636552766))) (node (node (lf 10403111059) (lf 105562176831552) (lf 1044946171204288582) (lf 10403111059)) (node (lf 106115691372703) (lf 116561923440716) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826911) (lf 138004682309640) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 7010510422517748121612) (lf 3162407) (lf 3162407))) (node (node (lf 120956816359564) (lf 774704900767711256) (lf 120956816359564) (lf 120956816359564)) (node (lf 1468229558850879559) (lf 9150593961442522431532) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 135805726957799) (lf 1130517866820010022) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490139) (lf 7231979442191768993812) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409392645) (lf 10470088732) (lf 909811792090808346) (lf 1409392645)) (node (lf 94569476931722) (lf 126454307012636) (lf 94569476931722) (lf 94569476931722)) (node (lf 14966972619) (lf 7822338327135587500096) (lf 14966972619) (lf 14966972619)) (node (lf 2056403) (lf 6124994647185017716744) (lf 2056403) (lf 2056403))) (node (node (lf 647185) (lf 94565113888779) (lf 7453340386469849055280) (lf 647185)) (node (lf 11437512784544503578646) (lf 123156845821996) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843413) (lf 1008922871877861460) (lf 1843413) (lf 1843413)) (node (lf 3350935) (lf 936823494653034504) (lf 3350935) (lf 3350935))) (node (node (lf 117108525670533) (lf 1026930675532202056) (lf 117108525670533) (lf 117108525670533)) (node (lf 140750441922744) (lf 125358956118106) (lf 140750441922744) (lf 140750441922744)) (node (lf 1585320401457348688) (lf 1130485979774369812) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309873) (lf 936849886958714892) (lf 3309873) (lf 3309873))) (node (node (lf 14966579351) (lf 14227767320) (lf 14966579351) (lf 14966579351)) (node (lf 13490495625) (lf 7379562420672666271798) (lf 13490495625) (lf 13490495625)) (node (lf 66527500755017) (lf 138000521019440) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457383) (lf 6272586621870053474326) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1122439) (lf 12214919222) (lf 8560145024297365651492) (lf 1122439)) (node (lf 95119232770189) (lf 954848888547131420) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901350691461298454544) (lf 9150593972437638709312) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712130791) (lf 7231862342004387381256) (lf 16712130791) (lf 16712130791))) (node (node (lf 927828394321723526) (lf 1035927979182309430) (lf 909834889216999492) (lf 927828394321723526)) (node (lf 9076653869361651925142) (lf 12214730806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287955625000986) (lf 123152819372128) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3293453) (lf 6272559594774731063308) (lf 3293453) (lf 3293453))) (node (node (lf 1677910025) (lf 1008922874092453972) (lf 1677910025) (lf 1677910025)) (node (lf 1613893) (lf 136354877866086) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 137998776188950) (lf 15504007363) (lf 15504007363)) (node (lf 3440961) (lf 5682272796012252938260) (lf 3440961) (lf 3440961))) (node (node (lf 2886000675) (lf 100059450884120) (lf 2886000675) (lf 2886000675)) (node (lf 8043708269824413548682) (lf 8486484158687564480566) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 59930565173323) (lf 1130514569895690302) (lf 59930565173323) (lf 59930565173323)) (node (lf 3391859) (lf 7010555464011580047382) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 155659) (lf 3408255) (lf 999881586957139990) (lf 155659)) (node (lf 15369347237) (lf 109958679560216) (lf 15369347237) (lf 15369347237)) (node (lf 114912724082829) (lf 1117002666804314170) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676909) (lf 138004683014238) (lf 15906676909) (lf 15906676909))) (node (node (lf 614411) (lf 15436144742) (lf 7231979452087373643814) (lf 614411)) (node (lf 11216124826914795126800) (lf 918820093004709916) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916739) (lf 1117002666804641864) (lf 14295916739) (lf 14295916739)) (node (lf 892989) (lf 7010555456314998652936) (lf 892989) (lf 892989))) (node (node (lf 1543675923) (lf 9329049658) (lf 8560226103384309628990) (lf 1543675923)) (node (lf 4362575917) (lf 12885770304) (lf 4362575917) (lf 4362575917)) (node (lf 6241755165) (lf 1130494775062216712) (lf 6241755165) (lf 6241755165)) (node (lf 3244315) (lf 6125012663782550487052) (lf 3244315) (lf 3244315))) (node (node (lf 1286173) (lf 125353654567012) (lf 1286173) (lf 1286173)) (node (lf 125907840311429) (lf 864785693971841068) (lf 125907840311429) (lf 125907840311429)) (node (lf 1062977070778040484) (lf 1130507971080994852) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3178833) (lf 828753600833699860) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1204363) (lf 196619) (lf 8191120065332397817882) (lf 1204363)) (node (lf 126456052375686) (lf 7517061144) (lf 126456052375686) (lf 126456052375686)) (node (lf 8707854107422429315212) (lf 1035947767908483130) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 6051198663690790535176) (lf 974947) (lf 974947))) (node (node (lf 95118293049477) (lf 864785695515344940) (lf 936849888971980842) (lf 95118293049477)) (node (lf 12416606357) (lf 1026906484061798428) (lf 12416606357) (lf 12416606357)) (node (lf 117112149942421) (lf 9150611993433217990732) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248821441) (lf 7453340364479616499720) (lf 17248821441) (lf 17248821441))) (node (node (lf 14161240211) (lf 105560632983563) (lf 1044957166320730182) (lf 14161240211)) (node (lf 105565935550622) (lf 126457528238156) (lf 105565935550622) (lf 105565935550622)) (node (lf 6376087583) (lf 1130488178260787212) (lf 6376087583) (lf 6376087583)) (node (lf 3309863) (lf 7453250294686092181516) (lf 3309863) (lf 3309863))) (node (node (lf 516127) (lf 918820090991050776) (lf 516127) (lf 516127)) (node (lf 57729259987013) (lf 1035922479812231212) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108016365787996386) (lf 138001058709546) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3318163) (lf 8560145015501272629268) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 819740903416971292) (lf 828753601907441700) (lf 4630814725)) (node (lf 33538393350187) (lf 6715389547731715719196) (lf 33538393350187) (lf 33538393350187)) (node (lf 1712209) (lf 8043735284817523802176) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 675614715594063880) (lf 1728691) (lf 1728691))) (node (node (lf 647199) (lf 1116987274648551468) (lf 882802288686039088) (lf 647199)) (node (lf 105015777091735) (lf 11543642156) (lf 105015777091735) (lf 105015777091735)) (node (lf 2040033) (lf 9150611997831264501844) (lf 2040033) (lf 2040033)) (node (lf 3547567) (lf 7674755336560062316552) (lf 3547567) (lf 3547567))) (node (node (lf 1237015) (lf 954875280248963148) (lf 1237015) (lf 1237015)) (node (lf 4765294659) (lf 136354072559706) (lf 4765294659) (lf 4765294659)) (node (lf 17248821471) (lf 1130496974890811412) (lf 17248821471) (lf 17248821471)) (node (lf 3522871) (lf 7453340366678639755276) (lf 3522871) (lf 3522871))) (node (node (lf 6510092317) (lf 15435874328) (lf 6510092317) (lf 6510092317)) (node (lf 128107132035209) (lf 8412580088802280210486) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642313) (lf 138004682637360) (lf 66528037642313) (lf 66528037642313)) (node (lf 3441003) (lf 7674539171474529533974) (lf 3441003) (lf 3441003)))) (node (node (node (lf 40133852209157) (lf 475147) (lf 936838887815823396) (lf 40133852209157)) (node (lf 130303739076749) (lf 85769423634460) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556937) (lf 1116998268758081600) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577781943) (lf 6272640657369000624136) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473613) (lf 1116992771199516683) (lf 111063023042630) (lf 3288473613)) (node (lf 12953526455) (lf 13690830906) (lf 12953526455) (lf 12953526455)) (node (lf 122610245001371) (lf 125351842627684) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 7231790286609372577804) (lf 3244303) (lf 3244303))) (node (node (lf 50029725442067) (lf 116557293158484) (lf 50029725442067) (lf 50029725442067)) (node (lf 55531042086981) (lf 819749694074175532) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 138004682424342) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178821) (lf 675621312663830548) (lf 3178821) (lf 3178821))) (node (node (lf 15235063971) (lf 105557411708952) (lf 15235063971) (lf 15235063971)) (node (lf 981897982089117834) (lf 9150593966940080570422) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1630362445917470794) (lf 138004682752062) (lf 1630362445917470794) (lf 1630362445917470794)) (node (lf 3424633) (lf 1071953478404145174) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548883) (lf 3539327) (lf 8191291199919214952470) (lf 548883)) (node (lf 30239724199971) (lf 116555346771992) (lf 30239724199971) (lf 30239724199971)) (node (lf 121509793849485) (lf 112157300195386) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958118) (lf 6051162634893771505672) (lf 1958118) (lf 1958118))) (node (node (lf 1663115) (lf 868363) (lf 7674728331454972461094) (lf 1663115)) (node (lf 12886352044) (lf 8412670146501176623132) (lf 12886352044) (lf 12886352044)) (node (lf 1728659) (lf 954875278302806092) (lf 1728659) (lf 1728659)) (node (lf 2056429) (lf 8191147077034557440008) (lf 2056429) (lf 2056429))) (node (node (lf 3422740499) (lf 918839882200645643) (lf 999906875724578884) (lf 3422740499)) (node (lf 35738356244535) (lf 116561655005256) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853149) (lf 1130507969201946632) (lf 14832853149) (lf 14832853149)) (node (lf 3522845) (lf 7231817308207136849932) (lf 3522845) (lf 3522845))) (node (node (lf 1946329101) (lf 126452897759334) (lf 1946329101) (lf 1946329101)) (node (lf 8412634141899923931268) (lf 918828889097732140) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 138004682539044) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 8191102047635353419796) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597587) (lf 3892510731) (lf 101165405093914) (lf 1597587)) (node (lf 58827831894059) (lf 10469457948) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465223) (lf 123152819290170) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 7010429355525432049672) (lf 811059) (lf 811059))) (node (node (lf 6346382602072256233604) (lf 918828891043889196) (lf 1071961176327831594) (lf 6346382602072256233604)) (node (lf 12349489300) (lf 1116978477548830748) (lf 12349489300) (lf 12349489300)) (node (lf 121510330671253) (lf 1117004865827848268) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195139) (lf 1071961174046130184) (lf 3195139) (lf 3195139))) (node (node (lf 46731190542357) (lf 918844284206678088) (lf 1071984268219842634) (lf 46731190542357)) (node (lf 4362575921) (lf 119860995244116) (lf 4362575921) (lf 4362575921)) (node (lf 15101321375) (lf 1130500272888872972) (lf 15101321375) (lf 15101321375)) (node (lf 3309867) (lf 7010555458514021908492) (lf 3309867) (lf 3309867))) (node (node (lf 6375596059) (lf 85769423388696) (lf 6375596059) (lf 6375596059)) (node (lf 57729259986953) (lf 864791188308705334) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365787996326) (lf 1130514568553513002) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3490145) (lf 8560172037099036901396) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221568645) (lf 981870490002604060) (lf 7010555471708161441828) (lf 13221568645)) (node (lf 59926403964941) (lf 9150359765465805717532) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750395977) (lf 954868681635692608) (lf 53331750395977) (lf 53331750395977)) (node (lf 958549) (lf 6125012661583527231496) (lf 958549) (lf 958549))) (node (node (lf 1187975) (lf 864791193341919286) (lf 8560226095687728234544) (lf 1187975)) (node (lf 105015642841255) (lf 109963377180726) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711950537) (lf 1008926170412744794) (lf 16711950537) (lf 16711950537)) (node (lf 3227913) (lf 8560226073697495678984) (lf 3227913) (lf 3227913))) (node (node (lf 1252017190694215698) (lf 1026932874287022156) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 5570617411) (lf 15033303136) (lf 5570617411) (lf 5570617411)) (node (lf 1153045214564942032) (lf 936830094205911060) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3473723) (lf 882782497476739084) (lf 3473723) (lf 3473723))) (node (node (lf 10625612833327407104016) (lf 94561892663320) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 58829979623499) (lf 900819988549009462) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835915977) (lf 138002266783818) (lf 136904835915977) (lf 136904835915977)) (node (lf 3285391) (lf 738672806958759958) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1188989885655097348) (lf 12886040640) (lf 1071984265669705764) (lf 1188989885655097348)) (node (lf 1062944631225090188) (lf 7822284264148849655836) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1008921229322191048) (lf 9150503904843137646664) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1693419988264583272) (lf 747672309632122888) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5435957257) (lf 105562444922938) (lf 15973417030) (lf 5435957257)) (node (lf 136352328261814) (lf 15301640250) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956933029609626) (lf 1117019159479058534) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178773) (lf 8191020978444014092300) (lf 3178773) (lf 3178773))) (node (node (lf 50031738707987) (lf 1008926172627337306) (lf 50031738707987) (lf 50031738707987)) (node (lf 117111478853827) (lf 864785690750566444) (lf 117111478853827) (lf 117111478853827)) (node (lf 107598678076771388835266596) (lf 1130500273828397082) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162439) (lf 6125012668180596998164) (lf 3162439) (lf 3162439))) (node (node (lf 12013887651) (lf 123151745237016) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 1116992771199991862) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 138002265882694) (lf 1941613) (lf 1941613)) (node (lf 3539321) (lf 936849887629803542) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1138821) (lf 100064618266635) (lf 6272631660065350516762) (lf 1138821)) (node (lf 1324114368627269666) (lf 1026940568519524376) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 121510062301325) (lf 1008922871206674490) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040902862) (lf 7010393326728413020168) (lf 16040902862) (lf 16040902862))) (node (node (lf 80999653353768227677749252) (lf 16644104312) (lf 1071967773129261094) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 8265123215508996046876) (lf 1466419) (lf 1466419)) (node (lf 51132995625029) (lf 981896876067078220) (lf 51132995625029) (lf 51132995625029)) (node (lf 1941725) (lf 882806691161735176) (lf 1941725) (lf 1941725))) (node (node (lf 10134659219) (lf 1008911876090232843) (lf 8560289157077627813956) (lf 10134659219)) (node (lf 4228341815) (lf 126457259802696) (lf 4228341815) (lf 4228341815)) (node (lf 14832804045) (lf 936823497136144392) (lf 14832804045) (lf 14832804045)) (node (lf 3277089) (lf 1071941383104970764) (lf 3277089) (lf 3277089))) (node (node (lf 86321998758028) (lf 136348502524010) (lf 86321998758028) (lf 86321998758028)) (node (lf 56630151028807) (lf 9150539918246993887276) (lf 56630151028807) (lf 56630151028807)) (node (lf 13208400238713586335814) (lf 1130507971215212582) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3539285) (lf 855785094202769428) (lf 3539285) (lf 3539285)))) (node (node (node (lf 872488965) (lf 125353386082328) (lf 7453340374375221149722) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 116558702215196) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 7517061178) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 7674512142180183867400) (lf 2023651) (lf 2023651))) (node (node (lf 7527046286980775231620) (lf 981879286095626284) (lf 1044936280431722544) (lf 7527046286980775231620)) (node (lf 1499191) (lf 109962706092076) (lf 1499191) (lf 1499191)) (node (lf 2023647) (lf 981901274113589332) (lf 2023647) (lf 2023647)) (node (lf 3260675) (lf 8191237149027105013768) (lf 3260675) (lf 3260675))) (node (node (lf 10182981046451145187332) (lf 981894679258415176) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 141300197744817) (lf 14227947604) (lf 141300197744817) (lf 141300197744817)) (node (lf 1843297) (lf 1130514566540247052) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 855785093665898508) (lf 3178801) (lf 3178801))) (node (node (lf 10671579287) (lf 475160) (lf 10671579287) (lf 10671579287)) (node (lf 57729796874249) (lf 981884780365168694) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755045) (lf 138004682588202) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424613) (lf 8191264177221939052564) (lf 3424613) (lf 3424613)))) (node (node (node (lf 11074183301) (lf 1116978478823964700) (lf 936849888569327652) (lf 11074183301)) (node (lf 90673421238057828838834188) (lf 8486322014807327686684) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843385361) (lf 981890279399964736) (lf 62127843385361) (lf 62127843385361)) (node (lf 8121147447) (lf 7674539163777948139528) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695883) (lf 981884783653765174) (lf 936853188446388286) (lf 1695883)) (node (lf 135802505322647) (lf 123157516910646) (lf 135802505322647) (lf 135802505322647)) (node (lf 51133398278171) (lf 1035947768579670106) (lf 51133398278171) (lf 51133398278171)) (node (lf 3178765) (lf 5534689831825006821388) (lf 3178765) (lf 3178765))) (node (node (lf 12282224791) (lf 112157702848523) (lf 12282224791) (lf 12282224791)) (node (lf 15235326147) (lf 15301738596) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 1130496975025029142) (lf 7181492323) (lf 7181492323)) (node (lf 3277119) (lf 1071967771384430604) (lf 3277119) (lf 3277119))) (node (node (lf 10625756967207180632080) (lf 1026915279751708696) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 113813212455107) (lf 8412670160794827784246) (lf 113813212455107) (lf 113813212455107)) (node (lf 128108541542600) (lf 16846274744) (lf 128108541542600) (lf 128108541542600)) (node (lf 3457393) (lf 7231871356900223533078) (lf 3457393) (lf 3457393)))) (node (node (node (lf 900799099506311300) (lf 13691314252) (lf 855785095410728998) (lf 900799099506311300)) (node (lf 4228259887) (lf 864776897476165660) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322158224) (lf 9150593976835685220424) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17249018089) (lf 1071947979906400264) (lf 17249018089) (lf 17249018089))) (node (node (lf 9731940489) (lf 119856096297018) (lf 1044949475108126800) (lf 9731940489)) (node (lf 11584834534455804051498) (lf 16643981370) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6241869909) (lf 138002668888144) (lf 6241869909) (lf 6241869909)) (node (lf 3162391) (lf 6051207673089068548108) (lf 3162391) (lf 3162391))) (node (node (lf 85232590957989897410068490) (lf 1117012563684425818) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377182403) (lf 94565114003500) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474425509) (lf 1130514567479771162) (lf 128108474425509) (lf 128108474425509)) (node (lf 3293511) (lf 693635711173345300) (lf 3293511) (lf 3293511))) (node (node (lf 1315075282931302404) (lf 900825483422728216) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 44535388872717) (lf 981890277923356730) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742765) (lf 16846274630) (lf 7315742765) (lf 7315742765)) (node (lf 3391869) (lf 7674701301061115166742) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 8191237156723686408214) (lf 155653)) (node (lf 125905692565667) (lf 918844280247222296) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724082885) (lf 1116998268757737530) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693613) (lf 1044949470611832912) (lf 7315693613) (lf 7315693613))) (node (node (lf 106507) (lf 15033491552) (lf 999900283486847014) (lf 106507)) (node (lf 62126769446959) (lf 7822338307344378200092) (lf 62126769446959) (lf 62126769446959)) (node (lf 12470404363979179180050) (lf 9150620998433449492552) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 958557) (lf 8191120055436793167880) (lf 958557) (lf 958557))) (node (node (lf 14027202705) (lf 9329000506) (lf 936853181466984510) (lf 14027202705)) (node (lf 4362575931) (lf 123158187999296) (lf 4362575931) (lf 4362575931)) (node (lf 6510321693) (lf 1130485978969063432) (lf 6510321693) (lf 6510321693)) (node (lf 3326231) (lf 7453160222693544607756) (lf 3326231) (lf 3326231))) (node (node (lf 981871590655615114) (lf 1117015861950873696) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 125907571875973) (lf 8043645201829859950636) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108474179749) (lf 1130494776941264932) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375437) (lf 7010501419716539875348) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1204359) (lf 85770966892568) (lf 828755800259641370) (lf 1204359)) (node (lf 100066766635142) (lf 1117015860944044056) (lf 100066766635142) (lf 100066766635142)) (node (lf 8117504253868195217548) (lf 1117009263874179130) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312604388730732592) (lf 8559919828922833928200) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 95118293082253) (lf 94567060160556) (lf 8560081977201117233194) (lf 95118293082253)) (node (lf 12282388643) (lf 1008892085552283676) (lf 12282388643) (lf 12282388643)) (node (lf 12544308438262509764628) (lf 9150593979034708475980) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 210014640521278) (lf 130854232850440) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 12013723795) (lf 105560230330379) (lf 130855440302150) (lf 12013723795)) (node (lf 105565935550622) (lf 119860458373196) (lf 105565935550622) (lf 105565935550622)) (node (lf 6510338139) (lf 666609718516678668) (lf 6510338139) (lf 6510338139)) (node (lf 3211559) (lf 8560036924712169029644) (lf 3211559) (lf 3211559))) (node (node (lf 1302559) (lf 85765799510040) (lf 1302559) (lf 1302559)) (node (lf 1468229558850871362) (lf 1026915280154820652) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 131407277777063) (lf 1130525563401519142) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162463) (lf 855765297758978068) (lf 3162463) (lf 3162463)))) (node (node (node (lf 2483134469) (lf 10469212171) (lf 936833390257684506) (lf 2483134469)) (node (lf 11476942986) (lf 10469851164) (lf 11476942986) (lf 11476942986)) (node (lf 16040714443) (lf 8265060184905422045248) (lf 16040714443) (lf 16040714443)) (node (lf 2056371) (lf 828744803935240200) (lf 2056371) (lf 2056371))) (node (node (lf 253963) (lf 94567328989228) (lf 7674701315354766327856) (lf 253963)) (node (lf 101717107957927) (lf 125355869110316) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745097) (lf 1008922872280514644) (lf 1745097) (lf 1745097)) (node (lf 3449251) (lf 999873890375745544) (lf 3449251) (lf 3449251))) (node (node (lf 14295474325) (lf 109958276907019) (lf 14295474325) (lf 14295474325)) (node (lf 140750441922736) (lf 126458467762266) (lf 140750441922736) (lf 140750441922736)) (node (lf 15101321437) (lf 1130488178797658132) (lf 15101321437) (lf 15101321437)) (node (lf 3359031) (lf 1044936278015803404) (lf 3359031) (lf 3359031))) (node (node (lf 14966841503) (lf 14630469656) (lf 14966841503) (lf 14966841503)) (node (lf 128106595131529) (lf 7527136373262611120182) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642341) (lf 1130514568956166192) (lf 66528037642341) (lf 66528037642341)) (node (lf 3228009) (lf 828747003898052630) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1237127) (lf 12214255627) (lf 882795691616272420) (lf 1237127)) (node (lf 97318390243469) (lf 981870486714007580) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858317001) (lf 1026926275673751616) (lf 114912858317001) (lf 114912858317001)) (node (lf 2040055) (lf 7674584199774221926408) (lf 2040055) (lf 2040055))) (node (node (lf 1187857) (lf 100062672109579) (lf 936856486981271620) (lf 1187857)) (node (lf 9076626847213796245654) (lf 136351656640566) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287955624935450) (lf 1117015860944175200) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3326221) (lf 6493920523659648335884) (lf 3326221) (lf 3326221))) (node (node (lf 1677893641) (lf 1026937272333533268) (lf 1677893641) (lf 1677893641)) (node (lf 46734412161093) (lf 917610) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 1130514567211335702) (lf 15504007331) (lf 15504007331)) (node (lf 3473729) (lf 828744804740546580) (lf 3473729) (lf 3473729))) (node (node (lf 11208532131) (lf 864791188308672536) (lf 11208532131) (lf 11208532131)) (node (lf 927853687049044106) (lf 981884781841825846) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 59930565173291) (lf 1130517868430622782) (lf 59930565173291) (lf 59930565173291)) (node (lf 3252619) (lf 7231916392896497319958) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286731) (lf 3441023) (lf 1044917583901933590) (lf 286731)) (node (lf 125905692565637) (lf 1008918473160097816) (lf 125905692565637) (lf 125905692565637)) (node (lf 121509793849541) (lf 954875276826345530) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906480301) (lf 138004683096168) (lf 15906480301) (lf 15906480301))) (node (node (lf 1155211) (lf 15435874315) (lf 855775193363628070) (lf 1155211)) (node (lf 11216124835161333678096) (lf 918820093407363100) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14295916691) (lf 8043735291414593568844) (lf 14295916691) (lf 14295916691)) (node (lf 761917) (lf 7231916385199915925512) (lf 761917) (lf 761917))) (node (node (lf 1812111379) (lf 136348502523962) (lf 8560289153779092930622) (lf 1812111379)) (node (lf 4362575901) (lf 12885819456) (lf 4362575901) (lf 4362575901)) (node (lf 15101305051) (lf 1130496974085505032) (lf 15101305051) (lf 15101305051)) (node (lf 3277083) (lf 6272586616372495335436) (lf 3277083) (lf 3277083))) (node (node (lf 1946378261) (lf 125351842578443) (lf 1946378261) (lf 1946378261)) (node (lf 125908377182341) (lf 9150449846254446313516) (lf 125908377182341) (lf 125908377182341)) (node (lf 1044961022799544484) (lf 1130514568150859812) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3244369) (lf 7010510426915794632724) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335435) (lf 1138712) (lf 8560054946807259938842) (lf 1335435)) (node (lf 1400875) (lf 136347495825432) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 119853881704506) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974931) (lf 6124985639985762959368) (lf 974931) (lf 974931))) (node (node (lf 112710479093893) (lf 864785690750451723) (lf 1044936280029069354) (lf 112710479093893)) (node (lf 12013838485) (lf 1035913683316555804) (lf 12013838485) (lf 12013838485)) (node (lf 14832804037) (lf 1035940071595622476) (lf 14832804037) (lf 14832804037)) (node (lf 141303889002688) (lf 7674701293364533772296) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 7748434236364146507923) (lf 105562445316160) (lf 130857453813830) (lf 7748434236364146507923)) (node (lf 12819284126) (lf 13691076684) (lf 12819284126) (lf 12819284126)) (node (lf 12913153249393756454942) (lf 1130493675819008012) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326247) (lf 8191120057635816423436) (lf 3326247) (lf 3326247))) (node (node (lf 778271) (lf 981870486713761816) (lf 778271) (lf 778271)) (node (lf 40136939708425) (lf 94565517049900) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266394278) (lf 1130507971483648042) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342687) (lf 882786895523250196) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9463472261) (lf 85771235573788) (lf 7010510435711887654948) (lf 9463472261)) (node (lf 26941055131661) (lf 774704901707366428) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412361) (lf 8265096213702441074752) (lf 53331750412361) (lf 53331750412361)) (node (lf 1126035161941164210) (lf 7674521149379438624776) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 647215) (lf 1116987274916986924) (lf 7674728336952530599984) (lf 647215)) (node (lf 101717107859607) (lf 136350985551916) (lf 101717107859607) (lf 101717107859607)) (node (lf 2040009) (lf 116555749605460) (lf 2040009) (lf 2040009)) (node (lf 3383707) (lf 8191264170624869285896) (lf 3383707) (lf 3383707))) (node (node (lf 30238247673875) (lf 954875280517398604) (lf 30238247673875) (lf 30238247673875)) (node (lf 5033730115) (lf 125359358771296) (lf 5033730115) (lf 5033730115)) (node (lf 141302345490641) (lf 1130507970007253012) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359035) (lf 7674701295563557027852) (lf 3359035) (lf 3359035))) (node (node (lf 4362280977) (lf 868376) (lf 4362280977) (lf 4362280977)) (node (lf 15638012041) (lf 864791191127326774) (lf 15638012041) (lf 15638012041)) (node (lf 13282196222757368004680) (lf 104465953628222) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3457387) (lf 6272631657866327261206) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1188963496839159812) (lf 1138746) (lf 999889283538534436) (lf 1188963496839159812)) (node (lf 792728653582860428) (lf 1116978477548388380) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724066449) (lf 8412634141893413404744) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023607) (lf 828753600028393480) (lf 2023607) (lf 2023607))) (node (node (lf 5435957261) (lf 1116992772475125814) (lf 114361557975110) (lf 5435957261)) (node (lf 16711622839) (lf 14227767354) (lf 16711622839) (lf 16711622839)) (node (lf 120410684874907) (lf 1117018059967381604) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 666609715362562060) (lf 3260687) (lf 3260687))) (node (node (lf 50031738724379) (lf 1117009264881107028) (lf 50031738724379) (lf 50031738724379)) (node (lf 97926090784102505085681668) (lf 7084369473998944649260) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280644) (lf 1130494776270176282) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195205) (lf 7674521155976508391444) (lf 3195205) (lf 3195205))) (node (node (lf 11476983971) (lf 109955995090968) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 1026920777712959542) (lf 1679437) (lf 1679437)) (node (lf 1630362445917470762) (lf 138001863196740) (lf 1630362445917470762) (lf 1630362445917470762)) (node (lf 3449251) (lf 855785094336987158) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548899) (lf 9059893259) (lf 8560226081394077073430) (lf 548899)) (node (lf 56628540137507) (lf 116555749425176) (lf 56628540137507) (lf 56628540137507)) (node (lf 121510062301381) (lf 112157702848570) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040902862) (lf 6272523563778688778248) (lf 16040902862) (lf 16040902862))) (node (node (lf 1155085) (lf 1138794) (lf 8560172046994641551398) (lf 1155085)) (node (lf 11879678096) (lf 954848890023739420) (lf 11879678096) (lf 11879678096)) (node (lf 14698569923) (lf 954875278705459276) (lf 14698569923) (lf 14698569923)) (node (lf 2056413) (lf 8560081958509419560968) (lf 2056413) (lf 2056413))) (node (node (lf 5570224147) (lf 918839886428602432) (lf 1044942872669372484) (lf 5570224147)) (node (lf 35738356244527) (lf 119860189937736) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305045) (lf 1130511267736879112) (lf 15101305045) (lf 15101305045)) (node (lf 3178785) (lf 693631313126834188) (lf 3178785) (lf 3178785))) (node (node (lf 85837127663780156267462668) (lf 9060614250) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8412670170696942895236) (lf 918828889500385324) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273252903) (lf 1130496976098770982) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424597) (lf 6494019607249497178132) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597603) (lf 116557292929048) (lf 909828290133966874) (lf 1597603)) (node (lf 58827831861283) (lf 105563585773596) (lf 58827831861283) (lf 58827831861283)) (node (lf 6376005711) (lf 1117015860944044090) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 7231790284410349322248) (lf 679987) (lf 679987))) (node (node (lf 7526974222789667537028) (lf 918828891312324652) (lf 855785096081817648) (lf 7526974222789667537028)) (node (lf 101167016476820) (lf 100067101294636) (lf 101167016476820) (lf 101167016476820)) (node (lf 990909030104334484) (lf 1117004865827897420) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3219847) (lf 882780298453483528) (lf 3219847) (lf 3219847))) (node (node (lf 10182728842672787832836) (lf 918844280247222283) (lf 8560289163674697580624) (lf 10182728842672787832836)) (node (lf 1441187619047702576) (lf 123159530176596) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14967070927) (lf 138001058463756) (lf 14967070927) (lf 14967070927)) (node (lf 3375405) (lf 7674638245168773726220) (lf 3375405) (lf 3375405))) (node (node (lf 4228112407) (lf 1116978477548142616) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874309) (lf 900819985864540214) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108016365720846502) (lf 1130517867088445482) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3514795) (lf 936830091722801172) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 1026906486276390940) (lf 8560081973902582349860) (lf 10000375941)) (node (lf 33538393350181) (lf 819740897981153308) (lf 33538393350181) (lf 33538393350181)) (node (lf 62127843418185) (lf 9150539929242110165056) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023543) (lf 828747002958528520) (lf 2023543) (lf 2023543))) (node (node (lf 1302673) (lf 918834388870463542) (lf 1071984266475012144) (lf 1302673)) (node (lf 105015642841239) (lf 112162400469046) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354475966664) (lf 1008926170815397978) (lf 136354475966664) (lf 136354475966664)) (node (lf 3260681) (lf 1071971069650927624) (lf 3260681) (lf 3260681))) (node (node (lf 1252030385236410391) (lf 112157300195339) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 6644359235) (lf 136354475212896) (lf 6644359235) (lf 6644359235)) (node (lf 1859683) (lf 1130517865612050452) (lf 1859683) (lf 1859683)) (node (lf 3506491) (lf 1044912086343794700) (lf 3506491) (lf 3506491))) (node (node (lf 10625756948515482959888) (lf 864785690750451736) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 58829979639883) (lf 7822338321638029361206) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835899593) (lf 114361558278224) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375473) (lf 7674584207470803320854) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1188989885655154697) (lf 13422878792) (lf 828755801064947750) (lf 1188989885655154697)) (node (lf 1062946280693858444) (lf 8043645193033766928412) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8265082710607389065360) (lf 981894677446475848) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 206716307161204) (lf 7674593206973476683784) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 401425) (lf 109960491499578) (lf 936859785516154954) (lf 401425)) (node (lf 34638710399019) (lf 15435874362) (lf 34638710399019) (lf 34638710399019)) (node (lf 9224362949183415074970) (lf 136347495825514) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195157) (lf 8559955859918876213260) (lf 3195157) (lf 3195157))) (node (node (lf 85231410240267290920763402) (lf 1035947770123173978) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907571876035) (lf 918828887084318764) (lf 125907571876035) (lf 125907571876035)) (node (lf 107598678076773038304034852) (lf 138001058578458) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3211591) (lf 6272586620770541846548) (lf 3211591) (lf 3211591))) (node (node (lf 15235113123) (lf 125351036928024) (lf 15235113123) (lf 15235113123)) (node (lf 51132458688581) (lf 900825483422728250) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584194667) (lf 138002668585030) (lf 7584194667) (lf 7584194667)) (node (lf 3187075) (lf 1044936278686892054) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 123154362793995) (lf 828753601236353050) (lf 1204357)) (node (lf 1324114369164140578) (lf 119854284357656) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 130306155323533) (lf 1026937269984591930) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454063665) (lf 7231754255613330292744) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81000833945388945089052676) (lf 16643981323) (lf 8560226090190170095654) (lf 81000833945388945089052676)) (node (lf 3959873587) (lf 8412697168098940895260) (lf 3959873587) (lf 3959873587)) (node (lf 12544308438262509879364) (lf 981896876469731404) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140754267504860) (lf 101164197134344) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 10403094675) (lf 1026926277485690944) (lf 1071984267817189444) (lf 10403094675)) (node (lf 4228341807) (lf 13422641224) (lf 4228341807) (lf 4228341807)) (node (lf 14832803997) (lf 1130517864806744072) (lf 14832803997) (lf 14832803997)) (node (lf 3178789) (lf 7010501415318493364236) (lf 3178789) (lf 3178789))) (node (node (lf 120956816408724) (lf 136348770959466) (lf 120956816408724) (lf 120956816408724)) (node (lf 1468216364308684866) (lf 981879284283686956) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 13208400238713586335782) (lf 1130511269750145062) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3359067) (lf 101165002440724) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409359877) (lf 9329000472) (lf 8191210137324945391642) (lf 1409359877)) (node (lf 94569476931722) (lf 119857237147676) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027448523) (lf 136347495776314) (lf 14027448523) (lf 14027448523)) (node (lf 2023635) (lf 8191020976244990836744) (lf 2023635) (lf 2023635))) (node (node (lf 139275) (lf 1008900880973791243) (lf 130854233178160) (lf 139275)) (node (lf 34638307581975) (lf 112161729380396) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826967) (lf 981901274516242516) (lf 1826967) (lf 1826967)) (node (lf 3285391) (lf 8560172030501967134728) (lf 3285391) (lf 3285391))) (node (node (lf 10537312403) (lf 1008916274136809483) (lf 10537312403) (lf 10537312403)) (node (lf 141300197695665) (lf 14227996756) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332690051153) (lf 1130517865075179532) (lf 53332690051153) (lf 53332690051153)) (node (lf 3211569) (lf 882806691430170636) (lf 3211569) (lf 3211569))) (node (node (lf 12819095707) (lf 12885426200) (lf 12819095707) (lf 12819095707)) (node (lf 14027399365) (lf 1035927976698921014) (lf 14027399365) (lf 14027399365)) (node (lf 57731273498697) (lf 101166881873968) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457381) (lf 8191291198819703324692) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221666949) (lf 11543830572) (lf 7231979450987862016036) (lf 13221666949)) (node (lf 97318390292645) (lf 864776894657544220) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553310987325458780586000) (lf 8412724209487914467392) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974951) (lf 8559982879317617229832) (lf 974951) (lf 974951))) (node (node (lf 1302663) (lf 1008906378532012043) (lf 1044939579503476798) (lf 1302663)) (node (lf 135801968320663) (lf 125356540198966) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909905995) (lf 119854284488794) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195149) (lf 5682263784414951669772) (lf 3195149) (lf 3195149))) (node (node (lf 819742003734659206) (lf 1117004867103031372) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161633475) (lf 136354743648356) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 1130500273559961622) (lf 15504023779) (lf 15504023779)) (node (lf 3309887) (lf 8560226075896518934540) (lf 3309887) (lf 3309887))) (node (node (lf 1335331) (lf 94565113888792) (lf 1335331) (lf 1335331)) (node (lf 120410416455883) (lf 954863183674900534) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117020816129425608) (lf 1130511271360757822) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3482023) (lf 747680006213517334) (lf 3482023) (lf 3482023)))) (node (node (node (lf 109960357789828) (lf 13691347020) (lf 882806693175001126) (lf 109960357789828)) (node (lf 3154468903) (lf 864776897878818844) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229187940496) (lf 8486529204579442917448) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17249018041) (lf 6494019600652427411464) (lf 17249018041) (lf 17249018041))) (node (node (lf 11879456909) (lf 125353654517818) (lf 130857454469224) (lf 11879456909)) (node (lf 11584834534455804051482) (lf 109964048269376) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6241869901) (lf 16846274677) (lf 6241869901) (lf 6241869901)) (node (lf 3211543) (lf 6272568601973985820684) (lf 3211543) (lf 3211543))) (node (node (lf 120407194837147) (lf 1035951068658057312) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111747322053) (lf 94565516656684) (lf 117111747322053) (lf 117111747322053)) (node (lf 130307497681061) (lf 1130517866014703642) (lf 130307497681061) (lf 130307497681061)) (node (lf 3342663) (lf 7674539170375017906196) (lf 3342663) (lf 3342663))) (node (node (lf 10773348923200854310916) (lf 981890277923356696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 100344827939109294114947140) (lf 1008911876090232890) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194661) (lf 1130517869235929162) (lf 7584194661) (lf 7584194661)) (node (lf 3416479) (lf 8560145016600784257046) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 8560172038198548529174) (lf 286725)) (node (lf 15369281699) (lf 981894675969933336) (lf 15369281699) (lf 15369281699)) (node (lf 121510062301387) (lf 981894675969933370) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315497005) (lf 1130531063778312272) (lf 7315497005) (lf 7315497005))) (node (node (lf 221195) (lf 15301927012) (lf 1044936279760633894) (lf 221195)) (node (lf 62126769446957) (lf 8265060165114212745244) (lf 62126769446957) (lf 62126769446957)) (node (lf 1745107) (lf 109958679838792) (lf 1745107) (lf 1745107)) (node (lf 958525) (lf 8560054936911655288840) (lf 958525) (lf 958525))) (node (node (lf 936845489248239752) (lf 9060614202) (lf 1044939574134489150) (lf 936845489248239752)) (node (lf 4094124077) (lf 125357211287616) (lf 4094124077) (lf 4094124077)) (node (lf 6241820749) (lf 1130488177992351752) (lf 6241820749) (lf 6241820749)) (node (lf 3162395) (lf 7674521151578461880332) (lf 3162395) (lf 3162395))) (node (node (lf 981870491076804746) (lf 1117015862219309152) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125908377247941) (lf 8265006130714777223212) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307497435301) (lf 1130496975964553252) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457357) (lf 7674584206371291693076) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335431) (lf 85771235328024) (lf 7010528444612839030810) (lf 1335431)) (node (lf 126455045701766) (lf 125351439925272) (lf 126455045701766) (lf 126455045701766)) (node (lf 8707800064226900869260) (lf 1008926169741606970) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974965) (lf 5534689829625983565832) (lf 974965) (lf 974965))) (node (node (lf 112710479126669) (lf 94561892663307) (lf 101166478835754) (lf 112710479126669)) (node (lf 12282388627) (lf 1008892085954936860) (lf 12282388627) (lf 12282388627)) (node (lf 14295916741) (lf 1026932872340865100) (lf 14295916741) (lf 14295916741)) (node (lf 17249018081) (lf 7231979435594699227144) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161207443) (lf 105562445267008) (lf 1044949469739221062) (lf 14161207443)) (node (lf 12886466742) (lf 123158993305676) (lf 12886466742) (lf 12886466742)) (node (lf 6510338127) (lf 1130484879725854732) (lf 6510338127) (lf 6510338127)) (node (lf 3227943) (lf 828755799320117260) (lf 3227943) (lf 3227943))) (node (node (lf 253979) (lf 864776894657298456) (lf 253979) (lf 253979)) (node (lf 1646665) (lf 1026915280557473836) (lf 1646665) (lf 1646665)) (node (lf 131407143526567) (lf 138004682555430) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211615) (lf 7453340371076686266388) (lf 3211615) (lf 3211615)))) (node (node (node (lf 4630618117) (lf 10470121500) (lf 1044919782925189146) (lf 4630618117)) (node (lf 1417261) (lf 10469900316) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 918839884616663104) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 7010438362724686807048) (lf 1859795) (lf 1859795))) (node (node (lf 647179) (lf 94565516541963) (lf 8191210149419573297200) (lf 647179)) (node (lf 101717107957911) (lf 126455380754476) (lf 101717107957911) (lf 101717107957911)) (node (lf 2040021) (lf 9150593983432754987092) (lf 2040021) (lf 2040021)) (node (lf 3482023) (lf 1044909887320539144) (lf 3482023) (lf 3482023))) (node (node (lf 14295408773) (lf 109960491778120) (lf 14295408773) (lf 14295408773)) (node (lf 140750441873584) (lf 14630600794) (lf 140750441873584) (lf 140750441873584)) (node (lf 123710025212113) (lf 1130493676355878932) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408183) (lf 7231979437793722482700) (lf 3408183) (lf 3408183))) (node (node (lf 4362313753) (lf 15033171992) (lf 4362313753) (lf 4362313753)) (node (lf 15638077641) (lf 7822284278442500816950) (lf 15638077641) (lf 15638077641)) (node (lf 62129454227529) (lf 1130517867491098672) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359083) (lf 7231817313704694988822) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1368199) (lf 12214951990) (lf 7674728330355460833316) (lf 1368199)) (node (lf 130304007577765) (lf 1026906483658801180) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085573325) (lf 9150611986836148224064) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130743) (lf 8191093033839028895752) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140957193) (lf 100064887128118) (lf 999906881764573252) (lf 1140957193)) (node (lf 9076653869361651826838) (lf 12885426234) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765561280206010400794) (lf 1035953266137808996) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3162383) (lf 828743704692031500) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 116557293109332) (lf 1269787) (lf 1269787)) (node (lf 55530505183301) (lf 16643981418) (lf 55530505183301) (lf 55530505183301)) (node (lf 1035953273856082082) (lf 1130517865746268182) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522881) (lf 7010438369321756573716) (lf 3522881) (lf 3522881))) (node (node (lf 11476967587) (lf 900819985864507416) (lf 11476967587) (lf 11476967587)) (node (lf 981897982156300426) (lf 8412724203990356328502) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 59930564976683) (lf 1130525565012131902) (lf 59930564976683) (lf 59930564976683)) (node (lf 3375481) (lf 792716002487304214) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548875) (lf 3473791) (lf 7674755344256643710998) (lf 548875)) (node (lf 15369281669) (lf 112157300195352) (lf 15369281669) (lf 15369281669)) (node (lf 130305886871749) (lf 1008918473160097850) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307430383788) (lf 5460866824533992112136) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1269899) (lf 15436177510) (lf 7674701309857208188966) (lf 1269899)) (node (lf 106114751766673) (lf 9150503880653881835548) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794259) (lf 8265096220299510841420) (lf 1794259) (lf 1794259)) (node (lf 1711431637323710524) (lf 792708305905909768) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 3422724115) (lf 136348770959418) (lf 1071984267414536254) (lf 3422724115)) (node (lf 4094009373) (lf 136352327729216) (lf 4094009373) (lf 4094009373)) (node (lf 14832853205) (lf 1130500272620437512) (lf 14832853205) (lf 14832853205)) (node (lf 3293467) (lf 828747003226963980) (lf 3293467) (lf 3293467))) (node (node (lf 1946378253) (lf 125353654616164) (lf 1946378253) (lf 1946378253)) (node (lf 8412670172896167502018) (lf 900814490588217388) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1062975421309026468) (lf 1130517866685792292) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3342673) (lf 747678906701889556) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597579) (lf 94560952975371) (lf 792718201510559770) (lf 1597579)) (node (lf 58827026571307) (lf 94568469331996) (lf 58827026571307) (lf 58827026571307)) (node (lf 1695823) (lf 119854284357690) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 6493920521460625080328) (lf 974899) (lf 974899))) (node (node (lf 112711552835717) (lf 864785695783780396) (lf 130854233129002) (lf 112711552835717)) (node (lf 12416491669) (lf 1035913683719208988) (lf 12416491669) (lf 12416491669)) (node (lf 14832803989) (lf 1035940071998275660) (lf 14832803989) (lf 14832803989)) (node (lf 3162371) (lf 8191210127429340741640) (lf 3162371) (lf 3162371))) (node (node (lf 1220629) (lf 1116998269764829248) (lf 8191291228506517274698) (lf 1220629)) (node (lf 1581121) (lf 13691125836) (lf 1581121) (lf 1581121)) (node (lf 15101321435) (lf 1130494775330652172) (lf 15101321435) (lf 15101321435)) (node (lf 3162411) (lf 8560054939110678544396) (lf 3162411) (lf 3162411))) (node (node (lf 2080595991) (lf 1026906483658555416) (lf 2080595991) (lf 2080595991)) (node (lf 57729796874311) (lf 1116987273641803820) (lf 57729796874311) (lf 57729796874311)) (node (lf 1071984270166999206) (lf 1130511270018580522) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3408225) (lf 7674728321559367811092) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000343173) (lf 864776899690758172) (lf 7010528450110397169700) (lf 10000343173)) (node (lf 33538124898341) (lf 7084324429206577840156) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843434569) (lf 8486457142587358347328) (lf 62127843434569) (lf 62127843434569)) (node (lf 991349) (lf 8191029983444245594120) (lf 991349) (lf 991349))) (node (node (lf 9961593105864873607178) (lf 100059450884107) (lf 8560172052492199690288) (lf 9961593105864873607178)) (node (lf 135802102669479) (lf 12214288438) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101239497) (lf 1117009263874408532) (lf 15101239497) (lf 15101239497)) (node (lf 3178761) (lf 8560199052099731406856) (lf 3178761) (lf 3178761))) (node (node (lf 30238650343447) (lf 981896878281670732) (lf 30238650343447) (lf 30238650343447)) (node (lf 5570601027) (lf 126458870415456) (lf 5570601027) (lf 5570601027)) (node (lf 15101305041) (lf 137998641971220) (lf 15101305041) (lf 15101305041)) (node (lf 3391803) (lf 8191210129628363997196) (lf 3391803) (lf 3391803))) (node (node (lf 6509764625) (lf 917528) (lf 6509764625) (lf 6509764625)) (node (lf 1044949476249731208) (lf 864791191529979958) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136904835916005) (lf 138001461477438) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506539) (lf 6493992586751244533782) (lf 3506539) (lf 3506539)))) (node (node (node (lf 9740205143287027277828) (lf 12886007872) (lf 8191291207615796346916) (lf 9740205143287027277828)) (node (lf 1062946280693907620) (lf 7379562406379015110684) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709085556881) (lf 918844282260521032) (lf 123709085556881) (lf 123709085556881)) (node (lf 2039929) (lf 7010510420318724866056) (lf 2039929) (lf 2039929))) (node (node (lf 139273) (lf 105562176487482) (lf 122058139484230) (lf 139273)) (node (lf 136902151184567) (lf 14630469690) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675210) (lf 1117018059967430756) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293455) (lf 7453151215494289850380) (lf 3293455) (lf 3293455))) (node (node (lf 50029859659795) (lf 1117009265149542484) (lf 50029859659795) (lf 50029859659795)) (node (lf 97926681079912863791333380) (lf 7822239236948668891180) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280612) (lf 765696606900404250) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227973) (lf 8191029990041315360788) (lf 3227973) (lf 3227973))) (node (node (lf 12013854883) (lf 112155286781976) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 1026920778115612726) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630362445917274154) (lf 1130517868833275972) (lf 1630362445917274154) (lf 1630362445917274154)) (node (lf 3473785) (lf 882806692101259286) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 9518817198302440800260) (lf 85770966892555) (lf 1071971070590451734) (lf 9518817198302440800260)) (node (lf 56628540203047) (lf 1117009263874179096) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306155323589) (lf 1117004865827602490) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958094) (lf 6493884492663606050824) (lf 1958094) (lf 1958094))) (node (node (lf 42333143932933) (lf 1106032) (lf 936839987327451174) (lf 42333143932933)) (node (lf 105564995944592) (lf 954848890426392604) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698569875) (lf 9150539935839179931724) (lf 14698569875) (lf 14698569875)) (node (lf 2105581) (lf 1071953477464621064) (lf 2105581) (lf 2105581))) (node (node (lf 3422773267) (lf 981890277923356683) (lf 8191291225207982391364) (lf 3422773267)) (node (lf 4362592315) (lf 123158724870216) (lf 4362592315) (lf 4362592315)) (node (lf 15101305037) (lf 137997836664840) (lf 15101305037) (lf 15101305037)) (node (lf 3211553) (lf 7453178237092054122508) (lf 3211553) (lf 3211553))) (node (node (lf 86322065875085) (lf 7517061131) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670172895966150788) (lf 8486457131592242069548) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 56631493189671) (lf 1130500274633703462) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473749) (lf 7010555462912068419604) (lf 3473749) (lf 3473749)))) (node (node (node (lf 7158066364012550996100) (lf 119855827861528) (lf 936849887898239002) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 109961632350236) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 125351439925306) (lf 5302214727) (lf 5302214727)) (node (lf 13651122103079349665842) (lf 666607516339306504) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7527046280383705464964) (lf 954857688331354156) (lf 101166881488944) (lf 7527046280383705464964)) (node (lf 11946721428) (lf 11543199788) (lf 11946721428) (lf 11946721428)) (node (lf 1827027) (lf 8265123246295321624660) (lf 1827027) (lf 1827027)) (node (lf 3227907) (lf 7453367386077380771848) (lf 3227907) (lf 3227907))) (node (node (lf 83418980732527781374738436) (lf 918844284475113544) (lf 1071984268622495824) (lf 83418980732527781374738436)) (node (lf 106115691389105) (lf 125358553464916) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967070879) (lf 1130507969470382092) (lf 14967070879) (lf 14967070879)) (node (lf 3391789) (lf 8560081960708442816524) (lf 3391789) (lf 3391789))) (node (node (lf 6375596055) (lf 11543085080) (lf 6375596055) (lf 6375596055)) (node (lf 44535120437257) (lf 918834384642457654) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 1130525563669954602) (lf 1908841) (lf 1908841)) (node (lf 3375461) (lf 1044916484390305812) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074117765) (lf 85771235967004) (lf 855785095276511268) (lf 11074117765)) (node (lf 26941055082509) (lf 7084369465202851627036) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 8265123235300205346880) (lf 62128917192781) (lf 62128917192781)) (node (lf 991351) (lf 7010456377123196321800) (lf 991351) (lf 991351))) (node (node (lf 1695889) (lf 954863185889493046) (lf 882809992917844030) (lf 1695889)) (node (lf 100617327796375) (lf 116560447045686) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 9150593986731289870426) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 8560289124092278980616) (lf 3293449) (lf 3293449))) (node (node (lf 1252030385236402194) (lf 112159515033676) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 13624713411) (lf 126459138850916) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 138004682407956) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 7674755338759085572108) (lf 3522875) (lf 3522875))) (node (node (lf 10625756967207314882576) (lf 918828887084204056) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 58829979607107) (lf 8265060179407863906358) (lf 58829979607107) (lf 58829979607107)) (node (lf 1117020816129425608) (lf 138002669437008) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408241) (lf 8560027923010472411158) (lf 3408241) (lf 3408241)))) (node (node (node (lf 79174032212100) (lf 13422362635) (lf 828759099599880230) (lf 79174032212100)) (node (lf 3288719403) (lf 8265006121918684200988) (lf 3288719403) (lf 3288719403)) (node (lf 941365585509941392) (lf 9150566955237920948296) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303956300009) (lf 8191102041038283653128) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 663569) (lf 112155286781963) (lf 1044946176573243466) (lf 663569)) (node (lf 34638576115755) (lf 868410) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810525) (lf 137997837049864) (lf 1810525) (lf 1810525)) (node (lf 3227925) (lf 1071938084570038284) (lf 3227925) (lf 3227925))) (node (node (lf 85232590831888008332066826) (lf 119856096428122) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111747289283) (lf 954857684640153644) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307766132963) (lf 1130507970409906202) (lf 130307766132963) (lf 130307766132963)) (node (lf 3227975) (lf 7010456383720266088468) (lf 3227975) (lf 3227975))) (node (node (lf 8338730055520019054755) (lf 7114014744) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336231399437) (lf 918839882200645690) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742821) (lf 138003608223814) (lf 7315742821) (lf 7315742821)) (node (lf 3219847) (lf 7231979443291280621590) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 9060565003) (lf 747682205236772890) (lf 1335429)) (node (lf 1324114369164197927) (lf 1026943867054456856) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 121509793800333) (lf 1035944469373550650) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657386792527921232) (lf 630578719320277000) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 81000834017446539126980612) (lf 16644137080) (lf 1071971071664193574) (lf 81000834017446539126980612)) (node (lf 1499315) (lf 981870487788011548) (lf 1499315) (lf 1499315)) (node (lf 12544308438262509879316) (lf 9150566957436944203852) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986733119) (lf 936849886690279432) (lf 7986733119) (lf 7986733119))) (node (node (lf 12013707411) (lf 1035933476472012864) (lf 936859778536783942) (lf 12013707411)) (node (lf 4228309039) (lf 13422690376) (lf 4228309039) (lf 4228309039)) (node (lf 14832738461) (lf 1130525561388253192) (lf 14832738461) (lf 14832738461)) (node (lf 3195173) (lf 8560027917512914272268) (lf 3195173) (lf 3195173))) (node (node (lf 120956816408716) (lf 136348502524016) (lf 120956816408716) (lf 120956816408716)) (node (lf 12027736546106405347394) (lf 8412724198492798189612) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 131407277777123) (lf 137999849930790) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391835) (lf 936849887495585812) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483101701) (lf 9060614168) (lf 882790194058133530) (lf 2483101701)) (node (lf 94569476931722) (lf 123155772080156) (lf 94569476931722) (lf 94569476931722)) (node (lf 14966989007) (lf 136347495825466) (lf 14966989007) (lf 14966989007)) (node (lf 2023603) (lf 8559955857719852957704) (lf 2023603) (lf 2023603))) (node (node (lf 253969) (lf 1008900883859898412) (lf 7231979457584931782704) (lf 253969)) (node (lf 65424633159703) (lf 116559775957036) (lf 65424633159703) (lf 65424633159703)) (node (lf 2023575) (lf 9150566961834990714964) (lf 2023575) (lf 2023575)) (node (lf 3318163) (lf 1071964472581062664) (lf 3318163) (lf 3318163))) (node (node (lf 14295408787) (lf 1008916277022687304) (lf 14295408787) (lf 14295408787)) (node (lf 106115624272048) (lf 136353669906516) (lf 106115624272048) (lf 106115624272048)) (node (lf 6510338141) (lf 1130525561656688652) (lf 6510338141) (lf 6510338141)) (node (lf 3244337) (lf 101164465569804) (lf 3244337) (lf 3244337))) (node (node (lf 14966579355) (lf 13422362648) (lf 14966579355) (lf 14966579355)) (node (lf 114912455598217) (lf 100062672142390) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642343) (lf 855780694075883568) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506533) (lf 8560226080294565445652) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221798021) (lf 11543085067) (lf 855774093852000292) (lf 13221798021)) (node (lf 97318390292621) (lf 900805692213379100) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901283135817486237712) (lf 1008911876761583680) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974903) (lf 6272631650169745866760) (lf 974903) (lf 974903))) (node (node (lf 1695879) (lf 1008906381418037302) (lf 130854635896894) (lf 1695879)) (node (lf 7010591510958326464662) (lf 126456051843126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 1026943867457142880) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 6051198665889813790732) (lf 3244301) (lf 3244301))) (node (node (lf 1677910037) (lf 981901276059746388) (lf 1677910037) (lf 1677910037)) (node (lf 15235375299) (lf 15435907174) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 138001058545686) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 1071971069919363084) (lf 3350935) (lf 3350935))) (node (node (lf 2617548835) (lf 94565516541976) (lf 2617548835) (lf 2617548835)) (node (lf 120410282221763) (lf 954863184077553718) (lf 120410282221763) (lf 120410282221763)) (node (lf 136355080093896) (lf 138001460543550) (lf 136355080093896) (lf 136355080093896)) (node (lf 3506545) (lf 7674593214670058078230) (lf 3506545) (lf 3506545)))) (node (node (node (lf 109960827576454) (lf 14228185172) (lf 101166210400294) (lf 109960827576454)) (node (lf 4228243499) (lf 9150449837458353291292) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 1026930673720262728) (lf 1728595) (lf 1728595)) (node (lf 16712016057) (lf 7010528434717234380808) (lf 16712016057) (lf 16712016057))) (node (node (lf 14026940557) (lf 126452897726522) (lf 882809985267433534) (lf 14026940557)) (node (lf 11584834534455803985946) (lf 112163071557696) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6241869853) (lf 1130480481410842632) (lf 6241869853) (lf 6241869853)) (node (lf 3227927) (lf 6493929530858903093260) (lf 3227927) (lf 3227927))) (node (node (lf 120407060603027) (lf 123152416636939) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907840344261) (lf 1116987273641410604) (lf 125907840344261) (lf 125907840344261)) (node (lf 125909316706469) (lf 1130525562596212762) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162443) (lf 8191048004439824875540) (lf 3162443) (lf 3162443))) (node (node (lf 1315106069256880132) (lf 1026926274868150296) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 100344827939109294114947084) (lf 1026926274868150330) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194637) (lf 1130525565817438282) (lf 7584194637) (lf 7584194637)) (node (lf 3441021) (lf 882787995034877974) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 936831191234428950) (lf 548869)) (node (lf 11611185285) (lf 1008916274136809496) (lf 11611185285) (lf 11611185285)) (node (lf 130306155323595) (lf 109958679560250) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906676941) (lf 138004682899536) (lf 15906676941) (lf 15906676941))) (node (node (lf 352267) (lf 15301959780) (lf 130854233096230) (lf 352267)) (node (lf 11215908654132681342992) (lf 8412634117704157593628) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698586323) (lf 1117002666804592712) (lf 14698586323) (lf 14698586323)) (node (lf 893021) (lf 1071950178929688584) (lf 893021) (lf 893021))) (node (node (lf 1204243) (lf 7516667915) (lf 130854634963006) (lf 1204243)) (node (lf 4094124061) (lf 126456722931776) (lf 4094124061) (lf 4094124061)) (node (lf 6241820701) (lf 1130493675550572552) (lf 6241820701) (lf 6241820701)) (node (lf 3195163) (lf 8559964867118130970636) (lf 3195163) (lf 3195163))) (node (node (lf 981871590588432522) (lf 125351439925259) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111747289221) (lf 864785693569187884) (lf 117111747289221) (lf 117111747289221)) (node (lf 1062977070778040516) (lf 1130500274499485732) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3490125) (lf 8191093040436098662420) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597575) (lf 1105944) (lf 7674611231267590848538) (lf 1597575)) (node (lf 1035927981061849222) (lf 125351842578456) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854109071898132620) (lf 1026940568519524410) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958563) (lf 5682263782215928414216) (lf 958563) (lf 958563))) (node (node (lf 112711552868493) (lf 94567328596012) (lf 909828291207708714) (lf 112711552868493)) (node (lf 12416606373) (lf 9150593952646429409308) (lf 12416606373) (lf 12416606373)) (node (lf 14295916693) (lf 1026932872743518284) (lf 14295916693) (lf 14295916693)) (node (lf 17249018049) (lf 855758700689211400) (lf 17249018049) (lf 17249018049))) (node (node (lf 12013756563) (lf 105562176880704) (lf 130855843004486) (lf 12013756563)) (node (lf 12886466718) (lf 125358016593996) (lf 12886466718) (lf 12886466718)) (node (lf 6376087631) (lf 1130485979237498892) (lf 6376087631) (lf 6376087631)) (node (lf 3260711) (lf 7010528436916257636364) (lf 3260711) (lf 3260711))) (node (node (lf 253975) (lf 900805692213133336) (lf 253975) (lf 253975)) (node (lf 44535120453701) (lf 1035922479409578028) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941351) (lf 1130500274902138922) (lf 135805726941351) (lf 135805726941351)) (node (lf 3277151) (lf 7674701299961603538964) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630683653) (lf 774704907143184412) (lf 8560226083593100328986) (lf 4630683653)) (node (lf 26941055131685) (lf 136349911810076) (lf 26941055131685) (lf 26941055131685)) (node (lf 1071978771065200842) (lf 9150503900445091135552) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1859763) (lf 7231799291609604079624) (lf 1859763) (lf 1859763))) (node (node (lf 385055) (lf 94567329038380) (lf 8560145030894435418160) (lf 385055)) (node (lf 105015777091751) (lf 11543593004) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843401) (lf 1026937270387376212) (lf 1843401) (lf 1843401)) (node (lf 3514795) (lf 130851011084296) (lf 3514795) (lf 3514795))) (node (node (lf 954848892909928580) (lf 109960491827272) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1597507) (lf 14630649946) (lf 1597507) (lf 1597507)) (node (lf 15101321425) (lf 1130494775867523092) (lf 15101321425) (lf 15101321425)) (node (lf 3424567) (lf 855760899712466956) (lf 3424567) (lf 3424567))) (node (node (lf 6509797401) (lf 15301640216) (lf 6509797401) (lf 6509797401)) (node (lf 14027399305) (lf 8043645207327418089526) (lf 14027399305) (lf 14027399305)) (node (lf 66527500738633) (lf 1130525564072607792) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391851) (lf 693636810684973078) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1122313) (lf 1105978) (lf 8560172045895129923620) (lf 1122313)) (node (lf 130304007577741) (lf 85769020981276) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085573321) (lf 105560633327680) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023655) (lf 8560027915313891016712) (lf 2023655) (lf 2023655))) (node (node (lf 139277) (lf 100063074762763) (lf 1044942878038360132) (lf 139277)) (node (lf 9076653868811560468630) (lf 13422362682) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350171) (lf 9150621013826612281444) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211535) (lf 7010429357724455305228) (lf 3211535) (lf 3211535))) (node (node (lf 32437539397651) (lf 116557561544788) (lf 32437539397651) (lf 32437539397651)) (node (lf 55531042054213) (lf 16643981424) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 1130525562327777302) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 7231799298206673846292) (lf 3547567) (lf 3547567))) (node (node (lf 12013838499) (lf 100063074762776) (lf 12013838499) (lf 12013838499)) (node (lf 981896882577490058) (lf 1008906379606097974) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 58830516477995) (lf 1130531062570352702) (lf 58830516477995) (lf 58830516477995)) (node (lf 3408249) (lf 7674638250666331865110) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 286739) (lf 3506559) (lf 8560199059796312801302) (lf 286739)) (node (lf 1026915284114751620) (lf 112157702848536) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713566560397) (lf 1035940071326974010) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040902862) (lf 5682227753418909384712) (lf 16040902862) (lf 16040902862))) (node (node (lf 1400971) (lf 1106026) (lf 8560145025396877279270) (lf 1400971)) (node (lf 105564995944592) (lf 8265096193911231774748) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728707) (lf 8412670172889455689804) (lf 1728707) (lf 1728707)) (node (lf 2105595) (lf 7674638242969750470664) (lf 2105595) (lf 2105595))) (node (node (lf 1812127763) (lf 918839886160166976) (lf 936856480001867844) (lf 1812127763)) (node (lf 1564735) (lf 112163608428616) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 138001058430984) (lf 14832853197) (lf 14832853197)) (node (lf 3326235) (lf 7010456379322219577356) (lf 3326235) (lf 3326235))) (node (node (lf 15944730714125) (lf 1117018061242564708) (lf 15944730714125) (lf 15944730714125)) (node (lf 7822338331541218279556) (lf 900814490990870572) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1062977070777794724) (lf 1130525563267301412) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3342675) (lf 7674593213570546450452) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1335443) (lf 94567328481304) (lf 8560081968405024210970) (lf 1335443)) (node (lf 58827831877675) (lf 100066027552796) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 1026943867054456890) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 828743704423596040) (lf 811091) (lf 811091))) (node (node (lf 112711552966797) (lf 900814492802809900) (lf 8191210146121038413866) (lf 112711552966797)) (node (lf 12349489316) (lf 85769424027676) (lf 12349489316) (lf 12349489316)) (node (lf 14295802005) (lf 112157703094348) (lf 14295802005) (lf 14295802005)) (node (lf 3187075) (lf 8560145008904202862600) (lf 3187075) (lf 3187075))) (node (node (lf 46730922074131) (lf 1116998270033264704) (lf 8560226109981379395658) (lf 46730922074131)) (node (lf 4362592305) (lf 136353133035596) (lf 4362592305) (lf 4362592305)) (node (lf 15101321423) (lf 1130496974353940492) (lf 15101321423) (lf 15101321423)) (node (lf 3195179) (lf 1071950179198124044) (lf 3195179) (lf 3195179))) (node (node (lf 4228112411) (lf 85769020735512) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453641) (lf 1116987273641852972) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108013067185963174) (lf 138000118366250) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3440993) (lf 8191237155624174780436) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074084997) (lf 900805696709787676) (lf 8560054952304818077732) (lf 11074084997)) (node (lf 24741897609229) (lf 8264916049926136627228) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192783) (lf 954868681233039424) (lf 62128917192783) (lf 62128917192783)) (node (lf 958565) (lf 8559964864919107715080) (lf 958565) (lf 958565))) (node (node (lf 1187979) (lf 864791188308672523) (lf 936845484885590064) (lf 1187979)) (node (lf 135802102669463) (lf 105565330604086) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711950549) (lf 8412724223781565628506) (lf 16711950549) (lf 16711950549)) (node (lf 3211529) (lf 8191291192222633558024) (lf 3211529) (lf 3211529))) (node (node (lf 10256632915856673923090) (lf 1008918476045942860) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 5033746499) (lf 15033253984) (lf 5033746499) (lf 5033746499)) (node (lf 17248821457) (lf 1130514567077117972) (lf 17248821457) (lf 17248821457)) (node (lf 3440955) (lf 8560145011103226118156) (lf 3440955) (lf 3440955))) (node (node (lf 6510092313) (lf 16643981336) (lf 6510092313) (lf 6510092313)) (node (lf 1663051) (lf 9150449851752004452406) (lf 1663051) (lf 1663051)) (node (lf 128108608659657) (lf 16845832262) (lf 128108608659657) (lf 128108608659657)) (node (lf 3539307) (lf 7010501420816051503126) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1188989885118226436) (lf 12885426187) (lf 8560226089090658467876) (lf 1188989885118226436)) (node (lf 1062946280693907596) (lf 7527136358968959959068) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085524113) (lf 918844282663174216) (lf 123709085524113) (lf 123709085524113)) (node (lf 1693419988264583272) (lf 7231871349203642138632) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3288473609) (lf 105557411708939) (lf 127555697705030) (lf 3288473609)) (node (lf 16711688377) (lf 15033172026) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675162) (lf 126451354255462) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326223) (lf 7674512144379207122956) (lf 3326223) (lf 3326223))) (node (node (lf 50031738740763) (lf 1008926169741606923) (lf 50031738740763) (lf 50031738740763)) (node (lf 112713432342723) (lf 8264961094718503436332) (lf 112713432342723) (lf 112713432342723)) (node (lf 107598678058756990325784612) (lf 1130496975293464602) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3342661) (lf 8559964871516177481748) (lf 3342661) (lf 3342661))) (node (node (lf 15235080355) (lf 119852807700504) (lf 15235080355) (lf 15235080355)) (node (lf 51132727140427) (lf 100063075188790) (lf 51132727140427) (lf 51132727140427)) (node (lf 13355929156955920744490) (lf 138004682801220) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3506553) (lf 101165136658454) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1106053) (lf 1105931) (lf 1071984264730181654) (lf 1106053)) (node (lf 1324087980348203042) (lf 1008926169741606936) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 114912724033677) (lf 981901273039798330) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040902862) (lf 828739306377019400) (lf 16040902862) (lf 16040902862))) (node (node (lf 42334217805837) (lf 1138800) (lf 1044926379994955814) (lf 42334217805837)) (node (lf 12886352016) (lf 9150539909450900865052) (lf 12886352016) (lf 12886352016)) (node (lf 1744981) (lf 8265123241897275113548) (lf 1744981) (lf 1744981)) (node (lf 2105565) (lf 855785093397463048) (lf 2105565) (lf 2105565))) (node (node (lf 5570256915) (lf 981890281211904064) (lf 8560226106682844512324) (lf 5570256915)) (node (lf 4362592311) (lf 125357748158536) (lf 4362592311) (lf 4362592311)) (node (lf 15101304989) (lf 1130514566271811592) (lf 15101304989) (lf 15101304989)) (node (lf 3244321) (lf 7674539165976971395084) (lf 3244321) (lf 3244321))) (node (node (lf 121506572181645) (lf 9329049706) (lf 121506572181645) (lf 121506572181645)) (node (lf 8412670172896167501956) (lf 954857686519414828) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 65427854647335) (lf 138001058676774) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490133) (lf 7674638249566820237332) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1089541) (lf 123154362794008) (lf 1044936278955327514) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 112160655638556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 1117018059967332410) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 7453151213295266594824) (lf 2056439) (lf 2056439))) (node (node (lf 7527046286980976582794) (lf 981879282806915083) (lf 936849889374634032) (lf 7527046286980976582794)) (node (lf 12349374612) (lf 105564659515436) (lf 12349374612) (lf 12349374612)) (node (lf 1728663) (lf 8412697198885266473044) (lf 1728663) (lf 1728663)) (node (lf 3252619) (lf 7674728314962298044424) (lf 3252619) (lf 3252619))) (node (node (lf 10182981044251920580612) (lf 954873081494143048) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 141300197744825) (lf 126458065109076) (lf 141300197744825) (lf 141300197744825)) (node (lf 1008928926708908190) (lf 137998105100300) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457325) (lf 1071953477733056524) (lf 3457325) (lf 3457325))) (node (node (lf 6375858207) (lf 12214255640) (lf 6375858207) (lf 6375858207)) (node (lf 57729259970569) (lf 954863182198292534) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454243941) (lf 1130531061228175402) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391845) (lf 7674755343157132083220) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221601413) (lf 85770967580700) (lf 101166076182564) (lf 13221601413)) (node (lf 90673421238059478307651596) (lf 7527091322972686172188) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192777) (lf 8412697187890150195264) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147495) (lf 693629114103578632) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302667) (lf 981884780365135883) (lf 104465953243198) (lf 1302667)) (node (lf 105015642742935) (lf 119858981978166) (lf 105015642742935) (lf 105015642742935)) (node (lf 52233044189259) (lf 1026940569324912730) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326217) (lf 1071984263790657544) (lf 3326217) (lf 3326217))) (node (node (lf 12282159251) (lf 112159246647372) (lf 12282159251) (lf 12282159251)) (node (lf 14161584323) (lf 15301689444) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 1130488178931875862) (lf 7181475939) (lf 7181475939)) (node (lf 3244351) (lf 8191264172823892541452) (lf 3244351) (lf 3244351))) (node (node (lf 10625756967207314849808) (lf 1008900880973791256) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 99739700883462732043010058) (lf 8265096208204882935862) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355080093924) (lf 138003608961118) (lf 136355080093924) (lf 136355080093924)) (node (lf 3441009) (lf 828753600967917590) (lf 3441009) (lf 3441009)))) (node (node (node (lf 900799099506311300) (lf 13422911560) (lf 7010555472807673069606) (lf 900799099506311300)) (node (lf 3288719399) (lf 8412580074508629049372) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322190992) (lf 1008916275210747976) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303956299961) (lf 8560036922513145774088) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 5436219409) (lf 112159514787898) (lf 999913478834339920) (lf 5436219409)) (node (lf 34638576050203) (lf 917562) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321755) (lf 16845283398) (lf 6510321755) (lf 6510321755)) (node (lf 3277077) (lf 5682272791614206427148) (lf 3277077) (lf 3277077))) (node (node (lf 85232590957989897477251082) (lf 1117012563415990362) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125907840311491) (lf 1008900880973905964) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474425541) (lf 137999044624410) (lf 128108474425541) (lf 128108474425541)) (node (lf 3260743) (lf 7231817312605183361044) (lf 3260743) (lf 3260743))) (node (node (lf 1351717) (lf 7516667928) (lf 1351717) (lf 1351717)) (node (lf 59928820162629) (lf 954868679756480570) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742797) (lf 138004279394374) (lf 7315742797) (lf 7315742797)) (node (lf 3375485) (lf 855766397270605846) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1597573) (lf 9060614155) (lf 8560036932408750424090) (lf 1597573)) (node (lf 10847144912193109418018) (lf 123152416636952) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 130305886822541) (lf 116555346772026) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657386792527921200) (lf 7674476113383164837896) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 81000834017453136398098442) (lf 819749693805658123) (lf 1071984265803923494) (lf 81000834017453136398098442)) (node (lf 1466531) (lf 981870488190664732) (lf 1466531) (lf 1466531)) (node (lf 12544308434414017740820) (lf 8412724216084984234060) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 25636552798) (lf 999900281473581064) (lf 25636552798) (lf 25636552798))) (node (node (lf 14161191059) (lf 1035933476740448320) (lf 999910174259494982) (lf 14161191059)) (node (lf 96111964126363120197550110) (lf 136352864600136) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8265136760400524181660) (lf 1130531058946473992) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3227941) (lf 828753600296828940) (lf 3227941) (lf 3227941))) (node (node (lf 990878240020267148) (lf 10469212184) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1468229558448218178) (lf 1008900882047959084) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 128108608643239) (lf 1130514568285077542) (lf 128108608643239) (lf 128108608643239)) (node (lf 3473755) (lf 1044936278552674324) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630585349) (lf 136348502523928) (lf 8560172040397571784730) (lf 4630585349)) (node (lf 11544125578) (lf 125354795368476) (lf 11544125578) (lf 11544125578)) (node (lf 16040730831) (lf 9150485886046581620800) (lf 16040730831) (lf 16040730831)) (node (lf 2056419) (lf 1071938084301602824) (lf 2056419) (lf 2056419))) (node (node (lf 385041) (lf 1035922481355735084) (lf 855780690921766960) (lf 385041)) (node (lf 11437512784544503578662) (lf 119858310889516) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135254830104726) (lf 8412724220483030745172) (lf 135254830104726) (lf 135254830104726)) (node (lf 3326211) (lf 909801896486158344) (lf 3326211) (lf 3326211))) (node (node (lf 10537312389) (lf 1026930675263766600) (lf 10537312389) (lf 10537312389)) (node (lf 1153027620231119024) (lf 123159932829786) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6510338129) (lf 138004682342412) (lf 6510338129) (lf 6510338129)) (node (lf 3260721) (lf 909828289194442764) (lf 3260721) (lf 3260721))) (node (node (lf 12819095703) (lf 13690830872) (lf 12819095703) (lf 12819095703)) (node (lf 15638012101) (lf 1116992771199549494) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243913) (lf 1130507971886301232) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359079) (lf 8560289130689348747284) (lf 3359079) (lf 3359079)))) (node (node (node (lf 7231862348606289805445) (lf 11543863340) (lf 7674701308757696561188) (lf 7231862348606289805445)) (node (lf 130304007577771) (lf 918820090991296540) (lf 130304007577771) (lf 130304007577771)) (node (lf 101553901350691461298487312) (lf 1008911877164236864) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986798647) (lf 6493992579054663139336) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695903) (lf 1035927978913873974) (lf 107764488126532) (lf 1695903)) (node (lf 9076653869361651925158) (lf 12214681654) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287955625001034) (lf 9150612004428334268512) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3260685) (lf 6124985642184786214924) (lf 3260685) (lf 3260685))) (node (node (lf 13745439023113) (lf 981901276328181844) (lf 13745439023113) (lf 13745439023113)) (node (lf 1017928978064244931) (lf 15435956326) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15369789603) (lf 1130507970141470742) (lf 15369789603) (lf 15369789603)) (node (lf 3408193) (lf 1071984264059093004) (lf 3408193) (lf 3408193))) (node (node (lf 2885984291) (lf 1116987273641295896) (lf 2885984291) (lf 2885984291)) (node (lf 120410416439491) (lf 9150539923744552026166) (lf 120410416439491) (lf 120410416439491)) (node (lf 136355080077512) (lf 909831586185822270) (lf 136355080077512) (lf 136355080077512)) (node (lf 3359091) (lf 6494019608349008805910) (lf 3359091) (lf 3359091)))) (node (node (node (lf 109960827576452) (lf 14630838362) (lf 909828290939273254) (lf 109960827576452)) (node (lf 4228243495) (lf 8043681221830785957916) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 9150611991234194735176) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410315186360) (lf 7231889363602151653384) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 11879456905) (lf 126453166161978) (lf 7674728344649111994430) (lf 11879456905)) (node (lf 11584825526706189451290) (lf 116561118134336) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510321749) (lf 666607519493423112) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 7010438364923710062604) (lf 3277079) (lf 3277079))) (node (node (lf 711654513434574986) (lf 123154631311456) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125908377215173) (lf 7527136367765052981292) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307766132933) (lf 1130531060154433562) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195211) (lf 6272631656766815633428) (lf 3195211) (lf 3195211))) (node (node (lf 1315106069726666756) (lf 105560230330392) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 100344827939107644646129676) (lf 105560230330426) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194605) (lf 138004682850378) (lf 7584194605) (lf 7584194605)) (node (lf 3473789) (lf 7453367393773962166294) (lf 3473789) (lf 3473789)))))))
set_option maxRecDepth 524288 in
private def p38332 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48960d6814ea4431acc02a8061244947c635986bb04c637241308db903c209d415c922123e148969278074a3370a1c8cd82168e0b1fcc39046fb8d661aec1318dc904c236e402a924f0d1e0c9c1a2922523063482359c6b301ae496a359cd3f0d76495c07380830d221c146dc8271247e496c06d81c3037e06ec7048d691b020634359816102ba4972359c10f23c647e491680cd04f6369411182b9029e1be437d86af0d661c4c38381d30a4605d292dc6bb24b6495a92ecd551a4201648d1523f8d76495c91f925ba41e0c9a91fcd3f0d7600bc9148d81031a1c146dc869104e2078c6d2827b0066039c8fc80830d02037c0e181bf07d238246b48dff23c6043c26e923ea4b31fd438347059a7e1aec92b80e723f2020c122868104b6090c6c8802f0066010c9148d81031a026436c86af0e0a496419380df038606fc1f48e091ad237fc08784dd02e9496635d920f24af1a4492ac26f04e649460479250a49f1aec34880cf01a60c9c146924f04de494e139925183ca090a927c6bb01a60c9c1468dc9065a477406a80cf048a1a3c34080a701fa0f9470383451bfe47e416380891b4a09dc39f524d87d61a0420784091bf237bc703843106920e9c9248e09088214dc29c9170a4971fcc3b85249886206c4923c0cd0dd2491635b87750735490e38392418fea1b9a91fc1750e0e1acc91ec6e701991aee35d8dd8a4771c4c0e9522d821e48b28eac68f23a948e619380e1065a10b491bc1d1019a47a438952358d0248ce0468182a3cf479c0c6808b1a7d4786321863700c6019417191e0a44b03cc8fc8275010e48940e181bf037638246b48d8123c60584918c10f245f0334916c6e924571adc37e8150a44b09d4043832b064e0b24163832d1ad236940b081e1244948a60dd91c8a44f04640ad522581e647e40e887130e2e1abc35b86e50e421b44066821900e60e646fc5221842e1c8435786cd01de47e491081612447000c035522182c2053c10b921f8dfe1f44393521d829e01ac90dc6f924331fcc36646bba4320ba435d920d1b721a4c19380d301ae06ec1478dc9048e092c6c88d3f055a01540cd80b0a4331aec9068db90d260c948ee91e1065a0cd46e491f901e6091c1258d911a7e0ab404580550162355403a8189033634840dd91c902c600ec083921783a2485609992138e2a48463fa86f2a41f0cd46ec520d811e08fa905c40907c94636048918ca3871af439446bb8c8218dc8e186bb2413070c25f46bb8d760c9a903c04b00e9481640492038ff61f1a35dcdd9065a2b1c55a885f047e36e4118885d0d022afc8fc83351b921cfc0798e0723da10b48f183d30d7638246ff853708da0f928e1cab510be216c3408abf0d261a3c0df91ef1b0205ac516819d033604648e191ff068a4806164815aa3ff03ec14951fd8e52033435e86eca387470c19251ef8d0247ba8fdc3c123b147e60d18681034a069c6c08d6923ef02348f751f5818e47ce0f08216a3e3470c6b451ef8242061a8f6c28723d7033439c91e98fe61b9239fc0f7050e1ce435786e5019a10c46fc46bb8d0203cc14387390e7e1abc35d86e50e3203348f18e090a6e14e40ea818923ce060c6c051e78312062c0c68d551a7e479602980b0a3c710e46fc51e181b60caa8efcac90b7a2b128eec0d30655476e03281e304454766030807a8fb301940f182248d8b1b143ec51d7875e16628eac0ff23a70d1419351d18d2218fc02780510b19473e32a86a1228e19ba8e6c0510779472e2248420a3931a048e3c08d030d452e32a914aa38b0b1c6ec51c3859237623a4c0df064d1b26364874883df07b40f7864a8d8f1b1c3f740a5814a10aa365c7e50d9620148d7c6550d451d868d7874a8d871fa436187610665470614e82b0a37f463c01a51bd83ca015410751bb8cba1a8a8dcc541236f1e443fd87aca36b193433951b38a1e1a6a3c9c7eb0f2546c63d087b30ea51e6e403879aa35f201c3f251ad8d861d1c16051ab805e00c42b251a98a3a02940ce51a78a32181c1c2842088f715043f487eb0f5d11c623880d508f5469600d8031071d08f604781e50479468e03091a181fe01d28cfc061079601ea8cec6a50bbd466e39087f30e71466606980d50a6d465e3bb91958fa21bfa8c9c0d901ba00d28c8c68d0f721fac3fe518f83ce07a4325518d88820fa28c5c67d09a5462622280e0a30f14542135185885e117a8c1c06100e9460603083c100ed1e8e3f987a2a2ff04640a3517d8a2a10aa8bdc60b0d3545e621e8478a2ef018407f8078a2eb01848b9c3c300f145c61cd916f88b645b63b8854b8fe61e222a2c54b0a8a1a6a8b5c43d08f2034c29b51699a2e137468e516781220d548b343bd80c204041de8076a2cf100c21d83e0a2cb123c248864922c60aba3afc68d06661fe43fd875ea2c708341028034a2c3182c320915f8a3a1a6a8aec8070fed08ee0f5823aa2b717dc1e885eca2b31934338856d22af1f9c3dbc7fb0f6d455630591538a2a1a6a8a8c4fb07a213928a7c4f709c111be233846f01c1453632686550b5e16d48a5c67122931a848a3c7e5228b201c40251438c9a450632c867294f729ec181830b14d129ee53d8307180144fe244848b006944ee89d913d8bf22d8a89dc209159144e614d831106060be21fdc5fd0a020fea337c64d0cdd44de22984571945) (ReplayFast.packedGroup 6 0x1c2a989c6d10db94c46087814ea61f0bdc11a530d83760c9a985c08704694c260dd82e69abb357406647e98c9a1fa2983d1c902360682982c303062a0cca981c8090e9b1fec3a6530181da069c0e8814f25ff498c38b4d41a392046c8f7816102c6350297dc06125f54bce3c692e38eba1b8a370c7310f521b82945c08b01f6098c94546bd8d7a1e32338c67125bf1a343f387fb0ff1474e06691d300d94ae600d804b1abf06840c24d5d8fa21baa6abc0d301b649a26a1c6151ad1223e32692f28d8f1b1c3cb47e98caa19c23cec64325bd1d2e13181a08e871fec3ce46858fd61fa2339c6ed01990cc66ba91ef1abd060e57a868f03060c3c18a831916122b7c17483408307272c3a58331111e224c34986811aba350c09681630ce60b246ab8d03037648a40c1801b257119ce6ae8af515be0c9414d865d05821d0c3a288070ff61f943a682fb0d0a19cc9714d43a5fe06fc8f782c902b604646a152ff9aae4b0c6a04d5d9aba4bf68f78d728e971a045a2874b1396073c0ae8b4f099213045b28b390c9a1954979c67308fe13e43f3849d0f231fec3c8474b86622c243a5864305624b0c6b9474b866a4bf4979874b25c54bf657a888f060a0c1c5638a4324ae028c0548075139605840ae8d05258634023a5c6550c9a1d2c40387e50ce50cc66ba91ef1abe0cc444789cb02c205746888d4b25f703fc93452f395ea4b941748ade866335d48f78d5f0d1e0d0c6df8b09066209149778dab04964bec69a43319b7e0cc46ba91ef1abe1a4456392f304de4bee9738d4b02ba272a979cd7523de2bd444986430c6e08ac17e87550ece2044350865d241e0b9c56f4bcb865a2f2c97952f996f20c545c352f797962ffa97ac3351ae52f2e18c831517954bce18b8bbca5e349dc2c8860ea5df023411f52ed83760caa975c5b922b147be0dc91eea5cf023434092e6a5d302343408039007634d46a592e7823606540c252e585360c6417d52e385de2d92970c43f0c291bce37987f50d9d4ade95b8166a5bf4b0c15851d581a647528b4d1691a094b7622a83d11bf54ade90692090c6e190c19592b725ba0b8c8f7922d25a20c9c1968681156a2afc30a842d088610fc22292df23da03dc7008dfb09ba35ea96fc16f0a5235f296ed20906560b5c96dd2d725b3111430a52d78c6e190425f52098c6e19040df9208a5ab043c94e52d3887e0382968c27504ee364a967c4450a6d4b360da8154a5970d3c00a52c9a5760caa963c0f924fd4b1630a8166a587046c91451e581a6035c8f24d29a58634940c58d28a58706440c68d42a583018403a92bf81aa1852900c063037e480295ec42d0c294ade0b392b72577037c30a52b9a542068295bd2b7065536160d381a51aad34ae6c28d2b1a5d4ade1748326a33f013c8cf52b58a8e14da37dc08f047e090c12281db0df54ace01c809aa5630334957d25d23e54ab63f18724a55735646a48d0b2553057c0a74d8584aa092c6c252a78e2e1b463f186d0a54b06fc951c2c906554a8607c8074a53f05840e8529d819a497c0aa529b81ee033294cc8070e954a5e06f832aa52b1a0404883e51a6e10246f94d2b848e34aa949c03b00d51b6e3fa86daa3d747ac1445291857247ca8aec6350d1a45743ef528f8d462016346915d10094a3607e928b80aa02c2944c08703c249dc11b92878e464a163fa872ea4bb49743925283834a0634066809b25031b943f986d8a4ff022c02580b0a47f018c03b920b8d26012c026819e8e4310ec90546c18ef61af606686c10ddd1abe39087290d5e1af43668779247d49f637480cc8d6f033437286e90d5e1adc3668775247f48fc037527b819a0e7437492798fc61dd293bc1e10431482e0458681241549d61a783a2a4e700bc1215271842e47cc0ed82431b4d47be04691eea4df1bf40a7526d96c608bc57b526b80d6000c0a74d4580ea01340278d448e771fd439d5269809a01d2933c09108760382932d25f0199496e92d80cca4c71f8c37e526180ca01d292fc6fd24bb1f8c374525b8dd646540a747418d7a1d02927c1ad0362359a91fc007073948b604280871add48863f986f8a3f301ac8f4c0cd23a747a4366470b80ca0b1c11146bb8fa21c2a359c0d323a5059e34886bb0d66022c0b3872d23f209b4907c1eb048547e63968dd923e30cd416383248e5b47e439651c585720cb48cd472d82ce36446d281dd0d66022c92786bb0e5a372412e8db9010e09ec8f891c506560c9c15c8335042e1c943f191e10dd2038421680cca38b1aec359825d1b7209ec04381c31c12478c06686e90d6e1c948f982b9238947c6359924f01da34840259182a38b483c192472d82ce36446d281dd0d66022c35d82450d220a041368243005e48a46c080850e5a03cc37d472d8d66022c1218025249e10b48f180e10386382237dc277019a47b4374832d0d6e0c9439282b9042d059e35986bb048a09841318db91b92021c13a81670346070c70491e301e6033437486b70e4a47146d291ed23e60cb415c832482cf1acc35d82630d1e059c1958327058e0d120b3c6b30d76098c6e492211a4203bc1308db91b4a078437d8189246a360402a924f011602cc13a8087048a47e48f88325065a0a1c39f87391c0e1abc20b84090d5a1cb46f78dff046a00fc1a581670029486690c8720a38b01940f191c50445)) (q (ReplayFast.packedGroup 6 0x13746b1536fa6c637a2189c313257637e2189c31303860c4c0df92d686270c4c95d8de8a6db12bc269536b87d60f929b2c18b1a914d0e0af81508e1305840a8431386264c6c95d87091b711d5e1d5806e8e134aec9b2934306264c6c916870903464d8c06686e70fea1cbc17b8757046a09149b54757a5764d9417b934306264c6c916870903464d8c06686eb0fa21d643ab80d301b6076c98d936304460ae4935831ea6d71d5c9b4c0d305254d9e114828f05720cb418f5331819a1bac3e887590dd21f8c3ba86e70fea1cbc1d58349073a1644112822903b60ae411a9331063d4d969a18d80a6c709f46dc53618572088a384d2bb06264c6c9a181a3087210c49aa8d811b72059c7048e070e4237a40e08d3f05ee35a40c681610e114d7e1f48db08a9714fc2a5535d8da21e2a3abc75701be18546e45359831a29721eac30d22b908e613e82f70022004c0bc83d504711ade1d886b6a6af0ddc2c6475781be18540b393570626037c30a81670d1e0d0c9ac935d26364d3c9a186911bd236046dc935104da078c189931b26864ca46c081a301b6088c6ec82b905960c7c6b4875702c2043c937c7e324dd4d7606f86151bd20a1457280df0c2a4d0c189931b26514d6e6ac930182c24c029acc3132636037c30a81670d1e0d0c9a1935718024ca46f45357865e37a2988c16126214d566fc84351bfd4d4e37280cca6a30cbc17b8b70a69f4cfc13c8daa8627037c30a8312a69b078498e4d4385ee3092189c313037e350c99ccda504fe37a26a1c0ed062606fc6a193430346035c6d28d811bd238248f18085019a1b943f9871b267236e4121823f03b607941228d91269300f40fc5339a686360404281a323c6033437387f50e5e1c1c06f80d301ae1a0417b81e1046a09148f3817302ee004400184dd1bfe0f941f48df907d60d549418def1a7e0eac39092491c0d4c768fe82189a870704189c31301be350a959c14309651f863fd87e10c69482618a8acca3cb078417b82450469356e18b93389a8f1a045e3831917f10c4e904831302c203b49a181a31ab6351c9a391e51aea36fc087931126021be40c4818d0fe64acc69a86cd00da4a2c01e8d88a3cb351c0d181611ab603b413f921c9a8f356c9a1831302c203b40d18d6b1b32043c988931d26021bf4696818903161f8c6a3875723ca4d246c9827d24570bdc18f4d5b8626356c9155349848a4c841308d951b0609e439ec03d050e01ac368873ca63b4d0c6b580850626058407681a301ae06340e887090e320bdc3e88d930dbe08fc1228039013148ae06f931c8e13043c042870902e5356e9a1816101da068c15d8d75021e356c6cdc189245607426add343057635d404280ed0292068c06980d725664d346f1934f006e00e401e803f1a6a36246ed80b101664a2c122840f1ab6378413b842f23d90c4e0b080ed02924d0c0d180d301ae0cb418982b9064a366c15d8d75010a4d24959934d1bc64d3c01b8039007a00fc69a8d891bb602cc945840f1ab6378413b842f23d201ca9a7d3431aea043c0b080ed03464d3a9a6d2b3268635d4087816101da068c9a6934f80da1b343f986f902a14d3606980d7006e00e401f8d35269a376a959c3a5269e378c9598ddb075637729a7c3af1bb94ace9a18d75021e02140b080ed0346037c06981510df21fcc36c8713269e074c29c847307d6105c9598d34a69f034c06b818b031a352c69a8053269b105c0595349a6860ae419282bb1aea043c0b080ed034606249a481d3245748ac38b53498d264d0c0ce82b9064a0aec6ba810f02c2068c06f80d30a72054437c87f30d9a4d241d28ddd07560ebc6ed8de3082e11ca9a4c161263f03b40394709a4561c226cdc32d06260ae419283171b310c4e196816101da4d0c0d183131b3635ac04293110df21bfc3f987d10d9a1bac98f80cd2692360c9a5c03d00d54d2607680d301ae01ac01b80391a5a4a2c0588d9504c24b426cdd3430346034c9a38d9b052e35c26cdc1a3268e366c0b080ed26221be43f986cd266a34c401c806aa68f0584076827724394d166dc932b1b210c4e1898693268606746cdc1610346366c98886f90fe61b3437f87d10e4e058407681a301be4874035827704f6001401e8d8704364c842c886191b71366e0b080ed2686068c90e827704f635c49908d6e86271a4c9a1819d0312058407681490346037c06b86811ad6021408793110df21bfc37e87f30fa21f8c36686eb0e1205cc0ba83131b3e0f94390840f1b3a36846cd83af179700fc0364313810a068c321863709ba368c0e182e71b322f2c18983d301994d0e0de9341a3de4b5a99fc27d04ea36fa99ec59104494cee29f8460a4d70cb414b525d8b46186290ed25d0f521ca410b800f000a487292ec6d50e0249aa10ed25d04394ce6340831517714cde0b08152a66b034c14b5333863223ba998c32d048a0a3a997c4370199356e6df82bb1ab54cb69318708a483005406692410d611cc63d487309b0f361c9288da6a6534ca46c0532b83ca4c5a994c2f71b711db63f1876ca64f046490053258eba1dea991c335052d4c86045825d047d4c7e216931d8c2a3692940d2810199490e17b80cd248605ca2a5c0cd08c2152c37246f3807603b40c5806d0de604ca98dc08f241d4c6607d828ea62f023c12d8240a62b4a9c0e8470b83c6) (q (ReplayFast.packedGroup 6 0x1b9c37487f50fc61c1c3ba93c107354d960d780d9010a00bc0838119048605e40ba82f726c94f060d78169010a00441a7817905ee362a9dfc5370a8e37ca9dec06d000e0e6a9ddc0cd0dca1ba43f987e30d9a1dd41cd93b9800e01ba9dbc2d7065537b607d924c82d305a46f693b58c2a37a29d1c681273b02441f441699bda05a49bbc4451bd14d661d79295869e0e6a6f6c0ed1bd9493603280e09bdb05a49d18441275a37b40b493a308824e7417b827d08621854048868102d211041f48355062614dc1f2808502ca1a4c6f7924d26ee381c1d58469033a4d626f6c68102d20c4c9d184410a6e14e404883e906aa0d1c1f283eb273a09f40d78085019a1b9437487f30fc61b643c487751bda37ac01f93b11b824ecc94a824b01394ece1da845aa763024434083e906aa009c1f286912712038407d917ca6934c4425d8d609bdb4d241cd83ab0a8e37b29d1d3a3085a4ebe30a9354a7474e8c0b493ab275b18546fc5311835e021498853ab888a37e29d4c0d505251f1e3e387fb274f202434f53a382d24e8c9d2d2d91bfd4e8e9ce827d010a06bc06686e90fc61dd437387f50e5e1c1c0b4823926920c4c340939f0a6e0e8c2c886192743151c703539f887a1114703539d82d21a049ce809108820fa40198243270a36e29b5d31b069e4e7c18986810a6e0e6c1d7936aa73f0d3c98d843d1b664d261d7839a8e37023c37287f30e3608fc121824503b607949a48d82a73b05a496c8dff26aa36e4047920f061e4ce40d78085019a1ba43f187751bf24e6e1898681069e0e6c1d78e07087a4ad29a2c6e90fc61c946dc808f241e3694187933906264d140ee8243042e009401782b90576056c6b45399857648729cbd3971be210bc9708df2a72f10d421892e11bf54e4613c827f1b294e3e6ce8daf011e090c0ed8218a6d7151c6d94d8ba5c2362a988c10f25630aec94e416982d238249888169256237a40d88085272209f49cb91e304fa033437487e30eea1b943f987890db237e46e4938f01221a049bb8e07049610ec9b5935ea72f0c4c9c491e3019a1ba43f187750dca1fcc3c48df9271e381a9cac0d5052d4e4e15c832aa71302443409388a72303940789376a71310ec081938907d14e3e1d780910d02148c1cd845b068e0fac1f3537586560b5c25f531182d24c446f4c1671bd11d5e6fc8def007e1d5a988d2b102d24dd4988937da63636e29bac0910626038c07780e501e24dd4121802501c210ec6e293211a754c460b4830f26724ac48f181b1010a033437287f30db24c429afc03901394c46048808506261a046dc823f0486091401981e507ce36441f5924d007a027469f52b182d213746ff4169a70a4b840b44dd781de10d435b416982d218520b7c42f069e05b61d7839c82d305bc6fe8e0101b237d41a783af26be37940b48db502da375c9274d8fa3e64de4357416d86260cac1d7816f1bfa0d3c217937d057237f421780f1010a1dd43bb87e30fa21ba437f80cd04f6368c16b931126e105a6189832b057238040788085241e090c6d181db03ca363c01e806f0d9a1fcc356801502da05a4958535f82de37d41d7834f01b210bc0788085035e4d7c6da827d2707033437487e30eea4df61ce93798b2218429afd20f0486368c0f2827f26f6363a965c24922b94a9607784390b261ada924d379019905be30a816f09ba18dc3208443270612fa0b7d2e102dd05c60478243004a4df20b7d38502e209f49af84dd036205bc04293711bf6043c0788433019a1b9437386e90fe61fd43f187890e0e1cbc3ba81730c2a37ec21980f101b2037406a8df1075e4b2c952823482e313740d880850d0205c492480910886009c1f4535fa5c24d7a9c6cd3904de4e061259350a6fb1a44047823f048603840f29380a6bf018c0b7924904fa4e1430a808509ba37ec07881b10866033437487e30eea1b9c3fa872f0e0e1b943f9878900c6036406a8df1075e4b2c11a92a502e64cf6008839aa597076c00981e1073a4cf46cf52a583121a4c3488245254a02c405b805708414a966fd84331a72025c291845aa49313740d8808502e24dfc9248dae82e337ec2198d8b1be105be0b7816b02e24a949af8d6706264b2c9be8de4a7174a0404c5389804e03829afd38526bd4e1e12392b6a6bf4d7c26e92a502e205ac18993711bc24df6195832705720cb4980535f89ba1a0417b937d004a008401380dd04864d7a952c17102de4e1c9658de51baf4a946eb52b19c02021421793891b6a09ec95853899c0210bc1e7808502ca1a4c34886fb1b8e4c8469e8427033a0fc451b52cb810a0bdc6da808f241e4dfc1218da31bfa076c0f2827f1b1e00f496592e11c014b2e078842f019a1b9c3fa86b1259637d29c3c06326fa13749c19385888618529c1cde1254a37429bec4dd05ee4df46d7937f1be14e0607e8272a6ff023c12180330d02110c1f4537d85ee05bc924d2e10872137404283130d261a043488d8b0122110c1f283e900660d1c1aa842b01264df4924824326e9492604280f1075e49229bec27901c2090c07d8da69b1736c46fd80ed011e483c12183af1b3e079413f8d8b26f7033401e93798dd21b4403753779a7e1c8470353759b6a34bc6d984dd0e4236c2189c0ed06254dce17b8178a3cf37a48f382f7048a05e400782348ddf1bbc06653719ace) (ReplayFast.packedGroup 6 0xcac15c8443010a033437487e30e4a1dec8f98d9e8ef7021406686e90fc61dd46c54771980a110c06c83af07aa02143bd824303ca36246c382771b3e360c01e806f0d9a1fcc3b88d8a9b0f0f546e18d87069e00f40378dd18d9a1fcc3b8839a9b1303641d78313064e0cb43bd823f048a033437487e30e4a47b4189832b057203649388d948ef7369c6c982770ef534de17b8aec980b110c06c83af07aa021469b8c05048607946e88d991b7e362413b937a9ba30f54042939119f534de22183d5010a34ce99f8cfb9a660332602c3d5010a369c6d58d9304f21dee9bc91e487ab0c4c1ea842d0ef6301430a91e326ee37d2602c77b085a10d421c8c0527124eba602c6811c0237ec9d885368ef710b43408431085e34dc29b93b11be10f560d283d5180a4eb46fc843f1be50f561ea92c507aa1dec189832b05ae33ec0b34dcd819a4d643734cfb8c6e19046e843d587aa18546f480850ef64c6c60283d50c2a4dbc066806502d20c4c340934505ee23e407081031c0d0f561ea8c0519f24e7c7044cf9888a10fc70043d5980a1dec98d816907aa4dbc6f48085019a1b9c3fa877f0e5e1c1c06a8c050ef601940b48681268a0bdc615933102f205dc34e8def0022003c08b811519f6381c8b382351bfe0c342fc85e723ce0f5a1eac0850d02110c21f8dfb1bc633e46d9834f04fa0bdc0668c2b0dce17942f3869d0fea1c1c397877f02f20f540bb4c05834a37341878c052769373660293ad180a1dec98d8085075e4b8c30a936f019a37a437487e30eea1b9c3fa87070ef605a404283130d02382429b93b1073637340089372a5c71dec98d808526ce4dbc0668de90a424b8a9b3cc050c29152e290831b0a954bfe97f81d6980b30140b38641180a1dec189832b05ae18dc6e8c445097d30166e88df91ba230149afc1af1bd130166e88de90ef64c6c6e8936f010a033437587d10eb21ba43f187750dce1fd43978707180a0354032816926be0bdc0bc8011001e05b411a8591048a4d9a9afd31b1b6a11046e6c6e90fc61dd498d936b1b6130161d78dd10ef6021406686e90fc61dd460293a126be37329d0c52125ad301604280cd0dce1fd438384490a42111c1d780d501b21dec03281690d024d1417b9331180a05dc0bc8def0312041c08583551aaa0f9c02d837b028d4d7e03282cb045216441d04dd18ef64c6c0b480850d0211142218deb1ba2377467b8daf1bea37c417b827d185603342f285e70d3a1b9c3fa87070e5e1dfc0bb817904720f561eb8509001e045c08a83d5046937ae0d781b11bc90c6e22486930d1e14fc2a8831a9ba3110c22284490ef64c6c0b480850d261a3c2a88d33019a0c6c29f8de504fa36d218dc681184a3344118831b1b5534ce9bc86e90fc61dd437387f50e0e05bc0b693c11bc11dee3bd8d33085a4b12699cd33258a1dea699cd3302ce1dea699c3130ef60c9c19a843f1a66375210ec21d019934ce3bd81a506260c9c19a8dcf0ef60c4c19383351b2e1dec2218313064e0cd40428deb04f64de46e8834f02de0c4c193833502d202143b987f50efe0f5c1f88da9264234ca6f5c31306560ae406686e90fc61dd4392937902da004c10f477b9bd61dec9da51e78a1245723bdc77b1bd6378c21f8de89bd71dec6f5842d26be18548f353778d0210b418993bea3cf1a0421691e6a6bf4af48f18e089bd737ac3bd939f0c2a1a048f3c313274214da6f5c1af010a37ac30a9339019a4ce43bd86e70fea1cbc38381af02d20214703934502060bdc8f381769bd71dec6f593391b4a06bc04280cd0dce1fd43bf872f0e0e05a43408e0919f6381c9a2843b1bfe0bdc0f08239185605dc0bc823507ae17942f3869d0a12045c08a83d49bd706bc3bd8085088610fc6fd8da11be60d3c13f80cd0dd21f8c3ba937907451dee6f5877b26ee4ed29acc7f50efd37ae6f59349885a10c49d64deb8ef637ac30a93390c2a02140d780cd0dd21f8c3ba8d35269236721f2c09107c934d61d78d349bd706bc3bd8085088a110499c80cd0dd21f8c3ba8deb1b3a4d646cf4deb9bd60ebc9d54deb810a06bc06686e70fea1dfc39786e50fe61b34222844102d24d7c6f88deb27720f5a9afc085035e033437487e30eea1b9c3fa870702d24d7c17b933d02f14d7e04281af268a033269bc4331be91dee69b877b2759479606686e50fe61b340378005263934de3bd8ddd0ef605a46fc81af085a036404284431be2367413f80cd0dca1b9c3f987f50db21c1c397877f1bd60f5c00382391b5e4c8411f8d37048a02726f5c27f01aa036404283eb07da0fc46f58d372642015c6d791e501691dee0428431075e1dec30a9339278637940d8935f01994f0e3bd8615267210c404281af019a10c41d7861526bf1ba43f187751a694b8e224868f0d2615440b486811c124d146a1c53f1a8534d61cd8347069e4e8c6ff477b8ef637946cc81b11bd210c40b48085088637841a78d351b174de40b74d358ee61dd43fa87e30efe1ba41eb80cd07e209ec69a93211b551dee2188449010a06bc3bd9339088e033437487e30eea1b9c3fa87070dca1fcc3c486cd035e03641d7843102d20214340839b068e001c00883e700da05d41f581c708b51dee22181af01b20ebc21880852786033413e827f1b16364c1a79321047e0e6c69682450ef60fc4971935ea787)))) (q (q (ReplayFast.packedGroup 6 0x352498d93631a6e47bc0c3802f020e046c6d78d611a9a021c0af80cd04461ba415c926e9a93045467b93ab0d6e1bfc99c80f1085a036418986811a6e47bc0c3802f020e046c1218daf1b3a35846a680870576057c92d4771885a1dc4376c42d01b2019c3768d931ab2022415d80cd24be4aaa69bc1151aed33de06e80d90dfe0c4c340871b23de061c017811b04864d8c67b82250b2234dc2208d3302d30ebc078842d01b205a43768d631a9e021c01d815f23a534de37f871b19ee037434080d90626061c01782250b22090c9b183af01e210b408a86b71b72021c06686e50dd21fcc3f186cd0eea0e740038d4100d933de06c86810626061c01782430236041c8f78cf71a6706cc6b44cf7a6c603c42168db90ee3021c06686e90fc61bf46d28d691aaa0aec954471b822a360237fc11506261a4c34092e101da1bfc6ba8de3011a48d40c38023023633dc08a83311aea1a040468313030e046c6a5815f25d210b42218de11bba0d3c3b846ff8c2a4b8408a86370c82111438d86ff19f635ea38dc115088a1adc21680dd01b203b418986810e3635dc043827d23de061c0668d61020e046c3748d4d0fc6057c37e814f1a660aec6ce46ff822a111422186370c821bfc6bc8cfba3de12fa37fccfb2636045422286b7085a037406c80ed06261a0469b91ef030e00bc083811b044a16440b781690eee09f43e88d591a921bfc9a14d3799f64c6c08a84450d6e10b40768d6f04fa0fba67dc115088a1adc221842d01b203b418986811a6e367c3768d7904fe021c67d4d37822a111435b842d01b20c4c3408d37030e00bc1218d3b04fa351e13f8d929a7703b41f74d37822a111435b842d01da35ac13f83ee9a6b023491a81870046046c67bccf701c134ce08a83130d0235dc8f781871ac200bc083811b1a9a057c9b0814e99f747bc0c38d63020e4ac267bc0fb03411dc61d787579ba201b2396d24b0d991b0604686c08e37045418986811aee1b046d746ed822a0c4c3408d791b621b0693981868d6f06cc0db8d6723de35f21f7d37902d30224360816e822b03b40b4811502cd0f561978bf882e3356c6a3416987aa05a408a8dc90d021a3c6f48343065e2c0208ad2bd02e2059c0b8811506260cac39683ef04ea1adc97082b9010a368416b8d65021e06b494e46b78e5a0fbc13a831302e20cac15c8115010a47cc39487a90dda03340d88cf90c290fbe396811502e24b84189832b05720c9c1968db3011e483c90682431b4209140ed8277233505c635b8de90e361adc08a81a5010a1cb41ea817126364d3c06686e70fea1cbc38381690d020bdc47c817902ee003c0858189046a091412582471c0e355469f8d9100b20fba38dc171263636a40b8931b1b56069439683d5269e05a4347871b1ab60d0c6a3471ba636021415c82cb25aa356235bc115034a021439683d502e24c6c9a780cd0dce1fd439787070e361d5c6f1843f0c3216442d18ddd0d6e379a3abc11502d2021434082f711f205e40bb800f0216062411a82450496091c9708d531a76363430a805901aa02c238dd31b1b6610fc30c85910b4636bc35b8db682e304540d280850ee24ce406686e70fea1cbc38386e50fe61b343968e0702e233ec0b480850d0223e40bc8177001e042c0c482351aaa1d5c122824b00b634fc1f7c0fd016105c63b88de90ee206940429339019a05c438d8d9282e30f5408a87711c0e0c4c1f781711b710fbe3b881a526721cb406c8db904860fbc11f4771834a1dc467b83d5267e1cb40b480850d02033437387f50e0e1cbc6998d9905ee23e40bc8177001e062411a82450496091c696928d1b0534ce37487e30e4a10fc9784cf7822a05a43408d371bc51dc697087708ef70fac23a47718e5a04546d08db31bc609fc0478243047e06bc1f7c1db048a0fba396c3d51b920f5408a92e11b8904569a48114888f0bdc15d8bb8822b04542238df887df021406686e90fc61c940b491ed042e0ae46ad4115888e0c4c08a832b07de0b1c6e743ef87aa370430a831306560ae404284451b3a37d413b81b10df603349578dae822b111c1ea8169010a1a043968771263618549a78445088637ac67b8df11bea37746d780cd05ee1b9c61587f50bca179c34e87070e5e1dfc11c817907ae003c08b811507de4b2c11a4771888e185404284451bd636746ee827f019a1ba43f1872526f2367493b938e8e5b0f546e044478e5a059c396935f0e5a37a4396844726364dbc04280cd0dce1fd438386e50fe61b341d78db905ee1dc2223c72d088e021499c877b26be03323bdc6e90fc61dd469a472d8c2a111e396935f088e4c6c396816726de1dea67dc2f71bd11dc60b4808502f2000c037472d888e0c4c222872d1bd64edc927472d888a111c18986370c824dd422183d5010a34cc221844726360f540428dab1b4e09e467d44478ee24d7c3b8872d088e08ac3bdc3af010a033437387f50e0e1b943f986cd02d2059403780031bd24ca40bc472d8e5a4ce2223c69107aa036422487711b7208fc12181e504e600cc04280cd0dca1ba43f987e30d9a1dd43bd8447273637fa3bdc68107ce103c3ab4771875e0f5418984450ee2031c0d88deb1b46371c193832b065a0ae43bd8d8f1b691dee06c8243047e076c122919a8ee30f543b8822b0ef63016968827b1b291dee3b88313180a) (q (ReplayFast.packedGroup 6 0xaec705859317762f84994816b2642067452c41a3839a037c30a8dff039a037c30a93390346111c9aa80851b4a35a470382bb021e03d494e4447839a037c30a80db01ae070418986ff1b721adc12141cd839a023c1218025088e0c4c07f86ec93d7040c4e8c43d01c11ade07f8770888f07340478243017a185406a84470ee23412223c1cd0c2a03540478243017a111c3b88d10888f021422392e1039a023c11f824526424cac9cb86b70c2a0354047877104851ade05e86b71a2d1dc601286ed803a01d235bc0bd1a12346c6838cfd04fe010c1f880eb0d3b4a0404e41cd839a111c9af8d80888f111c6ba92d90d6d111e96c8dea839b1bb46f486ed1bfe1a743768d810c8618dc0e682e7088e0c4c4e8843d0ee1274607f80610d0214dc263807c8f3b294c18b8a5a8ee30bdc34087710f3a2ee23b8c2f706261dc43cecda5057635a23b8c0d501ba18dc31f85b30d261a445de8bbb07a236946fc8bb50b26109c2108e0b009645ca223c44700c21bfa34ec6ed1b710fbe34e82f305ea0fba376c1cd25b5111e321863705ce02f43408d091a0634448b48446839b1bb40e687711b011ca670486930d1e1ca23b8c3131bd237fc03184bb0dff18dc31f85b301fe1a4c3478df91c12137437f86fd0e53154470386811a851c6e29f8c248dff1a0417b8c291b4a164c70546fd879217648e88078862702f469041cda5c20fa40e68d7b01ea0c4c30a41cd8c2a4b8437683e9088a0c4c37d86fd039a03d467c46fd81ea37ea0e6c2f70d1e1a4c2a8868109ba30940e689ee8df703d46f146f9817a03d468d46ed8dda36e203fc05100fd1bb603186151b624b846d9842f017a342c1f4922d088a1bb406680eb1a5e1bde02592a08ddb36c46d7834f1ade36d426e842f017a342c91686e70fea1dfc1eb83ed07e236b4697805125410fa61f4827d04f636621f4cd471b550c4e222842d25c248b406686e70dd21bac3fa87e30fa21c1c392875906264e5422280d500c602f41f482b90dda1bdc68246ed81aa018c05e86ed1a221bde03a801b02b51bb606a8063017a056c00d936500ea45a21f4c32d0dda48ac1f48d6a8ddb36641f4c1e126f2087a189c6eb0fa21e9c2168db11ade36cc6da816989ba045629f852a817b05a405e831306560b1c3ce81690df202f61f480bd02d204540b346e5826608b63e886f6822b05a4189832706560cb415c92d90d0202341898187020e48d40c491ef045a4c040d58d66817b1b9411680bd018e05a408a83131ad635c4376808f241a090c12283270656076c8e246ed822a35e4116816906261c6c6b7832b057247d439486150c221ea421f85910ef235ec0b78d76845b05a4116938502cd08b607681690dda0c4c19582d7058e0c9c98d868f0df60d1434086fd011a0c4c0c38107246a06240b492c306560ae4193832d022a060c349868f1a6a35049ad81a1046208b40b389ef13a24b8422280af0aa227b44fb92dd13e11bf696d871a8df705a4376831306560b1c193868f0df60d14340808d0626061c0839235031205a419582d705720c9c196931b00ca34d46a0935b01aa021c91c46fb82d21bb437cc31306560b1c08a8d728ddb03b40b483130d02190c31b86ed064e0cac19682b90df202348f79235030e0b8c0c4802f020e0cd41218c0526b51be60b48313064e04546b5827725ea35c2376c16902ce4af43768681011a0c4c0c38107005e48d40c491ef02d20c9c1958243065a0ae46a0935b010e48da376c6e502d20c3c08a8d711ad61bb421693b48ddb04546bc808902d20c4c06686fb0dd235bc3f1872525220caa372c169022a0c4c3218637064e0cac19a92fd05c50cc621a8ddc82d304540b48331034e05a408a83311aea1a040468313030e046c6a5815f01da4a4c36687f30df2041c0a8416982d20fa69c2868101220c4c372871b030e00c41f4844125ad1b9608a91ef1b01136e005821882d305a46fc816909b64c6c38d91ef01da34cc9b1871b0d02023418981870236041c8f793550dca022406686e90fc61bf46b493431aa91b966d88d631a9e021c0af922e89b706a40b493390e361a040468313030e046c083802f0c8618dc8f782e701da136c3728537098e151c6a089eb075e381a372c16926821c6a26dc2430ee1135e55b831515690fbe26d84d722b905a630a86ff022a0c4c34080d9085a111407686b707de47bc0c3802f0236090c67b81691be235846a6808902be033437287f30d9a4a4a0b4c6ff01b21a0418983ef030e00bc1218cf7023647bc08a84450d6e10fc06e86ed044a16442d1816899ef4cfc9a78da682d305a47028db31bf637140438dd68ddb036434083130dfe0fbc0c3802f0486046c08391ef022a111435b843f01da10b49c886ed010e033437287f30d9a34ec67b8d631a6e353a69dc0ed1aca354c69bc15f252533de21686ff2722045422286b71a750fbe08a84450d6e10fc076842d1ae235e46bd8d7704f20fba37fc6ff1bd233dc18986ff1a6a1c6a4f5c9e5063227aa69ac6930d0234d267bccf701ba1bfc38d91ef0d0203641898187005e041c91a818904460ae406a8297065a4c046b44cf799ee4e7c37f8cf7062634dc9c48e069a6f045435b86ff2672036418986810e3647bc0c3802f020e046c12180ed0ee133de21680dd01b21bfc08a83130d0203c467b93ab0d6e) (ReplayFast.packedGroup 6 0x68491a40cd80ee03340b4c0ff00c20234349868100ea481c00d804d1abd03368f7808d017a342468b8d0304fe06a415d8d21011202f49708d1b0df210bc06686e90fc61c949bc821f03b607841218d0a80ef01dc6bc8171263636046bb834f086a35d46b7827d245a4b8403d8d7b1afe0eb40d480f5270501ee2d1861080ef05c498d922d034601dc6f08de925c20cc40d28dbf01e64c6c67b80cd0dd61f443d38de30c2a11140b48de480ef1a3c0d1834302e24c6c05e80771a2e370c6d883d5065e0bdc02580f9274a2ed203bc17103461a3c1a181cd00ee01ec9be82f707a6019411c444783c6083a03dc17103461a3c1a181cd263601dc6dc82f707a6111c03280750d02034c06a8537098e01ea223c6fd0dda0bdc6e3832f0e3501de970807687a71a4c3408691009a012c90580511a5210a45318a6707a2297a11cc10100e901de0b881a30d1e0d0c0e681af263633dc91680650c2a036406a80df088a27b437e8bb900961ca437386e90fea1f8c383872f0eea08e4308931b035e01942c885a300ee111c1ce8df51be637dc26e80f70c36152a0e6d31b039a4b6418941a382e20f4c96c81a2888f10d42178df2863702f468586f91a36345468f827d085e0d3c1d6927a834705c498d922d1bd6068c6f08de509ba37a46f28437017a344407f931b00ca4b846f186fb1bba0c6c1a780cd0dce1fd43bf83d707da376c0288074834705c40d183d387a60c4a0d1c17126364b840d183d38dfe03fc98d80650d220a4c9038270834702f468582f70d6d05de12384d682e305c46bc81a31aea4e446b881771b0235d41e984351aed0f4e07981a90112033437487e30eea1114307859124ea35da0bbc1a302e235d434783431ae20cbc0bb92e11b0105de6be80bd1a0a01846bc81830d261a0434786911af6154429f8c5507a2310c37b842682e305c40d18de11bd2366496c8176847f01840278078846b0b9c1784177a5c206940428dbf01e609dc6f28437019a1bac3e887a709ba04546f1417182ee37fc11a80d70d1e068c1a18177088e070439f823f048a190c31b82e702e24e440d780851b920cbc07992f707a647b239fc6430c6e0b9c3478343272237240b881af010a0cbc07992f707a635a406686eb0fa21d640d78da51b720aec9154447834605dc2238dc88e371a045fc84dd1c1108d60bb8dff034605dc11a8dc9088e0ef49c8832f035e021405e86811a42012c07c871b011e4e7c11f82450e7d111e0d18177088e27bc18944478d1e0d0c349819d065e1a047048d3f09ba063453943bd811e1a44929823e846b1a3c0d1834302ee4e440d780851b92295c1898061077a022c07c80e1087a36e417b8e0713e21b9c3fa872f046a07846d2423581f2012c04586930d2208d412280b508420cbc8ba8c010c36382a1deca570d1e068c1a193910d02111c21e85370a720ef20bbc177011e08fc12281a3272206bc0428bbb1b860cbc07992bd23d92eee0d1817725761a44047823f048607941398025048a4e440d78085017a4af45de844501c203e45dd8d0c977b1a3c1a19391035e02145dc8bbb81e60cbc8f64bb9817a1a4c340868f1a1a371c07c84dd01c210fc2a88dc50a7e315418a8c2482ef4aec0d181771b620bdc05e8d171b861a043478343065e0f5407c804b176a111438dc53700c21c6a5dac68117f202f468b80611bfa148c38d8bfa87ab36c46e18691271905de0bb843f0d024ad452b43bd8d261a44137819d176a2ee45dd82f707aa1a4c348832f26a22ffc69583d1009e2fd41de8428977702f49c08cfc97730bdc04280bd0d02343469880610202039c0c68a4b14ce298c12783d107a64a0c0208d44976b06bc04286811b4e34bc0c680e9065e075453c8a730e320f4c6ae4a598dd6033252bc68f03460d0c0e689ef13db1a4c348826f033a27b417b8a5707aa13749c08d3c87ab1a041ea4a578d0234c46e3818d09ba298a4f6c6811b4e34bc6da818d065e137453941cd817a1a046858d0d22d20bdc1ea417782ee364c17b81a31b2a073403086810d1e0d0c22380f900960cbc5fc84dd13da368a4f8c42f253501de1d2807693df012c03092a082ef068c0e6806127221a043478343088e03e4025817713db111429b871b898e01da0bbc0f9035e021437e82f703c21ca437387f50e0e1cbc11a824524fe1c6c0c4817702e6043c9b847298e52371470080f3265d1ca621780f501991c6e02580f901161a4c348927f016a48fc1e084208dfb1a3c34985510d02369c6da8db3065e137429f8c54888f1a3c0d183430d26190c31b8691084e067437e84bb05ce111a37ec6930d021a3c2a8871b05ee1bf426e8a63184a07245fc471b8d1e1a4c2a88da71a5e36d46d983f1065e14fc62141cda72206bc04280bd1a12346c6858d0d01ee10bc06686eb0fa21d6417b81af017a1adc197922b057612ec68141a3839a068c95d8d808dff013c8d146ed89ba1ca2223c6930d22109c0ce86ff05ee111c38d82bb1b421bb4696471b9aca1bb469346ff9b66364c6978d5907e2063415d8a568dfb34f470086ed831a0fc452f46b78d1e1a4c2a880bd0d0245a468e871b1a35111e3408bbd17720f445da41a3839a037c30a8de9039a037c30a8dff0346073406f86150c6e034c06d8643088e0b9c31b863f0b6602f434986811a4236946b48df90dfa))) (q (ReplayFast.packedGroup 6 0x36c634287c89b5f1a148da4dad8aae17ba6d5c6a90d350c0614d8319060136a623f84e489b71de493c91c309b649f26d3c51d235203846d2c08b0339368e28784f29b43015c0594d9f87ca4e741aa917c9b3b0d3c1d88d9b873a3666396806e9b23364474a4d959b2a39140db8e4c9b2b06cc0da8eac8fd71fac8cb8154819b01040738d93019a488436c4d938322026218fc279065e19cc11c831e9b2309e47584d8f8a2e06826c6c03f07560e74396806c9b17142c28a8181003602ca6c4c43f0c2514ce299848d09d9361e0dc812102fd360e30584289aff049c0bf4d7d81fe35ee02891749aef06e40ad4d75865e06a43734d7383660aec0a74d71891a142c29684ec9ad7083c14f82b09ad303ac02283f90139359e0bf9233025213b26b2c54f0d35358e1e3807c9ac3040c1494d5f807a01ba6aecd5d086610e488e4d5da25a10c488f4d5b8aca192a6acc51b0d353556992839a9aa7021c13e92429a9f0cd46a14d4d94c60e3a602c2671809352e19d869a9a9307749a58d47a432085a6a2c29d055d350e08182969a83018c0df80e09a7f03ec14b4d3d80720ed41fc806d1a774c4c04d4d378382056a69ac019230534ce28c869a9a63070c8c44d2d828e04741574d2b86920e6a694c1bf00c64b4a38ac1d301361b6c38a4d2794c60e4a690c039031a1b9a68fc21900260e7268ec4450c2d0b4e16c82d30c95346e95381d29a0f341c0994d1787f2026a1e1c3c323b127c64f886dc9a2b19f42ef4d1381a60c9a688c2690d35065e07e8197083202ca687d2990fbd34362c885dc9a1700cc1c84d09a31e083a683d2210de134163be923a9a0748540e94d0182a24cb40ba4cfd848a02d267cc2b9253933de027918299eb164c614c3490739301620d80b497f706fc35b4bf98bf61f0a5f0c78908b52ef68c885709777160c1c94781a4421e025dcc6dd0dea04ca5dac6d100e52e0e07e84170169298e1ac83570c95295e035921b0f0127c638f81f893db01348c148078ff21ec42a0480382c21e02400c67d0bb90b9633582de85bb0b7431e82e48d3b020c34e47ff81ce4a0a3fec27725491fee043930e8fef03c49d947f588664cea3f9c27f26211fae21b92748de7042c37940cd834e0332384c1a70e111f8e0d3934682db10c40b647db84f64a223e8c0bd22d115be327856e8ae3193c2b84173810a05ca04ec0830139028604180a0846f021c11b4175810a05d20bcc08502f10266041809887af02241eb409b8106026a04fc083013d0fee22a83fa893f194424f44a38ca2128a250c65109411276328849c8937194424d45738c9e15ca2b5c64f0ad515b6327856c8f97018c93447478fd61d1a3dcc7eb0f711f0e3fd87f68e6b1fec39a46b58fc61ad23d9c7e30f851c7e3f1871e8deb1f8c37a477d8fe64d4a356c7f30d591d9e3f9877c8ecb1d9c3b247558ece1d52388c7670e211ec63d987b08f431ecc3d047978f661e5a3c3c7b30f0d1f163ed87ca8f831f6c3e047858fb61e123ddc7db0f7518d640386348f7f201c3e2475d900e1efa241c75d09051eae3ae87aa8f1b1d743c6476f8eba1dba3d3c7d10f4d1c663e887188d631fd4358476b8fea1daa38ec7f50e391a36401868c8ff3200434647f78ff21a323efc7f70d191e3e3ff868c8d7f1ff434646358fbe18d2241c78f0905005635f80148d731ae400a46b58d6a0052358c6b100291ab635680148dcf03b437347a985ee06bc13e831e8f03043c91243e181220f8205cc08b017102d604580b48447019411143e381220f8a1f3c09107cd089e0328226844b0194112422980ca08a211dc08f04750906047824089df1a0427744f18d0213c2279c68109e513b634084ec82b7018c0ad407d80c201f2059c08b016502c604580b0816f022c05b407980c201e20c0c08d030105fe046817e830b02340c24077879e01da121c08f04851dfe02791768eeb02f468e475b817a346a3acc0bd1a2d1cfe05e8d148e7702f46894737817a3432397c0bd1a151ca605e8d088e4b02f4683471b817a340a383c0bd1a011bf605e8cfc8df702f468246f7817a3442376c0bd1a3d1bae05e8cf48dd3181c34d46e7a62a01aa35bc063244d183e355869a8bcf1f6c39b45e581de4a4a2a5c6a922a50fbe305826c87ab1cec39743d38d524552198c60b08410c6e29b848d09e508e63d4875a834706cc90e407780f601d403b91e101fe190c93482b082e31d743c0407b82d201de03a8335266a0c9a03ac077017a08e403b80bd034601ec0b8931b19ee1a3c1a1807700ea02248f780bd1a1a03cc68181b3065e0c6c680810902ba0cc40de8d1d086e48ba198c0bd23de340c6cd9234863702f46858d0d19ea1a0434892e7023633f413791c904964be45c181bd16e217942f383ef1a3905c603b80bd02e208e603a8d10834701d468b417180ee47bc321863705ce1a3c03d8343047201d618d81a300c21a4c03a92a101a605c218dc11b1aae472211cd1ef017a34246868d0305760cbc56740cd821205740a7407b819a01dc03d80bd1a22068c03291a080f7033403d80ff00ee068c93041cd80620e5203dc0cd00ee02f468b807b1a41061e04681bd13d501ee0d4808926360194046868125c201ec18d85910c32089406f802f030d05a605e8d0e819b01dc06680bd02d234420d1c04d011a1a4c34092b882e3) (q (ReplayFast.packedGroup 6 0x4a4442848538a0a36ba428c88f12e1178e2f085e310a622cc96a83050c9a452c42884f722821f9c3e185f910a922ce45988b509ea13fc27b929112bd22e628e8426916b14e418280d901ae0084045808d0332369c09688d30c0a370c97148b390a6228606c80d7011e0cac30a831921622152429c3050c9a4a6c424914b11aa13fc3fc879709fe022c046819d0332144409692dd11b1178e2f185e0908f1f0c417c7e70fd1178e28183050c9a178c3e187e7228621922f1c5f91125178638888a1105e22d442988470a0e0c1c14d86590c9a024404791b50fce1f0c4a688b311721f8446185e10bc6429a45cc091011a11f423f8da31171214e32c8fc1117a13fc8da87e70f223772417c8530a36144c417485390a61304417c847105e071c45e48538116023480c4711a5060bbc44e871110d6214c42f4ddd811602340ce81990a2204b496e88b8929b17dc461485390ca4be444b802b04460cd495492d10cb2193442985f10c1621141838f6125b64b544a687c3110e1f9c6ee494d8a1213f44a648538cb2022c047827103ee0ab48da87e70f6e3d8442985fb25422152954c08b011e18249544f61a5624a0417b8f60a5f3022c047826f04d617c4304889703ee224c44388650aae170c32c9158a5a34b4415692e9811602340cc52a58d3209ba388c71110d5452e045808d2043146c80cc143033d3f06045808d25d13dce85082551e4d34d60678d34904b193418c914a8e23091406782931049064e346871103253d86045808d1ec24a02412c8250d2e035c97a4daf9b5e1afa4a5c24f048e3cc2412d28305de22744a592f9104a3dcc42292b102d64b6c96a88809ee708bc94892a4904b2094117883b10aa071c4bf4825848a033c045808f011a3c2c7e08825203209541499020904b023c04682ad25623dcc0ae8824a6233c6c1259050a61f155c2b652fd845e4ac297cc6a9048a4bde06b80cf05264bd61958342a5634ac40c692b10116023c0c58ee0a5e3035c048832b00e94a9695288549297022c046894b25d3145c0ce494b81b2035c010808d1296369c4694dc389fe370a4a5c3050c9a18144a592e78d7e1a146e24dc38c9a1fe435f87971b854b8e32688d525bf4b7c8a0494b8116023427a85050a02067c0a1896091a70c14326808b011a234c4a791410d0a4b8c35f84f509fe067c0a1894aa5c717e44aa52dd88fe127296ac091011a143496a52db805200640a352d5890e13ca968c08b011e02341388f718d3206727b0cf7105763d840c88ef6a597052416052c58b3a192a7b8c08b011a3dc40c88f089adb1e3c362861c9a1f023c04682ff1ada343a95cc5f9045e0bfc2f592b58f8a1d42958c08b011e023478581911ee54abe3e285eaa5574aac13752a18aae4a82955c0cf052d367621a8d9ca55308241384db99b7217aa402c8050d4149c61829270a54b05ac4ba49978c8e0ad2463c8c7132e17fc46148c78be617e446352a18ada26362e18896931326242fd85f5132d26264c485f313194a06045808d1e1f4a0478746c98cb21b228d6d1ad10151b2616091b50d921fc2356c1e10d594a6e2fc88e4a52711e4213529181220234946c48d09e54a26363849ca50700a406b815a9eeb033c1494dc79b8e1afa6ffcdff093519c632686709e1f3dd40c88f0ea503062c0c68ee6a4ff07ac112527ba436053a93ac057016949ce59a8b2106ca2c42938c5f9045e1f7c94c82f8a4df07c40f9864aa4d3021c13a8672a4cb040c23b526183ba1ab292fc3e3273a143c8b45253811210dc3be524f84fe06dc93e524383ba07e291fc1bb02fd48ee32d86a09903171c2e18c80a31317ec8c452398b7a17042dc8c7c92a3455c33745718aae15c249fc05d1a4d24c649f893106ce254249fc36906c624fa91bc3f107da3ba291ac64d22860c2496f522b86120a143af52278c3e489636287ec9b3310c41d78d990741486601c83f10135485626e83d6a41f092c04c86e12615482e20d8e08a40f049c8e351f580ba00d28f9c56123cf19a432543d584ea0a1c1ea930aa3cb163430386090171478e0d3926502a547860dd83228f5f13fc2a087ad0f5e1e4434284a3093a0ea4315866e901f1e84407879f0f8a17a4314869ea3a71304263838ea3a3099c8e2c0fb016942c611790b08a4f149c34f51a98632450c8a386a2a343147405781a0a337451434f4a6194c20c2c5fb51898aaa15b28bbc7b1101d45d6353869aa2e7144c6d55169891a13ba8b3c11b02fd457631b869a9bef0c0c6fb512d81fa11da88fc56b223b1ee43e44e959bfe128a1cbcdd107fd0e361c6801f072d382e3c786c50c45382607e80b49c0f015c2078e0586aa0e3a700c6470b1937fe3cb87f89b5b17d46d64dfd8f221edc2b5862f093537ee2f985ec9bf3121c2594df7862a0bf26fac209056937ce1c284b29be317e43ef87bf0bd937be33584be9bd719ac1704de98c8a16242c3805d06ae0e3a159c29d0565379629091ae9bc70e142c64de18a4213ba6eec5c30cdd376e3c9874e9baf1aa41a04dd18f7e1e0a6e7c55f0069138e29184e29b931e5c3f791b49b8f1e4c24e4dc58caa46d26e1c685093a18ac8da4dc188aa17f41fe4141828212ca6dfc55f0aba00d26dcc7bf0fbd36de24e812d034136d624384ec9b5313e46d44db382860ad212bc28504ad36b604480871b59) (ReplayFast.packedGroup 6 0x71c0ca8814822309dc91e867326621ac48e185970b2a044408982170c6a052c3f2866f107d031603280611ce609dc0318e4b01ba036c0628399086a086476487230d62043c9bc8e588b63215c1d2814d00c616c49b6939907564d0c9b89000a76b02143ff539981ba0344031847926e2401a3d7c27f273116c642b83a501ba03443d785b1076221e623c8fbc8b63215c1d280dd01a221e22d6c5b10c7216b23d7c857074a037406887af10f311e47d947af90ae0e940a683ab26863eb43d785df0b6a05341c2889910f21fa4280847a8f5f05343d753b3834e3b629d8c1611fd94ebe1db83ab21dd4eae87593a58756438a5ddc027002e2eea3d7c8990f5e21f282bd057007a4d2c0ee93a4a6ef06440c58f1292d348840a7485790ae0ed44b483a5029a018c9bb93ab26da4eb60b08ffca7574ddc42b896900c6058c0b08f68a74b1b3c38e81fc9be7121428c8df2a743195434f51e3857609fc8f1537989d214da42bc3a5029a25a403084d300c6392422b937902ba071c71a814310ad4ace30580af085525a622b814d075a0e9c4ce87e90fce1f943c89145256625a427f849b0c561a7a959d3a108ae11444ab83a526f212140a681c710ae146495983850bbd4e860a683ad074e0ebc1d28061271a3aec9b68e3d02ba4de2756c0db05720ca4756539f8a364aca9cdc34f07ad48c60d69230a72f036c011915f0301206615d827f1032478a713d3911c1a063471353918322062c707534fa1be3a6a0a6c14d269d4e3e0308e9b075a3a826cdc0611c7a0eb471a4005802600146cd538d80c6018472783ad1c914dd60b0900aa6df00fc036836d0ed61b3a7d5d36f075e0ed47d5536f80c24d9671a83a71c652216031806126dd0536262937b029a132c013801726ca4dd41c9867d10e6018443e888506ce3a620a6d36526f64dd433e8027002e132c1c990df10e5052e0a6814b2481437e1d783b521bd4dd69ba8882a713009c00b857f07250bb633282ed11a94e0e1d783ad1da94e06331867ea6fb182434d537b8cc60bbc46a5379906e4dde22b883ca6eb174c439937388ae225210ad34b0d9a08543be4d8d869236329b8c161104d4d9641384cb26c94dbe7b18e2f26d7018c0308e4382ba390a7b1c16102c63d8a9b3c21f243e05529b2d36505de4d3a9b2c0dd01a211e49a4536380c60184726815d1c753ab603180611c9a0aec75653618c2a16c29afc3330eca20429adc16102c63daa9acc51b0a3a0e3a9aac0d1052d4d4e03180611fde058474d534fa69e209a9a8c60904123804157534f9106073c436534980c601847f881611d394d1e304858ea68b156c2d7534381ba034423c5341879601f299fd183003a088a99dc6d30eee0ebc9de533184ee4c72357c6af04314cbe322864903e94b7e28881a08097012c96f51fb80a247ea996c0d50c2d4ca61aa83e0a41f0d1c1a483e1081e3ada386c1ef044505ce17b824b0e1a05cc001800f241d1c3638686bb0e621b7c3fd800501314c8626e8178a41f09d49075315835a043c0aa52f9891e0d7432552f784f6087a978c19522cd4b8e28783db0a6534060d6810f0316057468052df81f201e2968c19d1b1e046c8e352b18f1e1f142f4479f8f8a1e7a950c065044a00ac070529b8fce1edc2b551738cae19ba8a0c485223f19ac32550a7809a4762810c3672033155c2b5480f8a2e15423e3c6950685137e2f9852309be18bc31587c70bd1137e29185f3101e137a7b0c30d1ec13f0e0ce819b00a602d24b0c55b12c138162c4858700ba38127b0c605012e1e3c3c284009bbb17ec2ab911f0bd1370e150813d0569137e27b852309bd34862ac85e89a1f182c057826e930b0dcc1c18034839b006c0e6497980ae02e24bac5d911a925c6735907b075641f23ebc7b90fad25b62de888c92b721ac38880d70656036443283190c2a43724a7c66111ab1a9c33f425184a221aa45ec64d0a0636ba42cd0ab1e86092c85c425190b21324432825101b2035c04788cb0656185445e899a90b3094446a871110ca0a6c4a7896d25aa25e4465808b011a256c810885892b7256c045808d012e05ac786496d930a266c96a897909ee232c2fc822f0a324b544bc830501160234687816b203221624a7c25111aa232c4c28865129e25b24b0c5cf0b0d253e4cd88b589fe194445a48e58b12191c15748dd92fe148c4ba48d988a6187246ac6a725ed2286048808d0a2213c2428c8511e0a0fb4780485187e20fd48004849834a3482403c0d9019e11e2318c02b0445178e22a88068bc3192415842518e2202442f085e310a2094442488dd114218c46b888d88c632354283929b060a19343ef87bf02d62354283929b060a23941178d0f0c6217aa450d2d511b205ac047808d204608bc4724251a5064bc438885e10bc621444a792d511422584128917312e10946326808b011e00ac04684fd02d60a6c18290231e1a3f0c128868d0eaa0bec15d82232035258634a92f692bf0a4c1a2494f8bc2035c4a7832b063203640478615216122d614d88b4929f259c2f085e30e22214445083050a0e196432688c71b5d253618288d38c9a4b7a461d1450d4122f618c90b0916b0c6493848b38c8e083c1574851a2963f04048808f10a21474288894f12e225fc11783d1214d21563cb849a90a33f044b088dd0cb2022c046819f025a))))) (q (q (q (ReplayFast.packedGroup 6 0x492c91081530e1200240088215074538c60628e4d074a148403183af1c624e3a726d0eb00c23a6c9a98fb891db01840b483a50d2e12ac7308e4d11da3e6a730c06102d212ac34b88ed1c5d39361d28027002e12ac1c78413018a148403183af076243e4718cbbb055e3886324863d097d386e06d86a90651264e077827712931df491786cd2445249e13d927686a703740688352924302f434d49058d961fa2476c027002e41aa454c515071d0e6613b81dd04aa1a7404e83990dba4ab410c48a380c2258c39b46eb81b60c9c03088a311521ba618a8eb08aeb036c19380610aea264c4828927045e0c5473e457580c20a144768921045e3a1a1a9c41508e903167188353074a01840138017018a15d42a3854d0a9e1dd474f8ec30dd23b541d490e51d711ba603087750cfa1ba4748814b0d351ba603180611c9a069c07980dd01a211d403087750b2e3ae434d83eb00c2019473a82771d8600947dd860b08363b2c1208e21086a3a0c022824b0d39165e25789488aeb03147188353074a01940318061004e005c37485750eea3b3c74f8e751c9a0e9c2188eb9095e0e3c6c282ad0b2e399435481dd1d5a069c07a93551d2209dc10b8727255a465493e800902a915d61a98e31018a1ba480483a50a8615242ba83a700c2009c00b8e1b0dd605a48728e989c3701940308027002e1ca48728e6e929336142cb46eb81ba01840138017004a1bac70d8e61095e0e3c2cb82ad2746258c392824300ea09b44a48e7fa70e1cba730c0610e761a6a70dc0d100c2005c6c28ebb0cfa177c30386090b0202d473080431c351bae03180610dd6361475d8e47034e03d433e843100c2415c73f808704f61df436c85df01ba03440308027002e181c3048581016a0f8c7308e1b1d6a093c1f8809ca0af009412086090bbd361625790ec8dd70184012869b0dda090c33e872f0dd625244b1869a8dd70784043843101ba036c0318061004e008c07b869b0dd61c6c9d18759239236141a7811092c703740308027274601ea4a4c0610e6e1a6a2bac6e9018a01841a98e311d3a402476880610cfa1d6c2a48543074a1a6c15484b9096a15d2498c93112920d944b15009874a01840138017075a0ea475b875b1d9e12bc1c790ed0a92165a374c0c51c620d4c1d28061004e005c39f8ec11d86152437483b321ca3aca374c061018a3b0c25a80c500c23b147188ec306a60e94374483989f24b72374c0611d3619f42a485430e7e12e434d82a90aeb192c2ba85de818b38c41a980c50dd2130441c4fbb81ba0344203847490730eac1da8361017a0e9406e80d100c63eec2a3854d0a9e40240b088330d360d9c23a860710713eee0318023002e4eac8038147055a06240768161034e3eec8344fb9804e005c1d283930ace03b403283af077243bc83e8bbb20ad1ba671880c506a61ba42a48547017a0e9401380171f72439486f90e29f730d4c71880c50dd2151c2a485431f72130407680bd074a018c0118017028e0ab40c4869b21da41941d78ffd2222418a832c0ed00c640048329111834e3eea876c027002e0e4c303838ea1cb12bc835c393071e3efe30385968dd33ee40318023002e03b4374911121da402425781a7028e0ab40c48fbb20d51ba67dc83a5075e0ec47df854d0a9e130405e80dd01a21ba488c90e50cfa1a6c88ac47520db181c2ef46e9817a009c00b83930dd20e3a7dfc0ed00c6008c00b9115202244cc25781a71776051c83681891f77346c9a54fb9817a0e9403180270046005c7dc84af07260e3c0a3860722be153c2a4816120120ebc8084fb980c63ee41d793ac9f733ee40b090009f73151c0b090029f5f03cc0884f91874a17727c3c66f23361f927bec3a50bbd3dee15685949c770aec8814e31818a220a1a9c3531a1b018471a806326e23da2358c79109450d4e1d280dd01a20d4c1d783b10d623ef47df8cff8a8e11e2358c0c511060e941a983ab075e1ac24c1c0dd01a211d2358c0610e0e01940318027002e13044c18fbb1f223db47d7854f23a62eec9c4816108063e1c076934b102635c47dc803d03ba1b3c9cb834f1efa043c3584983898201843838063004e005c29685471ed63eb45dd9389071e15247c293971ef603b49ad810f269625ee90d870886a70d4c0a6c4c902990d4e0308e3b018a018438383a5096a12e41a984c10a86151c2a4939886a701841d289831d9238e46cd8431075a33fc07a8d0d10360d4c4bd4cff80c601840d38e2486a701847178e2d00ca38ac0318e2519fe1c1c1a98e3f05324b12716c06100ca38ac068827f04ee38c49918e2c86a749f493c83a300220d4c1a8929d057a19bc9dcc6350fc94e6671c8fab1b364e2434d45b18d8e19ba062c0610a72215c2d880c51d9238e2998c77724f2465493e800902a13b261d29342818b14e42d88857074a03740688061018a11e47604e1f87523ada062ce1f10ae16c406283a501ba03440308479055a398a72cc5570bea15b270fc0dd01a20e9403085b110ae11e474e40c58b620e9406e80d108f2031240ac55b0b11165e01180170227457c0a340c580c2215c76781f7074a05349b68eb7069201241d48ed102260314747814b0b2b177c2ee855b0b19052e06885df0c120a4a062c06300c2392c0d380651ce6077468c80f3018a0442089c061010602144098e1f1cb2) (ReplayFast.packedGroup 6 0x19405e811103960ed41db821520fa3e3484a90970cfa4d0c2ba854f0a4b116434d4215842a149435e854f0a9a248235ecec90a4b08540e583b7076a044403483a521d63ecc89282ad0a49194e15d87e28b6305842cbcd1b00d515d60118017095a051c28b84d28a4b19f42ca44818cce12fa10ac215039600fc1da811100d203141d280dd01a2018c01293ab1fde3eec0da847521d20fac305841b086e03b41208f3d214a09ec34e824b052642d210ac1cb076e0444031821526e2402a10ac1cb076a044406283a50cfa052c10a845981ba034488a42158d321a542908063200e433c2a881b502c2204c41b85251325027612a809c839701a4088806326e23ff20a9c55b0b0d044603480630756072c9d88215075e0eac034811102a63eb2088c2150a9e044428a83b1075602f4034845902c2072a22cc3a500c6401433e906d0d3508d613b87fe842b072c1d783ab00d20e940318161268640020e5c11107620ebc1d580c500d20e9406e80d1042a072c9d58479087211620e5c0c5074a01a41d583af0762044410a843901ba034422c84791f5a01a41d583af0762037406883a5018a10e4088821508b211e488b8521017a08d40e54459836a14e426484c1107e20cc3f487e70f22127c240847f02a214ac3d58702846b393403280630cce12fc2d784a70cfa08d4363883e842b02f429080dd01a2018c7f690011ece401433e883f08f21fa42a787e70f220854260823590660aa47268667093e11f432542158baa13047df4111875e0eac03483a50222037406884751f590446062852102220ec41d783ab087201a41d2806500c6260c8719001212219f40a984d3094e12fc33580ed02c220fc40c91ce839719f47c84153875e0eac03480632002438c01180170a7213040a38189055a0584832411187620ebc1d58069074a03740688475222d01a61d280dd01a2009c00b865300d20e3c257811103960ebc1d881531f79072e03083a5004e005c1c784af01ba03446cd8e3902a7474c2394111818a148403183a5004e005c034838f094a12fc31e84af0722160c15a4069818a148403192d7074a054c08884af0046005c15680270726361406285211c9a162433e936d0b6a051c28e865308720d842cb82150d524d54109806908b206ac2d88235022212bc0a98023002e0ab401383a50726361406285211c9a16242da867d26da165c10980690d52051c28e82150552019403185750cce0bc4173830f239e072c496457581ba018430b80f51da508d63548439046a49f493c9263255a1774032806300c216441d182f10022004c15c8155043e390211ac6a90b6a0aa40328235061e386c335864b0bba11f48a6899d125a25ac141849f0f2a1e6436287650c3e1a241994235a6aa0374032806300c2364430b86670469116629c851d0a42037406d806300c2009426a9169064e090c97886151b2a09b46c8852b0dd61e9c2ba8a591d1e03ac70a4213810e0224410881f0fd21f9c9018dfb103901a632983af02a6044401184af002e0ab401383a50726361406285211c9a162433e936d0b2e1aa49aa81470a3a085429c81890ace10e41b0806500c603b40d5821300d205847ee8fe71fa609dc0ee927d0e3e07f2109c1ab0b62074c26a87130f4614aa088c653074a018438384590222145410986bd076208547de46bd81ba018430a8e3e84270314329815308b2044421c83a500c2084c71c88df082e383407388c909822eec714421388b204449b882128733052c47642138a2a018438383a500c608547b5411188b2018438380c50ca610e40a983a500ca018c35e83b110f219f49a18f6b1f1e35440da83991dde1074207841f1f6e0d3c4768f97011209dc07783b1132649f4034927902220e8c007821325390e660308707074a4d0c33e83eb07323e5c0a588bf11db352c9aa48bf8956462a1ccc0e5007201947c78017004a09dc1cc869d1f0a09142c1820e90f3037406888788d7b018406e80d108f238e222cc0c50ca610e40a983a500c20ebc1d68e3d117e0e1422c85392315116603088df0b0638a471680631c4a06d41f5845901ea1af422f445988b2232246fc083011238342078e36919301840328e2b03ba38b40318e25036a4c7406e80610b22185c71f48bf8ca60ebc0a983ad00c238f433e8f7c8ca7194c686483d83ba085a329c0610e7e054c1b080c50a420e9406e80db00c6009c00b84af1b0a0e3c1c9859711da1a5c33d86a9055a39342c485b526aa20f46b8916909d6103c1938615097e09cc32986670cd6009412188bf0fd224b4485899911920c5485848bf8fce1fb43a687910f8222fc2cc862f0ab2127c4b248bf917e247447e899111be25761179138907b054c2578017055a009c1d283931b0a0314290838f00c21cfc2cb867b1c9a16242da836100c620f44bb895d0caa19bc3f387ed0f221f0424f847d0c5e12fc333859912e51b1e36387e89c9b018c718c6450c7212fa41ec3a502a6018439f8027002e12bc1c785970cf622642578655111e21f241ac317247516c6419883f107a20d427c84a30caa17242d848eda6da19ec2cb415382a60e94476806102d203740688479042b0d4c6b2415380c2054c2578e2f1f360ebc7ce415380c203141d2806500c6393421c8e311d3a3fc484083b1036a43e45dd9059269200f4076806b0d9a)) (q (ReplayFast.packedGroup 6 0x144c0318061106e1c6c409810d0b2e0e941a982148a27018c0308837102604341d287991152392c9c6867d1066144a38fc6dd0e3e07ea289c069021a204c41b87991152018c0308e4b271a19f41d285130e3604b434d86a9233a0bc445fc58311630a7415a48a9821a018c034812d075e4d6c413479980c61e641d583af2001221628c84b290f313e423f849a90af17ec30e483f8d3e451c8da483780d2057441348338afe177a411c6d9069e4982361c6c30fd120860d380f3245d207e985873124d1207615c91e090370cd4194414b92c60374068867d1a86052c23c854d1a95206626e8d00902701a409687ab910a209a108c041010604240d3869d01ce1b7436c92630d6a1df4108814e8f47009c00b841d0f55165e2a7854d0d3511360da81508897095404c41d983b20ed41db912483b3443c1dc9112821b01a4225803b074a019403180ed02c611343d188190b2e031c06481a703523fbc7ed90071fca0ed41dc93730bca3ff480586cd0d9e1b4c36b867d0e0a484438e87190f1a07644098497026a003c08682170d9220fa409c06300ca3f6c013801717760e3c1c98fd107d6159c0ee845f050a07ea2cbc44b00d2058c0318597200e433c40985e48b2f112c034816301da00ec9b9859690331e8c22580ed00d200ec031881b26e620647f781a70b61206640d937308960ee41da88190f4601a40b180ed00760e9440e8109034e340a40ec0610e7e018c01380171ffa402c33e93590731206e3d1844d089601a4032806321d64254803810926aa0cb419a8e3b260120663d1844b00d2058c4114813821225ea3d1c44d00d2036c011818903161e8c0bf90428f47008c0c480db00d2112c1da817f0f451eae255838e8f47062c0c4816301da018439f80d100ca018c00b9377203a40c47e3903d0166069c20e840f083e41044768089085e40b42f2827723d11c5636d8098889b0e9406e80d1089a11e235ed3130bc9113622680610e7e0e9422cc54d0f451136225806902c604b46c7882301b606240118069089611349bb81810a16064479e83a50d7a0d4c7a883b71ea6151c33e84588d7b018439f8d64889b0624030873f01a2005c0598515074a1e8a225c0610e7e01a41d280631c9204240ae81a702a2498c38b844b089a3b042a6871501ce1af238ac54d0a7201840318e49034e057439f81d303221af63d18e1c889b14e403080631c92069c084815d02a2498c38b87030f561cfc06d80d10046005c07a81d3031206440c58e1d1cae02cc05881811b16182c26a869b0a923b0c219852a889701840318e4900d2069c084815d02a2498c38b83a526863b0407a844d03a606240c8844b1c39113629f8856889703d403080631c92069c084815d02a21c043a0919500ca39c406880170162112c74086bd04ba115c2268e8d103609dc52c444b81ea01840318e49034e04240ae815124c61c5c0328e7101b6008c043827b245e112c0e9817f0316395a35ec0d1002e02c4122806500c239c412e8e8d04ee03cc144469d8322039c04d4513804e005c28988a88aeb064438a42138b0e072e32284b280d30e9406e80d1039611e4034411189a61464062c485096501a6088806900c2031474d8e99074e3a72062c0690222084c35e81cb018a14841d2806300c219f426984a7097e199c2ba8ec700d2044435e82130cfa0e94062852100c6072c26984a7097e199c2ba80610d3a0e9c75e469d80c23b4a2bac0dd0c2d084e03082131d663b041d98ec4842719ec75d83a71da1072e0e5811100d203141d280610356084c0b48e9b1d3210e41d383491d3a15342ba869d0f46385a34ec6e301ba034403080230106039c02286ef04fe11d474b83eb013606240c6923f1ca515d60308e9b0872037499283a30b22185c75142138396044403480c5074a01842ba82131d6638d44098ec500c23acc40c8e1d008a039c39f81ab0a4220742a7869c903b018470e8eb30aa23b0434a86a907f20ab4215935512ae243c1398e8d050a22c240cc67d00c21cfc29087a30aa21a547bd47a38a9e1e8a409c0610e7e0e941d98ec10a9e204c70e87a38f461a6a409c06107663b042a7873f03560e9407380450d3b1a6c06e80d100c2009423a83eb0c16101c1208ebf1d0210dc13d869d04960a4c74642138982084a3d1c0dd01a2106c23a4213818a148403481110aea084c1d280610f4638cc1d48e3d099211623ffc0650cce16ba3d1c069022203140118017028e14842ba82130d2a154406d87a30836101c0ce8d71238d1e8e1d289828aeb008c00b854d0a26145c0a386bc842703142ba80690222018434d854f0cf6084c3ccc06300c2391c375c3a71c9519ee1d68e1e842703142908e4d00d204442ba869b0a9e1af426082ad0b1a19ec0308799074e1bac68c82128f330e9403085951d751bae1d28930842703142908e4d00d204442ba81cb0d36153c35e8023002e1304156858d028e1aa433d843903560374068806122fa084c21092b3032a0a548b486eb1d6e483c7318e8f03ba01247d746eb874a0e9c2ef8eba8d7b01847d58e388aeb148403192d688b31a5434c84590aa114963f492250c3908561d2806300c21c6c72383a70752392c727854d0a9e19f429241cb822201a41d2806500c239c47358e6f074e0ea47398e770a9a153c33e806100ca1ca42924111874a) (q (ReplayFast.packedGroup 6 0x127e363849e99ab13fc27c8cd4a01713fc27c8c54a0130f6c21050038116024406780d925253fbe27b8cbc834709fc15d815f01de068a7f6c5590bd536be3268dae9d730f9475c84be9d7b3af42144135826a484c0e945e38a02178a5c9c3d109bd2e465c885f70bf217cc5c94bad975a17e42f98bae9fcf4d7c3504fe5a44e1fa27f1c5bd0c3939d63038e7489cb05942724fdd8bd23f6e31486a0975b33cc2ff8bac9fb313fc27b8cb897232e44657860517553f4e2818501151133a61aa83e6972317f42ff8b90974733a42ff85fb174533a6674860317553f460ad84be9f93140c27b8a9c9f8f19a42b1864a9f8b191431d8fc494eb13dc51d4a7394e613dc53a4fc5844216ca7dfc3610965348602d8390990717046418d209f7719349734fb98cce192a64fcc9f0a02140c5434faf8a1228f264fcc9f0a122a827d5c05d00b212ca7cdcd21240a48ea4a8c5f512a2406242ac6030f851ef642a87bc814b14740524f9789f213fc6684f918c020da46ff4f8f80ba0e4a7c6c3691bf9325e27c850509fe325a7c3c0ff267d3d767ae87bc8ebb1d743f24f858aaa195c9754dcf8b1e16241c48dce9efb4d7c74f4f7b8cd20b8a6ffc6511bfd3dae3dc8930951f11f424e4a85888616ca3fcc0970ff21e1c1ff4a83950a3dac5418501151d3dae281850919192a1628284ff0a0e2a127b0c05501653d7e07e80b29ebb1e5c2514f519bfa20ba79bc35d0ac93c1621d83e29e03199c2d44ed38aae17d4767d1910ad93b2e2ab85f525613b267ae8f370c363d7a761c6610b65389606a8e24943b07240e28a1c9d7f199c2d94ebda73a10ec21549fd93fa29da4d7c1c9135d050628c838702813ae606f815a9d6f00bc1214eb581be3892756c46b01c13a8e24780349d3f197418b86a09b6f14743f387911b6d36a68d88da89d231e5c3de4e878886389612180332739298632b8a611a01202e2de8e631c4a202a741c5bd22e539d61be89609ce716f48e74181837204840c04c838caa320c3e44e718b9a156c73041538b9a054a737d2031ccb1f5430e4e638cb61a7a730c6610b51394e248864a9c9712440ab8dee9c7f17d462d4e3b8262223a6e4cdc909451b2e36591b49c6f170c3cc4e358b661772719c37d0b1938b63e2880d0d4138ae1c48e2984161632712c6850fd1387e2ab8d9a9c3b44742b64e1b8be633b26cdc65522b136663f3866e93fb071c4fe4d959b6237ea6c9c5c51ac933ae67985fb19d523b601288ec8b6303b42d84d918a2e4b420b9c27902e5362e2848f609b0b19748d44d53835e354a0a5c5b902950d4e07983528b33196c2cc4d8181e24cea4a5c94b262135e618292b89aef03c46cc47eb836a1faa498c5f512612476224891c813b010c04e467b876219ea6b7c1b1264135962fa90209aa300f49214c818b72320268bc0eb1a2d34f60208d9289c713dc2714d1b81d634f23fdc27d0ff51fd607a87f48de7058c3794c7b83da31ea3bdc42f0ef5144e0de85128d3b010434e4d198a3a4aca686c16326d515c62fa85709a0706fc9db4d018be6348267ec5b7231133e60908d76980b03f46024ce7810a02246bc80871ade4dfc6c048a38d020614018923301be4e740dd8074804b0094121802301b64724916806300c21c6c37d810f0e7e009c34080dd273a1d6421a88a300ca1ca413b81ad00ea03cc67c832a832f014c0cb4ca788aa1502652c2810685320e342866e98f70b0c1134bbb83c6089a538c0e501364c4c0374a619b6246d2002c0050435267632385ae933305843d749918c4648943f4498381de1aba4bdc64905c525de0b1803b1ae925ce1a4839e92d7110c30c46af800a1aba4b2c445038614da4b1c1e125ed255e5308303060e29c2498c3690ae124b649689310bfa17ec6524931925a33a43008cae925b17cc2fb85f5194d237e2e288de924317142df85c919cd24761d781d8921f19a42ad85a892172c7c2de8b1891fb2c5c46fc5c916b523261b48367161d22a62db85c50b86320a41bcc7f247231ea419c3c70095208e0f2820e9027121c27747a38ac600d23ccc6551f0d1dee1a583ed07ad1af609484eb238d15d602483b30ad20db2289c44126f1112e0f7822488331c743914399869210c46b492450db908d607f9340842b18042b5414b8cae155494d866e821b18048ac4069842a018c03088370e36204c0868069074a112c01d83ab075e0ec40b1851307d610640a5934320263c1433e83990d3a1af47f3414b87d60e9403180610e36019434c86970a1e4e5c2ba8413080a3f648028f011f8a3ffc0a58083086a08d47f145758a320fac1d2806500c61e647ee90131e0a3f242058bbb01061a74085900d10463f4a20cc513074a15d43d184190f3115d61d280dd01a211e41f5816301da0ebc03180610e36037406d80650f323f7420f840f11da40347f38089086a0d3c13b85e50d9a1d9c3be83d70356135429b90108a270e940b180ed07620ebc01d806300c21c6c06e80d100ca009c00b84730f323f74809838f072219f425585670b060e647e98fe703ba4d2c36786db0e3a0d4c0fd8cfd1e09116628e81a08897018441b8063042a3b24725937311050d4e0c8844a842b20dc0868069074a144c10a83ab007615342a3854f0a72018c030871b01ba034434d845906a6400c78080ed02c606ac3bd8574842b) (ReplayFast.packedGroup 6 0x48f40b892850db60f5c985816b013d1ae61a580490d714fd6047808b04d6217a4e8c10100c2070c4e85295886a4a529f9c10b034a05d2409c50d10254d8e077806e9edb018c9b1816302c23db29f8c5010f85329e2808ca6a54f03b40e892a700d94fbe1d59116a44b489433753c780ca018c9ccc6470c720b8a944d2890cdd0afe14d8311057d4dfe88c81f7045609b2253c64b094e0ad299cc37f12c14a4e937824286a701041a9415182ba05426aec5211ab948e62889398a42702bc94951778bea484a88cc5f522314066354880e9c57182c7154e438bea40626f1c6071bc50276074809c9a7b039c69e4d818a16390a5e5c5112471109630493c687d30c3c03a83e926fe4ce218fc1a9063d108e2128699084505460d381508eaf0ed45e5470982c236041d791950e120044001875690ab193c42a46a38a8245dc35153ed851a03829f5c4fb0d7d4fa602d91a5028d4f9e0268078a7cb016c1c753e383ee15ca916c5bd245932c69f18cf30bfa32c29f1c5f30bee32ca9f0c24304e14f7e29191ba9b4b02346d253dd8116024421453db82ae0b8a9cdc43709ba4e6a9a0d2f726814f6631d863d02554f5e2ae83790b0d05ce0748172a7ab496436753d38b4e192a4f0c31513c14f460e18326a79f10ec23953cd8cd216ba973c38b25cd4f2e8ec8168a7930c9c0dd819ca78f157c1018588a78b123c1af50658cd64192904c20d2411328e0d0819d0276328a7b1c29d23e5390e29691689c5f3d8c7218e2ea56f1cdc95b86fca1430de424484b29ca7199c7294ca3811a00d264acca3198a140464a4ca389fe14146514f2792964284793825520994f0e8e3819ca70702449c153bf8d024efa5b4c317062a2da29e0c31505f54efe97b911ea77b1cdc03a8e7f0e494ee6574850515d54ede5c084ff1709310627f850118814eb6067828ea73304ec0be819ea47305f491c511f891a447a983c69b260e06729cbc05123b1425e0699096a71f42cc79c825520a949de1509276852b344c14a52b7a41a4adc125872ea71b1b6c68bc0451a2d4e260dd91c6a70f00940ce81a1011a48a408d92c300b601d49c1c35500694de61f3855d06aa16320a8c10902a1357621b8d5c9cff483473f5229806600bc34091c72452037c9b9d3a300e93e6e2fb8f9aa6d74d2484ad34121294d7e68980b4a6b3471c0cd53558c9a211a9a9c30325c94d2614e911ea19f0c1497250cb87ba1082747ce8f21960eac86752698a2212540be9269204213ca934c51124d213bc1f1817d23254bae0bd84eea413458c9919208979f19a497b864a977f2efc5e7520982760ac25d9c315176544ce9759209159d44a6894938322653a6e1d683b91d354d0e25a84b9231d4d063358e52a67f1624323855d0abe0ad499dc13b00694c8e14f82a100694b9e1bc92e6a5ef0a8c97b4b8380ae2e0a990c2c50c954c4e25e9311896e192a987c48d24d14bde1528034a5e710f423952eb862e0c64572487380d221ca85ac655216920fe32a883ea5cf050c96b4bcf98060c645e752dd862a0c0c351930305f94b5e6e182b5053e00d2968c143056d4b1615b82b5053a0bc295cc20904e54ace05788b8a563192416f529b80b64a6c1c752af97ee0c645e24bbf862e0c545df529b853a298a08ec11d023e192a949c51d1b0549de8e381989217242c58e52698a2213b2922c67d21c5490e18a923a9c17114c7055239892a13ba0acc53102b212fa705c5fd1c1548b62fe867090a7193442950018a2e36aa7fec65512a10f668c38d9f07b246323cdc47f09f21e6a723d0011c8e0ebc7fe522384560f3c2f752138aae17a2678c5bb19e148462e385c3163932968e78fe5061e3292732c7b71cc9230e4618878a41f183434d479b8f361f7a902c2f1055d32f61778340993b327427c84fb1929327665e8505193945462db824888db11b423280e08f3f1e7c8a84eb9a0d23ae28f4c61b23d5479e333864b0f4715843d151cb9f8e00d28d8c375096546a62e18d9aa33b01741c8919b8066083a270c63309c11b2e32a86caa32309e407b91eca31713fc5984e918bea3a428c4c05d1a1145ce24785611f7124c61b48f5d1261455e24791f2a2934bcc22d4ed38b860922126c7670db10926301864f04921f0c3ef8ed30faa1efc30f82472231092612487d50f6e480c987824d2231207e13a881e9ed7193c7b54e918cde455c98748c39d2215c23e9c8c30fa5094e17582529efb0c5c7be40ab827e02ac22c4e1d855a06825d2c1430335094e0a182b08493155c30f824904a6387488c4ba3974617cc2fc85f5174938b671691198aae17aa88ad1912031444e27f84f71975444627f84f7196d1d8e3b18332a21f1e3c2ab92ae9d5b118c7564f6b9ed61afa876c12d094543a65318390a1cb193c76950b5a29246d23cbc7970fde37123b1c6c50ec5425e06f8472a12b123c8b15091850a2bfa836c3cf239541ae1428b00a0d311041f25065891e192a831c43b07c941661e783610841415e17591c08f371e6c2705043827e083415a504186c611448dc8878a07b0a1430f50318706162a816c6950689408622083e2a03b0a147f24e839fc648947414cb5844616ba64bc55b0b15322e64b8c8a88f711ec8da4c8d803a00cc1c74c8b991a140427b8c8a991b323427d8cb4a023156c8f346c78c9a195c2ac93b91d05)))) (q (q (ReplayFast.packedGroup 6 0x1149da49178c8e0aa4153829f05420d7c02f8034922713fc2818a38921324240e781c71465242658181c51479240e4e289bb0392267a47cc10127cd23de18b8bb291d70c2c1818a5c91bb0ebc1d38eba915b03fc03e48939c0a0e3242fc01d00660e4a422c4851f71025647588ac804321140108094908b2374954886b011602340cc884510be4bf4449409591ba4aa404a487b8c0e21ea478c47f026212723b0d1430ec244e2475c84d124a245c48988f111c308bc048808b011e023404b8f291e160f440b5890290f714641c293dc90ef23e447b83d112050f5607b83d4812b025432688811126225c435885f045e25b42e4830510ee39d443d83d109f637c246ec887131a0252010d2d50042022c0168029003200ac0a3851119451ba6127824b1f0113c63278eca8653182c8af431b8c7a191c2d443118bfe48aa0ecc1611fd502f62da83b103b1025604a889d0dd218c437483110cca16d417580bd0cfd0c4643586e9063613c4422886510e2035c188832306520ab494043298dd2035c191887110ca0c44067832889e3219443880d7019e4ba4156832310d60c44194c29712364fd218dc0d70dd216d41949381017b02f406c80d7019e0244045808f011a1a5434b86a50c2a0c6c14b84f104de033c14b887110d6217c46e88968dd316d4176895a8c63035c1934095812a34d406c8613005608944468e790b263b1a04ac0950c6216d4a3a890e812b025437492a90c611ba6067895b051d08c69bb8f78812b025406b895b0645027e709809f1c22091c70a409f8496093c72f40958c6202440458081011e02344848d350dd223ac4cd892f250624344ce83111caa39f470c8ea91d123914118822f046603a421a834f035a043c04f8a5924820f4435d809502e91ba63188d35121200ac4708e51044e247c478899d0b261ba473648e18c6234d472888e101b218644c78ec691c3036430c88e1062e3ac2728c0d90c2a39c24cec08f011a3a04a3c8e56931f164c912491b8116023c79348dd862a023c14290b111ba4312484c08b011e0944304826e91ff18f44ce48fb9dba15a477446319a6a18c2374c08f011a39a417b8e508c6318c444688ff0c6251dc2da859311f616dc44e82ed01ae0c9c06c861712561ba448448fb81ae00ac4c788fb05da0c9c48d8315044a39b247fc63128ee035c19588fea44b036430b802b044e39e247fc02b044e036430c8eb11cf2164c470831911fd39ee0c681d29cc312bc1c946318c62227272ed279073922ce99292248c6316d4459866101b218c49b048b38cc20364067808b0032023c01585b505da0bac33f86950c2a0a5c730826f1165384e7098e5d04aa39eaa3cc2f71d4d51de06c86151d8d51d606c86149b9f181c6e754738c0e161a0e5c519070a072c6f154258bee14243e14da38062124c6d1942509d93776215842706c20f3c6ee4a7394e6140c27e8c549c5318241c58e28a8e309c47e4c0fb016533467e48aa309fa3342a37c5f31b5d51b618685030f8551ae1b48e42a8d31bfc1a2472d8e5a4a52241c40901fa10ec23a401589060052a33c277043101c639680708ed3492c3b45465882e36823abc0f10ead44562fa9114a8c719a4173546186061d7a9bfc28126fd517e08e80349bfb37f46cc545d8c9616cc0f7945c9a170074685545d85a2088aa2dc22323b60a7c15754598c12082440a54578c1216229a0d34100695156348826d2779514e29f81d4a8a303bc13a8a58a89f148c9d0544d8322010407380990c0a1a7209ac109034e04d2a25c0551c111c8e9b9835500e907e6391871d03f15126303858ea88f046c08f84eea88b146c259503b834a06ac0d4903a9e1306440c58f08a887435c2c99078a56318ec958544184ee164ca0a502b810e02148155225835203d437751318ca2141c3e15123a262426684c859322453c460c581911e213de6775818d1ef11c7e2dc8b5b16ce16dc5b04623a44a188a2dcc5b916b216f45aa45b98b72170c5af409d8086095438f809ca87f08a411282cd03dd50f60168390a87700e40218e66a87311042749328a86f1c5c37a81389f6b3ef41d78fb48b63069c2d8543583d6168c1125433a4de0902a18c6a9068550be45186faa85b0d3c21a839ca85700e4036542981a6037c23a542180365082a13c29b05f550960de817ea847021c0428f0a87ab077c12383d4a84300c41c852ff834e4bfc0a7541f82ba3b928c0c05123011dbe3b786e29ac73e2c7c18fa11f463ea42b4859316a92a060808d6294ff2a042918a7ea83b156c2e68588a83707ac1114d578232355c0ad5419888e505e14e82e900b20ac2a0ac4db073a4c7600680132639504e1df8800a823496427984ef0b16503e1aa90208ef718743bd9176a81b141c6d7540b8ac216baa04c64f0ce218a4767540782864702a02ccf9097d496632284ef09e60d7481047a588820f82295c52b02ea49643d254038b7a2092a00ce651cb1094e14e8252a32310cc0db9190a7f30c8419e431d836e0c749fc53ff85d247029fec3070f85211e32683070a12211a9fdc2e91a894fe607b843323d94dfe2ab87bb0f8a4dfc2b651b38d0246ca737ce6f0bd14fde02e9382a25b1024896510f8c9e443a4c1c27713054c2e2fe8b2aa50b17cc2fb8b2ca35b19748d691baa36f46dc24d409f869e10d404481ad0dde) (q (ReplayFast.packedGroup 6 0x3bc437787eb1dbe3bac0bc8ed9024a006c0d3870924fa383493c88fa8fd70c7c77881ad1db604a409381791db20494083802f1a4a1bbc77a92eb09b6089c15c81a725391bbe011802923d6038c07a80e1087a3bba240c08726363b8218fc31f1dbe00bc24086ef0fd6164411246ef820e05e476c8481036a049426d929c89030c7c76f82b902f214840d68edb025200bc2408226863f3bd426d831f1dc64ba40bc8ed9036a0494083922f253a507c15c82bb10363b9a18fc1791db206d47758125003603cc18f8e0d09b61bbc99288fb99ea476226dc02f09b50c7e079802f063e136e0438e6c863f05e476c8125036a041c0b0922e843b136c98e83a2835b0c7c7738d6f1dc647ac47d8edf02f23bac76c81ad13a238349c987e2835b0c7c77391eb2726021447d8edf02f23b640d68d6f1dc603cc6a78591024a087218fcd6f1dc623ec76f81791db20aec18f4d6f9dea05e476c80851dd60494011802923d64ba46b780e11f9a040c7068eef02c210c49184d6f9dea05e476c81ad010a3bac092842d088610fc3778eed1dde4c9472f4d4f9dea05e476c81ad010a3bac0928ee301e635bc37793251a9e110c21f8eed1dde397e1a792fd0735353e8f58ef50052008c6a74d6f9dea008c01491eb085a353e99680e09a3b3474778431f81e623ec76f802f1a9e0c7c7364d4f9dd605e476c8023005247ac216843101c23bbc08086531c19340e0b78eec8fd73bac0bc8ed9020e008c01491eb01c603d40708eef087a10ec77887eb1dd923ee681802f11f639a411148fb91f63bcc493c5a31de90c7e04282f7063d23ee0b28eeb02f23b64011802923d616d449392e911f610b421880e11dde4b3408181010d9a3b8c70692211006058415c902091f705e40b285b5124e4ba476c81ad010a049452c919511f64c52493d3d9063616a4322812a91f700bc47d4179a3d605e4773815706551c9e25d8ef089ab03b470641fb9a9e3b920bcc1211db6041c0178ef50e4e1aec0bc844508863bc47768d6f05ee39b20bcc7270d763bd497481211db607ec76f802f124e16447758e6d035e0494083803105ee397c0bc843509aa4e7477649278c2e3bd2393cef502423b6c0d78085024a07ec76f92e914b210b4393802f0c2e16444938e6ca5d3008c01491eb01c603d4070843f1ddd39b61218ee083f739b40fd52cd9dde04047068161076201ca681c02f044907ee0178222824b049477a416d82da0552092d2e9020e00bc0fd843f088a110c7778eeb1de23bb4681822705724bf40928ed9259a05b68cb9294824b00bc9748d03044e349409282db05ae3b9c949816ca5fb0ebc7408e0c9a0707ec2c884431dda11147788eeb25d2041c01791eb04863b8413e8ee70656340c15c90c58fd63b620fdd2e9004600a401791eb01c2090c770827d1dce08940fd90c4a5d716949e952e99dbe09ec75b8ee0a54747ac9514fc585463f147e3416d84fa3b8208ac1b30da203d47858ee10d9a492c00480110efa09fc13c8edf1dc60454706816d24fd045693f941b0b46045294fc1b302c24a0494f86cd24424cda94fc0f500da0ebc77552818366001c001803d029e3b7438187d9264a05b62c8816d1dd520062c885931de60f2c400481ba3d6206a924c10100f949063c6845aa4570e9c6954cf5874a0f2c1e08ef319ea3ba2912c6151de9487e21c8eeaa3eb03bc9a54e799cda39e411151eba5763bd2810ce0d1dce0cbc13c80ed23b63b7439e8245048e08ec770498fa836021c77048fb8572088a3d3c27523ea3b8a002c3b10b2600123b8d41b1dc1045607f918303523bcc00f8037009e014447d8a811dd23bcc77783b301fe3bac21883490ee21dcc3bb876b0f4e0db41f5898f20420f9c77884d50229087e1d78e70801706cc15d800b24fa4a74956800f043d002e004800b26cd35de10f921f262906a60d381a905133b6416b8ee683f7021c77585a31de6038c06a80d3019e07ec70681011f9a3bbc77184310c3609d41238e5523d507ee0ef81f71dd6168c779859101c6035401e83b100de367436786d51dda35dc38e87411dc609d412381fb051223ec30d83551dde100c1f14d7782063bbc01e85911aee3baa8fac1031dde47d477580ff1c1a040c77780e30e1147d62188eeaa3c305840ad8ed8a18b3b943858edca163006404880cf00423bb4779807907923bbc7f5cec71dd53f3603080ff01c13ede0c4817e9f0306a413c877c9ef305fc76d4f0b810e09f493e4efd9dca0b2c76f4ef994c647d2765cee505963b623b8c39d0b22164c76f877104493b1e74080f5085e022411a8ee31d123aa472a927c9d5349e494a4e8984ea09dc7708edf286a3bd2740c3a71dd201441d291d89cfb0cd47724e7983c607b415a49d1887227447784e7181e201ba230c0f70c361182736c2cb1dc939a61638ee49cbf021c9a64e57a3c23b6a72ac1ab034e3bc4728c4bb1db1274621a84311dda3bbc04889d09c3349e41d04e15834a33e476d4e1384c62e0a708c5cf1be318242ca40a3814606825d9c2af23822dae02c814696d30c545754a5d96d22dac18c8b7093c703b494f440b8816352a4f0c9e1049e091c77e49e19df2092c7e6499d8a224baa4c7c98f1f6e0fd4777498f87f20fb4776498d84f249224b6d27f0fb209c2273c1bd09ce48ca497c9e113c5247e48489029237) (ReplayFast.packedGroup 6 0x18c76c81b5102e4eea037c16d1dbe06a4706800504ee10c407983af0d5e164477a84db00de3b9c0b781b51db235040468edb03621c9a0dac1b51a3905be0b68edf010e10c40d48e0d075e001413b80f3277501be0b68edf03c2021c21881a91c1a0ebc002827701e64eec21881a91c1a0ebc002816d1dbe09dc03782170e561c143669363000e3552037c1b300dd05b60b68eef00ca07548f5802101c210fc77a416d80ca00140d48e0d23d613547798021077203840b78eeb1dea16842228443044e3bc477682b905123b2c0b6929500064c9436b821e82df3bcc7758591035238341dc80050c363bd422284431de23bb43fa816e89ab249c775800523d608942d092a0800b0014771431f88ea061c23c860b1b5501be15c8e151db100169128eeb063e0a5c216806f000a06a470684d51dbe03b477a84450886169c7788eed24f202249278e7d1dcd169e0d48e0d035a110c6818eee89ab0a4c34c80051de6249c4b6431f80de3bac0d48e0d1a4a0c7c7778ef505260a5c2218eed02de4c9436b821f007a3b741328d4b1dc90c7e00281d5835a3bd2037c5910c223bd2002c1a91c1a0084002859109aa3b7c18f87d903aa3b7401e8eeb07623bd403784430d9a3bb4925929489ab00142c98eea800b00140318ed903524dc47064005800a3bd2168c3b10d5d07560d484d4800b00840d48e0d23d6032477780e101ea0ee421684431dd63bb40b78779264a470c36b81d51b3a00f476e87d9000a3b7a0ead1eb0042032477781a91c1a110c7768eeb02de4c9436b877923861114778842d077203d40028edf0b4e39c40d48e0d024a3494001803f007a3ba476e91db03c63be415c82d5218900160d48e0d024a47ac0028073057247820d4c1a90b220b440ea881b1dc5075640082d1035216447758ef503aa3bcc010806123d610c41d680e108861bbc776878b069e3972168c1a903aa3bcc07f8ee302023bbc77583ad086216441688ed90fd61c02168c1d51de603fc77181011dde3bac1d6843103521644168870188c238643c542d183523bd43808edf0b4a040477780ff1dc6038c2c88eeb03aa3bcc69285390a7e3bc439c827504f23b84773941b12ca0b4488f4739834e0eb4218873924961df4006839c8e73069c30d83ad08621ce414581cf26620e82380ceeb03aa3bcc0808eef075a10c407f8ee301c606a42c8827711da1c020d4ceeb03aa3bcc0d48edf0b26208407180ff02023b8c777870104ee10c41d688ed8fd64ecca0a48219dd6075477981a91dbe164c77a802100c247ac41088ed1dc603241e18eef01c23bb421883ad088a0d3c778839d0feb45b43fa48ed9dea0754779802100c247ac070843f09b63bba410ceeb03aa3bcc0d48edf0b26206c771861b1001206e7758ef503aa3bcc010806123d603241e18eef01c23bb407a8431075a11141a78ef1073a14fc93c878b08b6460491b41a9845249fc11287d903523b8400e8edd2306021c77581d51de6038c07f81011dc63bbc13a8247086247a2400ca811ddd1c0613b8431075a164c230878b24f24ab468f41d59dd6206c7718e8907923bbc07a81d51db2069c21883cb1042507c9cb8ee9074e21d493e92790e021ea44008ede90430f2c4de83c91dde0f2c1d393971dd1206e8588ef507923bbc8f583c3103507560ea8eef07930f2492441d5824a47ac0ea81ab034a3bc476d8eeb1d8e3bb427491c683ab075440dcfeb1dd907560ea8ee3216247ac77a83c388863f320eaceeb03aa3ba402883c28fd714fc39341d588623a2407a83a7069212ec778853f1dca04948f592011dce0e6c197877724f21c6493e81d5010a06247bc47a988620e9c6144701886247ec8ec8ee9003a0e9c1a482250b220e72377c431088611147768ef11d8e3a0429f84611de5136e7758edf04ee03d42168ef5088611147768ef101120d3c97e84da8b433bd42218eed088a3bc497e834f011203d421681eb1dc209d426dc1ab248d0a260da81b705110c7e8f5924d058b08a40818eef04733b9415c82cb058e3b6494f8ee683f7056c25b84bd264106b60fd81011c1a06b47718ef3087e3b9492e8edf04ee03cc09291eb1a4a36242c8859d0b423bac1e2867d0bbe08e435783ab1dd2160c76e81dd04321c14366934b02c2478476c82c5262108e690f8ef1018239420fdc43f1de647ac0fd81ad1dc609dc7798ee501e610fc1e2867d08f217742a385911de23bac90f81ab043907ee76f85a3254106b6779843f1a4a040c1e28475030e3b940818d431a96182c149418788ea145423c41798356494a064c10325a503067068161019205e477180c103f63b9a060ceeb086a3bb406080cb00ca3b7c77280d1085a349415d8d491dba0a4c13288ed0a8a101423b40c9830e47ac4f580c8830f024418f4179a3d601940bc8ede8193383477181871dbe06b477386ef0a8e0ae41978e0d019210b48f58d250a6e136c335848d1db64cdc0f7870104721ea473646ef9c1a058481041ad9c1a061c0d68ede89b7144c18fceed086a3baa0d6d1eb1cd20caa0c3d1eb02f31f8c32982b906563b9a092d1eb0052008c0188eeb035a3b6c092842d087210d42188ef11dda3bbc27483e108da144a092c1ad1db605e476c8125020e008c01491eb063e3bc477a84db088a03843778eef030e04047718e0d02c22082377c4db063e))) (q (ReplayFast.packedGroup 6 0x1f4e3e9861c925f016c73047f58fea278477d49278ab63ee2490c44b05c523ee8ee829291db3f5c0b08e6a91930bac6a2479f87a21e7c2f448a98cf21a6a445c29d26d5218e14d87e088bb10c422e476f808a0dac3b7809a906f0c547dd853d0d951c2621887089043069c0e946e782c2069c373481d8d4e32f240dc37d289113868d788090e9a1d0c27082fa90072004526830314952006184830514b50a2622082888ffb194474a47f982fe06140de84ec8f5f21447ff47818f021ebc59347f5812627847e582551fbd1fae00e802f028d1f5e0178033191a373c1c947afa4e61e041b18b168f4f04fc09d87a28f37016c6934781919249ca3bcc42b0a1e4e742114771886e48523b1c22f03a91d0608f8ea28e7317ac95a82f88e4f0a747b191ca8e1f36fc10481ac8e0b082496b470180a63d7a377c05301651b7e10482198d32086470082b48dab1b542db85bf162d1b5658c85c516a916ee2dd8b588013002449086d50b8e170467246d5924233b42b3892119e11aee017801b041d1abe02791d88b4f0c1c6d745a19b7e162a2b8c4550c39136e2fa910e89ab4c8c15a4481932e162a1ebc36904290e1e1c388848747156c2e7903087431a5c215439fa82e4fea17bc207027e0ad2168c29d055e37ac103815700690b1631585071b8d0a3e86d90ab05ee40da145c7630c3d0a261aa939c8183030479a8f1d048e3cb2143c695067d096e234917c84734b640b3421f8bf616dc2aa861d0fae15aa0dac06503690876081917884330de41c584b125ad085e150813b1be907ae18686050ff107562f98fec835b18242c641a986c20f3c9094193845e0a6c18c830505f105d6867831902ca3784365417186c24f8a0b7c1f70ae105b610381450569053e01a913f06ea5112092ccd51fde331208ac0fd01610416328879a81a3182c95940cb8c8e18e416f40c7881e33a2061c92f062e0c644f44007886603ac1f884dd02ea1c3c35d81710dbe0f5c003809a81830304851824f20a5030612a824b209d01ce34b81a080df1024704801f1e0900368ed93ff051d002641b8c8111523222002c0ed0e11000e03782b900123b7c0068ed9000600143d3877080df002476f800d1db206a4706816100060014071812523d60304771810504ea09e477a8ee11dce3bac0d681eb076201cc03786cd0f023b6a060c003001a3b6400280c10f4e3b82060c0c11dce002476f800d1db206a47068161000a038c09291eb03d601bc76d8a57007a4c5c76e40c1800a040c77780091dbe003476c81a91c1a058400180cb018e038c9408ef500d61b3408a896880df48fc12091c70a22028a004cee5001a3b640d48e0d02c2001407180091dba4d2c367871d000609fc77382771dc60cd414882451aa10026001827f1dce09dc771833504f601bc770400380063bac0068ed9035210c421c80c11ddd000e0068ed9035238340b0800d1db2069c0048edf0902003476c800501c606a470691f9000600f492d8edd0572476a004c00d1db206a47068161001a3b6400280e30352383469180d11dc6002419680c30d9a1b4c36a87190e820a1c14581a713c6075c2ff877d0a060c3404281928187001407181a91c1a01ac72a8001029d0026004800d1db2030c0d3814f81a23b8c0068ed90352264c70640c3801a3b6400280e30352383404280c31db6207490e40d18012003476c800501c606a470681a7243a3b9415c833501a2021472b40d1801a3b6400281a701c606a44a48e0c8013003476c800501c606a47068ee70366058400487af1dbd002600481a91c1a034401e91db1db90346004800d1db23b9c0d981a91c1a001407180d1024a47ac8f091f881a300240068ed91dce034476f82bb10c503464c78009801a3b6477381b3000a038c06881a91c1a049415c816d1dbe05bc043808900123b8477681eb03aa3ba49fb8edd02c2053c90d934a83ab05bc00480010572003476c81b3000a038c0d48e0d03aa3b8c0818eef076a058493d806c83ab05bc0428edb00120ae40068ed90352383409291eb065e3edc980416f8572003476c81b3000a038c3be927d0e26498c0b7800d1db206cc00281a91c1a04948f58eef02063b8c401832f1db63edc4f141b583c63be20b7c1a9047238320b6c00d1db23b9c0d9800501c606a44cc8e0c80df096c148400d9dd601bc9258005001a040c77781a91c1a0ebc218929507423bd4776859112d501be002800d03523834692806f1dbe0b1433384b703de088c77e806f8d9a001400681031dde12ec7758ef1086206ac037827f1dca4a8c773400d9dd63b8c73c8edf04ee05b4366924b0e0a00340b781d50432004c1cf416f83520414002400d82da1b347718e791dbe09dc0d48e0d075e3bbc0ea84bb001a3bc20b6cee31cf23b7c3938277087206ac037c00501c606a4706821d03aa3bbc1d793bb0002087a006c4392496001407183a3001a06ac3be40059dd639540b78063000a10d40da8eec800b01bc777800502da3b7c13b80f3043a07562c981d4836b01bc77791eb24cd05be0378eef000a05b476f8277035238340798ed902de164477a81ad05a210e4060416f9dea3b640378eef000a05b476f81a91c1a06b42c983b11116260c3fe80c181823bc2037c00502da3b7c13b81a91c1a03cc8f584db075e10c477a86af0b2201bc770808f01c2) (q (ReplayFast.packedGroup 6 0xfde30a85a88637013c960831b23b61f64334829d23820b840b383f70ac2467c2d446f387f240321fbd1db009e460c3ec8669019e078c099859f202d0c6e8ed804f23061f64334810101aa033c4f783c100c216d418d85a9202a0ac42b087a30de604ec1fb46f387d621441f18fff07f23c0a1fbc5b523b6013c8c187d90cd2040406a89ef0dfe0f041fb85a9088e158480a86f318ba182c3bc46f393de1bfc3794c5d9fd2186c5858a0f038a2a2a4f5c60b04b5200631f92c10b511c565b38acb050a2c32385c2b9048a1c2c76480cd20291c2e15c824527fe27bc8e0870b18ba2c2a37ac7150ee51bce1a286950dd34c6c13746b58596476a11cc23900e9091e33787e7240627ac12385ea8d5b10746d0427b8a023eba11bc1e104f608da2f2ce0d27aa01aa1fbc5cf121d0c8e24a812a82f310bc07a817917c1092e0dd8d7e845b034c06f8478831f0fdc1f685e882e7450c8a38e9e82670184026945e81d31e0487340698dd2000a006cf9d001a03a46c39035021602148e082b705624a0c1508069216e4a2c99591db1e8242a484081e102664da40ad41338082018c122820726460d1c35a86dd1a7901a615882a101d2470403490d9024f06fc0ad4069856e3e7400680e91b0e40d403481271e82063c0b9823d215101a615882a1056e470400680e91b0e40d47ce820700d2056c06991830de63a72093c00d00aa08b405840e99f3a3fc40ae800d23820adc15886490c7a03a47a0808b00aa08b40598127206a062c4cf40e9834e05740848dd3008206440738133242e0c8c37a832d0dba1c5c04c809b289a074c12288010a0203a43af400d9f3a06248e082b705620a841258ff102ba00347a0832f00820c8c86c400d93de0032125c00d13de04e609c8198801b0adc8e081891f3a3a7401d816304964364191800d1fe10c8e08481330de248846b991db2101092e15882a1056e0cbc1258322865f06640d0851127110c8e8e083248497092c8e083450d2e4bb40cd424b84c647fa116cf9d01a603ec07c90b71d3a00ec0b1822d031247046ba832b21b108b67ce80f91d3a058c01d80fb216e092c7f88d87206a042c0c58133045a1b4c2f2424b9f3a03e474e8163007603ec85b80e301a6069c7ce810923820ac46bf90350316485c196832f06464362093cd7f024e036c2878da32645079e1b78d1e80d700ec076816300d501c61d58070801b33e47ce816323824a0c0318f9d206a042c042803b05620a8415b81e7031204cc378824b01c603940778f41216e0154131800d265600d484090a9068e1ab2125cf9d0076062481a810b026608b436982b1056e01b403493ab03ce017410790eb0b060ec487c4139a5be3782074c10901d201046ea81330dea1b7404c824b286642a2034c2b7074a081c03491d91d3901a603482b1056e081c8e0928326460d1c15083a51dda080409c849704123e7401d90eb0756438c9c1838d21e60fac0688d87206a3e74085818b1a6e04cc87b86f10ece1dc2776cf9d0d5e058c74e4139874a3e748ec8e9d02c60e948ec8e9d00763bb409c8137031204240858ff11b0e40d2776c22d0da60e948ec8e9d007603b40354eeb810e09d493e4ee9820611e2038cd2b007e01c2773c50506d23d741eb4ee5837a11048e4803127453b8e22193289a4b148c6924ee18c9e17ec9fe4edf84560bf2319c64f22290bee3a6874305f618cc8a749998bf62662751cea30fcd3b7600c943c9db7173c40a4ed9999617dc64944e18a461382765c08b04d53b1e0ab812a89c305ac27e84e08f3b1e7418a831914a93a8e3c888389d2b04ac3d14d23862a1f7c94792990c5a348a744c29704d538fe64885f31925319e59385fb165931761978f4b019a3fe25f7ce3f18b92fb65f685f517dd318e63185f518cd287e50f8a270bea28a250fc5fb0be6289213ec27f04fa41ca4d7c9af18ba2a8c0e28a1e9d0314b42a84e7d8976361c8b44e7b8c7a190c32492929cf31fe42794127824e0612738c319237533b60d28cec9cdb17fc81e49e18c022782478c4f911e116ee2df85ba91bb0eb446e4da387ba368a734c5f30bd5399604394509a8300bc6a04173835e05ca4c7c103131d3986218922a9cbf182c8d94e5d84c246f272bc04f088d0f0e04883c29cab14648d84e51a4ae4ada6f6c08b1bd938b6072942a9c33199ca054e15887644b2706c18b27e536d62868db49c030f1c47c4dfd8106508a6f0c1b923ed371e31b863f0b5e18426e0c0fd28c9367614e90949adf195c9164399874e0e626aac5f51c59353e3008f6a9a9317cc7ee421182ba08426a0c01b24d124c628289309a4b13fc8204d2386064f0268fc50f21953476340911e82b319ac0ac4d038a02370267ac2a31f8d33c602c91be99db039c73d4ce580ae0d54207839092f718ec4bd4cd5a69e43aa4d7c9af038e073c53c49af935e27fa65ec50106d237f2640c5670bad29662098d4a929f148c35145d18ba2253a372c6e514b115c62fe85709853156c96c85a883eb08840fa4b198ca2371a52bc7b70aa615aa4f5d2270cdd278e1b090ec93c314147c649d182624a224cec30d0bfe1afa4ccc30b0d7d265e2f98fe483b3076474b49938a1e181c1ee83770851263e21f847883f3077412a804303f1260e172815a92db14d44ce496b8ac6090a4b4c209258925262fd8e651c85) (ReplayFast.packedGroup 6 0x32f667c819a902f06ec40b880f08363dc2651c1bb033531f63f582b48b4b00e495340b781f602da00bc0170b490b0e00b82c28267005c099431b802e0c6a636c01719e11c1600b87048dbf005c36f45a1802e168226ac01709a91c3e00b870e8faf005c3eb42d1802e0b423a0c0170e811e8e00b87a298d3005c8f347a7802e1e9a10cc01704311c9e00b872698cf005c9334c65802e3be262ec01727ed032600b80c8829f005c0a74bcf802e2f3a536c0171b7d245e00b891693c3005c9f64985802e4cfa4bdc0172705247600b8d9c91fb005c9df48f1802e328a472c0172411222e00b888a91bb005c99148b3802e4b9a236c01708d9226600b92d6911f005c97b4883802e3ab243fc0171b9d21f600b898490e7005c6d3486d802e34c2433c01722c5218600b916481c3005c070446f802e11ba01ac0170069216e00b913e90830c146d7482f86060c1c53648278c0217d46364817a852203a3ffc43308b51ef677482728c53182c8ba42158a0a0da448e86290c561ef410a44e593c236620cfc0af2426067c1e784e48f5705ac4788ddb284d1c2e14c82ae8dc3182c057827086d71b142fd937f0c3d0ce632c8670829b0f4438540dd93c220ba06dc5fd0c0231f2032c50d24b1018e0e48a0680c30a1455c40278086093c0ef80990dc21fea012c017027e4cea00bc14d002d008e1a4836a802f209c47e886101ba21b40318061002e008c19c8c5d03b1008e43680db06560d0200bc89911fa218432c8065025a237444188732286130c43e888f10fe008c00b81470a221f9c3c884ff093a11f43a680dd10da00946a588671b0a05d4290885b004e4c3a1a8c5211b09019646e889910e60e9441380dd10da220c261887d0f560cec19a80650c7a199c25c82b51eda148c43f8351038e21021a8c8fd10c2226401285110ffe1a6c2c085d680cb23f443091430fce1e4432c881700c623940328521097e1234632406589fe0194031806108f6058c0ae8e411c9239141a8843104fe22ca472d1430fce1e4427f8063093a11f425f852112f52226104860911c9037643988dd1106226406e844910da0f1463382e910c21964261887d09fe11ec29087fe81bb237406e469f8c0e152a06ec89910e603741df886d18d20ba443091430fca451432c87ff0a421a7a3ffce4d0ffe2222634c87301ba0d844418899098623f4413887d10c213fc8a187e70f22343425140dd913221cc03080dd0799319e47e886d01b62256195833c81bb23f42da806301ba12346338521097e199c43088899112219ca01889491fb21b417488fc98cf21844bdcd8510cd037644180dd01b614dc726897b0fd2319643f87e5228a21849ef8c5d8632219a623c6a9068926462fe899089b3136415a4c3b828636cc3249444804f0374013860b07c525ee436802500ca018c174897b269130de19b869a86a339844b98351093530560a382b495630c1c8984a8d8a1a37e2436c86d104d25ce218839a89b31924259401589b200524b5c0af0c1609ca48ec601197923f60318065278e25ec012934891bf06ac0e9486d90da23740e7888291bb131c43945e182861784a2246238892188a46cc5f30c39221627e93fc90a315542db856a86f7121c1bd88848ef31de476893ef22492006323863d0c86192438685ae8f5f01746b54779923a237476242138c0e0e1428c8212831f063c30e47698bfa2362002cd5d1d9a44bc8908005201d1c2e721911d22ed1bce81f818b1f611ba6374921111fa2d62374cb6711be2c7a359c393071e181c40a435b81461aba16ac3f9008a0e9c1a487a90ed20db20bcc08301123c52094c53f02f1028e02791db23061f6437f82d5088e27bc374804f0146476c8c187d905560ab437f86690252052417086950d650b561e58155a57e243a051c1e3044a028c9ff91da8147476c16a81e307961bfc3798155054e04a40a4804f03ee018433482eb230627bc06788010ef20c6c26386450ab61ebc4b58def088e05941ad826f0a421c2c05185f110a22ac455384551519214664a885114fa314c6018c4718ca31a41838d4e90a325841858d2310a1258632786511991214660a8c23186e353c61d477985aa078c1e086ff054e013c030913f0b4a192c4b5835a8e17182c37f89ef0dd11bce16a82a70252013c03091db2306033c0f181490de61ad46f746f38c82191418d46b58a4220fa2d2d13f09650d6e1e08699254a258472b4155809e460c08080cf23b619a415c82d503c60f041e582a70b2204a41d2806110020c6c2ad85a50f46111c08381a702aa1c0c992835b1f5a25cc7d9435b848a013c8c1810123b60ae44f786ff029203343858f32863741949a042d585620a748ed42c38d02192c099c495092600d2094c04f03c61bfc8ed918313de033c3ec866902521ad416a82c30b9e167c22382b10ef2455c09942c3a3b60b5435a804f23061f6433480cf03c601841588119006a20048ab412989960f044f7804f2306040403086ff23b6033c06a87d906360b0c8cf88510cd2078c400835b0de6108c0fb8b2f18ba04a48ab803498bb19a432590110aa62c9c63391a916590d6e0f1835b04860f8c73a84470c1609ba1adc35b1ec521460279183257e01840279183019e1f648ed831b05860ab43d7919f0cd216a23d7c6451d291de634886e88de721443d786f31e05)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29141868ac898bf338462f8be7173e3f1c6184b8d971a32142fc8b8e9fd705545684b8d8be617fc5c64fe98a0e14145454fdf8a0e13fc51e4fdd861a0c2c55b4db9860a08bc6ff862f1b710bee5a78af514860bec5a24fcd860e0c145164fcb8cda1ba27e3c22f0ec13f0e186940c8b571e8c2d54fb18b6a20027a0c6090412163a78ac57d1e293c761bb94729dfb09c413680fb0ddd3b6608e81469c7f27742de8f8c99df38fc2fe8ed880ab015402c81a0995b00d4536906497530c241818ab493bb27745d4446788ce16f49428b6288cf119c67785f71959395e1bc8e5698530e14a394ba7826613b24eec5f30bfe2e9a43eca290bf22772233c5f30bfa32aa0aac1550982119a2dcca450b7a2902233c4671ed6131c0aa446790fa16e40aa866d0d22119c2da855b0042222c7a0487d8b72055423385b90b6a2054010855b28b23be4445823d847a1cbc43e85c915722c6c1178ae690fb49b456444678b6a21f448784670c291e5e59b85bd1675135e40a86990d2a30a42a842cd9642142451c42138a0a28da0aac5b90b6a05547b584d706fe3de4104820d0042081442d82cd05d20ab41098017288a13d43cb42cd82aa3dac2dc84d706fe3de478e82cd0dfe501c48480210b6a3bf41a2869527ad135e7d88fc302aa3ebc26b4fc38b723ec4166835b02aa3f347b54fb182aa0b347b585b91f620e0c9fd89ef230603fc2da8f6b10363ebc85a8fc31f73182495c42cd82aa3dac26182cc9ef300842da858b090239362ae8e4c9e3b27242de89cc859b3f1c16681551ed616e47e58f1c89af05547bc85b904120ba485a84d70bf23ee278ec20d040a0a74010866b1e3a0b9a7e6c20d040a0a74010866b05c63c760ab8ef50d223c727bccf7916c53f1e7e38fcb861e42d27e3c5b902aa3dac7d88383059a4fec2da881b1f5e3f1c7e190b49f8f0a742da8609084a515c6fa8f1d0c7204641734fc39722135c7dccfbb1f670c241828ae49f6316e40aa8f6b27f616d440d8faf0042162c2c784810aba157c30480250f2d3de62de8b5c859b05543ec82cc8f2f2e447d842cd82aa3ebc7b585b90b6a35141668c7b1ef20d841c1837305d21e5c21282248f2f16d47b5881b00422e447dd8803056a2614012869103de11f477d879709353de60aa85b51ed63de41e64fb190063eea7bcc1550fb205547b585b90b6a0eec7bc4faf9f3a16f47d6cb4d09fe2cda7cecb5109fe2cea7c6d13d15912ea667785f917513de62c58f6d8abe08927b5cf6b0cda242a7b5c5c90b822d7a513c305156d05562dc8155144e21f62ad8669004216d49a28221014621f46148e4a8147028c2c54a278b6a16e4a2c8a269ec734c45874a278b72156c33680210b6a0a7468e84d3108a1a4434985871df2289c9eb83851dfa0f9c148807526be39427a0c55b0cd2162464b93fb0d22181c94d92c49caf156c1c58e5682ab16d42dc8f630cda3d0473a815508ed3d8e21f890e9ebf49941a24f418ab616d423894731e6b0e142694efb95d60c1455e47059bde1c12513c01b0716289c77d4f339bde12ca513c5b527ae00842c386450c7e18e451343ad84620ec41d693911c713cb62da94588d6304b43584e959d2a01d278ec0210b6a21f453685869d5b3ab427f850116413ab67568b329e2b12943254f039ec209ba77ed3fb27fe04f44334efb804216d42c78589071629b277cc6af272e163a77ac8670aba222a726c55f1bdd22f618588bc96e318049f8480390063934183830d16e13bce019801f041d323e2848c8e8d6b1ad480c4ef1890a12fa777c813088239e2776c51102f63f0a4b6c48d12d93b1614e82e927f6506416f4e79890e143473c811b09e53ab627f850516493a7e34084870c953a5603d8e509caf216c5e740a381460f326f7c1451bdd39361858802984b13e427f8c24865f006c054832e9c83195427b852308f5289e63684b28b7319b438f866d0b72131c37445b98b72170c5a889cd144e071c5224a278b72170c2da8e410cda1ba4335802127f64ffc51387a702761a049e685a925762d1c05192d9270a47243e84e418b72170c5a88b0b0b72170c706c1cf139938262fa8b629bf32bdc42a8ac88b7319b437484c70b7137be09e80349b7f141c27c8a9a8b7316e45a54a27853a00842da813f0f4e36fc191c221279905f60be83228b73289c010829d0b7237bc58282e927fe501c09687a70caa2cd468e8b410a4620e43c893a69bdf073c4e34ddb862a42d241fc523107d374e0998726944f2d2c51f8dd3038e289a6e9ca3f0a0619346e98af127fa1f9c6e24dd5864203826e9c5f316ad373e18591309b7f1d047dc4da7891e31a26cec11b028d366651a8509161d0f561ea861c9aff11546c5413582ba04d217dc30706324f7c291816b05f620226bac2070069138618384e09ae71a042858daa90ab0c1442a4d6b815e14740ce4d3d9a7a2c7a6a7c22f223134f63748ad1104a2b9a635c6ab22bd2fce40886a09783451447bc6550d41067e28e819e91d723dc4758bc08b6300f42d848eb91ee0c645f9482f8a0619c2245c48518d1122625984d90916122410382010069209e475882f17e516762ce914081b7036c4138c6a9a6f068402b91d09a6334c469b83f107da3cea69bd0e107f23cfa698cf4121e60fd48714d239c124e240ce4d0d89f636ba678c1bf097d) (ReplayFast.packedGroup 6 0x473a27dcc1709ee30621ead111197d0dee7ec8cc086a3196433787ed0d8a1f9c9018e910aae473c7f28e6906320f52166c2cd153a13ec54442cd89fa142464c40b59fa60b342848ca0814702d41bd83510146278c30485b5041216242c7864706c20dfc6fa812d14ca3f7c513879694cb05542de8add166e289e32c85b893c70d4479680a386f6028c8ef830515ee028c1bd91df060a16f457940a3816a131c0aa80b506a23ec4513837b0d1616d40518efb07be450c3f3879114ca081464b89e3056929961a881550b6a36da1efcacd060a2aca1e6cfcd14620c3455a40a39fde39d42ad80210b6a0dfc99c8f790d2a1a64102885b002e37bc156835f01460f7c7af94690799289e1a881550b6a19b4178888906f62ea45138ae4907f145c6c7811b033916e63458dc886a33ffc1a88fdf06a216e20cfc361033d119e2338a6506162ff21a8c66d0e3e20fc8a187e706f602d433381550cb216d43268af7060a0c1c5648a4509862cec5ae8351168d2d7640086670f2220e423f812d10c60ad42a98201196920fe2e18b4b06f62bc433385c302aa0c1c51f883f16820d461a88fc2951f4aec96c8fd08d6b2a3c325446786060c1c53b437b816a131c0aa837b08ce16f456e81551c120dec35a80b51cea2f4c2da945908ce16f45ae864d0fbe1efc56c89b715be2b4c55985e3038e14845178acd045e199c7e1915b15ad028e2ad906307ca028c22185ac9c131ad405a837f06f60554010823d15b228bc0e389b68d6b0dec23385b98b86055456d437b9c7e1ad42dc84670b8602d477681431c122d2c27b850116820dec5934eed9c7e382423385b90b862d2c2818a3e9c7f02d426686b58d6a16e423385c31c122cd42e184ff16951ad62dc84671c12170c05a8b350a0e141451f8b2708d205cc35a8b049c1316e432c84670b8651bc5ab45b9a01e16e2469c0d31dd916e605a85b91cea3ffc75680b508ce16f45ae88d29b6f088c6cc45b988ce16f405a8b5d1ffe2d3432c80211f5e36bc1bf8503047a16e25aec5f316ba39d47f54cd799962e5c0c98c2088cf02d42618466847b050c61d9445041a08f24c5c52d1f85214e4ca8dad1315119e71f8155004216d4336846716761c7c7ef86591ffe2d4427f914310a636bc5d18e09015e36dc23e847f19ae199c34092391002192c63487a7040e0ad27ffc4c70169214e7ef8659125a214c5964b8f84c64712233c655016a2e3c73a84671b5e2cb42828b3a971f1e5c7ef865908ce2e3c7d7cfaf1b5d2e3e7ef86591c7e02d40aa80210b6a19b42338daf0a0a2cb41be94731036181c31f855d0a962e3a71fd00f1ffe119c05a86551c7e16e473a8d791b5d38fe32a8fff08ce38fca0687969c7f3ffc23380b51cea35e47dd4467816a16d480a84671c7e082440d50159cea51645c84fff9ffe403e26180b49fff19545228b3b0a0e36bc7048b589fdf08341d14fe99fd22a4c2828a889fd3141c2848c909af33fa46bc4feb8be64c2a7efc15515c12a965528a950a06330a552c4ff0a0e2a926bccc930a122a52647c29b1af12a1e5438c8f15213f2e51b85f7148530560198031003e083c60a4bd7849606ec8b382b08703050c2f082b106e30e041b888dc97ab14145e14bd397a62f542828bd697a7140427f8bd29f8725b42468bcb1fa13c0e15782b7027e2372780c02505693ace01288dd05613a6e52a8507178909ee13d8b250a0628da543c5070a0a2a1a5b5c2af05621aec5b54c7d853e31f2166cfd31545084e16685070425366633393449a1b2cac2848a4292273f7c4898b32816b02d47b54b29948214245944c9b96ba2b745628af31f8e2c1a33dcf0304d902d60aa866d0b6a19ec05a94591a7931de3578168847b081442d40b598ee02d433d81550cda34f40a1855b02aa0084242944523f622cc7d8823d108931de2da80b50cf605543368d3d129a366433d8c9b18ee19645c68dae99372ae41868a3498ef19ec7f54c738c1634ca637cc451a1a3162614cc29151613ec54f4c298a1213f464d467b8cf6130405a4c078a123eea4a6c55b185119ee2da867b28b217242da867b016a156c6148b9102aa2b845a88b2d15922bdc280894c98030de414f8dee8cf717242e38b58817b02f433d8eb307663b025e8ce9b1d3a0ec48754ad181fa3d82358ce51068502d62da8fcb28b202d458880b50b922cea05acfcb0ab6300405a8bd10d622bec5c68155180e2ae45688b0f0a0a48d2603c66d02aa00842da8f1d171f0bc447240b598023f2c2ad81550b6a2e3c5e886b1041a301c28b8c6f055a1abc6c7823d1b56181c78092bf016931be0aa80210b6a23948ed8e18980f2b4432c8b1b15722c5457384ff060a51ba358cc011f9605542da8c97102a0d843038ad1161e200432c8505236a0ad435887e697a305546008b8d15722b4451a86591f852e3e0aa8c0117a23f2c32c855b0b6a31dc3548b8f171a46d43f3879118e631bc2828c0698e7181ca3991b306c221e46394c77971e2e3463b84ff180f21046034c0182aa17247f78b0b15922b845b18fc715ed2dee600830306122dea600cb89060a30027f7c5c91f963ffc3548ac915ee0c147f7850509f22cb45a3900d8c0e46ca7f7c1550b923f2c57086590b6a3fbc6d74fff8b923e742da8fcb0b923fbc0aa8ff195922b844a68af69fdf17c489d8814990b)) (q (ReplayFast.packedGroup 6 0x2f141b08ee71869005600a8173137500560b986230be607b400a80a30cb219bc3f385b91562196433787e70d0a1934475887114662adc7ee899d18b613f4303838503962c041028681151a37bc2cb8d1e91d719643378eef0fcd1d860e38b848c472c2c0f681c5148917862ad88448b7307b400a866d05e2178433685b88bc308244b48b7926a116e6954820912d24d4460082ae85330abc02d88dd06f234b20f6c1730146005414c81ed0b7219643378b0b0fda1b143e0866d05e221c457f8ab711ca007c26391d90bc2199c4c58ae516020c1427c946e8bc32bec2ee8b071d4215648eb88d88b73005405186590cde1fb4362866d05e216e4954935111ca0ddc1b991cf063223ac3b48bf48b7319b400a81ed053219641788c51125608249a888e5055e16e41bb863d0ec2262c63741ed8532188c00a85e11346196433682f1175251bc27a8ead1b4a23941bb84d30aba19b40f68c9b278a0f3c53049a396f62dfa311c299002a028c32c85e11702188a3f0c6af214e4b120f6c5cf1b3236dc0f6870b840a4812311cb0315fe2adc57283051c11178633682f125524d44472837309a50a6600a866d05e2057e2f0914b06f2239200ac01502e62c1200ac2990146196433787e70f6e19b417885f51cb207dc62680151376268c19c84f502be1f8431189f282bf284c6e789b0802b313405186590cde1f9c3db8e5903ee17d414c815f0cda0bc465e801514de51bc27a86590426188c0e28a311f8e28b200ac6590cde1f9c3db8e5903ee17d453d83390e16005265ecc4d0146196433787e70bea0a6455846238cda188c9624a6f8cda200c53792c50a2a188e3118d2c956328cc5728ab115fd316e519942515f93136260815e8fc319641c0c9c1069b13944df429982e60a6200ac6590cde1f9c3db8e430c9a155c3f0834d1cb201249018dad0fca18d400a8c2085332c1405186590cde1f9c3db8e5903ee19b417892d1055e0a6433787e70f6e390c1b08e5903ee155c2fa92030fca313457f8ae517de18d477d415f923e028c32c866f0fce1edc33682f11e3a057c50f8381138a270470489d9860626e21c0d2d103ee39644e3415f8cda028c4ec82f10a364b440a183810d5e32f42ef8ea11fe6057c7cf49d99e3a19b405186590cde1f9c90187b70fca0bc462d8ba313b22ea42ab8e591c8636b419c81f7009213d49028da505323c0c31a8347002a2baa62dc65918b6073c5a54c5b8cde1f9c90185f518b63ab46d7830315d613945744f1d8cda028c32c82f10cde1f9c90187b7160a2c0c72c81f725a22bfc6268ae509fe316c77dc855156d3bbe3268a33160627f455b4eed86f223724f9c9b91f8e26d24ecc0a30cb219bc3f3874d13b227cc5784cd79a3225ec06847afa5a2050c3d785e098bf39ec1364c4d95fe139457e4c458be6265c8e793a12322187261acbef17852e760e28aae972f335c5544b89986a13946084b818bf217cc5c44b7f8cb2028c62f8b971c12073c43e4b7397023144626876317ed1d862f985f7188908ce181830916e5045e5bf830517e900568a187e70e9a196432693530ec208cc4318117002927ce7e381cf173927664ec895d13e523e647c8e7987563a8262dc5f518b526169548609130916e615b9351025a0d842dc49858b12191c4c24c5b9d22155c4a88a5383ee0d845f74985a086261250ec30b0606294a4fec5f928d9072e6f1887b0395231e4638b911bc6072e72681ca8e0b370c38781ad0c8e05b2212d2a90c124f5c212858f07161c124d6c9ad143a27f462d491d8c8224721c3c649070d39be3368d3c8faf00ac3eb4bff81ea2ffa384c0ed0e1121fe71f887e916722cc11ed14b04790e068a583809b33173c6cc41bb837648ca428c5fb10a1368e2878da29a8300c46a04e558d264e1a71fc55d1e3905e6042817892c319344b049178d224f823bdc5fb0ef51896324891683d714240f542c58c4a0b12704c4ff0ce12ece14e8bb29b9317cc737452b836214aa48ec64512391e7e2fb879e8faf00743eb473d81e63e02005c27f0015001e0d8800681df03bc39e4bff8356514a35cc0890d712fb62fd94008dbf4aa436f470fa5521c3a472c8e51e052fae5f685fb0be62faa5f7c6e12446484a53bc9af0bea26b450e89fd17dd26b653b89ad039e2a825c3d0e721de0e9c87c4b7980b634b24d2c9a517020c145fb49a586120c0c5ba49a3934a0c2c18189a293d32ec41838a54934b269418389e89167452c4594a7994f22e1c1828bfe94f30c241818b7894df297c272895694bf297c5fa830714dd299e5338bff060e29e2670c30302e62eda533c30b0606299a52fc30b0606297a66bc0a3151213945494cc1803e02b402d8ebc8c47182c056805b04e610ac1408622997f441475783ab220132d633386470b65289e32482a9144d0d7e323863d0c920d7c9c285b2994339e41f180df22ce3bba64cc7e906d61fb2618c16d21d12f9e3258a6309524f920b8c1710bc118d6326855712a2126431a4bdd99ae2f725cfcb9f19c22f9c0c98c30972f31445ee8ccb172e3f1c6104371a29630ec1b88db2982f1a04948848d18d12ff6660850315252f660fb82ad1f7e15ca5e9c07516bb0a2425f4acd88f2108a54ec4f70a062a6a532c649144f39541c349e397b213fc5f2437b9f2e0dea1c3c29f1bde0e1c46e4797862a) (q (ReplayFast.packedGroup 6 0x401244cc0310725212642482ef26d9212617784d3007a146417782e90bbe1ba43768d3322f634f490680bd083603045168ac1038e26d2373c41b0179068e2ef86e901df114c768910921a23ef480981a3213500f617482ef1ea61c4426982191a7a0ad4324832d007a1a5c19b84b308e2177c374836108a63b44701906f221243447de827912ee058c0778d8b137d086610c8898807b3d4c15a82ef05d234f41a1824b0542480419688490bb6002423884531da241bc8098fbd208e00f4373484985de134c7af84ab05d23d4c69e82b50686092c1509201053e088c1968f7900ae11c42ef86e908a63b447ad90471eba21227bcc2b5053e0a847bc897b25193d7e17784d31ea60ad454682e90686092c1509201053e088c1968f5f1ef30ad4150920112c93d7e69e85db001211c42298ed1222e404c7de9047007e1b9e0c586e688a7114c22884571659114e5a8845316493d769ad8ed092cb18f465a89651de13d4e7a9871105de0ba434a847109a64db46e181450b2a16846b24f5385d20d0c7a991dd0ddd3d4e17784d3028a370c242936d06860aa438882e91ca231a42ee8e471e5b11c46b24f1d9d76058480243b7876e3b5a77dd3fb0655205e0e188169ddf162c240855f0aba0092773c22d08e200c41ee8483278531e66448c7108aa31e2761c51b0a3a0e32755c15d1c9d3a9e674807524ae3a768ee8f609d37028c58f4b8d971a3a665878ab9163e28d42848a09861a4d521dbc3b707564dd2501ca09140611545034db79b6e2912723c481028a16826dbc64d168e221457b4a219c9e0aec73b4a0f9d4e0e9c7554a0b941e28842298a0a98b736dc73546eb9c8e316c3754e8d8c2202f448590fa9c934a2c1a246eb8dd639225f5c8dd17d5283e2288457141d3a2e2588375200637ba71fc3b31a79382628c84289bff421c2c990f093634ebc9d843b7876e0eac82288491ea526a64e789b9104a26da4c8c9b1136626a422989909b7f088c7614db7a0fa0ebc8404daba39e2cba6b2c0bd1a79347e2ff85a699df0bbc353834486cf0d9c4da4c1580b63b62479c2a900b630541c948e180b60e4a1b3cac3158e28b41b38abc880b10149e748af80b2463c3258c6d0aba083a427c945126a23cc457884f11c224e217dc2fb15bd33860518b6493b728a42ff89da997732ec19e4cd5a3360e4a65ec42b07c9317e018801f028d10760d68609083a36aa35ac12d05521ad220ed3e100ae10747e48c5f1a9932ee116832a996f50a4195480788e2201c4384c9b879a19c2637ced722360eac8954c5d98ba0d5410283928ef33a2c1d38e8c817b02f43bc4c5b876a0eac8034c519ca20cfa626c05b00ba0ada388c2e90e212ff625782b4970b0ebc89a44d9a14e1abc9cb84d887731d6c39d83a70e7d0ece5c28bfd07720ecc74c4bfd9d420ed48734bd197a22ff25e3ccd5178e4e9474e4387895e0dd41c34c35a14e1abc15b4c0b8c0e34ca4afc0d512bd2ff675090f9075e43ba5fac6470ac2158c5f5cdef05612f5659783d116912f362df8b6091f71aa447d43678a0e04c41b38f5d1ac92f262288cb2978f437c1d38e98978b4b64a2e4bc3855e0ac402c917e976343c4843859321f52ea602d892f0062051a5c2d0f91d3a0edc8714b818d4e23ea36fd351095e1b7a5bfc8fb16f34d441048b6f96f20ada2b5c6510f1e1eec1b3856b0c5e37fa47dc34511f60d025b6c59f04492d5e238800c95b732ec27e8a9495a71a04288937c8ebb1d743374ab1947613e451c4aa38f6e480c721905922ed2a466df8cb709fa2a42550ca3d09fa2cfa53dd1f30f462f3a537d2930dc107964b58d0f1a3203440f28eb718b90b16162867094ab2db427f8b6e94a72ff427f8507154521e6047808b2555067e41c8879025a067a50ec08f011609c2509c04b1cd527ce104860b056a27cc323935693e7082495482b509aa191c71549e98aae25445298e5893ab17e49aa49a38b9e36da1eac3d5222213e46674899a14213641c58898933b333c27e8aa092d3012c6be82729257140460548eb84124aa49a882af06e60e0c46e48d18402135236fc6df255208243828df521420e2c46e48719c7e219c43f48658c0e1654a244387870e0ac2311c5f90bee27520b9c20906fe1c1200ac01502e62b7a14cca65056105ce0b982988b732d5c2fd8b628533005458441ed82be1eba0b8c17125a100560f6801501460a6400a8ace85332b845598285132d07b633682f103da16e4104896926a24aa414c45b9814616e43f487e703da005433682f1143a2fac31193550fd21f9c326886515b628bc2ab8d9b284a13f40fb8ad315ae0abc6d183868c472b546e78a2e8b7307b400a866d05e2028c32688d114aa2f343f485f30fce1edc2dc82af13d22ec49aa9425110a2f0c5e38da3070e3a6a2dcc1f7041239645e441ed802a19b417880a303da1fa43f387910b72057c954896926a22394096836106ee188c34384a319dd188e9a883610fd21f9c56986230a0a473c18a8bb68c471e4432684a319c21f0a2dcc0a3002a1fa43f392030f6e19b41788adb0bea155c6cd8e4303ee0d8496292d117de04b456a8ee715a507b600a866d05e2028c46887e903da1f9c5e4879102be25a49a888e5178a04b41b0837717aa128a0f6c5570bea19b417887e91b361f9c0fb87b724064b149688e43025a) (ReplayFast.packedGroup 6 0x2e7578e931c7a39dc7688e4f14423b5413c80f703660424219800b253a02244718c8311d1005e00b803d055a0bbc09b8df305f71a7c2694137876a005c01e82ad0e220bbc174832d066e0d0c34a86970d521ba408884d300ba0dd424b83b71032080401a810705f633e425d8d3d2252194c2138d5d1cba40ac8ed912906a203b47da803b02c640ec09b92170de2062c3be902f04ee407a329c40f1d6e09ba1a8ceaf1d2638f47688e5b0ca602140c5873d0e262ffa17dc03d05de0cdc1a186a9002e0ab408884d310320edc17491db090a00f4153871100ba005c1ba8201006a0ab4095810705de0d0c37486a90d2e1a541da82e9065a224c37589a919ca029c17d81bd24664b8c07042fb9b6a287c17d89cd138e273c1a889b693531bac4e589cd1bba271a449ceaf1c9e3a4c71e8ed1144203cc0ae89e513ce115c97f4819876e0cdc1a186a905de134c242803d002e0ab4088805d0dd20ed4153871105d21aec223820f1046122c9a1918f097a34f489487ab1d5e393c7498e3d1d0a39dc32980f302ba021c8f143b7866e0d0c35482ef002e00f4156811100ba1a5c34a83b505d2370420183b7040220623d5c6eb0d6327244e689b9139e500c4db40cd9d5e393c71e8e23144203321dbc22d0dd21aec107815b2686359c04f86eb13510cde1da8017007a0ab4153871105de0ba419b86b10a2a152c8aa86e91a7a1aec90083b70aa212e49a18c6501790ede1878547080e0edc6b88185013e1bae0b181611edd027e04f8ed48d630ba401e8337061e0ed400b82ad054e1c44177811109a612ac02e84851a6645ec1078415081a1ba435d934309da122c90086111a7a0614894809f076e44ac1d78f5c813f027c71e43b5807a0ba4424820d04120ed434783430d62477405846e78dd21bb21dac03d1092081410682a70e221b9a05cc0b9141e0eac1da9102817343fc75283af21f9005e01e801709821aa4153871105de0d0c3d5820d040a082405c86b1029a1bac63f8893240246943f1c0bd0fc5224e01e82a7002e1eac104820d01721ac43888205029a1bac63f82ef055a1aa41a187e3061e130405e85850afa46944498d4d1ae212e40c28ad098ff005c354834305d232da5e6cbcd16cd2b463f18ad11ed60eb45234ad1a25200145688c31939a273c73989c895a33d7446183f11b55230e001815d1e0d1bae388803d054e1eac1068205041202e435886e7829a1b9a1b3c3670dd51eae174801709820bbc1c688491a7a02f442482ef002e1aa41a1803d0dd20ba415684c11a7a0e3418781f715a20edc4618cf91b0208c43d548c3871a1e0478e47ab8f0228fc51c8a43118628ea00bc2ef002e134a0a6c55b0fe9005e2428017007a0a9c177814d041a082405c86b10bc230c42c2857d0c961eac3f14c31807a121400b82ad05de12cc34b8343061e11c405e90b5163d1ac634786b0829b005c01e82ad054e0bbc1748cbf177600243768da70402081c15e8361284230c44bd8471097236d463f84bd01de053263fc2ad05de0ba46c5414d9cde31fc63a8c87029a31c26d3d19d057932fe01e82a70e220ba43338cbf28424674685805d0956319460b8ea6997f00f41568485002e0bbc17484b30d2e0d0c65f801b1b174804670c30f19c132fe01e82ad090a12cc34982e90d2e0d0c333918f041e3a7465f4ce18dd211c469e83b708a63d7265fc6991033090c13743819092083410285791031005e17784d3007a212410685830af2081415682a70e220bbc00b8693108a17721b3c36702ba0e02424c2ef0bbd08c61188e2707563c44001818d1eed20662ee87f59ca6369c01a47e3963e3dac5c647ab897a0ba401e8bbb055a0bbc2558c3708e203bc7b58b530de7291c0e389ce8dcf0bbc2ee4653887210cc760441d876a0ebc8644381a6ca38e21b3c16302c23d9c1d58f68857b176c796409f9cb63b3440c8e4e807b00f435482bd013e1a7c30381cb201a190431b863f0c8631f42c682b50712051c08c8b5d0486515204fc2bd007a0bbc17483810ca6130415a848118fa190c31e8647054210744bc824109821aa41a1830f2402092c6c083670182027c3fa80a302c2273a329c2bd070200f417484c118fa4fa42c78c970b1617c430482270c8a18e42ae84c127d21aa41a1932705de12fc2a3852d0f4a4b6405e8e990b630bbc6708f6b17aa448c5b043b7a39e273a1c0c2bd05de00f42ee855b098231f417486a90686088c9648ebe86cf26d455f8abd145a2acc1e687ab15690af601e86a905de0ba42ef86e90dda0af42a59155098231f469e824109820d9c060841f0dcd0af617785df0dd200f4354853909820af415a82a1071a0d0c900824b0f023aec83390050de616c215ec03d098231f417785df0dd21aa41748229871a0d0c11193270f023aec8669005212605843f189c7139e0af41c0403d85de00f411481cb09a508a601e871105de08a415dc2b5144e134a114c2ef09a60bbc9b688490d1e370c0a282a90e22122c17785df05d234f405e822905d20bbc4248d3d0d2e1a3c6e1814505521c4424586e90bbe0cdc34a803d065a08b40ad9167076e03f423c8cbf25c603f423c843f08921ba42ef82fb12ee194c57190170576427a329c7e90fce1fb4362865292ef17d42f98b588ca718746db43b7885210ec65f8617076e3aec86690930ca6)))) (q (q (ReplayFast.packedGroup 6 0x50c2054c1a5034e1bec8f7871a80bf001c005800505de134c0a18df31a2a1b9a003c00b05d21a043208637000e01d402ad2c902cd002e00282ef05d2015400586a90982152c34f91550bbe34f402f8d61203212e405e841f0152116202fc05500161a7c2a580050982017c20a841f2032116425c80a985521e6a02fc2ef00aa0014005869f0bbe152c174805f1b1e106c6b2405f800a0154005854b28621aa440b82ef0d3e177c174813b1aca151c20d8407261e471c7b8400b80aa0014177800b1e6a03ba005c055000a1474177800b1a96017c20f936d08b1002e00280550a3a1c4417780a909a64db41088497090a050451391a10d76111c0a781e926864c4c005841f0341002e002805523420bbc28e86e90bbe0624174832d186e116469e841722522e8c00581ab0dd603b47da803b286e074202fc01709a50156002871100be0cec066805501fa4694083851726fa358480c84b5097214c4296817d26b1041e002805f0676033402a814d01fb22cc2c28d5880ab0bbc388800500be033417481071ac203f480c8517200212d425c853102fa363c0cd91d100aa068a0bec13b027e0aa4536864a820f08246f8898481fb0bbc00280cd01df08f426940cd80be00140668ec3071a352c0a18d36819b017c00280a9200203346c7826723fd0336177800500be02a42ef900105d204fc8e880cd051a34f405e851708ea10eca1485331b21033630690008153001400b814c80bf001417480a900be03bc28b86a9286240049be88170b0a03340d1819a819b13046469431234a145c09f82a912f635346b884b9019a4062077c05f0152001438882ef05d20cb407e82a7055a083410282090b0616142be87f5177611c426993130a364f5c61b8035020e05f40d0927501aa184c99480ef137a242c375889281df03bc0518b6516c22f5484c40ef88e203ba07ec0a9000a0bbc45984d280bf02a400282e901fa061428b86a9286240040cd937d1946068c153805f0af6406425a84b90c95068e15a863d1316481a0c2c005015208f40a6c2ef09a503f600280a9047a1c44177813b027e0ab415485a114da1c3c2c685dd0d3231a426980fd096a406207ec00528620aa409d813f05de177460b80cc8153053417482ef1a7a1ba42ef800501fa3b0c1c69421098211c40a18d0b0e2206840cd80a919f206141538269091630dc5dd80ee830b0ba467c82ef0bbe00140a182b51002089c67081a2829b0ba41778d3d0bbe001407e8ec3071a13042388143233a18340cd82b5186e33e40d18137900231ea07ec2ef05d203f42ef8d6481fb0014177801709a650c438885970c1a03f46c7832f04d2120c26a82b50c8e4f1207ec2ef000a005c269859728621834a1486e90bbe1aa4174822900663c146b88d9101fa4a5c18f40cd827604fc691405f855a512c6c74017890a4e7a002c2ef05d2005c19d8335000a190431b86810d2601d4003805f019a0a2420183850aa2134a066c6930c7e18dc34885870b1a4a2c8ed842b25c238d202fc0751a7a017c391809f88860c4a02fc73f0e760ea42ef86ec800f3ae401883e6800b005c1778005026e05340d98007234e0bea003c005002e0cec1778007002e001409b81b300be1c4417782e9019a0a9c156805d0d76083c66a848b03d24d0c00493131b6a06143d5809e819b005c0028137029a017c19a833b0e220bbc17482110a2a152c26085510dd2107c47987d709760ad4111824111fe0332108d36d057506ce206840a829b105452c4137800a005c19d82ef03661a7c60584d2800f45543058d3309a5001602f8007026e07ec00280b79bea08243239456800b04dc0fd800700be005c38882ef05d225e410c82a723b6083410285850afa05346a5931309ea12ac8d284d3071e38142cb850b0a860d1c002818512160eb452085c1148d00165c691291aba001410889b5137e273c05b899e84233d7446186eb07e238f473b82111c9d086609b897903f6001c02f8017066a0cec38882ef05d2358410c82b518fa134c31e86470482088c26b85890c221a642a88e810976503c2d880cd819a1ac20fdc4af27d104de003805f1e82005c02f8007026e081438882a7041a05341778d610fc504de02f800705de325c09b87e2800f005c19d81b3071a12ac34d800704ca4672003c01703660e3426084ab08e20cec34d82e91a16088c257805f066a0a041778d3d049e1ba4133825f03f6033467c84bb1cfa44a4674800702c63ed2127c1b3071a005c255833b241d07ee4c88a0b1eb606447de40079c7a3b447118e5b1c4e3b340858006819b230c3758e67019a093c74241b380be06cc17782e91ac906ce00b810300be0bbc1748137063e1ba421f8c6f1a7904de6b0801680bf1c44177805f054e0e0205bc6051411017e38882ef109204dc10c82fb0e22212409b8219056a005c19d82ef09a6017c2bf8d4b016e03ec35640b785de005c42481370e22086415a829f0676134c02f857f1a96150c9f082a10c8e18f4324829301a607ec25f405f8c8e16340d6805f0d3247446b085511d0241a4312405f835a02dc02f413790920bbc154813705f60bbc00b833b10920aa409b93e909a617742ca86671c22156c34c8d610c9612d42a841378bc2177201ec667028e1d0408c84be802f0bbc01e82ad076a005c38386ed0146228c37d818b148d) (q (ReplayFast.packedGroup 6 0x400413280e880bf00349fd800b000a501c02f84d305da4ffc67786810cd60a741cf80ef041217349d487d905be01ec19092c310e60f92077c69301de0914100826311e21bf472a873f0d2618fc39d93c507323b9c3ad40ef8d024ea4779939d00f5033625b82e280bf00349ff812d27f607dc335800b000a501c14e839f00be082469380cd0122033c06c9213063e2f1c49a8941126e24c44a240cd801a0a740058005280e4fec02f8209030a455c2ec82ed09a5017e005800d27fe04ec002940727f6017c77a8f7519de134a02fc00d073e4fec02f802b041d017e006839f053a19ac005800527fe04ec9fd88af088e191498982e2801b002c002805f188e375c006832b0a624064066807a801b002c02f84c1000a375c35484c90a2e400440b80e922aa4df42ef8cb7001903a67e08c471bae0a4c08180fb2032363c41f84b509723bec15588ae80bf00140748643055e017c10480fc80bf001400580e90c860ac40a184d3029a0abc8ed85d90d0218fc31b86411d7e4aec967805e81d3002c00280fd01de057c10492a910c20adc157863d01d2134a077c0050282002c07e86a7065211c4262838d024e053c077814c829f02440458d31126903be1c680ee824f002c0a080fd000a05340c280330062007c24785d90f4636fc3318cef103a049c146886d19e1050669e81410bbe053a0c2cf030402081c759414f800a32ec5e8414181fa002c00284d30a36050c3a592d081fb03f40028b8081fb002c00280fd02be134a07ec141000a03f20a6c66311a9050600580050f5d03f65c084d281d320745fd84bf0386049a005c005001613240748643055e03f400280e90c860abc00586a91c9231449d48615062503f6104803c81d3002c3548005068a03a400586a9000a0d0419084c10cd60a741cf93ff27f62ecc76c8bc300520b8c3ec855b1c62053429789e081d3002c35480050992050407e91550412177c37484c1071a03a20a0c0fd000a0adc00586a902824df45bc84b10e0905060058005055e18f435482b701fa455432384c90bbe1ba42608c1501d103f600288fb001700140b4800a80ab1a4c340869100ea1c8c65e403d8bbe1b9a005c00500aa198c26288d500164ffc1cf829d0fd63b645e18b6d05c5002e00280550d4e002c2628b7e8017001402a800b0cc625d2005c00500aa198c46a86a7098a002c2e68b810c16397c0a782b1055e1e6c3f5820702821fd401e8561231a03f4677414f80aa198c324870d054219243318a8f1969015602a84d28283022c0a7900280ab01549fd818504121ba42ef82010016182c335829d27fe0014242851922823a2c9ee8bf50c22248479b84bb028236d41878c6f15ce2c7c51a8b1509c22c4a0c2c055073e4ffc9fd800b0cd60a742698485027a463c457887b041d05f60458091019e0364566414f8122033c06c81870845053614e8b6a820f160c2ed40fda51608742114065a2562e1476b405589a6002c002895b05320014005805512b6177409e8871000a002c02a80651a7a1ba409e85dd01fa08b40ad83870bba1464083814d25163ba49d4843b1b05053619e830f1861041e4d88ea081fb0e1c05e40658bba001415b82af0396370c4ad8d3d028a18f414f8035070e368c05e822d02b645ac77840558a3212143338055231e01942ef8801056221140a28bf5041e182c80140659be60aac2f04055855e072c083400b800a002c9fd93ff073e0a743358055098a0bb476c8bc305c6167c3ec405589a611c400580fd27fe177402a829d22824fec335829d000a05045eb806516262c745878b1517262c6a0a0c7d905bd03f600593ff000a134c14e915708e245042f08bf50bbe328402a8939128a251c49a8b93127903be238878108a64912005c00b000a03bc67791db0cc623542628b8116f20994103838d0bb245d428f848d01fa12fc29a81278656207207ed28317860d7c46e40ef800a002c33188d50d4e131423882b71a5a2dbc00f805301de17649a8895f07c62f1c7b140ef855e191c2628c7d1b7e0abc15086490cc62a3a02fc6b7097d01560fd80bc801b0e346b2400b89a60014005805512b60adc2ee82b1054203bc02f8d3c801701542ee800d000a04f407e88891eea002c1558c011c8d002e2ee88891eea002c15740fd80aa07ec15e4055800a516c07e82b110020ac415b84850bbe160c2598a8d0d2e01541a040fd800a00342388145027a03f4155848b0bc23b742ef8e3e81fb001415780fd020f177c40040fd855e191c333945b0b661b7c9d4861480bf11c45e8400d801a134a02ac2a1024e2592006c005001a4a5c19e400d88e2001402a82b700be082469e84530019017e00282b105420adc128805f0bba369c077c86727ae1a64850405f800a0ac440082b7090a177c2c184b30d2e0d1202ac00500aa017c128405580aa0aac14f80051bde03bc2ee813d095e391c15e40ef8c8e18f42428801095e16549e2828707ca2f14125881280ab04f40a28005055e0154104805f091612bc15e405f811e033c816867a80ab0014157813d028a0944245800b8bba11c46d3886706f23a32003ca050a46281a002c2e9000a002c3488681000e017c02a833500ea1bdc39f80cd20321d6c37c84bb0a6214bc1ec8ee508621c6c6f686fb0fe61ca2066c6930c6e19042a38721097e33e40ce405580aa) (ReplayFast.packedGroup 6 0x1c949bc80c712f60fac37e81db0139051624f89a5028905de08b80951166028c00a80051db612ac34c82b5025a04ec2558fef0fd21f9c3a6879108b220e460b82bc822f19b40bb80951166028c128829d27f60ad409681170a3a181c26d93dd0541045e15b829917221fa43f686c50fce480c3c884a3093a4d543178a79022e063c5bd4299a77214143cb8afc84a3025433682510542136c14c42a18c8e15742af8f008533025445980a305320a8431e8b910fd21f9c3f6874d0d8a0bb4469815b13163884756841f26aa14846c283de85db11645c88015000a0af427c84c706723fc214cc0a3012a005415a812d000a22cc26386550cde1f9c3a684590fda1b14901879117223ab414c841f1fe24d5424e83050c5e2aec0c78ac6857b2b5c5a28abf03262bb215bc7e90fca45143f686c50fce480c15e82b705d905de0bb837d06c20254205829d056a04b445980a30fd21f9c3c884c7053105de20593fb0522025414e82b5027619b42ee8177012a22cc33685dd08160a7415a80a3214e1bb49f2835920c9116656a8abd15d6064c59c440b812a094400a800507060dcc46e82b51166028c00286550cde1f9c3c8812d06fa0d8414c800506e60df41c191d285333ab42518b3708162baa0a2c49f15fe2af45b48b3b21221b0a04ac1450ab611643348095053a0a642f08eda8533025422c93fb014619b424788650531123e22c809501460d84247845927f605143348095014613643f487e70f221894096853109461a04203452d939626d44e489cd0ec626e2247d3fb0533200c109854326a9051604a845927f6028c0a241778a5a21fa0a2c8030c9a1fa43f387e5228a05143e1829915fe44c451941459f1a15444ee92430be62bd204ac459053a05dc04a86690ab6163434884a6812b05dc3368459012a231c9fd81cb0146200c2d89354812b0a7415a8145027a072c9fd91d90c4615742af8a6d2326033c31892d5012a213c43584c108e60c5405c417788b20dfc9cb81cb27f60a7433681770cd2156c2478ce9052a16820bbc37f02ed150e2a88fcb038a150a0bbc0a30fd21f948a287e7240611649fd8803039619b414888c70bba18449aa8b291a1a156491d85eb20e205dc869462588b24fec33692c48c4717742c545a197ce4b1214ac075052a4ef222cc66d014616840e58015000a39d432a84db0c7e1a7c33787e70c9a0f34489845926aa3e344ee85ff28062aca128c2510029168600a84b50b4117867f786911db20ad22e0c3cd01462e449aa450b8a1613ba2dcc319100916c6266827a8b432e4432a80a30426326a2c4c87d0be6276a2c2cd4309d603422b5cac109fe2af22a8cab70bf22c2226bca6309ad152e4bb85b88a5b023c010808b0a59150e31189ca8a6b18243f5853384863bf2298c6070ab630542c6452f811e022c0678e888a5b03049fa44db8c0e136c2c4426f93de1bfc1374237a50e08da28fca47165e025c56544e1939a11544df44db9c66177226cca391382071457f44d7a31e356a14fc29f0e1512e6468803487a31334002433999162e441e880a309722b1456e8305067112e625c8ab3157a2afc563829b08fe1b1a25cc65710810f460518af515e62ba45778aed0ab20f42205cabd1642102c59d44b5898600121e8c3d108aa3722212c20902e6177421244b18b9e5162255c5cf1001123e96a855b043a3a7a241c22f09b511b65638b4f28da290a22ccab515de2bd44fe8a3088a7028c5c48c1e883f2bdc577857115d110761788b7888371804649440d82da0abc1008bea88170c146b741619faa05847334407956213f42838b3087cf2a744ce43d9828a122a1dbc6671f850ed62e2856a868b0d1453e830718050eb6747841d0ef10e3e67585f51c350e2e97c8428870f43bc87388f9170d0e0600e80b086eb033c03c435f8c9e2ef207ec0fd19650d469548a6c868b0c2c1818a6a867b0aa45f343379416280a197c0691efd0cae029814684bf073c12f42fb82aa4d5214cc7e5228a0bec3f686c50f2e0a6215dc8d920da298214cc2991cda0aea08ac11508410bee176850714d2490c55642ed9bb6308215ecb73189d0ade73682b716e90aee5fb850714b50ade9218b948533292c2838b74851b1124551428995b6141c27c8a9e850f13fc61742678a0a3062132d11319a613e4661425f838a293a0a0c14104be073c553425f9402050453e424f990e31c41e88c74849714147c84233815e0dbc4f5422d82c23fea114c4af1751089e7d4815d1ff5049e09389b284331bac7558e3c84230864108421d87163bb2099c8a1026613ba10cc3050612300a108cb7d06062e2a0e8d10d220e0ec475841b39e9e44241fc9100822f08cc08b41a3803e00cc04882c307c9061ea38826c82bf4abc18a8317176d053e465822f1219053689b8c788283071c0e28c60824f288c0e48a0080c7018c4fc41038c9e3b3a07ec369199903ee34b8695258e38041e0842a81df1a5c0ce40e99d4205847f9400b975e33cc61e8ce317e222d46664005800a002c3548c3500fa0ba406980ff25e9003632186af214e0ad2005c00d0015017e949826a801b0ba4002807d01a603fc97a800505de1a5c26c84d2801730d4002c005001600349fd839f00be3f0428b86a9188e375c19080e90d224c1c07d8b8f01c211b4297901881d3375c1908c4727f6))) (q (ReplayFast.packedGroup 6 0x455472a825a85830ca48b092c300ea3b9425f41838ace02d400282c10d5211a45d190190a42241405a851d06720c64570818315bd029623580a48583001426187e90fce1d341608bdd173e13fc6fc42c18ace2e8c3f487e70e9a0fac00283a5065a11643f38365058221547698af4858313fc27c82c1169d0d963f291450fda1b14563885d18890a3635087d3051a20220c1c7e9239e0c3c0c143599d4203a47f98f43034e1692166ce7f0e6d0a8e1ed842285134aec064938501a109ee305851d1a960ab44b541b7877e0f1468c41838fce1edc72183610fda1b1490191770c3a187c1e7844905021f1c210414b81c2220c80440b5802a028c00284c3016a052c0c187e90fda182c1b581b70fd21f9c2fa864f04f62a949fe8af684f735cc14493fd06b106de05a814b03061fa43f6860b06d629120c1c0b50296290c0c180050986294c3f487e715ea3b845b14183800a182c3f487e70caa1aa48aa8d73030613340db816b13ea38ec60f41b799b630ac65c85071dc1052e3f487e5228a1f9c32785671746052c13d82a3059a2b240db8885289e2dda0dbce370fd21fb4362861d086619543f291450d4206dc7f2827901ee1f9c9018dad12a237343bd42cd8fd21f9c3db82a31cb2155c13d80050296159c5d187e5228a1fb436292030caa193c16688850a4e2b2471b8fe51cd2187429480f703be207a166c0b50a720e942b38ba307d62b24160c65512a21fa43f686c50fce480c71b8fe50c3a1dec07b84330ece2f82151cac704f700140a5856717461fa43f387b70c9e0c34a3691310546155c72c827b167613345a842a38fd21f9c2b38ba30c9e11b40a585671746001426687e90fce0c348988b3884f71954123414b8fd21f9c3a68a310296290c0c98a2e82972094524410d9542140c53a40b5821a12ac06e81f7016a1a242b3810d0296193c32a87e922b21f9c2ab82a2816b159c06e81f7029609ec05a940884f7159c49640b581ba07dc70f80b4821b028c00a8005098603740fb86010fd21f9c3db857306d2195408685571526211c60f414b829612ac00a8005099a052c06e81f7125a19548ac862f0aae3244544840b1419052e00a80a302961964002860101ba07dc086866f0aae1f9c3db857306d209eca0484cd15260c1c60f427b899a3fa20a5c00501ba07dc30086550fd204343f385570f6e15cc266836917b5037604a80dd02962c9a09ac1350581052e166814b012a0374094827b0146119c9aa414b81ba025454382cd0146052c9aa830b147d0b360a580dd012a17dc55481c5144909ee2608c9e829704a404a8b0501bb03740a5812914bd0376094849f02aa052c06e8a670caa25441b284c3104d03760a5849f02aa04a406e895684273a8c3f4418f86d212820a5c14b146e052c0948afd038a26fa0a5c14b04f613920a5c49f0426136c14e860102aa1fa43f387ed24061b140a582cd09b2155c0c78c2882971424300814b099a0d9451a42138426127a272c4db093d084e10984db8c020bea26ccffd0599052e0a581551ffa055455587e90cd21f9c52b8e9e8957170c596449f82520052099c5110265123e14e8fb083eb158c0fa445384122612212c6511b71091e2fc8246883f17f42f1441d8be63292205c50713a10de6181883686a306740d0811b27110ce66528af68253028c0028339012a04a41b8833506a21fa43f387b71c86155c49687e5228a1fb436292030caa3ab49aa837922321a840c782f315d10d4619c8129066a00141b882148253025419c8005074a0cd4261892d0fd21f948a287ed0d8a1f9c90187b70caa0d4420585571c861a847f28e37031e09e48bb81290c39102e541865508a6169c5cb4215969e2cac10a8b3886a31fa43f387b70c9a35e41a8840b108e30e4a358c2088172abca358a9486f319541bc43df806204ec26a43799676139459643598caa30b46108a691c7627da1a8ca8b27fa304a19cc0a327f6025459383350fd21fb4362809515e20ce42b88b58867320945f24335898e0012176c3690ae50af64bd8ba6856f055c49042a3816a2a249fe8c1085330884173425180ea0cd40b441f5854607d210ed37900e9072e2e78c9682ef03fc13941738c1209ca0a2c53b0c39025604a92a9013a261415081ad028a0efc0024145812a005414e8d45013a410c95482a1035a19b410b8985116605140b985cf0cd232346a6897b00ea0c3c163914c82e7025404e80151a8a4aa415081ad282626120a2c29d20864aa415081ad042e1474057896b09b639540ce8d43052e1c9c06880d30d7902760518095013a18240d686450c72191c15a855f27c2014c38781190f32148425f41179b0e4c248b3409d812a0274002817318fa18241c1837d0486061a04ec66d012a4b1402d809d0c8e18e42ad83510abe109408c8015044a14d41738d1304860a5c1f7409d8cda025496292a928ae02742e790a7022e072c10e83790952328400a8ce9202201d403d8d130dde394208bd2c5214e107463e93e90cd214c448b8e07048601ec1f7409d812a515c33683bf0bb9025604a88b30146045c2ad8177053a4fec6a28669056a02742c685f10d22181c3f487e70f22051414c86b4828b2cec57f901d157902761b0809502ee0a7415a813b025a045c9fd8291208622cc0518567028a11f480886910d023b6c85382950e6e) (q (ReplayFast.packedGroup 6 0x41741fc80fd1a2d052612a83530dba4ab409c908d21160e64844413984ee20f2097c04301f604bc09b83cb23b2000c0ae8037079247ec39e87790e4a3fdc7fc835307f203f2001c0fb13de010c09781370796476401b83c923f61cf40018f831f423e9c12a83f91ad23e8c07ec3a701f904de8cf80fa825f03ec1e590a681fb1b743b6927906921ea41b68591190103ee028839d05d203ec028839d150244240aa80fd004247ec87f873d161a0ab40e2905f148e15a47778b5a81fb27bc5408f4b00860a0439e8fa702ba06447fc8a4700e60d0c25d8b0d101e073c5a940e393de038c1a140fb8e7a010c8fd844900a203ec6f389ef0366473c14089ef165e038c1a18b0d039e2d4c8aa871481f7186c0aa8b668093298c636404393de2a048fd8049074a0f2c02186ff06b6430c79890bd218e42fc83b80f50862164c37c87a9038e4e343b9404380920f2c8fd839d150201444f7804320c2417c78d905120ba416c97d83f90e4a3e0c34e82cb0dba412c93c85930f5101268fd8a8113de22b485390c31e6242f47ca83f90d3a1b7493c8e61217d010e8fd839d1502014439e83cb0086442487f9103218605542b492fb1f4e05747fc82cb211a164c5ad8c9716c1010e1e583a523f60e74540805113de03d402480fb01fa4bec79890bd217e010c2b483f906920b541b685910b261db483b86dd24fe04e46b440fd8e7a4b12024d101220a431c7a781b300920d2497d80831f52089c0c8869d05961dbc36c908f025e498207dc05105d20e72071c695074101461ce873d13de0bc4002805106861a5434b8137055a27b408080e320a2430c79891fb079610ac2c790bd218e04a42b483f91951038e1ce873d026e0ab4178800501f60dc44f6810101c601441a1869513de09cc6ab8697074a47ec1e5842b02522b2c09c941b01fa05247a78f471e963bfc13b81a681fb0954830905f20ba416c825861b0b2603f416a40fb873a04dc4f6810101c61cf4178805106861a544f782ad04e6355c3548005074a47ec1e580fb01ba12ac09c941b0292117428f8f3088bb09dc22e8f4f1e8e3d2c77f81a78b2610c40d3941488bb037428f4149a0963c8412a90768273252c7b98710826f0e7439e82f100a20d0c34b8695000a27bc0398a8123f60f2c215813902920d6c09b82b4829342247909077211a3e2c84781910c360fe45454139873a1cf4178800507962a04028834313de01cc1d28139044e05247b28eff1ff23f8430d8191148905260ae81a700063e9c7d18f9501ce10c4a204139829233e47878a2f148e28c414d86c880a30e7439e92fb05e21bfc15a80ff230601447c3800515020f2c24088011ac6057438f83cb13de3fec7a79109097604e40c884c7221614fc51e439d93de3ce40738a8123f6436486a804507f20e747cc869d0dba1b8c93c876d0f1a117403e86af01fe4e3c3bd445d874a0f2c86d90d706921d2a1ceca8121b227bc79c91fb21aa0fe4853804d074a0f2c8c190db21ae03fc21883492166186c22e878b24f21db41ce85750b22510c3ec90548ef70e6486b47799fea05747d041f983ba07e4a33473d8e7a132c35ac6af0d691d2e3d4836d0b6e117239ec4c9103a2422392cf8302ba3f3a388d05f209a417478d905b12960e62387c08b0122109a385cbdf09fe2fa2383c5f50c9e18cc872878f06c207dc3e28bee896312c4002470583ee4b122a2c37f047909a6a2582690a891be61fc916f0f511bc60028afa8b970ec42e54423885e0fb43fb40f9820203e4211445d874e1172375d221249610e499e844c8dcf14fc50346b5a14e27bc03e86b5056a034c28892768dbf006c44c46d5a5f20f82363c99f0a0e27022ddc5bb0daa2d7a361c60722a51ad64f781a0835b37d4104864703591ac679e8e1707563cea34fd07d0872420a34dc155239d053e0a7899a8c5718ac8db467fa3060d6c8ea82de856f470402c8205056e222a33dc4cb0bb219fa329c5cd0cfd18a66a18d0e8c4b27344da82851375188e1048d448c3b110429b45eb815a4f822aec88f006a0c6c4518432856f191431f855d0cd6223c15b80348a4f4fe429392548bc718242af82030b19178629191b9107116c6340850f0c51136e33584da88670a9421945a78cca1a9433f453b9fc614ec73145a58cde1fb436282ba8b4714743039306859b0b3439245a19f1a17fc2f98ac687130ddc1c4888e8ae31c7c2eb8715052215421ecc13d07b1154630890d28a87291c1838af88a6b193c5b8453196a613fc59e45298a522ccc27c8b3e8a5313dc8c541a9929206a46e44527814e0382272caff09fe2c0a034c00300d209547c942d3896e0b4a26dc2a527b5136650a8cc5038e2a5a255cba113be071c528449f86de484a1dac5fb076905360a68ce317923222236d26f030d045628c81151c1106de80581b688cf3a4466844598d02374a219c4911d8d102e3218328823f19a414e8bb31786047c7bd82e10b46167c0b3945c86cb1f6417140cb8c62167c0654359803200b41c993dc85831414625427b811e3b2a10ac183002906de62484f71895060e0518335000a130c0c1812903ee1fa43f387b71cb208520c1c0b5030602bc28e8005074a0cb40c491a1033a04ec09f808d19f20b04347827b030a00cc66b846b230606dc1ac42c18c1614748ae82c0867302bc30580050d52) (ReplayFast.packedGroup 6 0x29b4045907d1b2e0abc8c78e5d1a12098c632907320ea41ec4b880271dd500b66cb8119262612dc335901b210603b401c818d0556024c80d82af027e501c1a3819d005a0244010851d20fe42141268579072a41ea1a3cd97231e31b4632835d20f6093483f42ab80ce0aac5e19083095e1304261897114fd0aae4098bc283e3019c0d4869f0022058c7c488ed023203b40dc92f11e3e3edc25b8cf90232019c01c866b011a41f46cb82af231e016477a8c651a1241ec4b882450dea34aa008c29d0021009e93c8d2a8023004478f806702c63e2447680ed17f633e480d818d203641e41559049004e39ec8394099a0f200e404182d51a561dcc93c86db24fa026413c8245052641d2008c6470c7a019c0d490830356058c7c488ed023203b416a8d9700a60ddc0df81b920360a7400880b305563b646f184af098613144b88d3c80231a7c83e808520f2014c0458189001e07c401a834700220e6c93c927d04f241d412e824080230e9462d8971082e50a2007d07d010a41cc13e8d531e1619cc008800f24f21cc43fd839b048a316c5c1897086ef0a740bd435387f2452468b42d5a57e421a160c3c1214d099e133907c853f10bc83f428d88b645b47304287a03650e483f426789761c247eb41b1a102316c83e83a7272e41ea0d4c4bb11d905ee73588ed02c61adc7c4416f8aae02bc6ee84490351049609281b10d0e1a2c7ce816f09ca05ec1428315045e0b543168fe684cb197c18b8fe683633ab413381b109ea14a4948891305d20a748e087a71a3906c61328183050e06c44f1428784ce39d4002426784ca099c0b78f9d28063eb2133c37704ca0554092868702de3e747d686570cde1f9c3f687e524061b148a287630a762d3a0d8c12504ce0c6413288f7101206c43a6819284cb0db429842178d0e1a2c16a41b199ba13fc663417b969e13fc59c416f95de13fc5754125922605bc75681b10ad60a7c305821702f604941ea815504c905ee75692e309ea244c0b7856b1d5a085c17492910c1635ac293817b13c1085e0d8816f0d16085c0c1870b0cba0a3418c828702ca4b943aa8bf2850f244c7568d6b0ad5085e0b789131d5a15ac14f81b10d1611744f180a30caa19bc3f3874d042e099e1438c1a842f4b940b28d6a828b1a1c0a293a0836306c42b541b785de174400241b19d5a05bc2d8852882df05bc0d883bd036e085c3f29145058232541338655062a1a8210bc7e9192906de0b781b10c16244c1a9816f0362085c25281b684cb099464c837a842f05bc0d88499042e1296340860b18d6244a24cc16f03621a2c48983bd06671fa418a87e70fe21d343b28d6b06660a040b28edf1a1d12263058c6a88bb332427f8cde877b244c0518c950c160d4e092868118d50a3661184ff186506c60b7828d03624edc18a83530d3629521a9c2b900290a365cc84ff174105be2b5852912263ab402a816f051a13fc59a428d80aa2d2a0b7c3bd12263ab427a929106a61a1c341868b22660a3427f8aef053619745a785570d420b54404822b0f6e218c370849902dd0a364898ead09ea4a441a991331f3a0ef405792390c161a1c3458aeb0cba0a6c1448b39051a0b542da85b704563eb43708661040e476c2d543bd92263ab427a929106a60dde56a84ff15b10d4e05792390d021994464829d05d60804632818507ba484a160cc410582310a133c35304ce30321a9c4ff12550a862ab86870d163554316873885130a244b592511a1d085e61284fa8407190c31b82eb119219fc0b441b196ea13fc5bb40fd8cca0bac33d40c78c7e031c1049456818f03f406382030485031e07e80551146339c34086430c7e18dc320860906a60df44b4942f018e09cc03d8e870625031e98d8729011e1a041f580c7014e105c12e80750eb21d6c39b842f01ee09dc189886d0e7e1dd41a787710362373207ec63f1c561a0402a8609041209c48f283ef018e35f403d4055815e0a7c8d08d6b023603f41948ad30b464e2491480df00aa090c31440fd8542085c34791a11ad6046c04680af077a03f41bb899324264be475a9206877b46846b5811b053e25ac22e896b1ad6085c347829f0b0a4a4a10bd1a11ad6046c04683bd10fe19d410b445da66a471a1dec2a1234235ac08d808d015e03f41bb899324263ad48e342a1a34235ac08d808d053e02bc3708d0f01fa4cd44c991c6853f114c14f82170ba6001214fc091019e03647e080d124260df423c4217815e182410489f3042e3ee437082a10b1a04fc1be8377000a00d46a18297053e22e447e8e248743146c0a18488873b36f4a30439389ee253a1bad25127f50db6265800486a71634348864a869713a43d2424d86960fd43b8824d01350cbe252839280d301a4197434994da51ca17cc4dd0a550b5617c875510223f6c39c4299800a1aaa113c6610ca5082e1048094836707dc09441a7877a343a0adc0a31b3505262f980a31fc904de324863b0531006600c8374825f30fc18a8c0881fb082c101803481f723f40ad4051800a0bc2021cb0d062a2be201bc089086a49f2001c9ef073a014415c804301e647ec07d83c9026e0f2c001815d006e3c6c7a58f451dfe0b2c25d8f211e9a3d1c13b8139035610e41d3887523f900de00180fb073a014402181370796476401b83c923f60ae439e8191025e0b2c0a4905f20b6))))) (q (q (q (ReplayFast.packedGroup 6 0x100c013403f807e0114735403f807e41f4024c7091fae12ec01cd083000e3e240c8853f0071011616a807e807f11248fd8c5a805b001c7c48109032201040078d0702a1009e21d82d5004e39ac1e38474804f10ec0038f8905aa03b401386d30e3200b40c481911e3e00ee059801f07c500b621d82d508ee003c29c854703a606ac841402781da001c7c4803b0876003c16a806d074a11d2008c75726ba108a003c2d5000e27b4735853920fa00b401f908118b610c4078802720f612bc00883eb08b6018c3c54011804e41ec0788011000e14e400782d51b424f9478f83551c5a41fc36b83f1248100fe016803f20f600446e08f1f095e016c00385472106153400781fb1b3a051c201901b288e41fc0c684dd135500fe003854705aa27b473580ed0d3e41f400783ab007e01b4366924b1a5500b683e82d5000e27b4735800f005a42041dd8547078a41ec34f908501da36342c886111bfd00b600384cd0022317c1d282d513da39ac29c843101e2009c83d805b077e4214031878b08b611841f59075072a23ac14940278022001c29c800f00ce1d5c9ae87f68023001c29c800f0312004478f8053032a406c0d2802d20f6011484080f503a61c5c3688757004e39aa022c02d20f6004478f81952036069400381890a72003c7008e6b007e03b40e987170da225c4036402d80223c7c0ca901b034a014c0c48007005a01148e68e6a808b14e40078d9701da074c38b87190da2011482491f520ea30142cb40459706105c6cb8e1304c209a483a90730d3e3992016c0111e3e065480d81a50312001c29c800f210203d40e987170da20b047358c5b263d008e1f5840f053e116a008c007031214e4008907b004639ac016908118b600e6072800f1c5a00e436990830e32237a016c0231cd60394008907b000e062429c800f05aa365c25783bb0a8e165c841841503560e340e9907d0ace15fc38b8475210a028c3d9843f1bfe172a011c011058241ea008c0e70312001c29c82d500463f5c0088e0127ce420483e83a508620d4a008c361031214e40078e6b00222082011c361000e062429c800f05aa12ec84187cb1cd606ac0e980118e2e1b444b88e2c800f003c01183a5005a026483d8071000e062400883eb08123c7c02280131c0239aa009ce2d01ca34ea008c02d009201c2003c071005a0b5400384090ddd001e16a8011000e008c1e2802c800f3c7c003811b2036008c1d2800f1c5a1b3c36d80e5013241ec022802d00e210ec16a847707d6063404d4007a10a3c7c01183a5001e38b4367871d01ca026483d8045000e051c02c9049133e15a40ff81fd012e004c9b74071a0fe026483d802d001e3804735907d086a01c204cc02d0776008a01cc0f5001e00e471686cf0da61b6c38c809b243233b41f5828680c739ac0078bb4805b420416a8011005a41ec07a8023074a003c3ab86d70f1a018c0338267210614fc3ff406785aa0fac1fc86ef1e3d018e007802d20f61d5c369871901ea062468d8f1f032a406c0d281d30a7e099c841402d801e00b47eb84bb210614fc4e2402d804641f41e087091cd5008e16a93e7005a003c011800500c6269a011c2d527ce39ac011907b001e062404c908100ce346c78f406780ce062416a8053032a406c04281a5163a01e407a800f05aa39ac01f8757254e1b34369832d0e32074c227877d05060a5c83a409985aa380473580ed0226406c04c817b0d9a1d9c8bc84711c2a420c83f907d07d64e6a0bdc02320f63804735803f001e00b40364099804641ec7008e6b007e062400780988227008c83d8e011cd600fc0c4800f032a026678f809901361b74368802d1c59026616a83eb07ea425c633907e805b25c4011c2c10046003c23883372101008e011907d000e003c6cb8e6b0132420420b8403082a3c7c83f802d07624214269805b0cf2044a04cd07d001e0ebc13386e72105008e00386df20fa134c00782d51b2e198c9f3811d1cd615dc84283b11379001e2618006802327b47354007800e420400883eb004500460039081095e41ec0338497001e0b549f38e6b007e00443ab4067874e41f2011c4af20f60b541fc8f1f02861bba003c00f05aa008c257806709864bcc8418db51c0225c400340678046012616a843b08ed00b63968e2c80470fac24b84af20f63804735897101da00fc007806d002341f4367876b0045003e16a800f1cd600447eb815d13da3e22013c2d5230500460078e6b00224214013908105aa35ec83d83cb233e08d483e804b209241d478f82550731009e0089085001e0f2473540118022003c735802715024202013c0f5037247ec25d907d20f6420c34f83a91cc214fc93c878b08c2116c83a83ed210e0f0c83f4011801e39ac00891fb20f6406c7c4818b0976420c01383a5078e420434f80f50a7e0d4c4f78f1e804f0b5403e4011801e39ac16a87ca801f004403381a92106058c7c488ed0d3e07c4013800f178612bc83d8971007e06fc83c901b010a06ac07682af005a4a2c9b4932b1e3e091413e818d271500b601f8085035603b44c69074801f06fc06b9083035604640768d9703120abc25b84bd0092019c4b8907b20f2406c34f907d1b2e12dc25e80991e3e4a4c007402783e2019c0d4869f0022420c0d581631f1223b408c80ed1b2e05ec33584b7262600b478f808b00a6) (ReplayFast.packedGroup 6 0x72c1d18edb0ab636641b98691002612345a48b93098e2d4a009cbcf0e19003e265881b012a4d1ca2b860906c20e0c1bf83730ab62d84007801308a6061a011ccb116ca2cbc5ea83970bd1004e0498cb104562d945b38b2f167a075428287cd0f0e0ffc20083cf17aa11546b88b52801f1824a2b855b012a2d849a38cb102e609c4140822b16ca2d9c59781d524061f54310845523a62d4a005c4cb001602540078011811e022c008860904e10046010808b011e3dd406088ca801f0f04007800b0996162c0e586450c7e191c31c855f00224b14178804d13da32b40ab943f1a260b9a008c00b0b1e1a5400889ed0901004606980ff1df60d0a007c00b001e0f042c581cb1ed9003e005809509963664007918323020134240400f96c203543098bb08017004c005804f2306033c53680110b0e1a641a4835b1b320354309810101a61bfc4f784cb098e009c0d08023005a003c89a402d965e2d4c5238455038e28aa013c35b055a2ec2011c5870d2a1a4477a92f50029004e005804f2306033c53680110b0e1a54348835b1b321bfc2658b6101463bd400a87e906861f941878bc08023002c0279183019e0dcc433400b8782002a007d09d0b26449a005c35b0016136c6cc804f0996460c37f80d326a24cb444a80150e2a42ea005c03106b6366402784cb1502130c26389ef23061bfc09280d5001e12ec0ab81190242048c6fa819924be03e4309800a801f131c261835b1b32132c027918301aa184c00781250dfe27bc5408209055a0ba48ee834301c601cc005c5c10016147c764400f809e1244018802906b60bc4156866b111e04ac98682e6800f003c16a8027035600b4840804101ea14fc78f801120f6001c1f58da10312074c0118716800f009c01690810a7e03d4009907f086e06ac04480071f12003c01b8d050312062c80d802d210203d4009907f004e10dc0d58089000e3e240078d87007e3f5a01bc0371fae00e4011c023005a010478f907d0076012c62d403b802641fc1a79279005a25cc8404039805a010478f801120f6015c0458027210214fc07a81ab0a42004c83f80071f12003c16a87170f16074c0eb91850312062c14180b10d5a406c83a825d04c604840c082bd265e13b201bc02d004e420429f80f50356003c16a803720ea00e4931871724d6075a01cc00702a23e2201bc0071f12009c01690810a7e03d4009907f086e00dc22f878b24c6054201bc0071f120424013802d210214fc07a81ab001e0a0c0eb871724c61132008c023005a010478f8027210214fc009907f001e00445094023a0fa0e9401b802320f500de009907f069e009c01690810a7e03d421b83ed22e1008e1d2802d00823c7c01390810a7e03d40d5800f05aa0f0403187170f16008c0e9402d804e06ac009907f000e3e24007803920f6011c016803b074a0f1c735907d01da01b43688036807700e483d801320fe001c7c4803b1e3e0fd434e86db008900ee01c907d007620cc4b8403b805a009c0d5801320fe00ec7548036808b00b4009907f004e10dc0d58089007648f201fc109245d00b605f80071f1200e483d8047002641fc007802d1cd641f44b8803e805b0f1c0168fd7004e148400980071f120114085901b1bc24c3c6c34045805a3f5c02290750efe412405f803920f6009c0d5801320fe001c7c4800f05aa0124839827d03be41e484386b91a52263c38c808d011614e478481d2809300b47eb804520ea023c843801320fe009c21b80071f1203244c781b90a72406c0c582f8808b0b5413c827520f241cc843808f1a5100b601c907b000e3e240138151008a39ac0168f1f0096001c7c48109002641fc21b800f074a012483e4045a32a1b4c003806b1f1100e60038f8900723f5c0a891950da647340358e6a8073473401c901b0372023416a80e1087e421a01cce6b000e3e24009907f004e13742f240238312008c6d04027a10600e401381b1210600e416a843d19fd009e01390828083001c0208f888077039c0768a131e3d009e83e801320fe001c0138f88807341f4009907f000e3e241d2802789764a540338fd6802700ec78f80071f12064401c804520f6011c007802707d62a047358971002500ee83e803b081242040038f89008a41ec007807f2036021408581a50316025c04c807100a6024416a80e1038641e413e827920ea09741c082408133001c03f803b0822066a04bc43101ea011c372407f80e2014c04882d5037a0382038c03b08124204022907b074e10c407a83eb210614fc146405380761024840804520f60e9c21880f507d6001c7c4800f08820f6c8418053035614fc0e9845b0312062c3c4901b0dd606047eb403b8076110c843403b804e4204022907b000e3e2401d84bb20fa3f5c21883a71a56019e8cb81508077009c84080f5001e0b5484181ab0a7e014c0e981890075014e389804520f6492c0294049889a1c0c9928d2a808b001c7c480491e3e0114020c191007100fe396806c807301c462d80711cd6019c0038f89007e042c80d90810082003c00983eb07e241fc1aa834b007100fe84080eb000e3e24020800f00e239ac01f907f1772486201fc03f00cd01c68fd8067a10241ec68b86dd24f2014e730907c80930b542078da101220d540c29274807f00fc1d283c1077641f47358049210100fe01f9081008b)) (q (ReplayFast.packedGroup 6 0x1fa43f386850f6e14d43e193eb138a13d428289c31382050c243817107a22f6496240f58a0a133c4e040ed802203b41b680f4821345444da40f58212240a076c037138e17ec07686c701d603d44e74109806e271c00880ed0d8e270407580f9139e134407fc3b500c103f62e2804c81f300dc4e385fb01d603d62e1935481db267c0758037138e130c03080ed0b8e195400885fb105e13044e240ed939e130c00289bb133e072426789c481d703ac07684c3138103b607a80f901da273a07cc037009e271a07ac037138e03b44e78655069a03d44da8305137103d607689cf0c1600dc4e380111932272a076c4cb01d500de076803701d7001407c404d89a2018201bc037098203d44e0804d137e141400880eb139e194410580ed0c4a01840518e0a81eb0014076c4c7006d01364e580eb139e028c01b804d00224d540a490b50d8e0a04187805528621892026c04d139d03ae2648037806e03b407a85d301fa267c0758011138a01842da89c10ca2049408484571ad903ae18580ea81fb00444e2803701ea174c03084570b9a272407685b5024a272c46c85590fba37243d883cf0a8214849878523138503d64e580fd01fe01544da801101ea181c07689c10ca2049401b89b9060a1e3c3e2852d02a60d8421241098be6272a07fc99f138a03fc0e489ba8203132c03040ffa6f600da07ec9c5006e03f44cf81c926f626ea07ec011137e17f407689c1024a00dc265806106c603f430489cb136a10944dc40fd937e03b44e08037099601844e2882b1bd234944e1851101fa14845e584ed1c0a191c8218a6c81fb271407689c1002226fc0308d251386144423884e11df21d6c3288037083e45d407cc9d9137503d62fe85ff137e01544da40ed898a00da075c36d137500ee8da87e90cb205544db4037939e37143f3803b138a273c3268095041600dc075899e806f07b428d8143047a151435a82a7006e0e14238833700a21d6c8a040eb936a27f44e5403b939e2714092803b137e004427085fd0caa39047418fbb08f6270c4e485210d02156c246820b26920edc1e6403b8c0e273c4e280110076018473a837d1392028c075403b8b92115c01d89ca81d7195440585231386143c2d289ca802300445b3836d01d62c2a022c2b70ab6222a008c66d008a03ac58580ed15c2060c5ac8dc50fca45140088b47091a03d2008c01116a24f7c18c8af681eb02541048dc50fce1d34564851102ea2bda076c0eb161600142618b3b0cda225c14e82e927f64ffc0aa839f025a04ec1098b470d02123477a8c690bae184487d40eb802238345a840e786ae0cba072c3a50b75038e282818e81c3170c42b40d980520f7a059c309016503362b1832281930e941c340b38bfe095a04ec05d18b9011602289cc802300442648b668023273419a8b0b01662b840088af6812f1344002404596ce29140228b3b026237143f387b701922d6405a815516c6152c72c8dcf03ee4fec585404596ce01145ac80b501621f9c3db81550caa29145b1854b1cb207dc9fd84c1161622f45a8404596ce37141058ac9013a0814106864d148a225c3f38685008a2cb43038385012e04541ee913b1b6d032652285070416028c64285a1058902ce0e78b51065a0ae4264801516cd01860598060817f0c241324061963e02fc587800515f62c6c2fb8061146a0c2c6034061817e2c3c58d85f7163e028c0028015019207dc05887e70f6e396458b820b00c23f9458e40c9817e2c6c58f80a3012a2c5c32a895106c230ec3c040bf800a2c7c05f8e9b15722c7403080cc817f2bec06c8a350616032458a8b1f041602fc58b40d9963e03643058055162e08540aa80b10fda2c741b58b1a81b32ae458f806101462c74066c5ff1fc9032629c89bd15f6073c58a40c18bea27a205fc005163e159c3748b1d0bf64d542608b110a0e28d45738afb0fd21fc43b2833300c24c12059c4c9162a26f40e786f0816305543f4409b819a342204cc11f01f900b63c88743005900fe18c803e812f0e1428c885b1e6501fe26086aa80e3182c4b5832b04e5018658e806115f501b630885710aa209148388ed7213e04e420c8d50808b0c34022406b8b9a5162033c2eb0cca0a749cb8169189a349a031c8510f6e1f543da91450bf648ec10f8e63106a0c7430f40578b7a3f92029c55706bd013e0aa8214809b025410485888093321c638824f1f35011e00292c4808b142430286be80831474305816e807f08bc10b9270807717cc2924039845e0a8201bc6450afa12ca016c47f033d009e32b875d0b35008e9488458802708b47574011862a1a6a005c0111b32003c0058169056e00446cc888d176203640088d990c310046007800b074a078c008859113460ae4009808d011e022c04880211e863a8485590f521de40dc072942d086a1ddc93c9195262a3fcc16b90db035e3c2a009c0110ab6003c0f189a3001605a444540118fb2003e04a84cb001e00442638b531dde0254379400f8996206c04a8b6500262d842ac800f15962cbc008836107060dfc1b98b3d0ca2008c0138a4716ce07ac1e78d711afe2d4a013c48d012a2d946a0851114da504447e816515c6323c57c4023965e14141b08b6516ce15645a4802317aa11fc3cf80930a3e34040b287c90f26128409681988027132c40d809516ca2cbc5b380110cce) (q (ReplayFast.packedGroup 6 0x9142b3821502aa19ac03d93fb27fe0e7c76281f7283204b4107830f03d201dc7c283050fd2366c3f3862f0f2212748a68c1c80f708547d9807782aa0494301935480db062405a806d03ee06249fd891e80db062405a8155061a180ca0485030fd21f9c3db8e59169d007628d801d174901264f08038803b050c26180050032130c28d84c505e233e40d0804b1c5e00da00cc4c30032007403b84c5053a19ac242806d0092135a036c0ed00d901e697c835d034e068a036c005053a01dc00e8019098a012426091410aa607dc05c40498012176c35786ec80330074103829d009219ac00c8c7300f601e40ab82e70c16146426d8c3700d901ee02480190c161464242829d23e619ac00e918f0916464c067870f063e21e200cc485053a01248f9866b003a463c03b84c509820e4403d84b3027a31b48c980cf08e631b400c82ad0bbe040205cc115135a29dc0ad407b890a0a7402491f300f20074335807b027a31b415680d7000a0c9c16f407b809219ac14e850d0a3613d424291f300ee0e4426080792282154c00e918f03ee00148ec807b01aa122c8c9808d019e0084318847301b608c405c884d062a212a06dcb1701b6209c08140d58cd6055c21981bb05cd01ee0458f610e4e46647254079890a19ac03b801d00920a748f991410b3e01e428c850d00f613142cf835b05620b2c374807f843200da03dd18f00b20ab45f580050c62042a03cc29d009245042cf801d090a001403c84b307b20ab4045809125aa18c46c1810a80f3012400e848500ee3eac002829d23e60e448bd806d898a01fa024c01d00ee131424286930d5e05a40368049055a12ca036c01d090a1a4c357816900da0ab41638723096501b631f866b00cb18542d940498d0218fc33580d5047e05a402482c705962f4a024c5df0b5d0076261829d056a01dc262829d0cd6121400e86910c16450402481ef00ca17542b28a63098211c4853806c80cb001400e829d0d2214bc1ec4049803a182c3488077053a121402491f31a42130423880650b5a4afc9f3806d817a0182032c077098a177a024c077053a007434891410cd6131430580090baa1a6415c8143000a429c30880dd00da045c5b08d4324b20194024401d853a05b450e866b090a01e403d801d03de37ba00ec01d0cd60a74173807922824e6477884ad038630dc193407b853a01e48a0801d095e1304262866b1de212b4290807b27320b9c1878c3701da047a03dc079053a45042b08033044901e603c8077098a00f200ec4af00ee131403d80ed02261a043498121003a330429941218c7e01e40b486ed05964f34004411381da1304262866b090a044c14c8c728227044c299410f82d2480403a407b898a165203bc29d1bea0a7403b91410c12082450e8e4c80ef18fc71484c3279601dc261863f1c520a740908075058e0b2415c91d90eb237d438d872900f6022496187370df602a40798277021e4a740b3842d0c2d048606386810c1208249bc40778982130c31f8e29018e1a04262829d0cd612142c891d902d201dc83483e5097e110c16585b280ef05a415c80750eb20b2416380770e361ca439b82771bea4db496185e30df6090c6bb81e10e5d044e00e846c80f3012c0bb807882030ecc030402f803604040178113086619ac24888a3054a342415a410182ae044c219866b092212fc09184c7005e130c0e684cb1146182c273860e805f044c090801b005e00a401881010ab904860898031003600a401781208247044c9ff41218afa157208fc6cb022b050409341138226130c26383bf022a003c26593fb025a0d8409289ad14ee047c1a2895702aa3d4208fc1251f761ff426c41158226130c26384cb07760f041568157077e0d84096800b022a43e47508ff30e1243ba08ac12502aa0e3c57c8b3d0ffa0c1c5234113803600a40178115045207ec08982ad18ed04560188115027a238208ac01b23b21244152866b022a136c0b48927089504560148031005e37bc8d293fb05d6006c8ec811b0922055c335936d1b022d7408a80c70529045636185491c95044e1c4857d0635023e010808b011e02341478859114d042e0108091011e0234147887721e904269898dea820315dc00740e387ae18bc07140ff8b0624fa07ec41508e10126097804881f336ec3af40f581ea26844e981c913ad03d612f8761149903b68a583a081d7193c5fc404d8ba6114a01dc737018e0a4201cc20104e500de01b89c701da004402680390076273c07c80eb05de1a9c0db82af13962724205810881d703b401d89cf01f223244db803901ea00440268037138e17ec075864f1376272c2ab87070d1a26d43aa895d137103e601c80f5006e271c07581f721ca272a01dc03901f2004201cc0f500722714076804d0a3a00dc4e380110bf620ac09284f70286270c53282b50562121c5ec84c50f76273c3f6803a81eb004401b89c70b86273c04bc5c5020100e60088037138e03d407e801101ea025c4dd804d006e271c07689b91396010418a89b50072092207ac037138e272c2ab804d002217ec07689cf0b861954020815b048e26d2026c011137e042c4e580ff138a03d426780eb006e271c2fd864f0d7e1ee44e08d93009903fe0758037138e00444df8501021613144e084cb01fd03d607a810b806e271c00885fb01da03ac32789cf0b86) (ReplayFast.packedGroup 6 0x4f3403a91f100e1039e0aa80db0cd2002406782eb272e001404e86e905221c5440a855b0e6e181c19e40db80120a745fe8009019e0bac9cb829d0fae19ac06386ed01b6037e11282e681b71f5c14e80050c620ad4175866b09a60a7402d8741097e15243cd86c32535027645880098cd6033c1759397053a027408380090afa037c16380db0012001406f86311239037e04e829d0fb20b9a06dc0810c95002604e80cf05d60ab4004407f81ce3422004c009020e4e5c03f409d80ba033c1759397053a027406d803d1a4d036e04e80cf00320174175820f0bbe033206ac05d000a00ac76e820f0c1621e204ec0cf053a15f42c193cd0b520b1c04e8e9f129a3b8c03a8f14813b15f42c185a928ea033c2be8583279a0b1c2d48205053a0354632809d00e90356067857d0b064f34163803101aa01d4221937281ab15f444540cf853a001406786691ef60b8431882af044219a49cb8169053a06d406a80450dbd035614e8e570051033e14e82af053a1f6433582e2818f05545e640c58c12031c10e40bb844e1a54a0e40898112071c0e28c54811327ec0e48a16810f2c8c1b48b30810b41ac55f408382da216a031c00100c502066e3831280df17e47f6400181020004041832d002a02ec0008083065a0054042808701621f9c3a6806e81030004041832d002a02044c380b10fce1cd4084820b118102060008083065a0054062800101060cb400a80b10fce1d3404040838002020c8da86550001020e43787e724060224429890700021f9c06787350106021c10593fb03ee231418282590bf22652067c00104161d3448380d5019e227a06ac085010e0c1417f829b11cd033e0428087060102263f392030112021c6fd8890818b000404480871b2a02c205dc0b11b6236b2000c0cf10de00040e288288003000442140b3838a00da040c085010e241c6fb892880df37dc48040019136033c264800105d6000403780850112020c79f810b2065000603780c50112020c19280810002229446683171e92241c142931921810006062806f01020c9404280890106021c6fb83150ea21d5481c8f491bbe179c40881951f4a000473880db01a9000604280871bee1d4c3d080890a42000446d84e3261e235a000c521010a021c6fb87530f421d442f3874f0e8e0c540c480890cba000445d84e3261e22da000c29b0176000404180870166037c092853d092e04d206fd271132902060428089115623bc48c88cf060a0c6497287530eaa1e8440884e323762454290930e80df0314042806f0a42020406f88ab11de233c18292e5260639c206fc08100de148406280850106021c06a88691bee4b743a8865d0bce036e05988e681ab021404380d51149020606d806f0a2619946738081010a020c82b813b05d60a744648f0d25f2219c72e40db80de144c042808701b6037c175902281bf23bc0428087064a233c18c902481b701bc2898869010a021c18a93d1204901be06280db00de23bc0e7883080df021c08080df00de020c79581950206415c19288cf063242ba081c0c502060c540894101818a0404081c8bb1156073c4164101820202240418087020623bc48380b30e6645143df8d491201040e06280db02020214043830505fa1d443e285e70eaa14f4081810882270214043830505fa1d442f3808301660042084c083010e265405989228207022404385f90bde189c346410181be01bc08481010206042e0ca905682030424080810282130c5c9994103919e0c5446641018106021c1758f2481bf01bc06292ee80df03149068085010e40a40628dfd010a021c03790270a7e036e0428089010e246457788bb12fa37dc2fc92b50bd9031606f80c50202036c0bc8de1022602240418f570cc6131425f84cb0922471c84b8f550a7e040a06fc0df0112036c0418101018a05e46f081130a3a0154305842724263d646c486610112020c69c84c51c420eec49f87bc81bf031408080db010602240438f2902f2037c36040db818a042422180db0215042608980c50202045c6fe81091a1e4cd408f4109810e020c6fe8d2f0211047e8e38031023646841f0410b8202042a08bc0c51d0e036e06d8101010a020c78c411382020214041811301a606f40e081790332067477b8f1309964f9c2028e0f0e123c5a089c0c50202187429b8083011211147ac410b8106021c79740c5818a04046b580810d020a2491c8329021613ac1ee81850cee29bc8c78d74821702240418f58820702140448087123225bc5778b331b5237da080c0af018b040c06284cb020104266f086631c4212fc36a80df0d79040e0428089010e24644be89811bf61f3c3aa8df715dd031608184510a0202140448083010e03144948995120e17dc6fb83fd0f0e1d4a062c0850112020c0438d030f064a6406289011bee248a081c0850112021c488895912a637ec3e787551bee23d2080c93b1266250c0628b1c81db418c78284930a15036e75a86c081af0eac03040d5913e197496e40cf86da226a062c0890106021c6818dd11bf500a60148031081a1aea05cc29d02120b4c1b2407ba2721f6c15f407786062baa036c06d096a01da036c0770c0619b4036807b02aa02c43f387b70a36050c96281f70ae60d84062407b80da01dc122866d05e207b2036c06d146601b43018a3d06f228c203bc1250c06)))) (q (q (ReplayFast.packedGroup 6 0x1942658005147602cc5804071810a2d1a032c0651691019e002800900222b5c58080851ef90196038806700ca004455f85ff1f7501c60868407099a00ea033c07900e201fc2fd8067153e071450d407180f2019417d8071080e1334004407f80f20024038820b00ca01fc17d84cd152101fe1058a9b00f2016c62b81c5143101e6105807880e3082c0388079816a2d02038c20b0c9a02c43f38071184e2a6c1f38ccf27fa072402d8c5680e301c419680891532073c4d5407182aa1954032806705f629cc9fd81f708cd019e2fd805b18b1019651d830715d90176051830513a9016e9fd820913124ffc1cf805b0012130c0a3405ba7f608241b6820105d24ffc1cf85f1053a04641ba826f02d20e3c50f8155063646ac9cc859f01d10166261800880af07746a38d5e808f0ce4057860b08d203446cf939503c9010e288860b015e0f741b78428807b003437b403b800a002400a40298a2a0d64234870e804f298c1c54025846e258a000c5b70aaa17ec15c80b1004e202c02b8f850d361fb409c87c10d8a4ab42cc8fe3086203dc00040218bfa36ba000c001249d005e00091ec8017173c005400980c2002401082eb0076005c06385dd00b5005e0108043002e01642a382ad05d600240128465007a00a430a80470b5900a633483f6804b19a401480210086005c02c85970be20014156812d05d60a7402e864b094e11f48b98d1d00ca177c04a8609241a00dc44e8c9d042207d40128b19152e0714629406580b200a4021866900420ab400b859700ba4b842d4405d800a350c2b185610ab6183413d8243004a1c0413540598042010c156803b05d6002405e80050bbe165404a86090e2a0a441d64043807600a400b802100120a74002805d0086165c05e8d15035a156c14883ad0c4a4c4c1b3404380ba0084021803b05d6002403285df0012005c01d805d004219ac05e854725c20162032c581017a4b84487405d8012008417580170cd6010c01d8029053a001402e82050bba02f42a385971c9615ec77a93130c62037a02ec0210076002417585db018e016e3088c6e80b316b42d48047859638c2021c02105d6011a01dc02105d600143f04029801a005c010800907721cec2a3873f0eea10e431b864102b2392c25f91c9021e0b2416586fb0e4203b437b86fd07d60fa448d401780420bac00480050052190434984d3002e006425982ad007500a601082eb00120a7400284d3002e00648a08029007500f643285de8077045404a80da8053001426980170d5e0ab40888471017a15e406d40219a8a470402c8009005205a401086b1011600ec022805a80773514014816900122f1c8e080210d6200ec057803c807701640cb84710a9e165c688920a8043010c01d8043001200a426480208087470401e80931a8a01640048029178e05a414e866b0086016c0028d4308e205f49098185087601e202dc66b053a111c04d4043808a05f4238403d800a247c01e803b805200245e392e1007500f60048029178e47042a780210b4e133c04c403b805205a40048bc71a8a47042cb85810192169c48780c68043177c374802080531abc6a24021a1ce39e4877400980120a740029397007619a4010855b00520bac16482cb268a010c2c1901114c6025401e8be70952305402a889d004a48340fa403d804200ec3348009000a4e5c01482cb117e4d12014c55b0cd20a740b4901123820a745318623095230546a288e50b0618c49d6808e804300ec334939700120a740028021005200f40b482b300b604643cd84a90c96032c53d403d807a0082021c63f0e462a1403a4029805200f617585de805301743349397053a05a453180ff0b3a00a47e280d50069008601d8009053a4e5c06680430cd200f4531806505964f34497802100e2006449f40218c8a0a740104065925e0ac2021c4c500cd00ee14e8043056a0a7401d85d9272e0394376800900ca0b3c49f80d500fe080404184d680ff01742ec939701ca1bb403f4065a382010e01d85d9272e03943768009053a019416d804280cb00ec2ec939701ca1bb4004829d000a01941648d130e920b645e8847909821e6a032c29d05ca002401d85d9272e0394376829d059e010e531892e80774e5c01d800900ca0274165808105920a7400293130afa0254308804303a10276002862305224e5c01d81690012019406390b90e2a02542be866b0171019617585a717a2201c08c9056807717742c188c88043462415a4009819e0bac01085dd0042002406782eb053a0014334803b258a0194a3182210b3e016c14e80050bbe14bc16180c5023a32b2032c2eb000a19a416385df0e92156c032403b800a0a4404e80cf0012008401d813b053a36cc02d86690b6a0bac9cb800501ce298c3cd9011012a22741088025026e0c3c38a8011161a2eb414540e7853a190416680f528c500ee02d866905d64e5c00280e702022ea49f48147012a156c08e87150075040602d8669053a04f425480f505ce18c41668a7a81eb19a414e82210476167c4bd94550c95039e002829081b7045407a806d135900860049397053a036c33480210dda298c15a805b095e1aca038ca63000a5164962879b1a4237bc3058a1c8043036c00480cf05d6001401080e728b24b1411482eb000a4b1402d9459019a19a414e8db301b21e9c693838d12f6) (q (ReplayFast.packedGroup 6 0xa7401282f7004e02c43f387b702aa00cc00b93fb03ee080472c856d0aa6259c18d403380ee2bfa017c01f004e02c43f392030f6e055432687c31672390c1f991768053007c01380b10fce1edc0aa864d01ba07dc72c80291fd21f0a014c01f01ba055405887e70f6e07dc72c868b009d007e10a802f0076130c01281550052015c00f8c5f27fe02c43f387b724060a741b780470d0a182c019846903ce005401c8a428067009410a815501621f9c3db9203053a00ec261802f06de011c0148057003e317c9ff864d024a013200fc36f0c1614740579213014a33dc70e835d003e00cc14e81690635015e01984c3053a182c15a8c5f015e4f82023c5f50aae39640fb82b517de317a017c2150076130c01280b10fce480c3db8155005e17d42ab8e431cb20d840fb8bef18fa090c30593e127f634fc1f7403989fa195401c8e3b167100e64ff8063145100be3368025042a055405887e70f6e00ec01480390986182c3268057005e35cc533804d0d0e290c8988046809b299c34287e70ace1afc0758c63173a287a017c03b00ae11a428a8025098619b410a815501621f9c3db80290072012402680ad006a182c0178421231a392a017c03b005e009202bc0250076130c336821502aa02c43f387b7005200e402680ad005e19b4012803b042a055405887e70f6e00a401c804d004a029c01d84c30c1619b402d8e5f0a1e1aac9fd82e925164fe40a5404d804a00ec261866d042a055405887e70f6e00a401c80490c164f8402b825b009a143c02dc9af002a049405887e700f24ffa026c60b04b63af42158e5f009a11ac35582e91baa0b4202bc02503ee02c43f387910f6e05541b0856f0ae618bc343805b09362a4c023ca11038a313a01cc3a5053a0ae430583eb048a159c0c4851d015e061417b82e900de11a48c389eb06c2011c3409239097200d415681db00721b848d1933527924c6c0f9819d0d7a03ec67a85d700ae15cc0b08a1e80af01fc02b943b13e20282037c2e9053a0bdc057807b00de122203fcf5b1da250ec53840579e9e388c791827f01e2015a03dc0af0a3a080447840298076130c01280b10fce1edc0aa860b0ace02340458091143a00a469a81f71d2a396441d897f039e24949ff92db01de457a03cc12d0f2220e4027cc1f15263b84665402f805e051c25c402d89ee00b2015c0b10fce1edc0aa802a804b013c0c180b10fce1edc0aa8025005701e472c402580f617ec015804f030602c43f387b702aa0ae42b393fb073e0ba40fb9419041e208c67e8573000e076c012807f0e564c9405887ed0d8a03843d490a480ff02c43f387b719fa0ae410d407b8056013c0c180b10fce1edc0aa80791cb22eaa03cc1f727f501b62768014805701b4027818301621f948a2856700764fec1cf80790d76083c1878321005611bc6f282e9203213345d940798d524fec174829d067e506435d82dd26d2260a027c07900f6013c10a80b10fda1b14736801080f701e410a80b10fce480c5848d4f15c901e655b8ab5062a013c8e74075898e00ea038c4c30075019e30082ec80cb082c562401780ce1a44032827313de019c348806504da4c6c3478245065a1cdc394827701520d0c0798167257a005a032c06700de02bc4f780650c6e190467d8681002a1f449c2831280df1a4c34893e124520672033c0670dfe1a4c340868f068627bc1a8406782d2019c03a868100de027c1f2406f8d2602bc70e406782ce0ba496440658d0241a412840638c9e2662024c20118f9010e05780050c16010c4b692e324720122026c463054501260248034807b143c00a40278bf6106a00ac015160201340024015804e2d040268015007a01ac55f830900cd01362658014807b018c56b803d065a2d0c0088835101a1b140268071017e2afa026c01500ca0154229804d164616d43b4806080c7005401fc4cb001100f65a08027968a019400a803f0cca0a7401e88c9040e080c12982eb004e415c0968b31164607dc498403d807a2b5c03280150ace0cb433282531192415c175813f040601bc14880711a12111c26492b1024a0c3c07c8309157d009e28e860b015e009c6d28184807f2b5c01ec03d0c9e2afc5768b45053600fa01ec011007a17ec18b865d0c9e20141818aec807b005426284f500c6005418b82b9065a04943528b2309a20c9401e917a80c700540318505098a2cc2031c0110c020fac03282450cba0074043807900c62bb432783030f861f7c3198745253201ea03cc015012e0042037c6030bf62e6a02ec5bf00c101060968704802b2d2402e820b168201bc5a28b490082005405887e70f6e028c72c81f71c86019401d8371010d01be5a486550082017400a80b10fce480c3db80a300ca03045a2405d9692004402080a300e2265c5a2404180ba01045a48183000202c43f387b702aa01ba020cb4900ba060c05887e70f6e0554020806fa7f607dc72c8cda80832d2402e81830ace01944408b4300824ffc3d3806e80832d2402e8065168a060c05887e70f6e055472c8041036501be334839f27f63b14223830f229901765a08aed00ba2d2405187e90fce480c3a680791736336c1178193000a01bc5f1808119b101765a480a300fe2d145a480a30fd21f948a287ed0d8a01e459f8abf028a0172040c2e9001501fe354841d168901e61058b4880cb) (ReplayFast.packedGroup 6 0x362486c4017800a0c9200ac001061e00543538340802b44cc007c03f000100362648000801300040258009000a0c9435786b5214e476403e800d115a0074331801b01a605fc15a864900be50cc0078f0f1e4e28b2007c0c302be1e7452e813100d1002e2658001803a00bc00a800f0042006400580170001002e014837505d24fec002800f001618448568dd9009a011200cc029000a00940278027000200640114027804200bc00a800f002f005c01540258cb600bc00a800f00f600ac0128027060a19442dc4017860a120a00ac029066a0492007c029000a004403d8017005a00c4013865d002a00041048335001e00cc2da84550fa60c640174015805200140218025002e00b41b4801100aa115400a8037094601940e387950f2201bc01c87850f5a01c41fd8ca7079e01b200ac025002e00b41b4801108aa087c0278031004e01540178319006e199c013865d026200e41c9805700de01c429080148063009400b802d00524fec104800127fe04b40fb89310041005e040803b079e005c0248063007a01cc028808b008200d4018807700b100d601a84d500ea014a020c01700c600f401d83cf00b601ec0fb8209000201041988361008d0106104800103ee0144053808b0052005c024806300ce008402d8005002211242318bed005e1c7c01c848f0082009c1748dd522e60b42028c063007a00ec1e780170092016c305807b27c2360c0fb820906c20004023c04700a101ce30582070bd5018e01d83cf002e182c014800500c60f4c23488a304721f444f7918680c7005c03d802f007200940b583070066148c082403b8022005c02d802900f600ec010802f060e1e3c27887c500023404031404180f60c1c18c8084807700e400bc60b005200140088335002e0ca4057851d007601cc0c2804106de484c1e7802109be00ca039c08d01dd015e2a0862b0d45010603c849e8077005c61b833b00e60ab402b4029807600e40598028807700a401d80370012073c021403b805e00a40138041007601560168505004900ee14d8303064a00ec03d803705e2372c3e187450006197496581d880830c9401d807b01060154020829107390156181807b00aa2584042c65d1009020e192803b024a020c305805510f20bc40c282330bbe1ba486d408380820c0c7be4015a80a005203dc0110be6008202cc7f900f5015e3e3827280a7046c03d4043898e00ca00ec4c500860004261801d00fe0042028c0530041007625a84c50982014400e805680a3010c26184c500b200142ef80410522014485c4043898a130c02c80510986131404184c11be6010c5ab4083898a12d40a184c100ad0206328802480db1484036405d80ba0042030c3af00c101fe2e28060802b13bc00a407b89e6005203cc3dd002901de249801480eb125400a40718a220052037c48d0029019e340801480cb13e42f040638962013a02dc0630982016a031c0390a0e009202dc1250986001402b400180022d6a02bc0010229013e0008b60809b00040a740478002150a021c001029901060008714807700045df40398002291a019c00116a500be0008af8805b0004597402b80022b2a014c0011619009e0008ae2804b000459e40238b9e003a010c00116c9007e0e780368033268c0f18d98800301c400f8539000204940128019110e28fc5788b350caa46d43f3802100460c0c1828b05158600b400a80ab0085008e00f8539024a009a010c001164e007c32a91b50fde1ec43f686c5002224b40108455194e0de41828fe31c8214845828ac316aa005409482010cce14445e5848d040e04cc25f802319f1006600f8539024a082c0178ab5005200bc6e287ed0d8a0094015803b0d120064303851d1cea0df457980a300220aec57a4019803e37143f787b10fda1b1404a8205003200ec574801108aa329c7f18e410a4200e4579402f804a00ac105802f0d120c140198abb002237143f787b10fda1b1404a8205003200ec00f8455194e3f8c720852100ca00e600a8bcb1346144401140339b8a1fb4362820b0076181c28e8e7506fa2b14051801105762b1a017c6550416007c29c812501461684338402b8416007c29c8125079a28b4014c0291f7500960008189004a0f34183820b15e1009600f8539024a00040128af104163eec55a80298bfe0042012c011003e14e40928025004f152c7dd4025803e009429c81251f7617f40138e750075009600f8539024a00040128b5500ca195468f4025803e195c2de8025105d009e0008b2704162e42012c54b0416168200fc03b0002004403a8b4b04162b042ff84c3024a3eec1828aee8033083404a4001842a000400c80248003085400f802f2772009400f81550ace24b405887e70f6e009c0178029006615b40fb80dd0cda00ac3c8829d05ee4b1429780d9025a127441c847d002a1a043938c130002303a019c02b003e155c595402f804e02c43f291450fce480c342801f0ace193449680290caa00ac595802f0d7e1a841799118805f055405887e70caa1f948a292030c6a1a8417a9118805702c43f387910f6e055433680e30082019a014c01f004e02c43f387b702aa00ac9fd81f700ce4ffc096802504020e7c14e81550ace24b405887e70f6e07dc2b685530f2232bc4aa8001195619a416188390029009e013801f1641009e014801f005e))) (q (ReplayFast.packedGroup 4 0x2467c8651025a002c0cd84f50a2e01c428e831108fe04b40e78aef15822c9418180b704962d2a005c00d0065002600080090032000a004c00f000d000e0ae81630005001600e802f001a073c59940018022005c007802b00160024006801f0002001c002807f1696073c01840058dee003c7d48013000a00cc94187a72625007e007800b001a007c01580070c22443200fc05d0046073c5a64017803a004400780270016005c0068125000e007c01481cf158100a61428dbd0621007e00e802f002a006c00f8025116a00a2002c2a9000900860108004800301ac0004007800e44ca019c007121100c60038b04805f001c57f402d800e28ca015c007064900a60038b08804f001c1484025800e2c0a011c007160d008633e8000803f001c55b401b800e2b9200cc001001e132c00b4015800e2b3a001c0031c890016000803f0009001e1b68000800b00042658017002a002474b800521b2018486b40058002006c00e8015002e007c86a8021000e19840028019001a350c2388417004600942e69344804b0004006847101fa104c00e800902d23e3c4548e188047005479c90b303f24152010c00123b6088c05d885e803f005c00a80091d2e035c86b401b800a00640068b07003e2d3200cc00b002e005486e801500123a5c2c890d700c2) (q (ReplayFast.packedGroup 1 0x3c00d8007000a33e400140058012003c00a8001000a0034098802d025a009400580710335002e14d852302ba46b2004c00f000e00040028011001e) (ReplayFast.packedGroup 0 0x4200dc00c80090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38332 : (runProg 6 (evenMask 217) (s38332,get4 s38332 0) p38332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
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
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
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
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h3 h16 h20 h28 h55 h63 h64 h76 h80 h84 h87 h90 h93 h94 h99 h107 h108 h117 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38332 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,Z7267,(R u1 Z4 1)⟩,⟨(R u90 Z895 90),(R Z4836 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1950,(R (R Z5518 u93 93) u120 120),Z1950,Z1950⟩,⟨(R u62 Z2789 62),Z6680,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z194,(R (R Z4160 u20 20) u84 84),(R Z7592 u28 28),Z194⟩,⟨Z1182,Z4995,Z1182,Z1182⟩,⟨(R u57 Z2093 57),(R Z5699 u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6822 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4407 u93 93) u117 117),Z7774,(R u71 Z367 71)⟩,⟨(R Z1473 u61 61),(R (R Z5119 u20 20) u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u62 Z2362 62),Z5960,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3428,Z6909,Z3428,Z3428⟩⟩,⟨⟨Z647,(R Z4663 u120 120),Z647,Z647⟩,⟨Z1753,Z5237,Z1753,Z1753⟩,⟨Z2599,(R Z6292 u55 55),Z2599,Z2599⟩,⟨Z3670,Z7084,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3967,Z7332,(R u65 Z24 65)⟩,⟨Z958,(R (R Z4886 u76 76) u120 120),Z958,Z958⟩,⟨Z1971,(R (R Z5548 u93 93) u120 120),Z1971,Z1971⟩,⟨(R (R Z2902 u55 55) u64 64),Z6728,(R (R Z2902 u55 55) u64 64),(R (R Z2902 u55 55) u64 64)⟩⟩,⟨⟨Z272,Z4196,Z7634,Z272⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5036,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2161,(R Z5734 u117 117),Z2161,Z2161⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z6846 u28 28),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4454 u117 117),(R Z7821 u99 99),(R u65 Z424 65)⟩,⟨Z1585,(R (R Z5138 u20 20) u84 84),Z1585,Z1585⟩,⟨Z2401,(R Z6028 u55 55),Z2401,Z2401⟩,⟨Z3498,Z6962,Z3498,Z3498⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4734 u76 76),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R Z1790 u3 3) u43 43),Z5296,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨Z2644,Z6432,Z2644,Z2644⟩,⟨Z3739,Z7137,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4050 u20 20) u84 84),(R Z7377 u99 99),(R u1 Z40 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4916 u20 20) u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2018 71),Z5598,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2959 121),Z6751,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4239 u117 117),Z7699,(R u7 Z306 7)⟩,⟨(R Z1364 u28 28),(R (R Z5066 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z5770 u117 117),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3328,(R Z6864 u99 99),Z3328,Z3328⟩⟩,⟨⟨Z484,Z4492,Z484,Z484⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5166 u20 20) u84 84),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6104,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3550,(R Z6996 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u108 Z1859 108),Z5431,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2674,(R Z6508 u99 99),Z2674,Z2674⟩,⟨Z3789,Z7176,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4130 u20 20) u84 84),Z7537,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,(R Z4969 u93 93),Z1108,Z1108⟩,⟨Z2055,Z5636,Z2055,Z2055⟩,⟨(R u121 Z3046 121),Z6798,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4352,(R Z7742 u28 28),(R (R u71 Z333 71) u87 87)⟩,⟨Z1390,(R (R (R Z5099 u20 20) u84 84) u120 120),Z1390,Z1390⟩,⟨(R Z2318 u61 61),(R (R Z5847 u117 117) u120 120),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3378,Z6889,Z3378,Z3378⟩⟩,⟨⟨(R u16 Z551 16),Z4564,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1712,(R (R Z5185 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u121 Z2547 121),(R Z6208 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3616,Z7037,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4799 u76 76) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1919,Z5483,Z1919,Z1919⟩,⟨Z2725,Z6580,Z2725,Z2725⟩,⟨Z3835,Z7239,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3882,(R Z7275 u99 99),(R u1 Z12 1)⟩,⟨(R u90 Z908 90),(R (R Z4846 u76 76) u120 120),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1954,(R Z5530 u93 93),Z1954,Z1954⟩,⟨(R u126 Z2816 126),(R Z6708 u55 55),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4170 u20 20) u84 84),Z7597,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1205 u20 20),(R Z5008 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2117 121),(R Z5705 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3192 62),Z6830,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4412 u93 93) u120 120),Z7789,(R u1 Z389 1)⟩,⟨(R u62 Z1515 62),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2368 62),Z5980,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3445,Z6919,Z3445,Z3445⟩⟩,⟨⟨Z652,(R Z4680 u117 117),Z652,Z652⟩,⟨Z1757,(R Z5244 u120 120),Z1757,Z1757⟩,⟨(R Z2608 u122 122),Z6368,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3689,(R Z7097 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z3979 u20 20) u76 76) u84 84),Z7340,(R u65 Z28 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R (R Z4898 u76 76) u117 117) u120 120),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1975,(R Z5561 u93 93),Z1975,Z1975⟩,⟨(R u57 Z2939 57),Z6734,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z290,Z4202,(R Z7647 u28 28),Z290⟩,⟨(R u90 Z1317 90),(R Z5043 u117 117),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2171,Z5741,Z2171,Z2171⟩,⟨(R u126 Z3306 126),Z6850,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4459 u120 120),(R Z7830 u99 99),(R u65 Z431 65)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5143 u20 20) u84 84),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u63 Z2417 63),Z6040,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3505,Z6976,Z3505,Z3505⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4740 u76 76),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1821,(R Z5304 u120 120),Z1821,Z1821⟩,⟨(R Z2660 u99 99),(R Z6456 u28 28),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3756,Z7143,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4064,(R Z7491 u28 28),(R u1 Z45 1)⟩,⟨Z1078,Z4922,Z1078,Z1078⟩,⟨Z2030,Z5609,Z2030,Z2030⟩,⟨(R u121 Z2963 121),(R Z6757 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4246,(R Z7705 u99 99),(R u7 Z315 7)⟩,⟨Z1373,(R (R (R Z5070 u20 20) u84 84) u120 120),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5777,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3339,Z6869,Z3339,Z3339⟩⟩,⟨⟨Z493,Z4514,Z493,Z493⟩,⟨(R u1 Z1663 1),(R (R Z5170 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2486 108),Z6124,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3579,Z7003,Z3579,Z3579⟩⟩,⟨⟨(R u16 Z774 16),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1863,Z5437,Z1863,Z1863⟩,⟨Z2683,(R Z6532 u55 55),Z2683,Z2683⟩,⟨Z3805,Z7183,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z156,(R (R (R Z4135 u20 20) u84 84) u93 93),(R Z7547 u99 99),Z156⟩,⟨Z1121,(R (R Z4976 u93 93) u120 120),Z1121,Z1121⟩,⟨Z2067,(R Z5648 u117 117),Z2067,Z2067⟩,⟨(R u121 Z3059 121),Z6806,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4363,(R (R Z7748 u28 28) u99 99),(R u7 Z337 7)⟩,⟨(R u90 Z1421 90),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2336,(R (R Z5857 u117 117) u120 120),Z2336,Z2336⟩,⟨Z3385,Z6893,Z3385,Z3385⟩⟩,⟨⟨Z606,(R Z4578 u120 120),Z606,Z606⟩,⟨Z1729,(R Z5208 u93 93),Z1729,Z1729⟩,⟨Z2576,(R Z6232 u55 55),Z2576,Z2576⟩,⟨Z3632,(R Z7046 u99 99),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4813 u76 76) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1923 u117 117),Z5492,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2740 u55 55) u61 61),(R Z6600 u55 55),(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩,⟨Z3860,(R Z7247 u55 55),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3886,Z7284,(R u1 Z16 1)⟩,⟨Z928,(R (R Z4864 u76 76) u117 117),Z928,Z928⟩,⟨Z1959,(R (R Z5538 u93 93) u117 117),Z1959,Z1959⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6717,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4175 u20 20) u84 84) u117 117),Z7607,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5015,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5713 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3197 126),Z6836,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z401 1),Z4427,(R Z7800 u99 99),(R u1 Z401 1)⟩,⟨Z1554,(R (R Z5128 u20 20) u84 84),Z1554,Z1554⟩,⟨(R u126 Z2384 126),Z5996,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3458,Z6924,Z3458,Z3458⟩⟩,⟨⟨(R u16 Z663 16),(R Z4694 u117 117),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1761,(R Z5264 u117 117),Z1761,Z1761⟩,⟨Z2613,(R Z6400 u55 55),Z2613,Z2613⟩,⟨Z3708,Z7104,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3995 u76 76) u93 93),(R (R Z7355 u28 28) u99 99),(R u65 Z32 65)⟩,⟨Z1038,(R (R (R Z4907 u20 20) u84 84) u93 93),Z1038,Z1038⟩,⟨(R u7 Z1984 7),(R (R Z5569 u93 93) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),Z6739,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z294,Z4210,(R Z7659 u55 55),Z294⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5054 u120 120),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2180,(R Z5748 u117 117),Z2180,Z2180⟩,⟨Z3319,(R Z6855 u55 55),Z3319,Z3319⟩⟩,⟨⟨Z453,Z4470,(R Z7842 u55 55),Z453⟩,⟨(R u16 Z1620 16),(R (R Z5149 u20 20) u84 84),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u107 Z2434 107),Z6060,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3524,Z6983,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4748 u76 76) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1828,(R Z5418 u93 93),Z1828,Z1828⟩,⟨(R Z2664 u99 99),Z6472,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3762,Z7150,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4092,Z7513,(R u65 Z65 65)⟩,⟨Z1086,Z4935,Z1086,Z1086⟩,⟨Z2041,(R Z5614 u120 120),Z2041,Z2041⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6766,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4320,Z7725,(R u71 Z319 71)⟩,⟨Z1378,(R (R Z5090 u20 20) u84 84),Z1378,Z1378⟩,⟨(R u108 Z2285 108),(R Z5819 u117 117),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3353,Z6876,Z3353,Z3353⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z4530,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨(R u1 Z1674 1),(R (R (R Z5175 u20 20) u84 84) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2504 u80 80),Z6149,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3594,(R Z7009 u99 99),Z3594,Z3594⟩⟩,⟨⟨(R u16 Z779 16),(R (R Z4770 u76 76) u93 93),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1879,(R Z5451 u120 120),Z1879,Z1879⟩,⟨Z2700,(R Z6548 u28 28),Z2700,Z2700⟩,⟨Z3823,(R Z7208 u99 99),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R (R Z4140 u20 20) u84 84),(R Z7566 u55 55),(R (R Z165 u3 3) u20 20)⟩,⟨(R Z1127 u94 94),Z4981,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2077 u120 120),Z5661,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6811 u99 99),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4372 u93 93),(R (R (R Z7753 u28 28) u55 55) u99 99),(R u7 Z341 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5109 u20 20) u84 84) u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2345,(R Z5866 u120 120),Z2345,Z2345⟩,⟨Z3412,Z6898,Z3412,Z3412⟩⟩,⟨⟨Z618,Z4624,Z618,Z618⟩,⟨Z1740,(R Z5222 u93 93),Z1740,Z1740⟩,⟨Z2585,Z6252,Z2585,Z2585⟩,⟨Z3642,Z7055,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4819 u76 76) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,(R Z5506 u120 120),Z1928,Z1928⟩,⟨Z2772,(R Z6632 u99 99),Z2772,Z2772⟩,⟨Z3864,(R Z7252 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3915,Z7308,(R u65 Z20 65)⟩,⟨(R (R Z940 u3 3) u20 20),(R Z4877 u76 76),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1965,(R Z5544 u93 93),Z1965,Z1965⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6722,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z268,(R (R Z4182 u20 20) u84 84),(R Z7622 u55 55),Z268⟩,⟨Z1235,Z5029,Z1235,Z1235⟩,⟨Z2141,(R Z5728 u117 117),Z2141,Z2141⟩,⟨(R u126 Z3207 126),(R Z6840 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4443,Z7815,(R u65 Z415 65)⟩,⟨(R u63 Z1566 63),(R (R Z5133 u20 20) u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2391 126),Z6009,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3472,(R Z6931 u55 55),Z3472,Z3472⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4714 u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1771,Z5275,Z1771,Z1771⟩,⟨(R Z2634 u55 55),Z6416,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3715,(R Z7128 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4026 u76 76),Z7364,(R u1 Z36 1)⟩,⟨Z1049,(R (R Z4911 u20 20) u84 84),Z1049,Z1049⟩,⟨(R u7 Z1995 7),(R (R (R Z5581 u93 93) u117 117) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),Z6743,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z298,Z4224,(R Z7695 u28 28),Z298⟩,⟨Z1341,(R (R Z5061 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z5764 u117 117),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3323,Z6860,Z3323,Z3323⟩⟩,⟨⟨(R Z466 u26 26),Z4484,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1641,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1641,Z1641⟩,⟨Z2454,Z6080,Z2454,Z2454⟩,⟨Z3545,(R Z6992 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1837,(R Z5423 u93 93),Z1837,Z1837⟩,⟨Z2668,(R Z6492 u55 55),Z2668,Z2668⟩,⟨Z3778,Z7160,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4116,(R Z7526 u28 28),(R u65 Z69 65)⟩,⟨Z1101,Z4961,Z1101,Z1101⟩,⟨Z2049,(R Z5629 u120 120),Z2049,Z2049⟩,⟨(R u57 Z3022 57),Z6774,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4340,(R Z7736 u28 28),(R u71 Z326 71)⟩,⟨Z1386,(R (R Z5095 u20 20) u84 84),Z1386,Z1386⟩,⟨Z2302,(R Z5829 u120 120),Z2302,Z2302⟩,⟨Z3372,Z6884,Z3372,Z3372⟩⟩,⟨⟨(R u107 Z538 107),(R Z4543 u120 120),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u65 Z1695 65),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),Z6188,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3610,(R Z7026 u55 55),Z3610,Z3610⟩⟩,⟨⟨(R u16 Z784 16),(R Z4778 u76 76),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1898,Z5467,Z1898,Z1898⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6568 u28 28) u55 55),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3829,Z7219,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4146 u20 20) u84 84),(R Z7588 u28 28),(R Z190 u84 84)⟩,⟨(R u7 Z1137 7),(R Z4987 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2081 u120 120),Z5691,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u108 Z3114 108),(R Z6817 u55 55),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4392 u93 93),(R Z7761 u28 28),(R u71 Z361 71)⟩,⟨(R Z1469 u61 61),(R (R (R Z5113 u20 20) u84 84) u93 93),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u62 Z2354 62),Z5934,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3422,Z6903,Z3422,Z3422⟩⟩,⟨⟨Z625,Z4644,Z625,Z625⟩,⟨Z1746,(R (R Z5231 u93 93) u117 117),Z1746,Z1746⟩,⟨Z2590,Z6272,Z2590,Z2590⟩,⟨Z3649,(R Z7061 u99 99),Z3649,Z3649⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z4826 u76 76),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1937,(R Z5513 u93 93),Z1937,Z1937⟩,⟨(R u62 Z2781 62),(R (R Z6652 u55 55) u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3874,Z7260,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,Z7269,(R u1 Z5 1)⟩,⟨Z897,(R Z4838 u76 76),Z897,Z897⟩,⟨Z1951,(R Z5519 u93 93),Z1951,Z1951⟩,⟨(R u62 Z2790 62),Z6681,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4162 u20 20) u84 84),(R Z7594 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1191,Z5002,Z1191,Z1191⟩,⟨(R Z2105 u43 43),Z5700,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u62 Z3189 62),Z6826,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4408 u93 93) u117 117),(R Z7777 u99 99),(R u71 Z370 71)⟩,⟨(R u62 Z1504 62),(R (R Z5120 u20 20) u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2364 62),Z5964,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3430,Z6911,Z3430,Z3430⟩⟩,⟨⟨(R Z649 u93 93),Z4666,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1754,Z5239,Z1754,Z1754⟩,⟨Z2602,Z6352,Z2602,Z2602⟩,⟨Z3671,Z7086,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3974 u76 76),(R Z7333 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z4887 u76 76),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1972,(R Z5549 u93 93),Z1972,Z1972⟩,⟨(R Z2904 u64 64),Z6729,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z287,(R Z4198 u93 93),Z7641,Z287⟩,⟨(R u121 Z1276 121),(R Z5038 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2162 u44 44),Z5736,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z6847 u28 28) u55 55),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4455 u117 117),(R (R Z7822 u55 55) u99 99),(R u65 Z427 65)⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R Z5140 u20 20) u84 84),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u63 Z2404 63),Z6029,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3500,Z6969,Z3500,Z3500⟩⟩,⟨⟨Z705,(R (R Z4737 u76 76) u93 93),Z705,Z705⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z5299 u117 117),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2646,Z6440,Z2646,Z2646⟩,⟨Z3750,(R Z7138 u99 99),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4051 u20 20) u84 84),(R Z7378 u99 99),(R u1 Z41 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z4917 u20 20) u84 84) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u71 Z2019 71),Z5601,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2960 121),(R Z6754 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4240 u117 117),Z7700,(R u7 Z308 7)⟩,⟨Z1369,(R (R Z5067 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z5771 u120 120),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3333,(R Z6866 u99 99),Z3333,Z3333⟩⟩,⟨⟨(R u90 Z485 90),(R Z4499 u117 117),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5167 u20 20) u84 84),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u108 Z2481 108),Z6108,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3572,(R Z6999 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1860,Z5432,Z1860,Z1860⟩,⟨Z2677,Z6512,Z2677,Z2677⟩,⟨Z3795,(R Z7178 u28 28),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4131 u20 20) u84 84),(R Z7539 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R Z4971 u93 93),Z1114,Z1114⟩,⟨Z2057,(R Z5640 u120 120),Z2057,Z2057⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6801,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z334,(R Z4355 u117 117),(R Z7743 u28 28),Z334⟩,⟨Z1391,(R (R Z5100 u20 20) u84 84),Z1391,Z1391⟩,⟨(R Z2319 u61 61),(R Z5850 u120 120),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3380,Z6890,Z3380,Z3380⟩⟩,⟨⟨(R u16 Z557 16),Z4566,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1723,(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),Z1723,Z1723⟩,⟨(R u121 Z2548 121),Z6212,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3617,(R Z7043 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z840 65),(R Z4800 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1920 u117 117),(R Z5485 u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2726,Z6584,Z2726,Z2726⟩,⟨Z3854,Z7240,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3883,(R Z7276 u99 99),(R u1 Z13 1)⟩,⟨Z909,(R Z4852 u76 76),Z909,Z909⟩,⟨Z1955,(R Z5532 u93 93),Z1955,Z1955⟩,⟨(R u126 Z2818 126),(R Z6712 u55 55),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4171 u20 20) u84 84),(R Z7598 u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1207 u20 20),(R Z5009 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2119 121),Z5709,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3193 62),Z6831,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4414 u93 93),Z7794,(R u1 Z392 1)⟩,⟨(R u62 Z1516 62),(R (R (R Z5124 u20 20) u84 84) u120 120),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2377 126),Z5984,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3446,Z6920,Z3446,Z3446⟩⟩,⟨⟨(R u16 Z653 16),(R Z4683 u120 120),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1758,Z5245,Z1758,Z1758⟩,⟨(R Z2610 u122 122),Z6380,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3691,Z7098,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z3980 u20 20) u76 76) u84 84),Z7341,(R u65 Z29 65)⟩,⟨Z1023,(R (R Z4901 u76 76) u120 120),Z1023,Z1023⟩,⟨Z1976,(R (R Z5562 u93 93) u117 117),Z1976,Z1976⟩,⟨(R u57 Z2940 57),Z6735,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z291,Z4203,(R Z7650 u28 28),Z291⟩,⟨(R u90 Z1322 90),(R Z5047 u117 117),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2173 108),(R Z5743 u117 117),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6851,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z436,(R Z4460 u120 120),(R (R Z7832 u55 55) u99 99),Z436⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z5144 u20 20) u84 84) u117 117),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R Z2423 u43 43),Z6048,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3506,Z6979,Z3506,Z3506⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4743 u76 76),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1822,(R (R Z5307 u117 117) u120 120),Z1822,Z1822⟩,⟨Z2661,Z6460,Z2661,Z2661⟩,⟨Z3757,(R Z7145 u99 99),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4068 u93 93),Z7492,(R u65 Z62 65)⟩,⟨Z1079,(R Z4923 u93 93),Z1079,Z1079⟩,⟨Z2035,Z5610,Z2035,Z2035⟩,⟨(R (R u121 Z2964 121) u122 122),Z6759,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z316 7),Z4248,Z7707,(R u7 Z316 7)⟩,⟨Z1375,(R (R Z5071 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u108 (R u107 Z2276 107) 108),(R (R Z5783 u117 117) u120 120),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3341,Z6871,Z3341,Z3341⟩⟩,⟨⟨Z496,Z4516,Z496,Z496⟩,⟨(R u1 Z1666 1),(R (R Z5172 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2488,Z6136,Z2488,Z2488⟩,⟨Z3589,Z7004,Z3589,Z3589⟩⟩,⟨⟨(R u16 Z775 16),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨(R u108 Z1864 108),(R Z5439 u117 117),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2690 u20 20),(R Z6533 u28 28),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3806,Z7203,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R (R Z4136 u20 20) u84 84) u93 93),(R Z7549 u99 99),(R (R Z162 u3 3) u20 20)⟩,⟨(R Z1123 u94 94),(R Z4977 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2069,Z5657,Z2069,Z2069⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6808 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4364,(R (R Z7749 u28 28) u99 99),(R u7 Z338 7)⟩,⟨(R u90 Z1424 90),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2339,(R Z5858 u117 117),Z2339,Z2339⟩,⟨Z3386,(R Z6894 u99 99),Z3386,Z3386⟩⟩,⟨⟨Z609,Z4582,Z609,Z609⟩,⟨Z1734,Z5209,Z1734,Z1734⟩,⟨Z2581,Z6244,Z2581,Z2581⟩,⟨Z3633,Z7048,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4814 u76 76) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,(R Z5495 u117 117),Z1924,Z1924⟩,⟨(R (R Z2741 u55 55) u61 61),(R Z6604 u99 99),(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩,⟨Z3861,(R Z7248 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3895 u76 76),Z7285,(R u1 Z17 1)⟩,⟨Z932,(R (R Z4865 u76 76) u120 120),Z932,Z932⟩,⟨Z1961,(R (R Z5539 u93 93) u120 120),Z1961,Z1961⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6719,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨Z247,(R (R (R Z4176 u20 20) u84 84) u117 117),Z7610,Z247⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5017 u117 117),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u121 Z2126 121),(R Z5714 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3198 126),Z6837,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4428,(R Z7801 u99 99),(R u1 Z402 1)⟩,⟨Z1555,(R (R Z5130 u20 20) u84 84),Z1555,Z1555⟩,⟨(R u126 Z2386 126),Z6000,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3469,(R Z6925 u99 99),Z3469,Z3469⟩⟩,⟨⟨Z677,(R (R Z4710 u117 117) u120 120),Z677,Z677⟩,⟨Z1762,(R Z5265 u120 120),Z1762,Z1762⟩,⟨Z2623,Z6404,Z2623,Z2623⟩,⟨Z3710,Z7107,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4010 u76 76),(R Z7356 u28 28),(R u65 Z33 65)⟩,⟨Z1041,(R (R Z4908 u20 20) u84 84),Z1041,Z1041⟩,⟨(R u7 Z1986 7),(R Z5570 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),Z6740,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z295,Z4212,(R Z7688 u28 28),Z295⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5058 u20 20) u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2187 u122 122),(R Z5750 u120 120),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3320,(R Z6856 u99 99),Z3320,Z3320⟩⟩,⟨⟨(R Z461 u26 26),Z4471,Z7846,(R Z461 u26 26)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5150 u20 20) u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u107 Z2438 107),(R Z6064 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3527,Z6987,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z722 7),(R Z4749 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1830,(R Z5419 u93 93),Z1830,Z1830⟩,⟨(R Z2665 u99 99),Z6476,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3763,(R Z7153 u99 99),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4100,Z7520,(R u65 Z66 65)⟩,⟨Z1087,(R Z4952 u93 93),Z1087,Z1087⟩,⟨Z2042,Z5615,Z2042,Z2042⟩,⟨Z3018,(R Z6769 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z320 71),Z4328,(R Z7732 u55 55),(R u71 Z320 71)⟩,⟨Z1379,(R (R Z5091 u20 20) u84 84),Z1379,Z1379⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z5820 u120 120),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3355,(R Z6877 u55 55),Z3355,Z3355⟩⟩,⟨⟨(R (R Z518 u3 3) u43 43),(R Z4539 u117 117),(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨(R u1 Z1675 1),(R (R Z5176 u20 20) u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2507,Z6152,Z2507,Z2507⟩,⟨Z3595,(R Z7020 u99 99),Z3595,Z3595⟩⟩,⟨⟨(R u16 Z780 16),(R Z4771 u76 76),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1885,Z5454,Z1885,Z1885⟩,⟨Z2706,(R Z6549 u28 28),Z2706,Z2706⟩,⟨Z3826,Z7210,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),(R (R Z4142 u20 20) u84 84),(R Z7568 u28 28),(R (R Z166 u3 3) u20 20)⟩,⟨(R Z1128 u94 94),Z4983,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2078,(R Z5684 u120 120),Z2078,Z2078⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6813,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4376 u93 93),(R Z7754 u28 28),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1449,(R (R (R Z5110 u20 20) u84 84) u93 93),Z1449,Z1449⟩,⟨Z2346,(R (R Z5869 u117 117) u120 120),Z2346,Z2346⟩,⟨Z3413,Z6899,Z3413,Z3413⟩⟩,⟨⟨Z620,Z4630,Z620,Z620⟩,⟨Z1741,(R Z5224 u93 93),Z1741,Z1741⟩,⟨Z2586,(R Z6256 u28 28),Z2586,Z2586⟩,⟨Z3644,Z7056,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4820 u76 76) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1929,(R Z5509 u93 93),Z1929,Z1929⟩,⟨(R u62 Z2774 62),(R Z6636 u99 99),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3866,(R Z7255 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3947,(R Z7322 u28 28),(R u65 Z21 65)⟩,⟨(R (R Z941 u3 3) u20 20),(R (R Z4880 u76 76) u120 120),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1966,(R Z5545 u93 93),Z1966,Z1966⟩,⟨Z2897,Z6723,Z2897,Z2897⟩⟩,⟨⟨Z269,(R (R Z4183 u20 20) u84 84),Z7625,Z269⟩,⟨(R u57 Z1248 57),Z5030,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2157 u44 44),(R Z5729 u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z6841 u28 28) u99 99),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4448,(R Z7817 u55 55),(R u65 Z418 65)⟩,⟨(R u63 Z1568 63),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u126 Z2393 126),Z6012,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3488,Z6950,Z3488,Z3488⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4716 u117 117),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z5289 u120 120),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨(R Z2635 u55 55),Z6420,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3733,(R (R Z7130 u28 28) u99 99),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4036 u76 76) u117 117),Z7367,(R u1 Z37 1)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z4913 u20 20) u84 84),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u71 Z2007 71),(R (R Z5582 u93 93) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2956 121),Z6745,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4227,(R (R Z7696 u28 28) u55 55),(R u7 Z302 7)⟩,⟨Z1358,(R (R Z5062 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5765 u120 120),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3324,Z6861,Z3324,Z3324⟩⟩,⟨⟨(R u90 Z472 90),Z4487,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1650,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1650,Z1650⟩,⟨Z2456,Z6084,Z2456,Z2456⟩,⟨Z3546,(R Z6993 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u108 Z1855 108),(R Z5426 u93 93),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2669,(R Z6493 u28 28),Z2669,Z2669⟩,⟨Z3780,Z7164,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4122 u20 20) u84 84),Z7531,(R u65 Z70 65)⟩,⟨Z1103,(R Z4966 u93 93),Z1103,Z1103⟩,⟨Z2052,Z5632,Z2052,Z2052⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6777,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z327 71),Z4343,(R Z7739 u28 28),(R u71 Z327 71)⟩,⟨Z1387,(R (R Z5096 u20 20) u84 84),Z1387,Z1387⟩,⟨Z2306,(R (R Z5832 u117 117) u120 120),Z2306,Z2306⟩,⟨Z3373,Z6885,Z3373,Z3373⟩⟩,⟨⟨(R Z540 u76 76),Z4548,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1703 65),(R (R Z5181 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),Z6192,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3611,Z7029,Z3611,Z3611⟩⟩,⟨⟨Z811,(R (R Z4780 u76 76) u117 117),Z811,Z811⟩,⟨Z1899,(R Z5469 u117 117),Z1899,Z1899⟩,⟨(R Z2716 u84 84),Z6572,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3830,(R Z7220 u99 99),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4148 u20 20) u84 84),(R Z7589 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R Z4988 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2082 u120 120),Z5693,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u108 Z3116 108),Z6818,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4400 u93 93),(R (R Z7768 u28 28) u55 55),(R u71 Z363 71)⟩,⟨(R Z1470 u61 61),(R (R Z5115 u20 20) u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u62 Z2356 62),(R Z5950 u55 55),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3424,Z6905,Z3424,Z3424⟩⟩,⟨⟨Z629,Z4654,Z629,Z629⟩,⟨Z1749,(R (R Z5232 u93 93) u120 120),Z1749,Z1749⟩,⟨Z2593,Z6276,Z2593,Z2593⟩,⟨Z3651,Z7063,Z3651,Z3651⟩⟩,⟨⟨(R Z887 u20 20),(R Z4830 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1945,(R Z5514 u93 93),Z1945,Z1945⟩,⟨(R u62 Z2783 62),Z6656,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3875,Z7263,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,Z7270,(R u1 Z6 1)⟩,⟨(R u90 Z899 90),(R Z4841 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1952,(R Z5524 u93 93),Z1952,Z1952⟩,⟨(R u62 Z2792 62),Z6684,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4166 u20 20) u84 84),(R Z7595 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1197,Z5005,Z1197,Z1197⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5702 u117 117) u120 120),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 Z3190 62),Z6827,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4410 u93 93) u120 120),(R Z7780 u99 99),(R Z386 u80 80)⟩,⟨(R u62 Z1509 62),(R (R Z5121 u20 20) u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2365 62),Z5968,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3441,Z6912,Z3441,Z3441⟩⟩,⟨⟨(R Z650 u93 93),Z4668,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1755,Z5240,Z1755,Z1755⟩,⟨Z2605,Z6356,Z2605,Z2605⟩,⟨Z3675,Z7090,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3976 u76 76),Z7334,(R u65 Z26 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z4890 u76 76) u117 117),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1973,(R Z5559 u93 93),Z1973,Z1973⟩,⟨(R u57 Z2933 57),Z6731,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z288,(R Z4199 u93 93),(R (R Z7645 u28 28) u99 99),Z288⟩,⟨(R u121 Z1277 121),(R Z5039 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2164 108),(R Z5739 u117 117),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3302 126),Z6848,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4456 u117 117),(R Z7825 u99 99),(R u65 Z428 65)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5141 u20 20) u84 84),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u63 Z2409 63),Z6032,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3501,(R Z6972 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z4738 u76 76),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1818,(R Z5300 u120 120),Z1818,Z1818⟩,⟨Z2652,(R Z6448 u55 55),Z2652,Z2652⟩,⟨Z3752,Z7139,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4052 u20 20) u84 84),(R Z7381 u99 99),(R u1 Z42 1)⟩,⟨Z1076,(R (R (R Z4918 u20 20) u84 84) u120 120),Z1076,Z1076⟩,⟨(R u71 Z2023 71),(R Z5605 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),Z6755,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4243 u120 120),Z7702,(R u7 Z310 7)⟩,⟨Z1370,(R (R Z5068 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5772,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3335,(R Z6867 u99 99),Z3335,Z3335⟩⟩,⟨⟨(R u90 Z486 90),(R Z4500 u117 117),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R (R Z5168 u20 20) u84 84) u117 117),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2482,Z6116,Z2482,Z2482⟩,⟨Z3574,Z7001,Z3574,Z3574⟩⟩,⟨⟨(R u16 Z770 16),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨(R u108 Z1861 108),Z5433,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2678,Z6516,Z2678,Z2678⟩,⟨Z3801,Z7180,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4132 u20 20) u84 84),Z7541,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,(R Z4973 u93 93),Z1115,Z1115⟩,⟨Z2058,Z5641,Z2058,Z2058⟩,⟨(R u121 Z3048 121),Z6803,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4356 u117 117),(R Z7745 u28 28),(R u7 Z335 7)⟩,⟨Z1392,(R (R (R Z5102 u20 20) u84 84) u93 93),Z1392,Z1392⟩,⟨(R Z2320 u61 61),(R Z5854 u120 120),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3382,(R Z6891 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z599,(R Z4574 u117 117),Z599,Z599⟩,⟨Z1724,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1724,Z1724⟩,⟨(R Z2556 u117 117),Z6216,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3619,Z7044,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z843 65),(R Z4801 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1921 u117 117),Z5488,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2729,Z6592,Z2729,Z2729⟩,⟨Z3858,(R Z7241 u99 99),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3884,Z7278,(R u1 Z14 1)⟩,⟨(R u90 Z910 90),(R (R Z4855 u76 76) u117 117),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1956,(R Z5535 u93 93),Z1956,Z1956⟩,⟨(R (R Z2821 u117 117) u120 120),Z6713,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4172 u20 20) u84 84),Z7600,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1222,Z5010,Z1222,Z1222⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5710,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6832 u99 99),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4416 u93 93),(R Z7796 u55 55),(R u1 Z395 1)⟩,⟨(R u62 Z1520 62),(R (R Z5125 u20 20) u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2380 126),Z5988,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3447,(R Z6922 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u16 Z654 16),(R Z4684 u120 120),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1759,(R Z5254 u117 117),Z1759,Z1759⟩,⟨(R Z2611 u122 122),Z6384,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3696,(R Z7100 u99 99),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3983 u76 76),(R Z7346 u99 99),(R u65 Z30 65)⟩,⟨Z1027,(R (R Z4904 u20 20) u84 84),Z1027,Z1027⟩,⟨Z1977,(R (R Z5563 u93 93) u120 120),Z1977,Z1977⟩,⟨(R u57 Z2941 57),Z6737,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z292,Z4204,(R (R Z7651 u28 28) u55 55),Z292⟩,⟨(R u90 Z1328 90),(R Z5048 u120 120),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 Z2175 108),(R Z5744 u120 120),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3317,Z6853,Z3317,Z3317⟩⟩,⟨⟨Z440,Z4462,Z7834,Z440⟩,⟨Z1606,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1606,Z1606⟩,⟨(R u107 Z2428 107),Z6052,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3517,Z6980,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z716 7),(R Z4745 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1824,(R Z5308 u117 117),Z1824,Z1824⟩,⟨(R Z2662 u99 99),Z6464,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3759,Z7147,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4072,Z7503,(R u65 Z63 65)⟩,⟨Z1081,Z4924,Z1081,Z1081⟩,⟨Z2036,Z5612,Z2036,Z2036⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6761,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4315 u93 93),Z7710,(R u7 (R Z317 u3 3) 7)⟩,⟨Z1376,(R (R (R Z5088 u20 20) u84 84) u93 93),Z1376,Z1376⟩,⟨(R u108 Z2279 108),(R Z5786 u120 120),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3351,Z6872,Z3351,Z3351⟩⟩,⟨⟨Z499,Z4524,Z499,Z499⟩,⟨(R u1 Z1668 1),(R (R Z5173 u20 20) u84 84),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u108 Z2491 108),(R Z6144 u99 99),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3591,Z7006,Z3591,Z3591⟩⟩,⟨⟨(R u16 Z776 16),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R u16 Z776 16),(R u16 Z776 16)⟩,⟨(R Z1867 u99 99),(R Z5440 u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2694,(R Z6536 u28 28),Z2694,Z2694⟩,⟨Z3808,Z7204,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z4138 u20 20) u84 84),Z7558,(R Z163 u3 3)⟩,⟨(R Z1124 u94 94),Z4979,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2071,(R Z5659 u117 117),Z2071,Z2071⟩,⟨Z3071,Z6809,Z3071,Z3071⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4370 u93 93),(R (R Z7751 u28 28) u99 99),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1427,(R (R (R Z5107 u20 20) u84 84) u93 93),Z1427,Z1427⟩,⟨Z2342,(R Z5860 u120 120),Z2342,Z2342⟩,⟨Z3388,Z6895,Z3388,Z3388⟩⟩,⟨⟨Z612,Z4584,Z612,Z612⟩,⟨Z1735,Z5212,Z1735,Z1735⟩,⟨Z2582,Z6245,Z2582,Z2582⟩,⟨Z3635,Z7050,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4815 u76 76) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,(R Z5496 u120 120),Z1925,Z1925⟩,⟨(R (R Z2743 u55 55) u61 61),Z6612,(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩,⟨Z3862,(R Z7249 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3899,(R Z7286 u55 55),(R (R u1 Z18 1) u3 3)⟩,⟨Z935,(R Z4866 u76 76),Z935,Z935⟩,⟨Z1962,(R Z5540 u93 93),Z1962,Z1962⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6720,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z265,(R (R (R Z4178 u20 20) u84 84) u120 120),(R Z7613 u99 99),Z265⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5018 u120 120),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u121 Z2128 121),Z5715,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3201 126),(R Z6838 u55 55),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4439,Z7809,(R u1 Z404 1)⟩,⟨(R u63 Z1557 63),(R (R Z5131 u20 20) u84 84),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u126 Z2388 126),(R Z6004 u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3470,Z6926,Z3470,Z3470⟩⟩,⟨⟨Z683,(R (R Z4711 u117 117) u120 120),Z683,Z683⟩,⟨Z1763,Z5272,Z1763,Z1763⟩,⟨Z2629,Z6408,Z2629,Z2629⟩,⟨Z3712,Z7119,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4018 u76 76),(R Z7357 u28 28),(R u65 Z34 65)⟩,⟨Z1044,(R (R Z4909 u20 20) u84 84),Z1044,Z1044⟩,⟨(R u7 Z1990 7),(R (R Z5573 u93 93) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6741 u99 99),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z296,Z4216,(R (R Z7690 u28 28) u99 99),Z296⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R Z5059 u20 20) u84 84) u93 93),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5761,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3321,Z6857,Z3321,Z3321⟩⟩,⟨⟨Z462,Z4472,(R Z7848 u55 55),Z462⟩,⟨Z1637,(R (R Z5151 u20 20) u84 84),Z1637,Z1637⟩,⟨(R u107 Z2440 107),Z6068,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3528,Z6990,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1831,(R Z5420 u93 93),Z1831,Z1831⟩,⟨Z2666,Z6484,Z2666,Z2666⟩,⟨Z3775,(R Z7156 u99 99),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4108 u117 117),(R Z7522 u28 28),(R u65 Z67 65)⟩,⟨Z1088,Z4953,Z1088,Z1088⟩,⟨Z2044,Z5625,Z2044,Z2044⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6770,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z322 71),Z4332,(R Z7733 u28 28),(R u71 Z322 71)⟩,⟨Z1381,(R (R Z5092 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2295,Z5821,Z2295,Z2295⟩,⟨Z3357,Z6881,Z3357,Z3357⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R Z4540 u117 117),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R u65 Z1692 65),(R (R Z5178 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),(R Z6168 u55 55),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,Z7022,Z3596,Z3596⟩⟩,⟨⟨(R u16 Z782 16),(R Z4773 u76 76),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1888,Z5457,Z1888,Z1888⟩,⟨(R Z2713 u120 120),(R Z6552 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3827,Z7213,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4143 u20 20) u84 84),(R Z7578 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),Z4984,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2079 u120 120),Z5685,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3102,Z6815,Z3102,Z3102⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4379 u93 93),(R Z7757 u28 28),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1458,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),Z1458,Z1458⟩,⟨Z2348,Z5874,Z2348,Z2348⟩,⟨Z3415,(R Z6900 u55 55),Z3415,Z3415⟩⟩,⟨⟨Z621,(R Z4636 u117 117),Z621,Z621⟩,⟨Z1743,(R Z5225 u93 93),Z1743,Z1743⟩,⟨Z2587,Z6260,Z2587,Z2587⟩,⟨Z3645,Z7059,Z3645,Z3645⟩⟩,⟨⟨Z859,(R (R (R Z4822 u76 76) u93 93) u117 117),Z859,Z859⟩,⟨Z1931,(R Z5510 u93 93),Z1931,Z1931⟩,⟨(R u62 Z2777 62),(R Z6644 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3868,Z7257,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3959 u117 117),(R Z7325 u99 99),(R u65 Z22 65)⟩,⟨(R (R Z942 u3 3) u20 20),(R Z4883 u76 76),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z1968,(R Z5546 u93 93),Z1968,Z1968⟩,⟨(R (R Z2899 u55 55) u64 64),(R Z6724 u99 99),(R (R Z2899 u55 55) u64 64),(R (R Z2899 u55 55) u64 64)⟩⟩,⟨⟨Z270,(R (R Z4184 u20 20) u84 84),(R Z7626 u55 55),Z270⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5032 u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2159 u44 44),Z5730,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3230 63),(R Z6843 u28 28),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4450,(R Z7818 u99 99),(R u65 Z421 65)⟩,⟨(R u63 Z1571 63),(R (R (R Z5135 u20 20) u84 84) u120 120),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u126 Z2394 126),Z6020,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3489,Z6957,Z3489,Z3489⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4722 u120 120),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1788 u3 3),Z5292,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2640,(R Z6424 u99 99),Z2640,Z2640⟩,⟨Z3735,(R Z7132 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4038 u76 76) u120 120),(R Z7370 u99 99),(R u1 Z38 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z4914 u20 20) u84 84),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u71 Z2012 71),(R (R Z5584 u93 93) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2957 121),Z6746,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4228,Z7697,(R u7 Z304 7)⟩,⟨Z1361,(R (R Z5063 u20 20) u84 84),Z1361,Z1361⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5766,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3326,(R Z6862 u55 55),Z3326,Z3326⟩⟩,⟨⟨(R u90 Z476 90),Z4488,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5155 u20 20) u84 84),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u16 Z2458 16),Z6092,(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3547,(R (R Z6994 u28 28) u99 99),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1857,(R (R Z5427 u93 93) u117 117),Z1857,Z1857⟩,⟨Z2671,Z6497,Z2671,Z2671⟩,⟨Z3782,Z7165,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4123 u20 20) u84 84),(R Z7532 u99 99),(R u65 Z71 65)⟩,⟨Z1105,(R Z4967 u93 93),Z1105,Z1105⟩,⟨Z2053,(R Z5634 u117 117),Z2053,Z2053⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6794,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4344,(R (R Z7740 u28 28) u55 55),(R u71 Z329 71)⟩,⟨Z1388,(R (R Z5097 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2310,(R Z5839 u117 117),Z2310,Z2310⟩,⟨Z3375,Z6887,Z3375,Z3375⟩⟩,⟨⟨(R u16 Z547 16),Z4558,(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u65 Z1704 65),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),(R Z6196 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,(R Z7030 u55 55),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4781 u76 76) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1902,(R Z5470 u120 120),Z1902,Z1902⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6576 u99 99),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3831,Z7222,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4150 u20 20) u84 84),(R (R Z7590 u28 28) u99 99),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),Z4989,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,(R Z5695 u120 120),Z2083,Z2083⟩,⟨(R u108 Z3117 108),Z6820,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4402 u93 93),(R Z7769 u99 99),(R u71 Z364 71)⟩,⟨(R Z1471 u61 61),(R (R Z5116 u20 20) u84 84),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u62 Z2358 62),Z5956,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3425,Z6906,Z3425,Z3425⟩⟩,⟨⟨Z632,(R Z4659 u117 117),Z632,Z632⟩,⟨Z1750,(R Z5233 u93 93),Z1750,Z1750⟩,⟨Z2596,Z6284,Z2596,Z2596⟩,⟨Z3661,Z7065,Z3661,Z3661⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z4832 u76 76),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1948,(R Z5515 u93 93),Z1948,Z1948⟩,⟨(R u62 Z2786 62),Z6664,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3876,(R Z7265 u99 99),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3881,(R Z7273 u99 99),(R u1 Z7 1)⟩,⟨(R u90 Z907 90),(R Z4842 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1953,(R (R Z5529 u93 93) u120 120),Z1953,Z1953⟩,⟨(R u126 Z2815 126),(R Z6688 u55 55),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4168 u20 20) u84 84),(R (R Z7596 u28 28) u55 55),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1203 u20 20),Z5006,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2115 121),(R Z5703 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z3191 62),(R Z6828 u55 55),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z387,(R (R Z4411 u93 93) u120 120),(R (R Z7781 u55 55) u99 99),Z387⟩,⟨(R u62 Z1510 62),(R (R Z5122 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2367 62),Z5976,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3443,Z6915,Z3443,Z3443⟩⟩,⟨⟨(R Z651 u93 93),(R Z4679 u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1756,(R Z5243 u117 117),Z1756,Z1756⟩,⟨(R Z2607 u122 122),Z6360,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3677,Z7092,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z3978 u20 20) u76 76) u84 84),Z7338,(R u65 Z27 65)⟩,⟨(R Z967 u84 84),(R (R Z4891 u76 76) u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1974,(R Z5560 u93 93),Z1974,Z1974⟩,⟨(R u57 Z2935 57),Z6732,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z289,(R Z4200 u93 93),(R Z7646 u28 28),Z289⟩,⟨(R u90 Z1316 90),Z5040,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 Z2166 108),(R Z5740 u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3303 126),(R Z6849 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4458 u120 120),(R (R Z7826 u55 55) u99 99),(R u65 Z430 65)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5142 u20 20) u84 84),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u63 Z2415 63),Z6036,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3503,Z6973,Z3503,Z3503⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4739 u76 76),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1819,(R Z5303 u117 117),Z1819,Z1819⟩,⟨Z2657,Z6452,Z2657,Z2657⟩,⟨Z3754,Z7140,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4056,Z7390,(R u1 Z44 1)⟩,⟨Z1077,(R (R Z4919 u20 20) u84 84),Z1077,Z1077⟩,⟨(R Z2024 u99 99),Z5606,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2962 121),Z6756,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4244 u120 120),Z7703,(R u7 Z314 7)⟩,⟨Z1372,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z5775 u117 117),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3337,(R (R Z6868 u55 55) u99 99),Z3337,Z3337⟩⟩,⟨⟨(R Z488 u76 76),(R Z4504 u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1659,(R (R (R Z5169 u20 20) u84 84) u120 120),Z1659,Z1659⟩,⟨(R u108 Z2485 108),Z6120,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3575,(R Z7002 u99 99),Z3575,Z3575⟩⟩,⟨⟨(R u16 Z771 16),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R u108 Z1862 108),Z5435,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2680,Z6524,Z2680,Z2680⟩,⟨Z3803,(R Z7181 u99 99),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4134 u20 20) u84 84) u93 93),Z7544,Z141⟩,⟨Z1118,(R (R Z4975 u93 93) u117 117),Z1118,Z1118⟩,⟨Z2061,(R (R Z5647 u117 117) u120 120),Z2061,Z2061⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6804,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4359 u120 120),(R Z7746 u28 28),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1393,(R (R (R Z5103 u20 20) u84 84) u93 93),Z1393,Z1393⟩,⟨Z2325,Z5855,Z2325,Z2325⟩,⟨Z3384,Z6892,Z3384,Z3384⟩⟩,⟨⟨Z605,(R Z4576 u117 117),Z605,Z605⟩,⟨Z1726,(R (R (R Z5190 u20 20) u84 84) u120 120),Z1726,Z1726⟩,⟨Z2560,Z6224,Z2560,Z2560⟩,⟨Z3620,Z7045,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4810 u76 76) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1922 u117 117),(R Z5491 u120 120),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2738,Z6596,Z2738,Z2738⟩,⟨Z3859,Z7243,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,Z7281,(R u1 Z15 1)⟩,⟨(R Z913 u84 84),(R (R Z4856 u76 76) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1957,(R Z5537 u93 93),Z1957,Z1957⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6715,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4174 u20 20) u84 84) u117 117),Z7603,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5014,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5711,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3195 126),Z6834,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4426,(R Z7798 u99 99),(R u1 Z398 1)⟩,⟨Z1553,(R (R Z5127 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u126 Z2382 126),(R Z5992 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3449,Z6923,Z3449,Z3449⟩⟩,⟨⟨Z657,Z4688,Z657,Z657⟩,⟨Z1760,(R Z5255 u120 120),Z1760,Z1760⟩,⟨(R Z2612 u122 122),Z6392,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3706,Z7102,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3984 u76 76),Z7351,(R u65 Z31 65)⟩,⟨Z1032,(R (R Z4906 u20 20) u84 84),Z1032,Z1032⟩,⟨(R u7 Z1981 7),(R Z5566 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),(R Z6738 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z293,Z4208,Z7657,Z293⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5051 u117 117) u120 120),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u108 Z2177 108),(R (R Z5747 u117 117) u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3318,Z6854,Z3318,Z3318⟩⟩,⟨⟨Z444,Z4464,Z7835,Z444⟩,⟨(R u16 Z1614 16),(R (R Z5146 u20 20) u84 84),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u107 Z2432 107),Z6056,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3519,(R Z6981 u55 55),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4747 u76 76) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1825,(R Z5310 u120 120),Z1825,Z1825⟩,⟨(R Z2663 u99 99),(R Z6468 u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3760,Z7149,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4076,Z7510,(R u65 Z64 65)⟩,⟨Z1082,Z4930,Z1082,Z1082⟩,⟨Z2038,(R Z5613 u117 117),Z2038,Z2038⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6762,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4319,(R Z7713 u99 99),(R u71 Z318 71)⟩,⟨Z1377,(R (R Z5089 u20 20) u84 84),Z1377,Z1377⟩,⟨(R u108 Z2280 108),Z5817,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3352,Z6875,Z3352,Z3352⟩⟩,⟨⟨(R Z514 u3 3),Z4528,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u1 Z1672 1),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2497 108),Z6148,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3593,Z7007,Z3593,Z3593⟩⟩,⟨⟨(R u16 Z777 16),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1871,Z5441,Z1871,Z1871⟩,⟨Z2695,(R (R Z6544 u28 28) u99 99),Z2695,Z2695⟩,⟨Z3809,Z7206,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z4139 u20 20) u84 84),Z7559,(R (R Z164 u3 3) u20 20)⟩,⟨(R Z1126 u94 94),Z4980,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2074,(R Z5660 u120 120),Z2074,Z2074⟩,⟨(R (R Z3092 u44 44) u64 64),Z6810,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4371 u93 93),(R (R Z7752 u28 28) u99 99),(R u7 Z340 7)⟩,⟨(R u90 Z1433 90),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2344,(R (R Z5863 u117 117) u120 120),Z2344,Z2344⟩,⟨Z3390,Z6896,Z3390,Z3390⟩⟩,⟨⟨Z615,Z4623,Z615,Z615⟩,⟨Z1739,Z5215,Z1739,Z1739⟩,⟨Z2584,Z6248,Z2584,Z2584⟩,⟨Z3641,Z7051,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4818 u76 76) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1926,(R (R Z5503 u117 117) u120 120),Z1926,Z1926⟩,⟨(R Z2744 u61 61),(R Z6628 u55 55),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3863,(R (R Z7250 u28 28) u99 99),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3903 u20 20) u84 84),(R Z7292 u55 55),(R u65 Z19 65)⟩,⟨(R (R Z938 u3 3) u20 20),(R Z4876 u76 76),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1963,(R Z5543 u93 93),Z1963,Z1963⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6721 u28 28),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z267,(R (R (R Z4180 u20 20) u84 84) u120 120),(R Z7616 u99 99),Z267⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z5019,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2136,Z5725,Z2136,Z2136⟩,⟨(R u126 Z3202 126),(R Z6839 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4440,Z7810,(R u1 Z405 1)⟩,⟨(R u63 Z1560 63),(R (R Z5132 u20 20) u84 84),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u126 Z2390 126),Z6008,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3471,Z6927,Z3471,Z3471⟩⟩,⟨⟨Z696,(R (R Z4712 u117 117) u120 120),Z696,Z696⟩,⟨Z1764,(R Z5274 u120 120),Z1764,Z1764⟩,⟨Z2633,(R Z6412 u28 28),Z2633,Z2633⟩,⟨Z3713,Z7123,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z35,(R Z4022 u76 76),(R Z7360 u28 28),Z35⟩,⟨Z1046,(R (R Z4910 u20 20) u84 84),Z1046,Z1046⟩,⟨(R u7 Z1992 7),(R Z5575 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),Z6742,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z297,Z4223,(R Z7692 u28 28),Z297⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5060 u20 20) u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5762,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3322,Z6858,Z3322,Z3322⟩⟩,⟨⟨(R Z464 u26 26),Z4476,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1639,(R (R Z5152 u20 20) u84 84),Z1639,Z1639⟩,⟨(R Z2451 u127 127),(R Z6076 u99 99),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3531,(R Z6991 u55 55),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1834,(R Z5421 u93 93),Z1834,Z1834⟩,⟨Z2667,Z6488,Z2667,Z2667⟩,⟨Z3776,Z7158,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4110 u120 120),(R (R Z7524 u28 28) u99 99),(R u65 Z68 65)⟩,⟨Z1100,Z4955,Z1100,Z1100⟩,⟨Z2047,Z5626,Z2047,Z2047⟩,⟨(R u57 Z3020 57),(R Z6772 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4339,(R (R Z7734 u28 28) u99 99),(R u71 Z324 71)⟩,⟨Z1384,(R (R Z5094 u20 20) u84 84),Z1384,Z1384⟩,⟨Z2297,(R Z5825 u120 120),Z2297,Z2297⟩,⟨Z3359,(R Z6883 u55 55),Z3359,Z3359⟩⟩,⟨⟨(R u107 Z535 107),(R Z4542 u120 120),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1694 65),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),Z6172,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3609,Z7024,Z3609,Z3609⟩⟩,⟨⟨(R u16 Z783 16),(R Z4777 u76 76),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1893,Z5466,Z1893,Z1893⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6560 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3828,(R Z7217 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4144 u20 20) u84 84),Z7579,(R Z189 u76 76)⟩,⟨(R u7 Z1135 7),Z4985,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2080 u120 120),(R Z5690 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3104,Z6816,Z3104,Z3104⟩⟩,⟨⟨(R u7 Z344 7),(R Z4380 u93 93),(R Z7760 u28 28),(R u7 Z344 7)⟩,⟨Z1461,(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120),Z1461,Z1461⟩,⟨(R u62 Z2351 62),(R Z5926 u99 99),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3417,Z6901,Z3417,Z3417⟩⟩,⟨⟨Z623,Z4642,Z623,Z623⟩,⟨Z1744,(R Z5228 u93 93),Z1744,Z1744⟩,⟨Z2589,(R Z6268 u99 99),Z2589,Z2589⟩,⟨Z3647,Z7060,Z3647,Z3647⟩⟩,⟨⟨Z864,(R (R (R Z4823 u76 76) u93 93) u120 120),Z864,Z864⟩,⟨Z1936,(R Z5511 u93 93),Z1936,Z1936⟩,⟨(R u62 Z2780 62),(R Z6648 u99 99),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3873,(R Z7258 u99 99),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3963 u120 120),Z7330,(R u65 Z23 65)⟩,⟨(R Z943 u3 3),(R (R Z4885 u76 76) u117 117),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1969,(R (R Z5547 u93 93) u117 117),Z1969,Z1969⟩,⟨(R (R Z2900 u55 55) u64 64),Z6726,(R (R Z2900 u55 55) u64 64),(R (R Z2900 u55 55) u64 64)⟩⟩,⟨⟨Z271,Z4195,(R Z7632 u55 55),Z271⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5033 u120 120),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2160 u44 44),Z5732,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R Z6845 u28 28),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4452,(R Z7820 u99 99),(R u65 Z422 65)⟩,⟨Z1574,(R (R Z5136 u20 20) u84 84),Z1574,Z1574⟩,⟨Z2396,Z6024,Z2396,Z2396⟩,⟨Z3491,(R Z6961 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4733 u20 20) u76 76) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z5295 u120 120),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨Z2643,Z6428,Z2643,Z2643⟩,⟨Z3738,(R Z7135 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4042 u76 76),Z7375,(R u1 Z39 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z4915 u20 20) u84 84),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u71 Z2013 71),Z5596,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2958 121),(R Z6747 u55 55),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4234,(R Z7698 u99 99),(R u7 Z305 7)⟩,⟨(R Z1363 u28 28),(R (R Z5065 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z5768,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3327,(R Z6863 u99 99),Z3327,Z3327⟩⟩,⟨⟨(R u90 Z483 90),Z4490,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1654 u94 94),(R (R Z5165 u20 20) u84 84),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u16 Z2463 16),(R Z6100 u55 55),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3548,(R Z6995 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u108 Z1858 108),(R Z5429 u93 93),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2672,Z6500,Z2672,Z2672⟩,⟨Z3784,Z7170,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4124 u20 20) u84 84),Z7534,Z87⟩,⟨Z1106,(R Z4968 u93 93),Z1106,Z1106⟩,⟨Z2054,(R Z5635 u120 120),Z2054,Z2054⟩,⟨(R u57 Z3033 57),Z6795,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4350,(R (R Z7741 u28 28) u99 99),(R u71 Z331 71)⟩,⟨Z1389,(R (R (R Z5098 u20 20) u84 84) u117 117),Z1389,Z1389⟩,⟨(R Z2316 u61 61),Z5841,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3376,Z6888,Z3376,Z3376⟩⟩,⟨⟨Z548,Z4560,Z548,Z548⟩,⟨(R Z1706 u99 99),(R (R (R Z5184 u20 20) u84 84) u120 120),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2542 121),Z6200,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3615,(R Z7036 u55 55),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z817 1),(R Z4782 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1908,Z5471,Z1908,Z1908⟩,⟨(R (R Z2718 u84 84) u120 120),Z6577,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3833,Z7227,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4158 u20 20) u84 84),(R Z7591 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),Z4994,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),Z5696,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3119 u122 122),Z6821,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4404 u93 93),Z7771,(R u71 Z366 71)⟩,⟨(R Z1472 u61 61),(R (R Z5117 u20 20) u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 Z2360 62),Z5957,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3427,Z6908,Z3427,Z3427⟩⟩,⟨⟨(R Z646 u93 93),(R Z4660 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1752,Z5236,Z1752,Z1752⟩,⟨Z2598,Z6288,Z2598,Z2598⟩,⟨Z3663,Z7083,Z3663,Z3663⟩⟩,⟨⟨(R (R Z890 u20 20) u26 26),(R (R Z4834 u76 76) u117 117),(R (R Z890 u20 20) u26 26),(R (R Z890 u20 20) u26 26)⟩,⟨Z1949,(R (R Z5517 u93 93) u117 117),Z1949,Z1949⟩,⟨(R u62 Z2787 62),(R Z6672 u55 55),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3877,Z7266,Z3877,Z3877⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38332 ok38332)
