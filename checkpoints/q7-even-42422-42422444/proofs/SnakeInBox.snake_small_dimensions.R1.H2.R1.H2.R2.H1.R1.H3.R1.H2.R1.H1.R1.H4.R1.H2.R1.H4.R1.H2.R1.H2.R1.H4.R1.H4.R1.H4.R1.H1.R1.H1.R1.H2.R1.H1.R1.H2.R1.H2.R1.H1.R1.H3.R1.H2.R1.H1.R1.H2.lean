import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s22620 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150422830154240180278) (lf 155653) (lf 155653)) (node (lf 135802102669479) (lf 1130512368456482842) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321755) (lf 7453277329477995986980) (lf 6510321755) (lf 6510321755)) (lf 3391803)) (node (node (lf 1237139) (lf 1008918473160097856) (lf 1237139) (lf 1237139)) (node (lf 55530505150469) (lf 792710503452475400) (lf 55530505150469) (lf 55530505150469)) (node (lf 130307766132901) (lf 8781695110963702595632) (lf 130307766132901) (lf 130307766132901)) (lf 3375481)) (node (node (lf 6375596055) (lf 8412670172889455689804) (lf 6375596055) (lf 6375596055)) (node (lf 1044949476249747652) (lf 1044939574134423560) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 15906480301) (lf 954848888547180572)) (node (node (lf 102815948431523) (lf 125351439925338) (lf 102815948431523) (lf 102815948431523)) (node (lf 116562394103954) (lf 101165136855062) (lf 116562394103954) (lf 116562394103954)) (lf 761917) (lf 954857684640202796))) (node (node (node (lf 4630618117) (lf 8412670160794827784246) (lf 4630618117) (lf 4630618117)) (node (lf 11584834534455804051482) (lf 1130517866820010022) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14832738461) (lf 828755801064947750) (lf 14832738461) (lf 14832738461)) (lf 3195211)) (node (node (lf 5838921751) (lf 123151745499200) (lf 5838921751) (lf 5838921751)) (node (lf 125907840311429) (lf 936836688792256520) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407277777095) (lf 130854232637534) (lf 131407277777095) (lf 131407277777095)) (lf 3359103)) (node (node (lf 3422904355) (lf 9150593979034708475980) (lf 3422904355) (lf 3422904355)) (node (lf 1679437) (lf 6051207673089068548108) (lf 1679437) (lf 1679437)) (lf 2023603) (lf 109961632350236)) (node (node (lf 130304007577741) (lf 136354877866086) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832804037) (lf 7453223284083444187168) (lf 14832804037) (lf 14832804037)) (lf 210014103650366) (lf 918828888023990316))) (node (node (node (lf 221195) (lf 102260621705274) (lf 221195) (lf 221195)) (node (lf 4362592311) (lf 1130517867491098672) (lf 4362592311) (lf 4362592311)) (node (lf 141302345441489) (lf 7969849215037097885734) (lf 141302345441489) (lf 141302345441489)) (lf 3391835)) (node (node (lf 50031738724379) (lf 8265060189303468556360) (lf 50031738724379) (lf 50031738724379)) (node (lf 15436677319) (lf 792724797103849480) (lf 15436677319) (lf 15436677319)) (node (lf 8121032807) (lf 8560181070686570725444) (lf 8121032807) (lf 8121032807)) (lf 774704902110019612)) (node (node (lf 11611185285) (lf 1026937269984641108) (lf 11611185285) (lf 11611185285)) (node (lf 8707854109071898132676) (lf 8560054939110678544396) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 974951) (lf 1008892084881145884)) (node (node (lf 1450033) (lf 138001863180296) (lf 1450033) (lf 1450033)) (node (lf 6510288983) (lf 882806692772347936) (lf 6510288983) (lf 6510288983)) (lf 3244301) (lf 1026915279752052780))) (node (node (node (lf 647185) (lf 12482986042) (lf 647185) (lf 647185)) (node (lf 6644392003) (lf 1130534361507938372) (lf 6644392003) (lf 6644392003)) (node (lf 15369789635) (lf 855785096081817648) (lf 15369789635) (lf 15369789635)) (lf 3506533)) (node (node (lf 51129505521677) (lf 1117002666804428872) (lf 51129505521677) (lf 51129505521677)) (node (lf 57730333745221) (lf 936845484885409800) (lf 57730333745221) (lf 57730333745221)) (node (lf 61030211084387) (lf 8781695132953935151192) (lf 61030211084387) (lf 61030211084387)) (lf 819740900128636956)) (node (node (lf 3288653833) (lf 136353669906516) (lf 3288653833) (lf 3288653833)) (node (lf 53331750395977) (lf 6272631657866327261206) (lf 53331750395977) (lf 53331750395977)) (lf 136905775456473) (lf 136349911810076)) (node (node (lf 1515699) (lf 1130534357749841932) (lf 1515699) (lf 1515699)) (node (lf 136904298930389) (lf 1071944679627145248) (lf 136904298930389) (lf 136904298930389)) (lf 3293467) (lf 1026915280154820652)))) (node (node (node (node (lf 548899) (lf 100061330014262) (lf 548899) (lf 548899)) (node (lf 9076653869361651925158) (lf 1130494776672829472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321749) (lf 855785095276511268) (lf 6510321749) (lf 6510321749)) (lf 3408193)) (node (node (lf 10403111059) (lf 116554273030208) (lf 10403111059) (lf 10403111059)) (node (lf 112713432342723) (lf 747680004065902600) (lf 112713432342723) (lf 112713432342723)) (node (lf 1044961022799544484) (lf 972881985465417790) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3473785)) (node (node (lf 6509830175) (lf 112156226535500) (lf 6509830175) (lf 6509830175)) (node (lf 1663051) (lf 1044942872669356040) (lf 1663051) (lf 1663051)) (lf 7449960527) (lf 1026906483658850332)) (node (node (lf 26941055131685) (lf 868442) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726248130400632900) (lf 855766398881218582) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2056413) (lf 1026915279751872556))) (node (node (node (lf 13221601413) (lf 12214517814) (lf 13221601413) (lf 13221601413)) (node (lf 1126004372998013082) (lf 1130507971483648042) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6376087639) (lf 7453277330577507614758) (lf 6376087639) (lf 6376087639)) (lf 3342675)) (node (node (lf 12215050386) (lf 136347495645248) (lf 12215050386) (lf 12215050386)) (node (lf 8412634141899923931268) (lf 747687700647411720) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726941383) (lf 8560172060188781084734) (lf 135805726941383) (lf 135805726941383)) (lf 3473791)) (node (node (lf 12013838499) (lf 126457528238156) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 6272586616372495335436) (lf 44535388872717) (lf 44535388872717)) (lf 1859795) (lf 112160655638556)) (node (node (lf 1062944631225090188) (lf 16845283422) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106488855) (lf 6494001599448057430048) (lf 48934106488855) (lf 48934106488855)) (lf 3187075) (lf 112161729380396))) (node (node (node (lf 42334217805837) (lf 102261695447098) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819316918) (lf 1130534360165761072) (lf 12819316918) (lf 12819316918)) (node (lf 1013430876934635680) (lf 1044926379995152422) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3178845)) (node (node (lf 85232590957989897477251082) (lf 954873077937373256) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 48933166964805) (lf 936839987327189000) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258185) (lf 8560262135479863541828) (lf 7047258185) (lf 7047258185)) (lf 774704903586414620)) (node (node (lf 1026915284114751620) (lf 1117009263874228308) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854109071898083468) (lf 7231979437793722482700) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7986667575) (lf 1116978477548650524)) (node (node (lf 1450156) (lf 138003205521416) (lf 1450156) (lf 1450156)) (node (lf 53332287332425) (lf 101165807943712) (lf 53332287332425) (lf 53332287332425)) (lf 3211535) (lf 1116987273641639980))) (node (node (node (lf 2214731789) (lf 126456320278586) (lf 2214731789) (lf 2214731789)) (node (lf 15235326147) (lf 138002266046538) (lf 15235326147) (lf 15235326147)) (node (lf 1035953273856082082) (lf 1044936280431722544) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3359083)) (node (node (lf 88521223397517) (lf 1008916274808094792) (lf 88521223397517) (lf 88521223397517)) (node (lf 48933703852041) (lf 104465953177608) (lf 48933703852041) (lf 48933703852041)) (lf 13355938164705535475786) (lf 7379535384781250838556)) (node (node (lf 7046832165) (lf 136347495645270) (lf 7046832165) (lf 7046832165)) (node (lf 123159329734856) (lf 828753600967917590) (lf 123159329734856) (lf 123159329734856)) (lf 141303956185273) (lf 837764092986343468)) (node (node (lf 1499191) (lf 1130496975025029142) (lf 1499191) (lf 1499191)) (node (lf 136354476007636) (lf 7453232293481722200100) (lf 136354476007636) (lf 136354476007636)) (lf 3457321) (lf 11543593004)))) (node (node (node (node (lf 1597573) (lf 1035927976698970166) (lf 1597573) (lf 1597573)) (node (lf 9076653868811560468630) (lf 1130534359360454692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820701) (lf 8560145024297365651492) (lf 6241820701) (lf 6241820701)) (lf 3178821)) (node (node (lf 1286291) (lf 14227767360) (lf 1286291) (lf 1286291)) (node (lf 125907840311491) (lf 972859988789870600) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616135) (lf 936856486981271620) (lf 61029942616135) (lf 61029942616135)) (lf 3219847)) (node (node (lf 4362346513) (lf 1008918473160212556) (lf 4362346513) (lf 4362346513)) (node (lf 99740291179273090748661770) (lf 1044946171204288520) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 974931) (lf 1116978477548437532)) (node (node (lf 90673421238059478307651620) (lf 15033253984) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12544308438262711230532) (lf 1071939182069006358) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 140754267504860) (lf 1116987273641459756))) (node (node (node (lf 73735) (lf 125356540198966) (lf 73735) (lf 73735)) (node (lf 4094124061) (lf 1130517867088445482) (lf 4094124061) (lf 4094124061)) (node (lf 53332689952801) (lf 882806693175001126) (lf 53332689952801) (lf 53332689952801)) (lf 3473749)) (node (node (lf 5972959255) (lf 15033172032) (lf 5972959255) (lf 5972959255)) (node (lf 1630279) (lf 855774093314916360) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 972881979425620030) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 918820090991050763)) (node (node (lf 12013887651) (lf 116554273046612) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082829) (lf 8560009903114404757516) (lf 114912724082829) (lf 114912724082829)) (lf 991349) (lf 954848890023739420)) (node (node (lf 1564849) (lf 137999044263944) (lf 1564849) (lf 1564849)) (node (lf 103367511405016791359471638) (lf 6494019613846566944800) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326211) (lf 8265096202707324796972))) (node (node (node (lf 112710479093893) (lf 918836584605384762) (lf 112710479093893) (lf 112710479093893)) (node (lf 1441187619047604256) (lf 138004682702958) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9445746396616225063072) (lf 8560081977201117233194) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3408225)) (node (node (lf 12483526811) (lf 8486457146985404858440) (lf 12483526811) (lf 12483526811)) (node (lf 57729796874311) (lf 1071947978161569800) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835915977) (lf 8560226107782356140102) (lf 136904835915977) (lf 136904835915977)) (lf 8486276978811053899804)) (node (node (lf 12282290339) (lf 9150593983432754987092) (lf 12282290339) (lf 12282290339)) (node (lf 7449747535) (lf 5903651740395191353366) (lf 7449747535) (lf 7449747535)) (lf 2039929) (lf 123155772080156)) (node (node (lf 1532083) (lf 1130493675819008012) (lf 1532083) (lf 1532083)) (node (lf 5973385289) (lf 8560145022098342395936) (lf 5973385289) (lf 5973385289)) (lf 3326223) (lf 94565114265644))) (node (node (node (lf 5435957257) (lf 954873077803057216) (lf 5435957257) (lf 5435957257)) (node (lf 14161633475) (lf 1130534362313244752) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280644) (lf 8781505959779352690736) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3285391)) (node (node (lf 990879889489084556) (lf 125357748158536) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 128106595147973) (lf 118759604551688) (lf 128106595147973) (lf 128106595147973)) (lf 7315742821) (lf 837755298638151708)) (node (node (lf 1400875) (lf 15301640278) (lf 1400875) (lf 1400875)) (node (lf 15034097864) (lf 7010555464011580047382) (lf 15034097864) (lf 15034097864)) (lf 1153058410315186360) (lf 8264979109117012951084)) (node (node (lf 11437512784544503578646) (lf 1130491477735243802) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51133398278171) (lf 8560036937906308562980) (lf 51133398278171) (lf 51133398278171)) (lf 3391789) (lf 7527109351664846848054)))) (node (node (node (node (lf 106663500726404) (lf 109963377180726) (lf 106663500726404) (lf 106663500726404)) (node (lf 33539064422427) (lf 1130507971215212582) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101305037) (lf 8560262117887677497380) (lf 15101305037) (lf 15101305037)) (lf 3211591)) (node (node (lf 1745029) (lf 125351037157440) (lf 1745029) (lf 1745029)) (node (lf 125908377215173) (lf 765699900402040840) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214782563847118798886) (lf 972886383511928902) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3441021)) (node (node (lf 15033704604) (lf 1117004865827717196) (lf 15033704604) (lf 15033704604)) (node (lf 13691871426) (lf 1044953867785797640) (lf 13691871426) (lf 13691871426)) (lf 13651122103079349665842) (lf 900805693421453340)) (node (node (lf 97318390292621) (lf 15301689444) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832804051) (lf 855768597904474138) (lf 14832804051) (lf 14832804051)) (lf 7449862207) (lf 8265042159511796252716))) (node (node (node (lf 73733) (lf 900822184887844922) (lf 73733) (lf 73733)) (node (lf 1564735) (lf 1130507971886301232) (lf 1564735) (lf 1564735)) (node (lf 12986944727638820388896) (lf 972878685722574886) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3424599)) (node (node (lf 153937533648904) (lf 136347495776320) (lf 153937533648904) (lf 153937533648904)) (node (lf 127007083520195) (lf 972867685371379720) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500755045) (lf 1071961172301561918) (lf 66527500755045) (lf 66527500755045)) (lf 136347495432203)) (node (node (lf 6778363941) (lf 116555346788436) (lf 6778363941) (lf 6778363941)) (node (lf 130306155323589) (lf 828753600296828940) (lf 130306155323589) (lf 130306155323589)) (lf 991351) (lf 1026906483659030556)) (node (node (lf 1958059) (lf 138000118136840) (lf 1958059) (lf 1958059)) (node (lf 66526426882133) (lf 7969786161343779700768) (lf 66526426882133) (lf 66526426882133)) (lf 3547567) (lf 116559775957036))) (node (node (node (lf 112160656171140) (lf 1008908577555529786) (lf 112160656171140) (lf 112160656171140)) (node (lf 5033730115) (lf 1130517868430622782) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 8560145027595900534826) (lf 7181492323) (lf 7181492323)) (lf 3539297)) (node (node (lf 18143888236557) (lf 109957203279944) (lf 18143888236557) (lf 18143888236557)) (node (lf 57729259986953) (lf 855780690384781320) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108541542600) (lf 1071967769371328586) (lf 128108541542600) (lf 128108541542600)) (lf 6863008536317934354460)) (node (node (lf 126456052375714) (lf 126458065109076) (lf 126456052375714) (lf 126456052375714)) (node (lf 6375989319) (lf 828750302432985110) (lf 6375989319) (lf 6375989319)) (lf 1693419988130267224) (lf 1035913683316555804)) (node (node (lf 12282388643) (lf 1130500272888872972) (lf 12282388643) (lf 12282388643)) (node (lf 8120967257) (lf 8560199065293870940192) (lf 8120967257) (lf 8120967257)) (lf 3522841) (lf 8486511174787770613804))) (node (node (node (lf 1204243) (lf 109958276907072) (lf 1204243) (lf 1204243)) (node (lf 46734412161093) (lf 138004682096734) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474425541) (lf 7969885249331675054128) (lf 128108474425541) (lf 128108474425541)) (lf 3391859)) (node (node (lf 2080595991) (lf 1117002666804592712) (lf 2080595991) (lf 2080595991)) (node (lf 128107132035269) (lf 882809985133166600) (lf 128107132035269) (lf 128107132035269)) (lf 7315693613) (lf 102265050841116)) (node (node (lf 10994736873683535806474) (lf 16643981398) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6107619411) (lf 8560081966206000955414) (lf 6107619411) (lf 6107619411)) (lf 2056379) (lf 102266124582956)) (node (node (lf 105015777091751) (lf 1130500273828397082) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287955625000986) (lf 8560054952304818077732) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3408183) (lf 8412553067204515938358))))) (node (node (node (node (node (lf 286725) (lf 900819985864589366) (lf 286725) (lf 286725)) (node (lf 135802102669463) (lf 1130514567479771162) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241869909) (lf 7969786163542802956324) (lf 6241869909) (lf 6241869909)) (lf 3277119)) (node (node (lf 1269907) (lf 13690830912) (lf 1269907) (lf 1269907)) (node (lf 97926090784102505085681668) (lf 972854491231649800) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108474179749) (lf 882809992917844030) (lf 128108474179749) (lf 128108474179749)) (lf 3408249)) (node (node (lf 6375858207) (lf 954875278302806092) (lf 6375858207) (lf 6375858207)) (node (lf 1044953874296258756) (lf 891820483057057800) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 130307430383788) (lf 85767678853148)) (node (node (lf 12550758563) (lf 15301640282) (lf 12550758563) (lf 12550758563)) (node (lf 1744981) (lf 1044936278686892054) (lf 1744981) (lf 1744981)) (lf 1711431637323710524) (lf 94563771875372))) (node (node (node (lf 4630814725) (lf 116560447045686) (lf 4630814725) (lf 4630814725)) (node (lf 11584834534455803985946) (lf 137999850127398) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 53332690034775) (lf 7010528451209908797478) (lf 53332690034775) (lf 53332690034775)) (lf 3244363)) (node (node (lf 84023517546408279781031942) (lf 125351037190208) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125908377182341) (lf 972865486348091400) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805324288199) (lf 7305793463174249873470) (lf 135805324288199) (lf 135805324288199)) (lf 3383707)) (node (node (lf 6644129827) (lf 1026932872340865100) (lf 6644129827) (lf 6644129827)) (node (lf 44535388921925) (lf 6272568601973985820684) (lf 44535388921925) (lf 44535388921925)) (lf 2056419) (lf 918820091662532636)) (node (node (lf 792728653582860428) (lf 16643981418) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990910679573217476) (lf 7969732118148251156512) (lf 990910679573217476) (lf 990910679573217476)) (lf 17249018081) (lf 8265060173910305767468))) (node (node (node (lf 352267) (lf 1008908577555349562) (lf 352267) (lf 352267)) (node (lf 4228341815) (lf 96764875751472) (lf 4228341815) (lf 4228341815)) (node (lf 123709622460577) (lf 8560226090190170095654) (lf 123709622460577) (lf 123709622460577)) (lf 3440987)) (node (node (lf 50031738740763) (lf 8412634141893413404744) (lf 50031738740763) (lf 50031738740763)) (node (lf 15436669122) (lf 101166210138120) (lf 15436669122) (lf 15436669122)) (node (lf 7047274569) (lf 8560199085085080240196) (lf 7047274569) (lf 7047274569)) (lf 7379472334386467536924)) (node (node (lf 15369347237) (lf 1035944469373599828) (lf 15369347237) (lf 15369347237)) (node (lf 8117504253868195217548) (lf 7010555458514021908492) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 974935) (lf 1026906483659063324)) (node (node (lf 4362477613) (lf 138001997414408) (lf 4362477613) (lf 4362477613)) (node (lf 66526426882121) (lf 891813892027105312) (lf 66526426882121) (lf 66526426882121)) (lf 3260685) (lf 1035922479141011500))) (node (node (node (lf 647179) (lf 8412724206189379584058) (lf 647179) (lf 647179)) (node (lf 13356277955) (lf 1130517868967493702) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 882806693846089776) (lf 15369789603) (lf 15369789603)) (lf 3539301)) (node (node (lf 10478164998020239958042) (lf 1008916274136957000) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 48933166948361) (lf 972874282441244680) (lf 48933166948361) (lf 48933166948361)) (lf 59930564976683) (lf 8412535038512355262492)) (node (node (lf 7046832167) (lf 123151745499222) (lf 7046832167) (lf 7046832167)) (node (lf 101553310987325458780586000) (lf 6493992586751244533782) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 136905775456441) (lf 6863008545114027376684)) (node (node (lf 1466533) (lf 1130488178931875862) (lf 1466533) (lf 1466533)) (node (lf 136903762026697) (lf 6494001601647080685604) (lf 136903762026697) (lf 136903762026697)) (lf 3391773) (lf 125355869110316)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100061598449718) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9076653869361651925142) (lf 1130534359092019232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321741) (lf 7231979450987862016036) (lf 6510321741) (lf 6510321741)) (lf 3440961)) (node (node (lf 12013723795) (lf 1008922871206674496) (lf 12013723795) (lf 12013723795)) (node (lf 117111478853827) (lf 792716001010696200) (lf 117111478853827) (lf 117111478853827)) (node (lf 1062975421309026468) (lf 104465953439806) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3506553)) (node (node (lf 4362346525) (lf 1008918473160179788) (lf 4362346525) (lf 4362346525)) (node (lf 58829979623499) (lf 936857579513495560) (lf 58829979623499) (lf 58829979623499)) (lf 1648378493627318350) (lf 1035913683047809052)) (node (node (lf 26941055131661) (lf 136347495776346) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544308438262711230546) (lf 8560172038198548529174) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 2105581) (lf 1035922479140831276))) (node (node (node (lf 1351813) (lf 1026920777310224438) (lf 1351813) (lf 1351813)) (node (lf 1126002723126591642) (lf 1130511270018580522) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6376087631) (lf 7969786164642314584102) (lf 6376087631) (lf 6376087631)) (lf 3375445)) (node (node (lf 1491095) (lf 1026943867054456896) (lf 1491095) (lf 1491095)) (node (lf 8412670170696942895236) (lf 765702099425329160) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266394310) (lf 7969885257028256448574) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506559)) (node (node (lf 15235063971) (lf 13691076684) (lf 15235063971) (lf 15235063971)) (node (lf 51132458639373) (lf 7453178237092054122508) (lf 51132458639373) (lf 51132458639373)) (lf 1859763) (lf 9150503880653881835548)) (node (node (lf 1062946280693858444) (lf 138004682154094) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232641372183) (lf 828753601639006240) (lf 52232641372183) (lf 52232641372183)) (lf 3219847) (lf 9150503889449974857772))) (node (node (node (lf 80999653353768227677749252) (lf 12482773050) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35738356260897) (lf 104465953628222) (lf 35738356260897) (lf 35738356260897)) (node (lf 1153045214430691488) (lf 8781695105466144456742) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3195229)) (node (node (lf 85232590957989897410068490) (lf 954873078205808712) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 57729259987013) (lf 972868784883023880) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032777) (lf 8781695121958818873412) (lf 8121032777) (lf 8121032777)) (lf 774704903854850076)) (node (node (lf 1368103) (lf 8486511196778003169364) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 7969849200743446724620) (lf 5436465227) (lf 5436465227)) (lf 16712130791) (lf 8412724189696705167388)) (node (node (lf 1466419) (lf 16845094920) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 1044936279357980704) (lf 66526963769429) (lf 66526963769429)) (lf 3244303) (lf 1008900880974168108))) (node (node (node (lf 3288473613) (lf 12483117114) (lf 3288473613) (lf 3288473613)) (node (lf 13624729795) (lf 1130534361910591562) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 1071957878195994672) (lf 1876069) (lf 1876069)) (lf 3391851)) (node (node (lf 10537361549) (lf 123158724870216) (lf 10537361549) (lf 10537361549)) (node (lf 57729796874249) (lf 107764488110088) (lf 57729796874249) (lf 57729796874249)) (lf 13355938164705535475754) (lf 7527109337371195686940)) (node (node (lf 7046733833) (lf 1026943867054456918) (lf 7046733833) (lf 7046733833)) (node (lf 123159329734856) (lf 7969741119849947774998) (lf 123159329734856) (lf 123159329734856)) (lf 141303956054201) (lf 7527109346167288709164)) (node (node (lf 34638307581975) (lf 1130500273559961622) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354006204616) (lf 7674593222366639472676) (lf 136354006204616) (lf 136354006204616)) (lf 3522857) (lf 1116987273641803820)))) (node (node (node (node (lf 1335443) (lf 100062672191542) (lf 1335443) (lf 1335443)) (node (lf 16711622839) (lf 1130496976098770982) (lf 16711622839) (lf 16711622839)) (node (lf 6241755165) (lf 8781505953182282924068) (lf 6241755165) (lf 6241755165)) (lf 3195205)) (node (node (lf 1745043) (lf 1117009263874179136) (lf 1745043) (lf 1745043)) (node (lf 125908377182403) (lf 1044917583901540360) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273252903) (lf 972885284000301124) (lf 57731273252903) (lf 57731273252903)) (lf 3375485)) (node (node (lf 6509830161) (lf 1026932871938129996) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233317385855918090) (lf 972891874627551240) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 974899) (lf 7527172387765978988572)) (node (node (lf 90673421238057828838834188) (lf 1117015860944126048) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510599237843) (lf 6051252716781923729434) (lf 121510599237843) (lf 121510599237843)) (lf 7986864223) (lf 7527172396562072010796))) (node (node (node (lf 188423) (lf 126456051843126) (lf 188423) (lf 188423)) (node (lf 4362575917) (lf 138000118562858) (lf 4362575917) (lf 4362575917)) (node (lf 12986944728738600517712) (lf 891813892429758502) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490133)) (node (node (lf 5972877321) (lf 15301640256) (lf 5972877321) (lf 5972877321)) (node (lf 56630687899719) (lf 891802890870751240) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266164902) (lf 8560262132181328658494) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 10469212171)) (node (node (lf 15235113123) (lf 1008922871206690900) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 7010501415318493364236) (lf 112713566560397) (lf 112713566560397)) (lf 958565) (lf 116558702215196)) (node (node (lf 1958065) (lf 137999446966280) (lf 1958065) (lf 1958065)) (node (lf 1777753) (lf 7231916398394055458848) (lf 1777753) (lf 1777753)) (lf 3350935) (lf 8412670155297269645356))) (node (node (node (lf 112711552835717) (lf 112162668904506) (lf 112711552835717) (lf 112711552835717)) (node (lf 1441187618913386528) (lf 1130511271360757822) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1859683) (lf 7231979454286396899370) (lf 1859683) (lf 1859683)) (lf 3440993)) (node (node (lf 102265051635858) (lf 954873079279550536) (lf 102265051635858) (lf 102265051635858)) (node (lf 44535120453641) (lf 792726996127137800) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835899593) (lf 972886377472131142) (lf 136904835899593) (lf 136904835899593)) (lf 774704904928591900)) (node (node (lf 15503515811) (lf 1026937270387376212) (lf 15503515811) (lf 15503515811)) (node (lf 5302214727) (lf 7010456384819777716246) (lf 5302214727) (lf 5302214727)) (lf 13872496543863466164312) (lf 9150593952646429409308)) (node (node (lf 1466531) (lf 1130494775330652172) (lf 1466531) (lf 1466531)) (node (lf 8120901717) (lf 7969876233336327274528) (lf 8120901717) (lf 8120901717)) (lf 3227927) (lf 11543461932))) (node (node (node (lf 3288604689) (lf 109956934729792) (lf 3288604689) (lf 3288604689)) (node (lf 15235375299) (lf 118755108307032) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304280612) (lf 7305793455477668479024) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309935)) (node (node (lf 2214846491) (lf 9150611991234194735176) (lf 2214846491) (lf 2214846491)) (node (lf 119311039013063) (lf 12348801032) (lf 119311039013063) (lf 119311039013063)) (lf 7315742797) (lf 8264979100320919928860)) (node (node (lf 58827831877675) (lf 15435874390) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 7305703369191469744150) (lf 1728595) (lf 1728595)) (lf 1153058410315055288) (lf 8412553061706957799468)) (node (node (lf 11437512780695877238806) (lf 1130493676758532122) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909840411) (lf 8781397866791225835556) (lf 52232909840411) (lf 52232909840411)) (lf 3457325) (lf 7822257256844736544822)))) (node (node (node (node (lf 872488965) (lf 112162400469046) (lf 872488965) (lf 872488965)) (node (lf 34638576050203) (lf 1130511269750145062) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101304989) (lf 8781623046772594769956) (lf 15101304989) (lf 15101304989)) (lf 3227975)) (node (node (lf 116558702723204) (lf 7114244160) (lf 116558702723204) (lf 116558702723204)) (node (lf 117111478853765) (lf 792721498568917000) (lf 117111478853765) (lf 117111478853765)) (node (lf 108203214755541699262988326) (lf 1044943977549987910) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3473789)) (node (node (lf 1835169) (lf 8412724216084984234060) (lf 1835169) (lf 1835169)) (node (lf 1671371) (lf 1071975465952673800) (lf 1671371) (lf 1671371)) (lf 2056439) (lf 8265042150715703230492)) (node (node (lf 95119232770189) (lf 1117018059967381604) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916741) (lf 6125057710773940551712) (lf 14295916741) (lf 14295916741)) (lf 210014640652382) (lf 900814490588217388))) (node (node (node (lf 139273) (lf 918836583665762362) (lf 139273) (lf 139273)) (node (lf 35738356244535) (lf 1130511270421233712) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709890961617) (lf 101166210596902) (lf 123709890961617) (lf 123709890961617)) (lf 3490135)) (node (node (lf 1261056276323024904) (lf 16643981376) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 13423403202) (lf 90166262005768) (lf 13423403202) (lf 13423403202)) (node (lf 57731273498697) (lf 8781695118660283990078) (lf 57731273498697) (lf 57731273498697)) (lf 15033171979)) (node (node (lf 11611185315) (lf 14227783764) (lf 11611185315) (lf 11611185315)) (node (lf 114912724033677) (lf 7010528436916257636364) (lf 114912724033677) (lf 114912724033677)) (lf 8121147495) (lf 1035913683047989276)) (node (node (lf 1564839) (lf 138000520839176) (lf 1564839) (lf 1564839)) (node (lf 5973401685) (lf 792721501656055840) (lf 5973401685) (lf 5973401685)) (lf 3383707) (lf 9150539918246993887276))) (node (node (node (lf 112161729912964) (lf 12482953274) (lf 112161729912964) (lf 112161729912964)) (node (lf 5570601027) (lf 138001460740158) (lf 5570601027) (lf 5570601027)) (node (lf 6913024067) (lf 8781505956480817807402) (lf 6913024067) (lf 6913024067)) (lf 3391845)) (node (node (lf 33537319477275) (lf 1008916274136924232) (lf 33537319477275) (lf 33537319477275)) (node (lf 48933703852101) (lf 882802288551657480) (lf 48933703852101) (lf 48933703852101)) (node (lf 1117020816129425608) (lf 972891875030270032) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 819740898383806492)) (node (node (lf 3288653861) (lf 9150621005030519259220) (lf 3288653861) (lf 3288653861)) (node (lf 7449731143) (lf 7010483406417541988374) (lf 7449731143) (lf 7449731143)) (lf 141303956300009) (lf 126454307012636)) (node (node (lf 12282388627) (lf 1130507969470382092) (lf 12282388627) (lf 12282388627)) (node (lf 8120901705) (lf 972865486751203360) (lf 8120901705) (lf 8120901705)) (lf 3162395) (lf 1008900881645305900))) (node (node (node (lf 1812127763) (lf 13422362688) (lf 1812127763) (lf 1812127763)) (node (lf 55530505183301) (lf 675616911396012040) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474425509) (lf 891809489551409200) (lf 128108474425509) (lf 128108474425509)) (lf 3424627)) (node (node (lf 4228112411) (lf 136352864600136) (lf 4228112411) (lf 4228112411)) (node (lf 128107668906181) (lf 891817184522125320) (lf 128107668906181) (lf 128107668906181)) (lf 7315497005) (lf 9150422815860589019164)) (node (node (lf 10994736881380184383498) (lf 15033172058) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 102157552558725185994768402) (lf 855785094336987158) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 958573) (lf 9150422824656682041388)) (node (node (lf 105015777091735) (lf 138001058578458) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287955624935450) (lf 828759099465662500) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3424567) (lf 8486340043499488362550))))) (node (node (node (node (node (lf 286739) (lf 918834384642506806) (lf 286739) (lf 286739)) (node (lf 135801968320663) (lf 137999044821018) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241869901) (lf 8560081973902582349860) (lf 6241869901) (lf 6241869901)) (lf 3350935)) (node (node (lf 1466515) (lf 1117004865827602496) (lf 1466515) (lf 1466515)) (node (lf 97926681079912863791333380) (lf 1071933684510195720) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1062977070778040516) (lf 891817192172601406) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3424633)) (node (node (lf 1318945) (lf 116561923440716) (lf 1318945) (lf 1318945)) (node (lf 1044953874766045382) (lf 936856480001851400) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 1957999) (lf 85767947288604)) (node (node (lf 102266125508770) (lf 126450951569498) (lf 102266125508770) (lf 102266125508770)) (node (lf 51132995625029) (lf 7305766419586253045782) (lf 51132995625029) (lf 51132995625029)) (lf 2105595) (lf 94564040310828))) (node (node (node (lf 1155205) (lf 1008906378532274230) (lf 1155205) (lf 1155205)) (node (lf 1126004372998078634) (lf 1130534359494672422) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510338139) (lf 828759099599880230) (lf 6510338139) (lf 6510338139)) (lf 3178833)) (node (node (lf 12215050386) (lf 7114276928) (lf 12215050386) (lf 12215050386)) (node (lf 8412670172896167502018) (lf 87967238717448) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108608413863) (lf 7969876249829001691198) (lf 128108608413863) (lf 128108608413863)) (lf 3408255)) (node (node (lf 11208532131) (lf 125358016593996) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 6493929530858903093260) (lf 44535388921869) (lf 44535388921869)) (lf 2056403) (lf 8412634117704157593628)) (node (node (lf 1062946280693907620) (lf 16845283336) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232775721031) (lf 738678306127511584) (lf 52232775721031) (lf 52232775721031)) (lf 17249009888) (lf 8412634126500250615852))) (node (node (node (lf 614411) (lf 1026922976333267002) (lf 614411) (lf 614411)) (node (lf 11732417495893935570974) (lf 138000521216048) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 141302345375905) (lf 8560262118987189125158) (lf 141302345375905) (lf 141302345375905)) (lf 3473755)) (node (node (lf 85231410240267290920763402) (lf 918844282260521032) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1646665) (lf 891803990382395400) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 7969930296323065118788) (lf 66527500738633) (lf 66527500738633)) (lf 7527046286976412385308)) (node (node (lf 125905692565637) (lf 116555346821204) (lf 125905692565637) (lf 125905692565637)) (node (lf 8707800064226900869260) (lf 7969786150348663422988) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 974903) (lf 85769021243420)) (node (node (lf 3288702993) (lf 138002265882632) (lf 3288702993) (lf 3288702993)) (node (lf 5973401673) (lf 936849888300892192) (lf 5973401673) (lf 5973401673)) (lf 3293453) (lf 94565114232876))) (node (node (node (lf 9961593097067841011718) (lf 123157785346106) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 13624713411) (lf 138001997611078) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 972878686393663536) (lf 15504007363) (lf 15504007363)) (lf 3408231)) (node (node (lf 85837127663781805736280076) (lf 109958277054536) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259970569) (lf 1044931877552914440) (lf 57729259970569) (lf 57729259970569)) (lf 61030076604459) (lf 100066027552796)) (node (node (lf 7046750217) (lf 125351037190230) (lf 7046750217) (lf 7046750217)) (node (lf 12396576851988690042896) (lf 7969732112650693017622) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 136905775325369) (lf 819749694476828716)) (node (node (lf 1515685) (lf 1130491477466808342) (lf 1515685) (lf 1515685)) (node (lf 136904298930377) (lf 828753601907441700) (lf 136904298930377) (lf 136904298930377)) (lf 3490077) (lf 9150611975841031946284)))) (node (node (node (node (lf 1204357) (lf 1008906378532094006) (lf 1204357) (lf 1204357)) (node (lf 9076626847213796245654) (lf 1130496975964553252) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321693) (lf 7969849213937586257956) (lf 6510321693) (lf 6510321693)) (lf 3522881)) (node (node (lf 14161207443) (lf 1026937269984591936) (lf 14161207443) (lf 14161207443)) (node (lf 125907571876035) (lf 101165136265224) (lf 125907571876035) (lf 125907571876035)) (node (lf 1062977070777794724) (lf 1044939579503476798) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3539321)) (node (node (lf 6509830173) (lf 13690912844) (lf 6509830173) (lf 6509830173)) (node (lf 58829979607107) (lf 972886377069330440) (lf 58829979607107) (lf 58829979607107)) (lf 1958118) (lf 85769021030428)) (node (node (lf 24741897609229) (lf 16643981402) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308436063486623812) (lf 972859989193064470) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2105565) (lf 94565114052652))) (node (node (node (lf 1613957) (lf 12214550582) (lf 1613957) (lf 1613957)) (node (lf 4362575931) (lf 1130512369530224682) (lf 4362575931) (lf 4362575931)) (node (lf 1843297) (lf 8560081975002093977638) (lf 1843297) (lf 1843297)) (lf 3391829)) (node (node (lf 12215050386) (lf 1035951066443415616) (lf 12215050386) (lf 12215050386)) (node (lf 8412670172895966150788) (lf 792723697592205320) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266394278) (lf 891817186132803646) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539327)) (node (node (lf 12013854883) (lf 1117004865827848268) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082885) (lf 6493974566855176880140) (lf 114912724082885) (lf 114912724082885)) (lf 1728691) (lf 8265096193911231774748)) (node (node (lf 1450155) (lf 137998104625160) (lf 1450155) (lf 1450155)) (node (lf 103367511432038939215151174) (lf 7969741125347505913888) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3252619) (lf 954857684774584364))) (node (node (node (lf 81000833945388945089052676) (lf 1116994970222854202) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1441187619047702576) (lf 138001461477438) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1153045214430625952) (lf 7010555475006696325162) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3318163)) (node (node (lf 102814874558611) (lf 8265096218100487585864) (lf 102814874558611) (lf 102814874558611)) (node (lf 40136939708425) (lf 91265773649928) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835916005) (lf 8560199086184591867974) (lf 136904835916005) (lf 136904835916005)) (lf 8264916049926136627228)) (node (node (lf 6912663591) (lf 1008922871877861460) (lf 6912663591) (lf 6912663591)) (node (lf 5436465223) (lf 8560145011103226118156) (lf 5436465223) (lf 5436465223)) (lf 16712130743) (lf 8486511165991677591580)) (node (node (lf 3959873587) (lf 138004279394312) (lf 3959873587) (lf 3959873587)) (node (lf 6510288981) (lf 7969849211738563002400) (lf 6510288981) (lf 6510288981)) (lf 3260687) (lf 1026915279752085548))) (node (node (node (lf 5435957261) (lf 136351925076026) (lf 5435957261) (lf 5435957261)) (node (lf 14161600707) (lf 138002668699728) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 7969849220534656024624) (lf 57731139018789) (lf 57731139018789)) (lf 3457387)) (node (node (lf 14832345243) (lf 9150593976835685220424) (lf 14832345243) (lf 14832345243)) (node (lf 57730333745161) (lf 108863999754248) (lf 57730333745161) (lf 57730333745161)) (lf 13355929156955920744490) (lf 7822257242551085383708)) (node (node (lf 7046832137) (lf 15033172054) (lf 7046832137) (lf 7046832137)) (node (lf 14027423944) (lf 6494019608349008805910) (lf 14027423944) (lf 14027423944)) (lf 136904835801273) (lf 7822257251347178405932)) (node (node (lf 11437260579116744491030) (lf 1130514567211335702) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136354476007624) (lf 7969741127546529169444) (lf 136354476007624) (lf 136354476007624)) (lf 3195179) (lf 136350985551916)))) (node (node (node (node (lf 1597587) (lf 12214337590) (lf 1597587) (lf 1597587)) (node (lf 16644513974) (lf 1130500274633703462) (lf 16644513974) (lf 16644513974)) (node (lf 105180088500219139439820828) (lf 8560226089090658467876) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 3227973)) (node (node (lf 1286277) (lf 6040502336) (lf 1286277) (lf 1286277)) (node (lf 117111747322053) (lf 738678302235164680) (lf 117111747322053) (lf 117111747322053)) (node (lf 56631493189671) (lf 1044942878038360132) (lf 56631493189671) (lf 56631493189671)) (lf 3391869)) (node (node (lf 6510092321) (lf 112157300310092) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233317385788735498) (lf 1044949469739221000) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 811091) (lf 7822320292945868685340)) (node (node (lf 90673421238059478307602444) (lf 136354475212896) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119311307530437) (lf 7010483408616565243930) (lf 119311307530437) (lf 119311307530437)) (lf 7986864191) (lf 7822320301741961707564))) (node (node (node (lf 319495) (lf 12214681654) (lf 319495) (lf 319495)) (node (lf 4362575901) (lf 1130534359763107882) (lf 4362575901) (lf 4362575901)) (node (lf 12986944728738600517664) (lf 909828290939273254) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3539285)) (node (node (lf 5972959241) (lf 15435874368) (lf 5972959241) (lf 5972959241)) (node (lf 98530627489893313900199942) (lf 909817289648668680) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 8781623061066245931070) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 116553870213127)) (node (node (lf 8338730055520019054755) (lf 1026937269984608340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130305886871693) (lf 7969732107153134878732) (lf 130305886871693) (lf 130305886871693)) (lf 958549) (lf 85767947468828)) (node (node (lf 1400999) (lf 137999715434504) (lf 1400999) (lf 1400999)) (node (lf 53332287348821) (lf 7305703374689027883040) (lf 53332287348821) (lf 53332287348821)) (lf 3449251) (lf 8486457131592242069548))) (node (node (node (lf 112711552966797) (lf 9150503897146556252218) (lf 112711552966797) (lf 112711552966797)) (node (lf 1597507) (lf 1130512370872401982) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 7305766430581369323562) (lf 6913040483) (lf 6913040483)) (lf 3490145)) (node (node (lf 12483518610) (lf 116561655005256) (lf 12483518610) (lf 12483518610)) (node (lf 57730333745223) (lf 1044928579017981960) (lf 57730333745223) (lf 57730333745223)) (node (lf 1117020816129425608) (lf 8560262136579375169606) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 94568469331996)) (node (node (lf 127005875298467) (lf 125358553464916) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 693636812295585814) (lf 6375989323) (lf 6375989323)) (lf 1693419988264583272) (lf 8486529180390187106332)) (node (node (lf 1466515) (lf 1130496974353940492) (lf 1466515) (lf 1466515)) (node (lf 66526963769417) (lf 8560172043696106668064) (lf 66526963769417) (lf 66526963769417)) (lf 3424537) (lf 1116987273641672748))) (node (node (node (lf 5436088337) (lf 109957203165248) (lf 5436088337) (lf 5436088337)) (node (lf 8338874188302428700867) (lf 138004279394398) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 7674728336952530599984) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3482023)) (node (node (lf 2214846487) (lf 126457259802696) (lf 2214846487) (lf 2214846487)) (node (lf 128107132035271) (lf 127555697704968) (lf 128107132035271) (lf 128107132035271)) (lf 7315742765) (lf 8412553052910864777244)) (node (node (lf 58827831861283) (lf 1117019159478976598) (lf 58827831861283) (lf 58827831861283)) (node (lf 5839167571) (lf 7969786155846221561878) (lf 5839167571) (lf 5839167571)) (lf 1121531562716496056) (lf 8486340038001930223660)) (node (node (lf 11437512784544503480342) (lf 1130494776270176282) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 50033349713947) (lf 7010528450110397169700) (lf 50033349713947) (lf 50033349713947)) (lf 3522861) (lf 837769592020877366)))) (node (node (node (node (lf 4630585349) (lf 954863182601158710) (lf 4630585349) (lf 4630585349)) (node (lf 32439015923739) (lf 1130512369261789222) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832804045) (lf 1044925280483524644) (lf 14832804045) (lf 14832804045)) (lf 3342663)) (node (node (lf 1237015) (lf 704576) (lf 1237015) (lf 1237015)) (node (lf 125907571875973) (lf 101165807435784) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608643271) (lf 1044949475108126800) (lf 128108608643271) (lf 128108608643271)) (lf 3506557)) (node (node (lf 15033704604) (lf 1008918473831350348) (lf 15033704604) (lf 15033704604)) (node (lf 13691871426) (lf 127550328913928) (lf 13691871426) (lf 13691871426)) (lf 2023651) (lf 8412616103305648078876)) (node (node (lf 130303739125925) (lf 136354743648356) (lf 130303739125925) (lf 130303739125925)) (node (lf 14832836821) (lf 6493992592248802672672) (lf 14832836821) (lf 14832836821)) (lf 210014640652350) (lf 109962706092076))) (node (node (node (lf 598025) (lf 954865381221597242) (lf 598025) (lf 598025)) (node (lf 4362592315) (lf 1130512369932877872) (lf 4362592315) (lf 4362592315)) (node (lf 123709890961569) (lf 1044936279760633894) (lf 123709890961569) (lf 123709890961569)) (lf 3178841)) (node (node (lf 153937533730824) (lf 7822338331533634011208) (lf 153937533730824) (lf 153937533730824)) (node (lf 126457260597442) (lf 1044925280483049480) (lf 126457260597442) (lf 126457260597442)) (node (lf 7047274597) (lf 7674737355146901635140) (lf 7047274597) (lf 7047274597)) (lf 6715389547731715719196)) (node (node (lf 125905692565667) (lf 1117009263874195540) (lf 125905692565667) (lf 125905692565667)) (node (lf 121510062301325) (lf 7453250294686092181516) (lf 121510062301325) (lf 121510062301325)) (lf 8121147479) (lf 85769021210652)) (node (node (lf 1958055) (lf 16845832200) (lf 1958055) (lf 1958055)) (node (lf 53332287348809) (lf 8560081971703559094304) (lf 53332287348809) (lf 53332287348809)) (lf 3178765) (lf 94564040491052))) (node (node (node (lf 112161730035853) (lf 1035930175722438714) (lf 112161730035853) (lf 112161730035853)) (node (lf 5033746499) (lf 1130534361105285182) (lf 5033746499) (lf 5033746499)) (node (lf 6913024035) (lf 8560172049193664806954) (lf 6913024035) (lf 6913024035)) (lf 3424613)) (node (node (lf 51129505521691) (lf 109958277021768) (lf 51129505521691) (lf 51129505521691)) (node (lf 57729796874309) (lf 891809487940616200) (lf 57729796874309) (lf 57729796874309)) (node (lf 136355080093896) (lf 8560262142076933308496) (lf 136355080093896) (lf 136355080093896)) (lf 7379517370382741323804)) (node (node (lf 2617548809) (lf 14227947604) (lf 2617548809) (lf 2617548809)) (node (lf 7449862223) (lf 8560009908611962896406) (lf 7449862223) (lf 7449862223)) (lf 141303956299993) (lf 10469851164)) (node (node (lf 12550824099) (lf 1130512367516958732) (lf 12550824099) (lf 12550824099)) (node (lf 103972048137830297584173128) (lf 8560262115688654241824) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 3195163) (lf 123156845821996))) (node (node (node (lf 3422773267) (lf 954875276826345536) (lf 3422773267) (lf 3422773267)) (node (lf 55531042054213) (lf 738667307118723080) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 972874282844225584) (lf 125909316706469) (lf 125909316706469)) (lf 3506547)) (node (node (lf 6375596059) (lf 954875277229064268) (lf 6375596059) (lf 6375596059)) (node (lf 128107668971721) (lf 972881979022753800) (lf 128107668971721) (lf 128107668971721)) (lf 15906676941) (lf 900805692213428252)) (node (node (lf 10994736881380117200906) (lf 1117015860944044122) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14295916739) (lf 882806692101259286) (lf 14295916739) (lf 14295916739)) (lf 893021) (lf 900814488306450476)) (node (node (lf 135802505339063) (lf 1130507970409906202) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765561280206010400794) (lf 7010555471708161441828) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3522871) (lf 837769593363054646))))) (node (node (node (node (node (lf 548883) (lf 954863182198341686) (lf 548883) (lf 548883)) (node (lf 7010591510958326464662) (lf 1130534358689366042) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869853) (lf 8781442902787499622436) (lf 6241869853) (lf 6241869853)) (lf 3375425)) (node (node (lf 1728659) (lf 116554004594752) (lf 1728659) (lf 1728659)) (node (lf 97926681115941660810297348) (lf 738672804676943880) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1062977070778040484) (lf 936853188446388286) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3449251)) (node (node (lf 4362346527) (lf 9150539935839179931724) (lf 4362346527) (lf 4362346527)) (node (lf 1044953874766045380) (lf 972885277557686280) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 7449960551) (lf 1008892084880932892)) (node (node (lf 1417261) (lf 15435874394) (lf 1417261) (lf 1417261)) (node (lf 51133264076869) (lf 7969849206241004863510) (lf 51133264076869) (lf 51133264076869)) (lf 2056429) (lf 1008900880973955116))) (node (node (node (lf 11074117765) (lf 100062672371766) (lf 11074117765) (lf 11074117765)) (node (lf 1126004372998078618) (lf 1130500274902138922) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510338135) (lf 7305703377987562766374) (lf 6510338135) (lf 6510338135)) (lf 3244369)) (node (node (lf 1237138) (lf 737344) (lf 1237138) (lf 1237138)) (node (lf 7822338331541218279556) (lf 1044923081459761160) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143526599) (lf 882809986878046270) (lf 131407143526599) (lf 131407143526599)) (lf 3441023)) (node (node (lf 11476967587) (lf 9150611993433217990732) (lf 11476967587) (lf 11476967587)) (node (lf 42336231399437) (lf 7969669056758351577100) (lf 42336231399437) (lf 42336231399437)) (lf 2056371) (lf 918820093004709916)) (node (node (lf 1062946280693907596) (lf 138001460928574) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232775720983) (lf 8560027928508030550048) (lf 52232775720983) (lf 52232775720983)) (lf 3162371) (lf 918828889097732140))) (node (node (node (lf 1155085) (lf 1035930175722225722) (lf 1155085) (lf 1155085)) (node (lf 12819325111) (lf 1130531061630828592) (lf 12819325111) (lf 12819325111)) (node (lf 1153045214430691536) (lf 8781623047872106397734) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3490139)) (node (node (lf 85232590831888008332066826) (lf 112163608428616) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 44535120453701) (lf 909818389160312840) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121032805) (lf 8560226106682844512324) (lf 8121032805) (lf 8121032805)) (lf 7822194192156302082076)) (node (node (lf 15369281669) (lf 14227816532) (lf 15369281669) (lf 15369281669)) (node (lf 8707854107422429315212) (lf 8560081960708442816524) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7986798679) (lf 10469720092)) (node (node (lf 4362477585) (lf 138002668584968) (lf 4362477585) (lf 4362477585)) (node (lf 8120901719) (lf 972878685319921696) (lf 8120901719) (lf 8120901719)) (lf 3162383) (lf 11543429164))) (node (node (node (lf 1140957193) (lf 125356808634426) (lf 1140957193) (lf 1140957193)) (node (lf 14161584323) (lf 1130534361642156102) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 101166881685552) (lf 15504007331) (lf 15504007331)) (lf 3457383)) (node (node (lf 10805813403) (lf 13422510152) (lf 10805813403) (lf 10805813403)) (node (lf 57730333810761) (lf 1071953475719790600) (lf 57730333810761) (lf 57730333810761)) (lf 58830516477995) (lf 837755296893321244)) (node (node (lf 3288637449) (lf 737366) (lf 3288637449) (lf 3288637449)) (node (lf 123709085556937) (lf 6494001593950499291158) (lf 123709085556937) (lf 123709085556937)) (lf 141303956185305) (lf 100067101294636)) (node (node (lf 12349489316) (lf 1130494776001740822) (lf 12349489316) (lf 12349489316)) (node (lf 123159866671304) (lf 7305658340891777351716) (lf 123159866671304) (lf 123159866671304)) (lf 3227943) (lf 126455380754476)))) (node (node (node (node (lf 1335429) (lf 1026920777310011446) (lf 1335429) (lf 1335429)) (node (lf 9076653869361651826838) (lf 137999715909668) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820749) (lf 855774095462613028) (lf 6241820749) (lf 6241820749)) (lf 3547567)) (node (node (lf 14161240211) (lf 116555346772032) (lf 14161240211) (lf 14161240211)) (node (lf 117111747289283) (lf 855766396733407240) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 891820490707484740) (lf 1892455) (lf 1892455)) (lf 3187075)) (node (node (lf 53330676293661) (lf 1117004865827684428) (lf 53330676293661) (lf 53330676293661)) (node (lf 99739700883462732043010058) (lf 1044943972181000200) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 974947) (lf 10469507100)) (node (node (lf 26941055082509) (lf 125359358771296) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308438262509879364) (lf 8560262110191096102934) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1941725) (lf 11543248940))) (node (node (node (lf 13221798021) (lf 123157516910646) (lf 13221798021) (lf 13221798021)) (node (lf 4094124077) (lf 1130514568553513002) (lf 4094124077) (lf 4094124077)) (node (lf 53332690051105) (lf 855785095410728998) (lf 53332690051105) (lf 53332690051105)) (lf 3424597)) (node (node (lf 2214780937) (lf 123152416636992) (lf 2214780937) (lf 2214780937)) (node (lf 8412670172896167501956) (lf 101166075904008) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8781695141208057757862) (lf 8560181067388035842110) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 918820090991050759)) (node (node (lf 15235080355) (lf 136353133035596) (lf 15235080355) (lf 15235080355)) (node (lf 130306155323595) (lf 7969714092754625363980) (lf 130306155323595) (lf 130306155323595)) (lf 1126035161941164210) (lf 8412670146501176623132)) (node (node (lf 1450151) (lf 137998775795720) (lf 1450151) (lf 1450151)) (node (lf 103367511432038939215151126) (lf 8560036935707285307424) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3318163) (lf 954857685043019820))) (node (node (node (lf 81000834017446539126980612) (lf 109963645616186) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1441187619047702560) (lf 16845832286) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1153045214162190496) (lf 7969786166841337839658) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3375457)) (node (node (lf 10470252690) (lf 8412670170690432434248) (lf 10470252690) (lf 10470252690)) (node (lf 48933703852103) (lf 1044926379994693640) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108608659657) (lf 7969930297422576746566) (lf 128108608659657) (lf 128108608659657)) (lf 8412490002516081475612)) (node (node (lf 10847144912192639614982) (lf 123159530176596) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6376005711) (lf 972854491634925580) (lf 6376005711) (lf 6376005711)) (lf 16577781943) (lf 1008892085552283676)) (node (node (lf 1499315) (lf 138004682096648) (lf 1499315) (lf 1499315)) (node (lf 66526426865737) (lf 855771896439357472) (lf 66526426865737) (lf 66526426865737)) (lf 3293455) (lf 1035922479141044268))) (node (node (node (lf 3288473609) (lf 918844280247222336) (lf 3288473609) (lf 3288473609)) (node (lf 15235342531) (lf 1071971068376105040) (lf 15235342531) (lf 15235342531)) (node (lf 59930162274341) (lf 8560145030894435418160) (lf 59930162274341) (lf 59930162274341)) (lf 3506539)) (node (node (lf 10805813389) (lf 8486529204579442917448) (lf 10805813389) (lf 10805813389)) (node (lf 99135754527527676485861384) (lf 114361557975048) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1941613) (lf 837755298369716252)) (node (node (lf 1333122667527831560) (lf 1117015860944044118) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 15034097868) (lf 828759098526138390) (lf 15034097868) (lf 15034097868)) (lf 1153058410315186392) (lf 837764094462738476)) (node (node (lf 11437512784544503578662) (lf 137998776385558) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1117015867454554312) (lf 747687704405524516) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3309867) (lf 7379535399074901999670)))) (node (node (node (node (lf 1597603) (lf 1116992771199598646) (lf 1597603) (lf 1597603)) (node (lf 1531963) (lf 138001058676774) (lf 1531963) (lf 1531963)) (node (lf 15101305045) (lf 972867685774458916) (lf 15101305045) (lf 15101305045)) (lf 3162439)) (node (node (lf 1745053) (lf 123151745466432) (lf 1745053) (lf 1745053)) (node (lf 125907840344261) (lf 747685501624123400) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808136231) (lf 936857586492899398) (lf 61029808136231) (lf 61029808136231)) (lf 3416479)) (node (node (lf 1319068) (lf 13690945612) (lf 1319068) (lf 1319068)) (node (lf 13691871426) (lf 118753564753928) (lf 13691871426) (lf 13691871426)) (lf 679987) (lf 900805693153017884)) (node (node (lf 97318390292645) (lf 126459138850916) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564368595) (lf 828753601236353050) (lf 14564368595) (lf 14564368595)) (lf 7986733119) (lf 900814489514475564))) (node (node (node (lf 581639) (lf 136351656640566) (lf 581639) (lf 581639)) (node (lf 4094009373) (lf 855780694075883568) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600452128) (lf 936849888703545382) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3359063)) (node (node (lf 153937533730838) (lf 868416) (lf 153937533730838) (lf 153937533730838)) (node (lf 98531217785703672605851654) (lf 936838887815544840) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 1044939574134685758) (lf 1908841) (lf 1908841)) (lf 136347495432199)) (node (node (lf 1351717) (lf 1035944469373567060) (lf 1351717) (lf 1351717)) (node (lf 121510062301381) (lf 8560027917512914272268) (lf 121510062301381) (lf 121510062301381)) (lf 2023543) (lf 1008892084881113116)) (node (node (lf 1564843) (lf 137999849668616) (lf 1564843) (lf 1564843)) (node (lf 48934106603593) (lf 7453277327278972731424) (lf 48934106603593) (lf 48934106603593)) (lf 3514795) (lf 954857686116761644))) (node (node (node (lf 94568470126724) (lf 116560715481146) (lf 94568470126724) (lf 94568470126724)) (node (lf 4765294659) (lf 1130514569895690302) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 7969849217236121141290) (lf 7181475939) (lf 7181475939)) (lf 3514795)) (node (node (lf 1286173) (lf 9150539933640156676168) (lf 1286173) (lf 1286173)) (node (lf 48933166964745) (lf 101166881308680) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355080093924) (lf 8781695123058330501190) (lf 136355080093924) (lf 136355080093924)) (lf 9150359765465805717532)) (node (node (lf 15503646887) (lf 9150611997831264501844) (lf 15503646887) (lf 15503646887)) (node (lf 7449731147) (lf 6493974572352735019030) (lf 7449731147) (lf 7449731147)) (lf 1693419988264583256) (lf 125354795368476)) (node (node (lf 12550856883) (lf 792710508083281932) (lf 12550856883) (lf 12550856883)) (node (lf 6510288969) (lf 7969885240535582031904) (lf 6510288969) (lf 6510288969)) (lf 3490073) (lf 8412724198492798189612))) (node (node (node (lf 5436219409) (lf 1008916274136809536) (lf 5436219409) (lf 5436219409)) (node (lf 1613893) (lf 130849736343646) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304034852) (lf 7674737344151785357360) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3359091)) (node (node (lf 4228128799) (lf 13422641224) (lf 4228128799) (lf 4228128799)) (node (lf 128107668906183) (lf 130854232637448) (lf 128107668906183) (lf 128107668906183)) (lf 7315693645) (lf 837755299711893532)) (node (node (lf 10994520700901422022666) (lf 868438) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 6107603027) (lf 792716004097916950) (lf 6107603027) (lf 6107603027)) (lf 1153058409375531192) (lf 837764095804915756)) (node (node (lf 101717107957927) (lf 1130496975293464602) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765570287955625001034) (lf 7969759141945038684196) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3359031) (lf 8264979114614571089974)))) (node (node (node (node (lf 2483134469) (lf 8265096208204882935862) (lf 2483134469) (lf 2483134469)) (node (lf 11584834534455804051498) (lf 1130514568285077542) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14832803997) (lf 8781695104366632828964) (lf 14832803997) (lf 14832803997)) (lf 3490121)) (node (node (lf 5838725143) (lf 136347495612480) (lf 5838725143) (lf 5838725143)) (node (lf 125908377247941) (lf 855771894291628040) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608643239) (lf 1044953873154637912) (lf 128108608643239) (lf 128108608643239)) (lf 3539325)) (node (node (lf 2886000675) (lf 123158993305676) (lf 2886000675) (lf 2886000675)) (node (lf 1663170) (lf 1071984262045827080) (lf 1663170) (lf 1663170)) (lf 2023635) (lf 900805694495195164)) (node (node (lf 130304007577765) (lf 15435907174) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564368581) (lf 7010501426313609642016) (lf 14564368581) (lf 14564368581)) (lf 210014640521278) (lf 7822338316140471222316))) (node (node (node (lf 106507) (lf 102260353269818) (lf 106507) (lf 106507)) (node (lf 35738356211743) (lf 1130514568956166192) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709890896033) (lf 1071957877524906022) (lf 123709890896033) (lf 123709890896033)) (lf 3359067)) (node (node (lf 1269787) (lf 918844281186779208) (lf 1269787) (lf 1269787)) (node (lf 126457260597442) (lf 1071946878649925640) (lf 126457260597442) (lf 126457260597442)) (node (lf 66527500755017) (lf 7969885260326791331908) (lf 66527500755017) (lf 66527500755017)) (lf 6862963500321660567580)) (node (node (lf 15369281699) (lf 1008922871206723668) (lf 15369281699) (lf 15369281699)) (node (lf 130306155323533) (lf 7969759128750899150860) (lf 130306155323533) (lf 130306155323533)) (lf 8121147447) (lf 10469687324)) (node (node (lf 1958079) (lf 138001460477960) (lf 1958079) (lf 1958079)) (node (lf 66526963769431) (lf 855785095008075808) (lf 66526963769431) (lf 66526963769431)) (lf 3195149) (lf 1008900880974135340))) (node (node (node (lf 918828892453707908) (lf 102261695660090) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 5570650179) (lf 138001863393348) (lf 5570650179) (lf 5570650179)) (node (lf 15504023779) (lf 8560181056392919564330) (lf 15504023779) (lf 15504023779)) (lf 3457381)) (node (node (lf 51129237069837) (lf 13422477384) (lf 51129237069837) (lf 51129237069837)) (node (lf 44535120437257) (lf 909823886718533640) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355080077512) (lf 1044953867785846872) (lf 136355080077512) (lf 136355080077512)) (lf 7822239228152575868956)) (node (node (lf 7046750245) (lf 1117009263874359380) (lf 7046750245) (lf 7046750245)) (node (lf 1712209) (lf 6125057705276382412822) (lf 1712209) (lf 1712209)) (lf 141303956299961) (lf 1116978477548781596)) (node (node (lf 12550824083) (lf 137998105296908) (lf 12550824083) (lf 12550824083)) (node (lf 123709622493385) (lf 1044923081460269088) (lf 123709622493385) (lf 123709622493385)) (lf 3277083) (lf 9150593961442522431532))) (node (node (node (lf 5570256915) (lf 112156226453568) (lf 5570256915) (lf 5570256915)) (node (lf 55531042086981) (lf 765688905285599240) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132933) (lf 8560262124484747264048) (lf 130307766132933) (lf 130307766132933)) (lf 3252619)) (node (node (lf 4228112407) (lf 8265096220299510841420) (lf 4228112407) (lf 4228112407)) (node (lf 972891882211819716) (lf 104459913379848) (lf 972891882211819716) (lf 972891882211819716)) (lf 15906676909) (lf 918820090991345692)) (node (node (lf 12550774955) (lf 1035953265466703962) (lf 12550774955) (lf 12550774955)) (node (lf 14295916691) (lf 972878684648833046) (lf 14295916691) (lf 14295916691)) (lf 892989) (lf 918828887084367916)) (node (node (lf 101717107859607) (lf 1130511268944838682) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 7305703376888051138596) (lf 1810525) (lf 1810525)) (lf 3359035) (lf 102266795671606))))))
set_option maxRecDepth 524288 in
private def p22620 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x204e503859914091ff64fa89fd0a4e146c2bc89e3042207ac3fe8607848608f440945ff849a181c2ff49d184821ff2339c543084e167a2e9ca5706ae29722e7c579010603ac06945af839a090c11045ad93ee139450140618376018450b8161137916ae68f89b0838b35bc3ea406180c207040df80a281870d641aa85d280c306fc0308579038a1f443bb8161018626c42d4c0831ad9142e4f889e301e627920e2c06114a206dc6be8db309ca05844d789c501f20c7c4d880151ad901860e0806081d328344e889d480c32944051816100c20d5c1ad89e680c32944051806102c201cc01a81bb036e26e402180650b92172c2e785ab0b5a16bc2f685e70ce603a40e281c30b522714272850b0c3b123c6cd45a98a46146c1848d3113ce12d424b861c838b047c02185230a3605e427289c51a6212d46d040e9823e010c01a8579030e05e427289e7092e363c0a74063945e34c451640618146294453189d3036e045c06b8061038a362c02a80e90636018c2d4806f137226c468f84e5038e22922d4cd991b39018e6cc8a0313da271403d806f1b290186030806306a20d5c1ae835b13ce28242d485bd14d20c6c4ee8321003601320e2c579049207a40db8035038a0c2418f8d97002a35b46cc80650b9616b42f381611372279c08f8497029d07160e281611389071606b81b713a600d40228db901d227a427281c51b3b05844d789b100f636520e2c06f1362347c0e287d09b2b00d403285c902c216ac4d885dd1a3e031a4f4c9e91b3a369c6ca4db9808a035c01a8db900ca17242d585ed1b7627a46ce80e71b2936ee022811f09ca05840bc818b135936e6037806b135936de0ad8161136928360c7818b141936ce0b089b894c705844d94a09806a171c032835706b605844f3c9c51a62270a051c0a313a707ec05240a3837636cc5318a5113ce028c07a80f9141227d46b680e9036e00546c589d314260c7c0c58a1f09ca1fa26d9c043036e284a531c06f136d028e0dd89e714c629446da8579036e284c12481e9014636cc50e8a231a62287c2728429131136d61ab835b0ba7287c6988a1c814700cc03285d30145298e03c807b14c536ce1d58a229b2f01bc0358d971b0226b2531cd6d13e92776698831b13ba0cc45314d95808a36544fb80650b9216ac2ee80c71b630fcc5194da7836e01bc4dc49f181ea03e44f849d1831227422dfc6910b7d343e28c85831a1e19da350c59f0b06343c3504027804e015a30ec5791b4e267a2e8c5c70d1e16f22d9c61d00ca16cc2e84daf8b5a172c0324dad80ca0adc2e58dab8cfe186a6d4c035006e28726d3c17310d136961ab835b1b4728fc6988a3c9b431f9c28387e89b3f34c45324d9d80f201ec6b689f69b3722dc28388b48ba7174c33f85ca9b33010402189f69b2f01dc03789c69b2b27dc07c89e89b2703bc6ba45df8ce2177a6c8c57903f209226c7c1e9049103a60748d869b1b05845244d8b8b0e06dc0d346178d1e185a6c4c34d006e03f403285c70b9616a42d686250c360d8c21182b49b07177434885c894a3360c5284d878af203426c2c1611449029604080a49b0736140fc8d829b0b15e41244d83836228945248161139d3606198831a9aff1a94335c6970cd535e62bc8d789afb15e40fd82489af7039c0684d79811203526bbc0d701b227846bac02500ad35ce1ac83551ae3299c6988a6a9adf10a43e44d6d8af2035267fc53919fd17f614a85b9883a0e8a097c5b90bf904b6096812f0a5d35ae050814d16d535a61f18d6789a215ba2abc38b0c66155c2dbc5b70d153596206810d086916ee34085bb0d42358e29c859e9a8f351c2ff45b58d0a16d4305824c9ac307041264d5f8a9a084c2b94d5d8a82167a6adc12b0031181e2dd86069ab316ec3508d578a8a167a6aac24f03e2354e30385f78d4617da6a8c4330c5a1a5c3284d4f8a62155a6a6c0a103e119ee33d85188c5f1a1c31745d78b6e175a6a5c02b02913526315863f8d4618fa6a3c6a30d01351631586378d4618da6a1c5490782350605083ae9a7f0f842d1856e9a7b10cc329c6850d0e194a69dc4850b1e0e8a69cc545048207ba69bc535076e0dd41c44d35801a005415341298252049c1154d33844e06dc1154d3184d60c7a697cd2f16260b445864d2f9a5a2c5416a8b0a845715e41154d2d85ce0b3c587449d893a128c2974d2b83a2079a32ec5830cba1a1c34c412b825204ac2974d29810e0e02693c54b0ae9349620c83489a470f942bb4d218a021642222c4df09b2152c2b985850a5d10fe222843f0b21347e4e283f313950c5e13283169a3b098c15e4317865a0c5a68dc583049a1a5434b86089a33051c09f80189a2f14fc1ec85569a2b10842c84d13880a0c2c2798d1187ee160c31f8d0f8d461a4a686c5310aaa11cc685c6830cb71a5c32d45f38b0617cc33a869a9a131404683c4190b213416202830b07f9340e20083f89a0314c429c84b1096a12dc2828cff8aaa33f62ce8cfb8d0233e635186a099ef14c429e83c70aad33d604780ce99e714a428f84b1037a12aa678ccf1129e0ee44b64cf1877e0f2c49d4cef8a6214fc2ab4ced99da08b411a86f899db1c3c118884a99d7224411987b899d308d411b878e99cf1c3c11986d499cb0df41bf8018843f073411d822d043d338e200842306f20fda2a9c5310aa5) (q (ReplayFast.packedGroup 6 0x180c03285c90d2217742f6862101be29546988a57035a28a408f84e5062a217c0bc8313000e097c130821d0432164c27d80c70826343a06fc6031432148c28d82b101bd01f603e81b306ba29e41ad83571b4236ea06fc4b501bd01f60d989a901f6010401881b300ca03a42bc807d056234c409089d504360fd442f412181f6010401880650b921a4431085ed0bba03a40908d710436047c186830f019205dc190804901ae061c02e89e080fb03a4291851b096a36ec03e80df892e261a03ec5c90d2217b42ee80fb01d201042bc8a791356048410d811f10be0324065817710ba165c188807f00fa061c11b84f5092a343c06f8d9313c1138e18784e309ce165c209807f00fa36e2505c34f0696363a4eac599035a28ca4d4ca230b322892338c1bf0c0519360df8a0a8bcf086c272886a86c70b7c1b145958a1a05840b28d9a829f1a942cd4121946a06d4512815d142103a651080e9024219340a78a5b0b2a26a20a7c5e7008203ec10d814e8bcf019c03889d4829f29e43388d3114ca0d6c01880650b9619fc2f3814f142e291450785790a0e21aa507c03100ca172c33f861b0b921a442f682b702da059c004825714ea283c0bb8a5f024a120c01781870291285e6988a7914ca0d6c01880650b9619fc2f381af029f29e453280311446047c24b814f03d207ac05589ee8c9b03a451981b50c9919c66988a65059a0b4c52f831714d9048651080e914f229a4090806f148a06c452d81ad1466139410d857910d504860748a690242296c33889a9949e288a338c0e90b2b06c42ca4121944203a453c8357008200c407d80650b921a442ee85ed0c4219c40da8a3309ca086c090817d000a0312338ca2101d229e41ab804101f600c403285c90d2217b451186711466139410d811f02f919c6074864d944606b42cac161148903a65108a3101d219344d4859500ce01c40dd86708b2b03a45108a310c9a26a41ae80fd008200c403285c70b961a3c33f85bd0c4a186c50b81bb147236c42ca89d90ce1285e0d7864c935303f402081af1b3a06bc2cc835d006201942e5867f0c36171c34786250b7a34c45338a490b2a26a44ecc18b024629aa326ca311442285c326806f00ce01c433881b113b119365108a31142e180c18f826504aa34c41ae80fd008200c403285cb0cfe186c32681b1143a286c24b80a28c9b288430180311b6228643268a52942f0c7c13282551a620d7407e80410062285c032806700e216644d44a178b32172c33f861b06ba00c45338a61059a10a415a40a38146285a2cac03105a610a421282b506c60954190831c81d303a42ca81b5037628a22cac0e90b2a06dc0d68a0b9432058451c460394a229722cac0e9145206c46c440e9946228841ae80fd008200c42c3831b063e0c8400b801104aa099430181b5035e369c5158a2714160074166806f0b2a019402385c7034e1a3c2de8611009e0a14074846b0291180e30181ad1b193676037807113b327646c08a409b1b28842cc8d8d1449180e510860294d7006c0274a3187e629ac52b81bb036228c2535c3f3144216645354a21944206cc0de8a451aef05845114a3b869600c412e82d3056d288651081bd03660fcc07e80411aee34c418d8d81065a0c7c12a89d90a1a123c50e8a1b80620d646d78a1a93b301bc03389d8943700c430d82b7059a286c0b08a3a9b13289c509c161142535de0de81b3146128860de81b307e628c4698831b063e0c8412a8a2094e318941b24a2194e228840b08a4094e3282c50eca1d02c228f2518ca3f02c2287a517c18900c1282e020807105a636224efc44306e127564ef8d8114d926a64f08d8114e119c652d8a5913b60fcc6ce45959466275451883f31b0228ba1fac5990ce10c465058a5d1aee086c0c380cb000a05da0bdc5ad14510486203821b09ca0fcc1fa830d02f605f418889a90b2a08dc0904dbb94ce16645324db194aa296c69883f314ad369e6d880628b5b369c51a412386420c6a090c123024213ec6874209841216b4503431589ca0c52527cd91149d36e611b8d0e861b086c003800901960c340be4db38b3229126d3c599146536866988a689b3f171c0324d9d9b02295a6cdca47094228f26cacd3114a9363e6cf8a6893eb27d40b089f88c9b125c3264d7389ca217a2e6c5cd00c919e634b86790a3128b612087f4942328d45168a108ce31394534464d859a0ada1aec35d1ae5180e2cc8a348b9b173433886028bdf19342f74d839b06281a516c1271459360e10d8a348c2b19fc30a45d18ba201926bec5c900c935be10d80651b06031268fca27043628e2531c9f704a528b62bc81970309283610d8176941310041bc842307f1280e021817693e314c44f849fb8466070c12949f3845a08f412646018d2e18023fec20b0c0f06ec10642098b5226c410489f902ce280a104c9b10c0e06c43fe89f30a4e146c10449f38c0e07fc4fd47fd836206bc3fe4209841227d40ae89f28b8b17bc32685c4940727cc4fd49f78d0a182a4f6c55513bb160c34186970d2917a633a85e88c0f27b430389dc93e707944f945578a620ddc1e984030aad16de2db863293e314e42aa40a3814628524f6c579049216a44fe49e98d4a190634b864093cb020c06a46858d0e1a124e8c63b0cae1aaa316c6970c59181e2bc860713a127762bc86071091) (ReplayFast.packedGroup 6 0xa9a309c6130c860fda33bc37707ed19d60e781e68ce3354c126466d883a1642334c09b010a079a333c2570569197e31d82aa8caf0ca40264655802e0aa2326c2630585192e12b82b68c9318142c142f184c60bc415546478b061814127463b84d2099c29746398b62180c219420f8ada1372103c2070a42083a027c03f009d0d8e0218a0c80e301c41b14633896e34ba314c5791a65188601f8a6a8c3f0ba469644758a6611d2062c0410189031e02080c6856f00dc15b404b807e012a15ac03705690c3e022830e809b00fc026438d8a6a0e321c8c53507210e3e29a838e871714d41c545558a6215522acc5310ab10e2629a83888c3733a467344778a6611da238c53308e111ce29984728c271a1c33d460f8d0e18e22fdc6870bf5175634385d48b5b1a5c2d645f18d2e17c22f1c6970bc518363478d9e89cf1a3c27346058c1e18322fac60f0be917ae30785ea8bb3183c2ec46038cae19522f6c6570c8d179e32b863a8bcb195c31945dd8cae187a2edc6570bc9174e33a866c8ba319d433345cb8cea197a2cac6a30b291726351866886f718141bd45938d22164a2e3c6910c25160e34f85828b631a742c145ad8d2a160a2d5c6930b05169e34d85828b2f1a642c145198cfa14622cac6770a31105632484148b27192c20a437b8c520dea005c5b10015139e2d3800a89c7152c6b442278af2089a114c579045108962bc8224892b0c240be43f5800e279a1aec26b05750d6600389ca86af001c4e44355800e271a18ac00713850c4e00389c08623001c4db430d800e26d2130c007135d097e00389ac84ab001c4e6421d800e269210cc501034908262808340838f109c3de417d836200220bdc68f0bb500262d480088197001c4de4009823e03a400481b5037a001c4e280cb139d05e609281488013047c00480e88197001c2bc85e71371030e11e87fe80cb001c4d94009819606e400389c50186018c0bb821b01f601040038579136e16ac4e5803506aa002434885c900ca071c4204177800e26ea091c007139d047e00389b081d3001c4df40cb800e273c2cc89ca818706b4061404f8ba2013a064c6d904821b9a061c063036608240038579137e27144e7821b09ca16ac42f40098c4217b42ee83f3000e26dc4df89a5023e086c186817d0012032c27180c880fb001c4d98075138d018e00389b8801305dc002811f0196287c1f98a22800f001c0dd85a901d206c4003c0070af2018c03e8007018605e40da81bd001234c4003857902f6048c500417b8af205ec4f28007006227e44f18d99140e01bc1ad80650b9619fc30d831f04aa09944ff82cd056a0eac502417b863e0054053412381aa005418f40c38246030c0bcc07d0b5203a2061c1b50b52030a091c5a9037a01f4074c00713e901f6003857900c606cc2d4807c8187001c10440a380ca171c3478a7080fb001c409406393ca27f2004c0ff020627bc6bc8a04800f00ec03e80070012028c52881bb00c605846da4009800e03a42bc800901460d74061821b10be142453c40c3800e028c1ae8a5a814706f40618d770145030e00380a302c2030a051c07d000e028c6d183551489028e003807d06b22912004c00700fa00241ae806301460d6c1ab8d8e814728d40da8d8480c736945244009800e06e4004806306aa28ca004c3591465001e03e821d000e269c0dd80a2800f087407480410062048403285c90d2217742f686210c9a05ec091825f0c0629546988a5709ca0c54189800700120c84063817901ae061c0c5805d13b5048e0bd864d024604840208031043a01942e486910c42171c34785bd01d2098452c86030432295c6c089d913b509864f0817a84bf086c130417b84be19340da817a84bf08742e9825f1352058410e425f8242139a10ec12300fa03a4520821d04be29240dd8a15062228f46d181b7144e13940b28a4705ea00f447243118376285452485230a36161c2bc82b1092e12d44c2885d07ea05c42728173147e1f3c6c081a684bf087411c85050ce1087603e89ab00fa28e407d81b90b2e289a091c123069a282a091c07d04be08740dd8123014705840514123824601f412f821d0376294450e831107eb06dc51343119a6228fc07483f4843b097c09180e90b2606d424a83110b320872188c25f0b2606d40748123092a02fc18845938b26174c2c985950b3235da2cac25f1b0a164a24ac60314aa28a469884948623360c188459380fa26ac12fc1bf037a048c03e825f0b2a286212fc9e10246164c03e81bd0b2a2852091c0e90a46146c15889a7024606ec52884b504bd048e09089a713aa06d407482d3008200c403285c70b921a3c34886250c4216b43018a2904320d940918a568b5b269c4ea81b50b5a278610d831093ab01f44d380e90562146c29184b51356097c6c249ab947236cc52449a7837e193603e81bd09ce03ec32644e789ce165c188821b0ba7058450c4597808200c403e80650b921a442ee817101d2347c065807900f6029c4f544e789ce164e0dc8a1289cf01f40dc8a26892b295c1fac4e513110c4607482618af2218212fc9890a0e261a03ec1af00f908762bc8a65146629e4698821b1ae629a210cc25d0629048607d80fd14b5037e2988cfe80fb06c4074807d024206cc2e980df1b29048603e8a5b00fa269c50c80e9008200c42bc80fd0366))) (q (ReplayFast.packedGroup 6 0xe3a6e4c0bf044d371e2a584aa9b8b141c47a4dc38a0e25626e0c425084e24c26dfc3bf07aa23226dec37714a936ee1c483ad058e10ca319cd290a5d187e319861e87fb0ddc1fe8d499a920e226dcc077014536d631f864e9b67269c1c84db18ca615622ddc5bb1a9d273633989cd17f536be25a84ad09a20aea6d3c36707ca111a6d2c2970915368e34f8cee828b0a840a2848a9adf1a144f84d2f8b5a1a0c4f848f987920f2c47c4a718d06154a071c10f01c5288e08788ba8cff0f241e583b511c117161ec8a7084b303ec33f400584b20012001c5c5000528865118a2091e70d7c4794cd585b234ba50dcd6f19a928062018a1a897312e4500465780da195a4d4c4011351289e20b8a2699ff108467f447589e211d2691c089014d345e1208d5693ab10244ea462180ce1882600c5a31a452b7e2988d16956b2b7c55a816118012b7e0ad815d15bd36861ef84469b3f0f842b94d9d84ee0c026b4c12502b134ce0e8822693b7276c11682310e0127fe4ff899909ee24aa4ffc4f309e22492479c2d3198118ce47986328c3f23cc58a861f163123ce6b48d3291df23cc4ff88ee9b37049c0a44d9980da0d440274d7988ce006215ec4a105792e665cc81611af136562c581c91b1f06b40d44d8d87760f041e389509b1313dc2384d8589ee343267dc40306ee0e22567c59b19f6353a55ecacf15ca056c55e45b58b6a15624fac9f50871360e1c0852e9b0313f468a443b888210ec2c84cc199820b7c1728cd0998332f41758cc09af305745ff4d2f85a234ba6bbc173043d16de2db8558991f35dc57682e3191d35de16b82c915d535ce29e8d4e9ae3058463242d585aa0b845814cd599aa32fc1768cc099ab0b8c1728cd49adf0b3416c82d7199135a616b82d305b233726aacb0f05922c226a9c15b15b93536010818b009d28be51780629433100c50c4d3b83ca12ca699cd3305d20bac66a4d33999e0bb46684d2f85962c12696c45709e211ca68fc45f090d12ce26f84dd08be122a257c4b30a3a12ba5becb7d015e2f02648c2cd1921343e29c859a99ff140402a834899d308f46b14ce78b7e2bb2613c62d0ca22fee2048434947b13e451e45bf85a60b7c647404d8b7e01325f5c4ff0b212f9e5c680af17b52eb61ba838896bf0ea45af4b9997ce059c6134b5582b605745714b4396ca2ae40578ba296672dac0578bac956f2bc40588a8c94f302bc5e449bf8482355c311c24d0bdf181435645e1866e16422efca9702c62a6a2e2c16502da2ea22e1cbeb02ca2ada1b1c16102ba2fea1a5c4ff028626fc0f3432382ba2c52187c45f0961086e07c80fb1aa90316294852d0269012e20f83a2800b0d2c191830f050618543114003977a05845d740018436062c00180c5000200142e240038bc2177c2f785c306c6000c0254a7584e614ba538c11514db1a7c2ac4a6b8c5e182a534c5d30c89299e053821094cb15e42c84a618a76154a52bc4f714ad297e161830294bb0f8c2fe4a5b88ae11c252cc41b0899295e13d84c508e1290622f8a4094ab100421283f6834f140402a81a694a70a3414e801894a313e4119813903860652527c24113f129262838498948f2dbc61281eb18c129162088a149483133c2424a3f890e14ac0f34a3d827211da51cc9f5086928d62f283889467103c51245198bca1462518c5ad14571a0c2ac4a298c5a0e2a513c3df0745289634a8596944706340c48b4294432ccc0c58bfc943f115c23948418812210250ec5970d0a2172420c531079616c42cb85e51081286e1e68a1986ee0e2a50bc5491a9928561ba83bb0715284e18584ec813b02740f84a118a7e07c46a7812f0d19283e21283f8941b16dc1c5485f90be165a4dec9bd07111a76298869c941713d428385ad0d4a280a098c131026614ba503c6410ca210d2502c16d1879280e2a0859c9403131447a49ff897e12e447849fd9a1615524fcc233049d11d622b847493d300bc32f49dd8a62144e677823313b907d64f483f883db07b428981f48b8b062c02585c5140527d630185b093df00bc00c49eb88ca279e2a7852e93cb122c27e84ff00bd12461ad8491056d02b604480ac93c713ac11c89e182e20892215c42b0a12166a4edc6ed046a20f24ecc45508e527561ba83b50715273e21a89cd8c061aaa4e5c62f0d4d272620b83a2938f14e42ab49c58a3616424e1c3a30a521212157c9bd07210a961528011055d00a6014833304ca0a9a4e0c56f0a3a121a4dfc52b091526f62f285b09377168c2c8469989e21a624dcc62d0cb611c428a8388936f14a42438485005e099c15349b5853e122a4d9c239044d176e2ed85b0936318b421389af8ca210ca4d6c2991a7526ae2318018935310941fd49a78bca1a2c6a749a586ee190c42fc62f0715217629c8d4e90831a141c585111a9d204e23184610031039620680e48d470f2c1c543fd88060ff234fc9f7049d1a764ee85528d3707441124699808a010c34940e5808200fc11a810f01c91a5e32186958d0a353a349c45709d90ff61bb83fc8d2300a402c4101820203e434841018d262d4c0808b988d2703fc07d810316a91a4607e80fb171116fe2df8618889f14041a34449889e163422444a985fa083a253c015010a021c16184a7095214ba347c081014d1a1e137826d0a5d19fe0218d6e8cfb10fc08e467b8c76) (q (ReplayFast.packedGroup 6 0xabc04b8e0b0bce373c47f87a3122222040e8853506ee08cc314890b0b5602fc3ccc4290c7e0fe22f3c0971c160abc2f38e7b0f3e23f445e887d084a0f5c11983e7022a29cc51c45e7812e382c15785350f3221fc72a87a1117e08cc1e485b10bce24223ccc2af012e382c3cc81d10c520f9c05f83c9084a283c66f86430c8218bc3288e7d19f51e6629a879310de231427a8439846610942d683cd0ca204545fd42af812e074431480bf07ce10e415789330f62253449f888b119a10a41bc83c5046629cc68942af8642373c04b8e0b0cb2238c3e588a104f20f4411982ae8cb314d41908dcf06ee196413c83d107fa26f418588af04661f6a32cc8e910ee236c3cc84290466344a21cc321012e074431480bf1c1610e432c88d506c20f5c4a189af061624e24a1c3d71b820fea32cc439012e0c84705864f0cb213cc27d879a8cb3025c1908e0b03a218a405f84390c9e14d473f86590f3608cc43c465986ee0c847058e770c8618bc1e6838a8c9f10946a84439812e07441908e0b1caa27d4444894511961ebc08a836104660f5c21c86510c9e19643358cf90c0a39744a189b71bd6093a4fac3211caa025c7058d370a6a1e5c43a83cd0466045473089f49a6f0c8472a80971c1609e41e482af0fa608cc45349b1879226c469b4e83912a08cc3de42af8a6a0aba6a8c27906c20f246a88cfa9d03190c3178cfa9cff16ac31f8a0e9ce339c44a3459b9256245c2cd89289c430de42118d429b77232c1b08dba9b7f014427e8dbf090926de22f8e210a96025c4db858b07ce15ba4f1c1b503f208923dace430b6217b44ae8a0f1311172671f85b10bda1ed42e489e28f6b39fc3da879f06161eba4f1c409141e1f4a2e4c4090b5617242d885ed13c6283c4c34e7f8b5617244f189589cdb0a7424449bf838626fa0a7c5ad029d139e27386110509282e22f848893c7282c283845913c5382e7058e6c9cfb0b742194e7b9cf613ec27987b69cf7240c27a879e9cf30ddc6814e7786ee341273ac00f002e0a9a736ce6d0816100447e4e6d91fe101449f49e788be279a72ace5509e613d43d04a0f86ee283a6e7cdcf09e613d43d14dcf923a13ec3ed4dbf88c61184736495192ba13d43dc42a184663852028c42109fa004402882a11cc916de2db838c8cff070c12643bd86ea26f21dbc3b70cfe36fc1de43fd88060ff2099c1331cd90ede4a88dcf076d25464998951078623321dbc8ed076e25ba6b8cc391ae22bc21dec93d077a235a4d7ca09084626ba6dac53114490fee20084331b6a0fea739c58b090939c6185822883bf077c1134e6f87821f22736c1df003203343144e6b878e0f6c46d41df83ba077c00c4e6988c604d2733c53f0a7a2022732c31f068d398e2d5863f1a0938fe71f84f309ea1ea2730c36111cd36ee1eb8dba9cbf0d8447b4e5d88b2141c4f18a029cb7262427a87d29cb3268c27a87ec9caf395c27984f50f55395e3f584fb125915d626685749cab1f4427d89149ca7109c44a4d7f861635fa311c6230b39381e70384849ca313d43ee4e4f8852343a726c2391c89392e15d84b09c9313f46e64e4789fa385a350cdd30482188a114c4010b5618fc2d385d3084a26a452a80bf0a2a144427686a102e208a26f2c3791bc939162a681d714cf089411381b5019a299a613c3b5184d390e2048401128939062138d649c7f24ac27d87e89c7b103420587269c77099418e4e398c1e190a71bc99909f21fa2714c6951c51038e20680e29bbf10946ef459b884a166a71ac54f08ce14ba719c429084a25ba3a9ce3312fa101c3a94e33880210343a44e31807a02f2717c5290a3e055425a4229847208a2716cd0b0aa50aa601682a89c5714c450e4dd9830206a26acc1d7048e0892217c24119de3764340842f1ab1246e48d840b081a1c9248dc91b08261d2a714c4250c861a9c4d48e279ac626ce05f89b29c4b090468d4e238386346a710c57903ae1534297481f903a100440f4e1f8f5e10043d84d3d9a7a15624fec4f113fa296a6bfc7e11afe166a70ec4f90b5928d652d8a350cc1386e201840f1225386613f89bc9c2f15e468a459b8a0e15042cd4e1586ee26f24dcc27f1371384e09c8d0c9c2314e4707c2331449383611985b09c17100c2078409122138260b886929bdf37bc33049ab891a121c15089aa9ac308e46b04dbb822a27d22f3c6030bce17942a18375084e36ea703c52b0c5138162a7820c9c0718144fd49cd884e27324dec5351379380611c86a09bff18d42ec80bc9bfb06e411247b58f3e1ed42798dfc94eb09c453a4dfd8b4e174c3f0492387720f2c4b547a589e21e923f0c4590a0e13a23d3c7e109f213dc3d347e18fc213ec49147a589ea13cc3d24dfb86e60e2a0c9c5f3032537e608786469bef09041274df5838206926f9cd891be3342c2ac4def8bca0e42613c427184e27526f6c507140537ae120881c8cbb19742394de984e20c7a6f3c54b0969379621483f69bc7150c21486a09bc304343844653886a194c2a94ddf884e25926eec10b1bb1376e11d8da29bb309046d14dd7896612324d7c641135d3756082824e94c7298c6a7469389e21a4a6e9c54504821672351c6830c5a1a8a6dec5e50cc104ce0998127090d1a5e29c83cb0d2e36f26b7cd6f0d4d37461e583cf11d1373e1e788ea9b9b0a5c5204dcb84ee) (ReplayFast.packedGroup 6 0x10e403a84011c3e222408a83d91a9e380c346407587b207a44e785390a62085c263855314621a0c340868b0cd633e430186990f2e10942158d63086a10cc12580f700ea091435a85cc88730f6429c8439098e33ac34e44398b02100440f842f11110fee2638e128147028c32180511339028e32180a31329044e464824c821310942048cf90c7e0fec6ab40a39412102432180a30f220f3408a87d5084a10d45008650814710243218a0d0a66028c45c84391315028e3218a0d0a66028c2048658814710240e88643141a1ae435b88a9084a0f3447c81091a661a6c05f8171141e1e94322864104fa174c32880a309d504260e88643115223e41e684250d6e1ae42048239117e02fc50787a50bda190413e86ab0ca21684051c4350866142408481130145283627c84f10fd528063168a009413190c4b049f9826e26924d8c9b10ab127d626389b6939f13e427887b6937b05c40c849b78aa626c66858a1e935f08cc32489f88f4b1e94454484188120f2c6a786830c5a27541c583771d0621024d2c2151a5523f613f827d118d190e321805111fa263a4c9c609048209324a6c23903e923f632188fd1321146628c838e83eb150c1bc842903ea167a4a1c429121523f604b864311fa250c3ee48fd83a201442a682130c52079c066802b11f9250e32188b1128625164bd8403129d250e11984f10a6616ac67c882f12f625b449fc4291a2d24461198e2285df132401e82ef147924264e7859e920708cc3248a4e91ff079c015809111fb029c0bc820c91f30f341fe464380a2190c474ce3709ea13c43f14643917e02fc02886431bbe22cc4c189710a8628242f686ab1a2e167c72688308c8722fc05f8643038e1e3c3e387d31412100408a83c1140d190e29988bf017e190c474809711a523a611985ad0b561a9431f88e51a2e23a45048d03105214447008e4491d3259c08a83c114712396212842712cd190e472889d114e0de450486430bda183c3558d430ce6393440a481f8812207a0e3c425038d23962128e5289d7115c27548d3881210044a348d1916621ec453827d06ee132451a47a5879a1e923c9ce430f25232630485f10321220645182330f991ed653a831e8f5f29a427447a7871e36f452d47a59d0239e22eec5d50c150bbe33085dd05dd0ff6185827f19f60ff431880bf0ba6382411543bd84fe0ef23d1c7a50f4d1e7e34382c28f27254c44787930f6d1e5e4a087af11121e4e29986588d2b0f5c1e088c88c9f0f441dd88da8c7313d470645e799fa353a1eac535081228c2114c40306ee372c24541338386160c68d85f5047206440b8869a80a304cc4bd8133012e253c4e38050826704cc1148051012e179c31c894708120f5231cc4fd1b9a10941508dc31a1e1a9c342895907b21304530413380a2025c09985e78bce2622099c0971c16014409983d5928e0f2c29c8d4f0d0618b450a89668267025c02881d1054214e4482830b07b238a2028c051132201444c480970c722572028c05112f601441148133052e13f434a898c8267014404b8e0b128e14d472a87d30cb2229a028c2290c9e0f54028899509fa0a5c269848508c204ca1eac64f012e253c6e780971c1614d448f88b10fba08cc0e185ab1a3618fc11c83d51ced1a5e23083e914bd193e114864f052e391c27e85a50d2b134c7038485091a03342308d188cb308cc08a8e030b05193e04b84250c72072473d889119d61ee448281c3148639c231cc3cd03a2100431480bf134a283a2f3c2a112b9172621389688b3704dc0b742af941a1562114c2af0452169472343fb84f2283a1eac0bf1a650a8621284090a720f2c34a86430d4e283c6b18279817e08e46994229812e08a44a782291b9e025c70582af07f60f544c988af123a23a43ed8dd104f20a821fdc53511c61f2c45083fb12f90f5604b82af03a2382c11488eb0a6a373c31480bf07aa248444087a307f714e41e78e0e87ab0c2c13c83b707f90d1e1bb8a288453025c70582af03a218a405f83471cf60fec114842512061edc469888f12be0d84119853107aa18e21fdc949111223f43d78531046636ea114c22907f621f4483879f0a620f5470843fb884a0c2c1b083b707f508a643888bd0f2a235c18582330a6208a21a3c097055e0d1a1e4ccf91cb90d1e0e88629017e382c1a3898911f2109450786410ca210cc72f892a868f382c0e88629017e0d1c48b8e0b03a218a405f834711ce09e41b089b112cd0d1e1bb8e3f0a6a109450786430bda1904342862f0b6219441a383c90c9e0e2421982dd0ab224ba1a3c347061621bc1198792868f1a5c47d42af855e15e40e8859b0842391c27e85690ab6079c23d84830c5203ac2978de9068d166e04b859b129e166c4bd859b123e166c04b88bf017e382c32c459b855e0da404b84cd0b36251c71f850d084a17244ae8dc3120a0d845378ceb1ce1172646988bd1afe23422cdc097117e02fc70581d1055e133429a859b1c7e17243da459b812e0abc2668e0b117e02fc2cd85e710fe08cc3d045e7812e0abc26681d11c1622fc05f85350b36179c13c836113623a0a2f3c8e50f2e21d411985c88b3707442f3864f141e17b4355859a8bcf179c50748bf83a218a22f3ce3f11ee17b435586450ba6397447a42af855e01446df8291026713f409981d10456033468c89aa855f)))) (q (q (ReplayFast.packedGroup 6 0x2966341862d1759290614c8a4081c708d40714a578832369a40fc055103d13ae27884ea828b14040a24a4f89e2296a4dac4fd1369280627f8a00868b0774112421b81e6086a1a1c3450b1e0d0a521c5331c3928e629985ac946b10142cb4a33805a34d404d4a318a7a0f1c2a94a2f805a0a9a34fc69f0aa928b64d184f3125d28962128d569247286c58389231631287e66f8cd305b22c5a50ec46105261212000c06b000128361bb838e9413153c2584a0188c604f4243497d83b603522e4ce330b9225f24facc191632057462249eb884a17323d2c1cf13d50f3e3d283b9079e21ca3efce6f0fbd01860bb806104bd274614f8348939f3034636818f1695271e4e38c4f168a063460149c7938e06240c78b3e938f2cd40c58bf6937f305c5a7818f18f91d8e120823d0ec526de0bb800912d20c322d4c5a90b2101860db80610316018a32bc0210cad266e09381848b5316a4078498b84ca00624c0c31d08c209942454969836e28ba4b2c31f0011257e053820c8cff08cc33f495389ea1f824a4c531146124d6116823d049d16be11685ae925b2b8463a82cd18ed248e1658b0c9233024468c48178a9e227c29748019002205a3f7c23d0fdd21c608a89fa86c721c4557836317c9243e1ec8e6a91f331b4606818918ad2376106808d811a14ba46bc2d105d62bb2468c48708c2118c464c091003107560e981d50031227e0ec88c890e3227c43848c983b600622f3c5390bcd22e629c8ace914b30ec579816118cd205e4268243102d227e0b3815b1585224e11d822d1b451ede3e087b691132bd463481611879221e0a181aa910308f45164695879a1a52438cc2506c62b5a403c83d0486201a400c241047a2002420c41b1375021604280870a5d20863e88c2502ca2b5a40fc421089d1fae0e6814d1a711f562028de28fa3058c0b68ac28f9b14c41dc8a328f9335bc68747c58f920f443e247c9910e0f1443847b78f6e224a3e0c3d30f811f161dd88728f830f1c44347bb92c20eec4bc47b78776227a3cac3d307b61e523d9c3db07a623523d8c3d3078e1eb23d2c8710786221a3ccc109012e1e643d2479b8f621e6a3d2c7a50f630f441dd88de8f4b23541e2893a8f3724f41e288d68f3304241d9805106ce014422481d10f311e5e3dd83bb0f9115262a483790616101421482451c720fda321c45714ad18fe20d829506ce18e42c5834901de112231cc41b088d13b60b8830909d9042604b8108897712ec4d041f5880a07d2122c429048916861bb8642885f02845bf43af8a9e12b2084c8e9075e04221fec947080a24121d7c3af07fa100c4c4824b0fa50ff61fe89c70fa50ff61fe85331c210ff645b824b0f1d0ef609b82ee875f25743dc824b8a721682122c3791a8104260e882450f460ebc4b0863f04960a84299810907fa10bc3f541098f56243c44282330211092e12583bc875f014420d85790a0626ea122c245075d04262018108875f28342998961131a100c45d87ed0f4a25e2177c21503cd091631c82ef0806257420188910f7224ec2a1842906f20ebc46a8797027209123cbc93b0a86345c2cf8e4d10450ebe028893b06f210a42d183e5075e357c41142ef80a2251c3cb88e704fa01443e985a30f3229641af82ee8f33039c31447938a961e4a35cc42912ed18e631c88e90d7214cc3d983770c5202fc3db87990f361ec43e2479986ee14cc3e0827d1c2a0e24119862b0f32226a3e0c8790f4a23723dbc79700a11ece44787b70f4a24e23d8c42904fa35241fc46b980a223a431c86b90c5202fc3cb87b10f8e1e3c0fa8239048239143b347b18a661ec413e8e15046623423d8c87b11be1e9611981088f2f168c20d8da68f27168c1f28d668d7314cc6758109127518e64c48947114e18e4321c37512cd18e63e985330c7217941c5463f8c7e100c20289068c7f252420789188a2709f42648a3c885f257c45c892d046638621dec969077a2462150c37706f224f2084c4290d71028e1e3896a80eb29a4682405180ea028c028898e8147025c028864300ea028c4cd895305422602051c1d1014601d40288109085e15f420089650a720efc6a786830d0219ac67c8e5d0ce625fc11c854f14cd10be04b80a300ea01443d2842f09ea1ecc3e087cd06ea14e40e3863e885f14c450e8793110208cc15087b28213025c051807500a21e9408485810812223421788208213014403a80a3021213d43d982a10f990426028807501461e9429887930f2e14fc6a78a250a261a0444081090f651e9649183bf12691e5e41082a110551e4e44682a11145028e04b80a28d4f1014731460f88ca35e2122c4f10d4a1a9c32d860f143e091423a46b986f216c46f185ed047237241fc46b59c6a006203ac09700ea264435a853900ea1ae41fd83d30f611ae635a80750d7214e46a786830c5a168450c87b08d731ad429c80750d711e4621485cc8d7316843e546b7802e052235ac64300ea26521d7c5430142345c4e883ae8d3b145c1fc463f9a9e173634186810c8233e471383f88b7718b450a45a189e204e44fa43fb88ae13c41fd44398a7216ea219cdf108e5091616583ac80eb025c051824500e910ae11989be87ab13c44db424b915208cc3ea424587960a8412287d1114a13e411984c707a9091629c84f1108101d64e780510f26273c051853900a2) (q (ReplayFast.packedGroup 6 0x142591c4271645139e2808e1688bb115422e84e6857b0bdc15e4c4b8a7a0f2c2048d4f17f71a0c316838a860b0c1c32683049647043c59143cd822a0f345fd4c4982aa04d2621c1cd142d217e29a885e983b117c4da4c15821624d24dcc40f13712cde29a8b3697e714c46974bef8a022992217c3c7085d2db6535893496c3042c67b89f712692c8e68b85ef167d2c365868cce96430db42234ad38cb618b4239857d142929264d08507134524ce5698ae8919f116452445f3846e012420985f303291a562998535119d193e34a864f119a0f144994aab805a2aaa023c04716422c8a598cbab16d202bc5614b1d836a06ec34d4ad184923182566c2130ce911fe23f84d89593079c290857289d314941cc859080eb0c2c03a84e89577159c2c849cd839a19e21dac3b5139902ee019803101752a661ec885c892300dc2484a83876a314247ec23d0ce501a647e88d504f62412033c06900ce2a62373c0af01622a0a34ec29712e908866b186a50c02190434e82208d7f1b9c360822d0d7d1b9e119822f0dcd28ee11b82350f0d013611b82310ef5011e0238b2116c2063c5b6401b80da006c0268a3a955b1a1c15d4aa9801e004c04d4a978026005c73a89ab05552a5604a80910c1d29fe016865e8f4f09fc3d34a07839e1ad63d286b49013204c0a18d46864f2cc41938bd4898b020c0674059804a016225fc687057d12ee440880887f310042128a0707f112e625c84bb098a12fc4cb44bb897626722d9c5b314fe2a6c0ae8ba894ff059c0ad8a968b672e7454a816117351246248835b0b65170e009800d029110c62188c4b183e057458f4431955a2b440b58bf286470c8c53f8aa9157610c42e14abb97de059455d4a7f94fe05ac0af8acd08622b22191c323174e30742188c1486470c8c58e815d175e10c46244b1d954e10c458e43238646310a6b7c23b02161a7a6b0c27f1b112d1e22f84cf1cd929b62c683488cc7042c12786050826160a2f5c10b14d902de2ac80b70bae1a2a0b7c4c7027213e40e184730866198c30285eb13f602d40b74b41807a2bd259bc41110bd252e2088718927b363449e83d307b224ca477c3d3129506264778b47166e06245a0493d9b1a24f44b74d2586ce349249ecd8d079a24f26abc8e512f525f60eb897c961b2d6416f8b0c9aa3348c105426388c21a1c131858709152c96280836c956f2adc5924193846e13ec02484130325351e27f848a8f230de43c8494d8456089405f894c868f100c1a34cc1848219fa628c37504fe103c1c44c058466290a5fcc13b1bb1040e1a781030c190cce1998e3a91df23bc628818d180923be0c7818b17f112e647784b911f5306609289ee8c970d34163864a97c70bd415d49df83b238bc71a4667858e199a2ffc22d0bfd023617e89de8117022c04649ef8c7627ba5bec4cf09fe12ca5accb59160e0b4c6624b59858e0b3458948118056026a407c16d02ce30623fcc7f9101e090c42247f9848208f43fc47fb9022090411e87fa8ec71d8c3b282430ed12c965e38a9d01662d62406c80d0486210a590cb21031a06245924b219642062c5b14ac188420d02410cb7d15d5124612b84908bbf208444440038006177c5534aad82be059455f4aa99736059454a4a7f82d6057c54b47f7847a09043fb407380e62b0453f8aa900e62b0453f8aac8fdf09043f74ac180e605a40b5815f15812aa60b18aa88dd308d411686e881c3038452846c3846608d436147cd85a60b1c58446a789e61a9a1dcc53d0f990e2e1ba83b90715087e6778d47043d1ebe2c1860512690fde18584f30f5e0fda5dfc5011a292b4e5df80af16f52a0625b82d9198129fe0b2816d02d62f8a53eca7f15a629f40c48a8095a7062c0c68aac95570e7c1554a7f94fe2aac0c78ad2950b2a14573818f157d26ae27e89aa9a9314840f34d4389fa12126a0c4f3082616b269cce2d149d1a4602c81a88c2306bc256433186620db21bdc611050d002e1bd800a86770cec348469f8a7e1a7a4a5c3d9129534de2a78210987b30f45c181eb191934d60d28d610d35344e116823b043e09340b88df49a1f08b468d4d0b827234b267ec1371a551956007865499bf009402f4c2d83a6079a5f8c4ff0286347a55ec4ff090d2a8620e829f074501ce55e807302c20574602407397e2059c616406f80de01ca03bc587034a26da039c07300ee2a82669c41b019d25964b28265001125d627e848c92b725d41dd895a9023211c121881098ef063419387a88bff087c11d85fe98eb14d420885ac98af315c26084c7132d315e4ce84bd13412dfe264899c956f2adc05a80af16fd2d4e5a980b5015e2dd25a9cc57151529ce5a980b514e5315e0588ae296a72ae40588a8681ef03dc5a94c4f9b0e047a622c1cd04412ca6021804116511d363a681150e15305e2d1845097ef117c266848697cb09ac1614b81822a0434381420f85f6083a0f9c033006a07ca5a7c3d3082236d25a5c41107210abe1ba83b9055d2d166ff8390967f08d46fb47978f621e5a59ac41d06912bce2e886a895c3168c1f2856e94b30ee452c885c959f05fc02843658a0207221a9c07706c90ad6096815884bb0d4c12e82b494f32eec5da83ab16ad29ce0578b6494df17bc49a4a69970229e45794a67859a331a530cac3092e2bb20f7c1cd047607ba52dc3970a5d) (ReplayFast.packedGroup 6 0xc0415c889f095a022c29681db1619227e1f780f7053a0a641db84b706020ae422f84891482161c0aa8147102d0a762a880f707de0fa46788deb053a0a3444f845f0a9e12dc1ab8e0f1c2f12b4045c54f037e022c69b4e0f8a9e03dc22f83ef1bd60a7414681550aa20fa46788357010a00626f5c3b707de154425b83e9060d354618e8d5087df03dc25b8551121e0fb41ab83ee961b12dc242858716190fbe2a78deb07dd0a8e22f82a3102d0ede07b8551076e39241b743ef82ae0c3a1dbc45f0a9e12dc1b484fd1a86347c14f82911a320fbc1db8e0e9c2b12dc50e84850a52148c28e8b0c9bf337e40044e138f0a08dc3824e11896e294c40984849c1f0d5c0424e0d97ca0d0a703c10b0e99380e23184aa9c0308cc11a86ce9bff103c6da493787a60f1c49b4b618f1208bc42248478f1608bc42346bf8d7e2d8411882370ed1052600b8011029137e60be8060902f339440b4df7846a35023b8c2330ee137c66918d329aa300240fc80ca99d3075c6a8822696c308d435f40f7898e03da59bc42919d1238e27d85f281ef03dc4b8875711662d8443381d719ee260c45cc4070f21141647184ab8132024c00c4439838627ca1d6c375166d03de2a88c5712e214f42a784b7078e33dc3408cf90c6e260c21483ad087222e407b82b1047214142bc81d70956089c29480cd012a281a5dcc1d7044e348c10848ed82aa28222f3c23d0bcd0836040820c919b08d463a48bd8106026a0bdc17b119a1c5220ac41511da22f25c3c10b167d28465bf887b1032239c4f8868119f2345c21488de844308c411048cd82f6103446648db846e290a228c41908a1236646c84250852236a078c055084203c24a5c5a51a2920e64a588390e29232e6f888f09073104420388ca8fdf1fbc40187ef048620e24d8cb8715fa02bc5e648e18262061232cc4f90cb11a9e02380b314f9030606083790d4d231667e89b08dd31ba450888389187238446288c2974702cc0578bb902ce2e8a6facb53177117fe0b985fe9b9314a42968dc88efb08d408582528cc708d433146fd89e223da361c6c30dfa08dc3be4df189f21e725f7cbef0f3137be13f8712942308b411886fc918b13dc27888c4882b10442078712843704dc696417b8822102438d40c7839a311411d8a110436093c03d80dd018e05ec20a4deb839e2ab2538c9b914e128ae1e98a2a9297100c4a54de98396079a6f1c45711ed377e28080550351358e29f89ec945726e451548e189ee23c22edc5db11c109c60c0842100aa358c1338271089d358e0438018851f0a3c2dc4c29812a23221d7c155075d022e04580a68507095c1414a3f828613fc51f4be989ee28d25d6c37513990eae1d58b16958f13f46b1453b8a7627b255acab517d230a40b38ac696af0eec5d645b38b662d4c05a80b114e6056c5444a9b95362d5c0598bb89bb305745b343f194fa271c059804680170fc40054cad995a2e226e8c0550a0206aa6d0c3ab16e933461cf83ea961f105c6d0445d882e111a22dc45b08b9299e0b38aca91e732b45c346d7845e08c436b42d185a22c545338cd08ca7109c32942d191e60b4458749c389a60a641f1856f0b1616344e14dcf8ade14742444dcd8a3a147c1f189ac9b7310441c540d981b200025bfcb7f1aaf131c26588f096ff2dfc47d4b2b85560a9c27e8d1e808b00fc0228b2a81ab25f411280d497b310a46ab4327864e2f626d6c1c30fd9255e299853512ad2cf6021803f008a2cf26c3c2431095358612b8d6098f723943a843a787520e9c63d4cad995a0eac1d38caa995b32b41d48cb09ac300dc1ad8dac86f718341bd47a584e21e92665c5011a49330e263898e98bb22cc26388ba972b0e6c6944b5187b6213a07bc86719d222ca07acddf131d03ce07980f901ea03fc5ca40f381ee03cc07d8b5a81ef03dc5a8491f9b0e1ca4206891e93db14c44f64b85999631742728cc291db104c207871489ab12e426a8c9e86a30d446dc45db921e0f0447640e381c610342ed4927881e09fc6f78d6091c3243c47083d712dd1f961d283a717091eae3d5892709f61f923d5c4f909ee1eaa6e5c4f909ee1ea26e4caad0969370655085291369088e0b882228fd708ec33887ea9b7f0f2c50c4dbd899e347a6ddc23d1b4d36c64ae84f3120936be22f8d46844310941104da7849e27de4fb89f09b1b06d40d781a284430304203822085e300bc24182f08193032411e82430db5362e08b844a9b1310346fc4d878816104c3a84c45847631126bfc10f126901ae0da8072809f01ac0274d5b906213c441a4d2f9a5e22bc085874e95332ba4604816702ba31840d78c2e944726545118760875b0de421483ac937313dc4dc48cf8a82233a3e6c11515310b4616887cc86a70d441a9479988d61e62084c46b021118fe1ef863e800303ec0004a0582c22812333c34d0ccd01866c5806094af168c52b4cbf81ce1312594c03f165132f628d85230a1a12c469881bf001123760ed88dc96b3152c6d742458a8609123cdc7b30f35283e2018a0e91c7076471a48d991b2109c4714b0d8056356a167cb0d16b20b5c16782c916092c365868cbd05c60b6c5854cbd997a0ba45814b0d961a32fa673cce7192d35e620c84fd06ce358e14b83409a5f043408a870c999f0f646d88d64953324d44fb8a9898a308ec62144e789ce))) (q (ReplayFast.packedGroup 6 0x28fe4598955119a1d5a48eccf50c511b7e36f841108061b8236fc81d080e1b7a3d6c7810eda31443d64915922a1d142028726922b101c2098914871338f41c484131239269e14584aa8c6f023c5f940dd9a46311411d8ddb01ba310c36443b7827e0e8a0edc5fd027f0df4255408f8c6e022c25b8551042a28fc09f861b0116154431b81db096e212c0e889a50c52025448c80911026023c4d38233076d023e6a8828d011e0ae418d827496c316046d94adf8e6608d444847b784661eda531c1ad044918de31b8539027e16040ed8adf012e298a56fc08b1c3e383c6b28cf70d061a2c31685d71b7238cc1ef80a50dea387c05083c703ca02e40b58b6494c738cc1e98d4f0d0618b41c58d64942b1ccc50a873e8deb0f7c217c0a5085d18de31b8e1e87730ee437a8235108918de2638cc315be1a0431b8d651c42260a520cdfb0a5d26b6028884a90d322641c5888c8d3b01445b044c18e9608d445543b9845a08c438440a387b2028a1d8c093053b0df468c413f827e025c14e438d885e2272158c69d07210a7614e8e331c3e0ac4661840915be1a8c1ba8d64856335941e98e1f03b633bc34086370d0618b429f84b706ea02841d882b107720d9c6ce838c877327fc1dc8e34853b022c29c81db0982392425b829d17e2389c6a78db50d1a1814434840f1046224466087b890d3206c3d48cc111051a761c6840f06ea2432260ca411c2a14fc1e9813f03b612dc14e8db5081e130414b8d430d3a118448c408f811e3464265c26d19e513062608928827f298c43481db053237ac09f814719ca289c265808b096e26b470b83b3053a36d2265c91f09fa132a4d6c9ad08c212aa434ca63053a076c29c88690e66388c1e98e491c0636d2434c53914c60a744348b4f148121a6531829d03b639247138e031c550a760ed84b718ba21a414e81430d3931767248bf11c7d298e7078a6318ba38b40ed84b70a62359467b86831a8238d41b38c749c6b131c4924d65898e25c262ece1f19860f6456f868b098e180c07a8d6494c714e42a88c5d1c1e38cc1e98d4f0d16042c2eb80bd02da298a719c4c712a938be372875d0daa1c3c6bb86f8968f051c5a34e2d898e266263ac3df052a0c1a489cc750826244a714c1810269389e1e383d31275383e26387569c07383c7014e2389821d6a70ac08b1c29387e04584c71061386e1e38828929f386c399840d129d386e20484110ea1385e29e853f105138562608832818f20bc45880c710c92dee5bd80b315d1380e48284130e652b3e567869a908f211c119822d0ee9240670d8901080a25025b0ce0316c1380645584091119264e70089930e111c2e5f283008da3385436882330e15385611a82370f1533560e88e5c908708bc4214c4b83ce02540ea4811989620fa361cc4b0e0517360f385c310210e2671e874e83b70e240ed44cb812638521c4c08b0aa212dc265838917e228421c4c5cd012e0e222e6c4b70712132c04585511422173436188c708261c82361c4cb0d86335429f8e171b6a132c708c3c711bd33562658e10992f14043364b0b96161ca420287469617104c20389168b9b117c2e64b038526074c2554a819502335458182dd1615235e46b8aef05b2325a6abcc9905b22bc263ac743080a1c924c9c2370f11244e2038912871312dc6ab8bf10712132c46a43899aae117c265899307120f4c43d8e17011631d440c879d118e103c4ee4c75896e354448c43899aae12dc5058d1f09fa09dc1c449938996385c04586c310f620643ce872118ea070c4c94e1d881e100c48b484b909608b4119877890971e3c117884a9c331d9c11787fe9c2f23dc27a879c9c23022c40c4e0f8822103c3944e03845a08cc3b94d2382e6087a4becd2312fa08426a8c2911a8533ee02c81a88d2f06d434b4a59810a026a520c4c112b10a76260829c934f130445a48698982267c279892885470a4c15145cd853e350a07bc1d71cb9022e07b84b70116173443481db05320f7c513837d14bd21a607b85cd08be12dc4d38587039e279c1be8099102e055443449a781ee117c2a784b7148228742428e4b053e05546a882a28b9b03dc2e689a709de13f427f84c112b225cc3f38929077208cc45a49a78b9a076c07b84b70a7213044ac8973126e353c341862d1b721d6c04a88d1027e024470845cd839e03dc25b85cd0b0e055c43445cd81ee296425b845f090a39240e7827717e214e41c4890512761ee44a384fb078e10a467b8379080a36d411785cd10ad0e2629c85a107a6269c67d8389081e245a52cc0f7096e117c24282770996235447388df08062962443c2390cfd21a622f854f1c2d1f4627f8886876f13043f340c1839e1e7a045c08b03b603dc1db82991bd6079406045f38c3616b2060c0f7076e022c0ed82991bd6050c25b889f1c7e025c09b8531018213043e8875b0fce17cc49440c181ee073c1db808b03b60a646f58097028612dc44f8531036a06ec11286bf0982267c4c3875b12e621a406089289bd712dc2448b0d88c2380a44fcd430a3a14ac3fec68f0ff90fbe0e48072876f022c1db81db0aa212dc1f74697835e06921f7c3e906090ede04581db01ee0edc14b836e876f022c0ed80f70aa212dc1b786971a850a764cf84f50fcd076e26584c111e9022e07b83b707de0a745208587096e117c14c84890a9e) (q (ReplayFast.packedGroup 6 0x154c34686050aa2085412d889300de1dcc29f85530d1a181412d86830bc6039430d8da3047e094c34585d70176154410a811d17962f1c00e83ec80df27ec3bc401d870611ac162829905fa0bdc5e08bc500de2a745e1801d069a095c1bd40e58d760394359438580720ddc30d808f0a7e154c34585d70e1e16bc4e688b1169e154410a838510f600f444e80a101710e161ef80a507190dde01c800b0aa2085410fc21f0563050c334834a84b7042c5ca421f82860d2c58181e6818f00f456b4039811e025c01c80c70392002c2a8821504b6087c26783eb18ca10bc143c1c30f8d096e0528c691706070c05087c6843f00e4063808f0a7e154c34186010392002c3408cf90cd6154410a825b09ea070c4ee821f10b5096e3e387e70f0202840a68017002a05640548b68843f028406ec0a516dd031e01c80970016023c29f85530d1a1814341862d0c02154410a84ff02860d2c3c08d2b1a2609dc14882b110ad00e604b800b007207242a88215011e1e0400b80150aa2085444e80a901420e345b78b8307d6133c546815902c22da201cc5510016025c047853f0aa61a0c316821511220d2c3c0827705220ac2011cdd1035a377a005c023001600e4063808f0a7e154c341862d0e12223420888688073002c0118039011e0a1c063cbad0ead002e063808f0046154410a80dd0a7e154c341865b1a5a04dc69584f119da358c6f4800a81bb031c047853f0aa61a0c32d8d2d026e13c40118551042a22443878d2b082233b45f940c78072023c29f85530d06196c696813709e2008c34686050d0217dc3008551042a031c6958ced1ac62c2c09c80dd0a02344c62186f881bb03743bc40c78aa2085410f889c8047025c011808f0a7e154c341862d12aa28644c14023811e031c29f85530d06196c69681370aa2085404b89a503ce072c278853f0aa61a0c335800b1b6a212c5f788ce801714fc2a986830cb6293c29884570cf2096c69680230cd61a6434085f7070a215c628800a818f031c45942878aa2085444c821f8dea07be50884df1681031e047853f0aa61a0c32d8d2d012e04e42a986830cb6293c13b8d2d026e115c278866b10c613b43c7407f86e6289a01cc551011e085410f811d06ee031c3a58bcb178e137c26b82fd05ee0bec162848f153a2f145e18bc10072192c12b86190b8e0a141438321070601fa063c551042a14fc2a986830cb613c469681371a56031c676894f1ac5031e2a882150a7e154c341865b1a5a04dc69584f1070614fc2a9868d0c0a1a0c3008ced1ac607bc06386f886ef22cc2a8808f042a087c29f85530d06196c2788d2d026e34ac4588ced139a1c3a10fc551011e025c10f853f0aa61a0c32d837700a21a74696813705de072c1ea4377811e025c10f853f0aa628fc4aa898f08120ddc4c14a3f8aa2023c29f85530d0619ac32d84f11a5a2fbc09b89a51c162524467c22d195e29c4429421f811e14fc04b88cf11d228fc700821e947f14fc1fd878e919f22cc04b853f0aa61a0c3358bef10c7224453888828f5b0534467477383a234ac3148147117917ae11a85ea8d3b023c29f85530d1a1814028869d19e61dcc43888628a7b058463041ef99de1a3430286810bee14fc11d81ef02b609321eaccef0d0217dc29f83d509e214f46b1838502721eb24e6c40d12911f6e11e8dec8ed7023c621875c8b8b17143ed45af89ea1e3a10fc08f0d3a27b20f9c22d04661daa0bac77f045e20ea03fccef0d0627fc51f400b99de1a042fb86830c0214fc29881cd0b5e087c0ba89cd03e601fc0054cf39a4608ec2e287d699ab0b3457a4bef89e22fba42dc57d12e6335442d478389fe1e0a5b0c34b04ee2d82667ca35128d2fbe1ea84571a72236e09b827709d9234611a82330d8d1e0e04a88d08db308d411686d88d7b08d411986bc8e071e0c381889911b6101c44a40c599ca0604062485b8f8e35dc42d4b0d9c7e26d658689b4975b08d46ee4b958e1e04543a84a1d812602644044a0189fe287450084aa8e971d2c0858de1115528462a88a10952f10845f749ab808a26aa1d7c467075d28a62698dcc92b7099c5ca404588c23542020c0410089255e2988956926f161c351cd8f0355102620486a28f4f13dc3d34325845a35ba03ac4f300e9006e192801a9233003c54b43f7880a0fda41ec93712b51e0648c8c4a89db377c276881e8e971c2408a874a8cd300b4334476d8eda1e04117883c8edb08cc116876c909333cc1e3876e8ecb1b6c11b87648edf1e0c11b87028ed322bc386889b084e333a29ec53d0aa61a042fb86831c321afc2c08457012e1dbc3b4822f107a212441f47698a621eb43c18bad0ed11dbe35f853d012e154c34085f70d0638642c08233045a1eb43b7884986ea28a23c6ccf50f1a08bc4244cf5846608b43bb4cf3846608d41e386c899871e0411b87008feb1fd437f82370efd1fd611982350d891b4e369878d046e1c32369c233046a1b4a29ec53d0a7e399c11687f48def1bdc42482310e1932be42b822d112132a628f8dc88def08d411686f698eb0a246924c5d84ea147c2584c45995e2c041668ca8927b24f464f44af837212ba156c63b005a0ab2517c52f0c760e6c5174595934e289a063c40d080e104c06343858a62115c4fe83850b29310e12085ea96cb20543ff823d0bd52d3e4488b4f0e1d) (ReplayFast.packedGroup 6 0x220441f47c189ee24ba3d0c807047a09043f9478f91a2330a3c3cb7b191111b6236874a8b2b33942ca477398b231bc0c58b4c8cbb14cc32e477195fa0b34655476b8fda08dc3b04765949232823a2c5330a6a255239ac27f12c11cce57a8bcb015e2e0a397c4f913391b5e625813b18510ba626f82e8809b1b5c02686fa8e5b120c26d45bf89862682176c6bb05cf143421842e1873e28ca16ecb4302ba2cca16dc2db05ba0bb417082e716090b564918a1b05aa16fa174cb7f04a90b4e16f82d318e50b6e16e82e905c60b6c58a42e996120ba4663471b802a0aaa381cbd5161202bc5c546f5812e0faa373cb270dce2cba379c4890de3118c2308c2885d723645f38b1685bb0bac37882dd05be2c62378cb1305ca3372377c41f08420a92376c23717e51b960d185028db3056403945db811e23ea1ebc3d70bb51af614984aa8d77371447b46b7836a177a1ebc90f07ad1ace45e822a8d3f30e40598b68871f323c1c7469d93a637c22f4cbdd0bd22c62175ccc9198a0bac58346998d322d5455c816118051a666158a6717d91a260168a588cd300b415544a38582128c5f1464b8906192a24bc4971ac1192e35b82aa8c330b0449145f7802a004404d45e9815e2e3a2f1c57d072225422ebc1e11481171e1f5879b1ae1154e022836889cb13945c282cd0aa5128e2518686858f2b6c1638adc85a32a0416844e596222b542728b1e8b7f286c6aa459b9632203c63f455399ae33342728c5e8a7f0d5418982c70629130601e8a7c88e325e4214898c885f235c21743b199ce0ec46488aee87af0f5c1e2896e886713f4336442f95ea32741698c9a88130f5452d43bd91ca0ef21fec52b04e90f56232846709550e3e1c78c9286c30d8449743bd97b225b21d8c5bf058e2baa1c7caf1059a32621c6c591090213621c2c947080e1cca1bdce1d07f90dde1bb8413080a1b2a1bbc6c5080e1e821a5c34b08261014378434b90a2101c37541f183e221fc20386fe864b2f941a042918d7a1d9211fc65b0c5a11c428a838e8477115c4fe88db1a5907c620984050e0901fe03f822d0ee107765f282fe83b707740c08141898a08aa022c0451a3226aa06ec4fd096625d203fc8430f0d00e65298d468017002c01c807f078e209a03fc00b07a60f1c01c853f011e226c49c85550d1a181404b8b870e7900e60058e1b00720372037cdc107622a8201cc00b078e0f6c46f800b00fe0f1c1ec80390282023c03781db0a7e155434283b30a620a644e4808706fa025c42487c709ea27b40f8821f880e259a0f8c7351a3228d44da872283b714fc04787bf10b208cc27a805113da076c39b414180160f1c44e403980160f6c1e38971142215440a0853f011e00e20a0c00b012e14fc04781410aaa1a0c1ec83c700fe002c3df80a30e6e30140edc40712c5050600583c700fe14fc04785550d06025c381407f80fe050c0ed800b07a6050429f808f0aa2155434181f100de269429f85550d1a18145c386ec83e3002c2a885310e020f3c0f88d4110fa0a5c10a834a83e3050c0f8407f811e002c10f806f0a7e1554346860503b60f4c0a08b87011e1544397807f0dd9087e0ed87c1001507c64d289da83b715440ed8143143a2c0c17741db8a7e023c0ed85550d1a18145c381f0807313c422b80391a1a072c1de41f18a7e023c0ed800b00de0f1c0a0808f0aa21ce4377807f89e201fa0edc00b07b60f1c0ed81ef10e5076e00583db1422076c00583c70a7e023c44c84f1007207340478551107e01fc44c41db80160f641e9814103b6222c1e983d90e5a08d4085808f04821a7a0edc00b07b20f6c1e381410a7e0ecc047853103e201bc2aa868303b6050c4da81ef118237dc38d41db8a7e1554346860503b62e1c38d41db8a7e087c2aa868d0c0a1a0c29888590e6e25ac6a084f108ae343448581370a02076c0c08d34843f15442bf8235098201fc37941f180160f641e3889683df0a6450e4141812e0376713800a816f15444d2407f88ae27e4686406f8a7e155434085f7045a073411d81f101621a7a01cc5550d0614c422b89fd0cf209dc03f400b801620d4005806f016e1b4c3b58038816f01bc0058039016e023c43583250eb902de01c806f0a7e002c2a88215011e34ac0a080b70136020c69982390bd61cc42ab8744816f154410a800b00de00e469581410276050c58e808f19ca02dc2ca855103dd02de047853f0aa61a34302868b0bae34bc08e80b7017a2eac0b081eb04a101be005809712ba14fc2ab8988807322dc005c0390016154410a808f00de1564346860503921d9c0e189fb15ae02bc06e40e59a5602ee34d8137137900e62a882150072087c047806f0072002c2a882151ab602ec372883108ae10cc67e8b64817715fc11a86d9118a1b8a037c00b102900e60058551042a023c2ac86830c5a00e404b834b0f0209dc148806f0afa0e446d8406f8a72208c40d8b611bfd00e6047800b1ab6025c41885590d0619ac32d84570866293c09b827709da206c4dc8822803b04343c3400b8072002c047853f0aa61a3430286830c02154410a8377070a00743b9808f1c5e042c192806e803b00741c2803906ee186c0e4808f0a7e154c34485e90d0618042a882150176377439086d51c5e00f40e1859b1a5502ee1ef8c650dea0a1a00ec38506ee00e4005808f0a7e))))) (q (q (q (ReplayFast.packedGroup 6 0x281c0ed813e82231a0467c86830cd60eba083c539122a0fec1bb40df85f216dc005859b01162fcc06f81f10696042c6d340df93e21a0467c842d07061bfc35887270d5e1bac11e8dbb01be041c08885091afa1c8c59b85928bc714c432445b780160be40458e0317e5166e0058b0b09ee15660458bf28a77104c159452b899a2df20ecc46703b1143e0a18782851f0df414744919452270a224c29f113d038e11a80e2875b0eec1d643cf859612421c5c40f0f4d0be601489fe8567143c4f642b19732234c55941d983b23122153c54f036a06e46e488e084e3260400442638532133c505420f87b638420c1c4bb0fde0acc3fd40b7981230bc0ad8c608053154405b80290016083c0c180971c4d083e0e780950cea1bc46a380910f06025c2bc820f099e153c503867b04e2377a107cd4709ba278c7148a52830702dc00581cf0cea00a404a86f11a8e02443c180970046060c267854f1cea19ec153898b0012098c11c81f91a01060e2a880b70052002c011808f0cea1bc42ac86830c5a351c13b8783012e083c1ab81830b4a2fac1ff83911b6232bc29d41838aa200a405b86f11a8e1e0c0058675041e13741ab82f909fe106c2c8844901de36543e84029816e00a46a3852b0aa2147450e84ff0d2e0ac446b81830422020404d80251b1e1f42014c0b7005a13fc014852b0a3a204c040800b0d2e235c1088183836e06c410c40298aa202dc55e8183099e00a44da8b030736002c71d89e7001205f402c806080530ac4519854f118a24dc0148009036e05f410c4183816e2af42a8802d09fe1f7c26e88930d220bec0da8e27035a1a6205bc5e3012e023c37880b70912122c27784fd0306133c3d985590d0618b41e7837b07150f3e2ac86850a6233ac66789048307023c2f18097079e1bc405b8489091613bc2c5858f09fa166c69583d30305166e69581d10ab21a0c340862d0cd633e40c1838b081e0ebe4958e5d12510e2e50c894907163a0a0c1c051100e037c11c8d3301ce1134254844a816f178c1e781d10af2025c0c1859b016e153c31d8c290f66133c1d7459b879e178c0c1809103a2166c2678a53016e0ebe40783ae8b3715442f183cf030607442bc809705de07242a7863b185205541f586988307178c1e780911a561bc40e885b713c6166c5298183026916de05b83cf8bc6025c2a8808f0bce117c00586750a9e0f3c505848b099e13bc2c384fd0f361564341868d0c5a181437c88db0bad0f3e2db83d3011e178c04b85b713e21a3430287b1052e0f3c3ca843916a11ec62f1808f012e16dc4f8868d0c0a24e43b68bf30f62224421c88628b6f09dc2f1800b039e02442f381c9012a025c047890b0b6e0dcc4f3892d02ee262c6db81550621242e2ac868d0c0a224442bc7b90872215a37cc5590d1a18143b689491122218c21c87b88bcf15442f18097011e1be471385e68df31bc43ef45e78ab21a3430285e70df2236e207888310c61c3e21c87a88df338fc42589488bcf179c448459b8bc6025c2cd45e38df2117c485854f11b6178c4918dbc8bc7242c0e4855111b6073c2f18d2b07d61e6c4f186988bc7154446d86bf0f66178c06e893c8bc7023c46d82770d7e1564341862d0bc60e1471546f99216073c26288db1c4e236c04789450ab21afc5f986f9112210443874945811e236c2ac86830c5a254450c8e5a927b380c71f8e2a8b37023c2a881c909ba0fac3cd859a92730f4c4a848db8c36023c4da8b0d11b521a672e86d2869721a41a5492d801206c44db490b816e15444854923968e161c52c490f87823902485c00b049208540e488cf10023182477cc4d17ea056c61148db8a722c2c4f6453b9c1614ec4a448d789fe235c0d68cfa91af01643e8453b8a7623ba462c4fd08be1a24245429d95420a746e047df89fa231424346fb8df61f7a469cb991aa62b12468c2351b11233e6d688ba822708cc08948c59b4a1372460c1d10989225e0e88140912707bc26e8a00909b1d9c27d881a900b133c5f8465d82721972158c21505611c460ac8d6918590f661ec87108f7f079c09d84aa8e230f1c39b46fb87b20f1c3df42318df61c44118884c85a720144c742c7925a0b4c163488d934613c44ce488b9936335464a47358e6a24ba440c2c105a91bee11a822d0df521fe0f08a2e8c6718ec6c1446988d218ca43ec3e9127921a611e81f08d8b13e4362480d8126026400c863b076d1f6e08a880c8a1f143c32e46f98d0233e437c449988aa126237cc5e708221d7437c87db0eb5179e40385e710ad0e161c2841108061d1a0eec1dd0681218e429840f10ad216e4698944901b042c36647f78fee20323bfc4f709f21dfa262c4c50c51216614a8b3490a308f412087fe895f06d4257484980aa0a246654843908602d40588a8e90872a7c0598b5a8f77389c3dd483f873e20ea397c2bb05a91b9e3738b43031e37d238ec13f051e12aa38ac72f0fd90b6616c8c4485cb1c546f7871c85b30b9457c82d919450b9617282cb15f520ee2fb8668900b13e43ee47f1813216523b8c8050fe21dc2402cca315f20b5c65247f185c60b2457d42438fe2090c120883a8fe31fc411e8804904f13e436a418d98a6302c0c68b48901f06fc6fe48079b8625721fec52d07f91fce45d822d10d91f063e0899c83e7119462e417583e605d225dc4bb0486) (q (ReplayFast.packedGroup 6 0x79402f815d031e1bbc26c821503c2025c53f82a51232157c4e28159057d063e02f815d03ca085426c8097031e10cc42081e1068a22042b284bf164a0b42219c64f07ce18621a2c18f090e025c26c821503c20294440856507ce12fc1688443086606d40dd8159068a0b643d087f904fa1c0a0c7c1e109b2143435d8431036a06bc0dd82250fde063c65d42b58c9e0f9c176418f982605a4638405f82ba063c15a805e8647168c684400d801a1c6a15acd1d09b2085441d883f0742187c15a86af0b46112a15ac11d087e0ce41b6418f80be057441d81e502ba017c26c8215107e0e6c15a818f0abe325c32a850d0d76056421842b5814a057426c81c90f3a045c03981b51aea1a9c373418f856a063a02fc05f064605742364487898613244cb446d842a15940f084698bee2aa4234445d83620892219c4d907dd0c8e0f28322867b092408e88d90fde0cf46078ca708da32da191c21500be0f842b2856b02ba13640f08397073a12fc15a8591031e0b441b482bf86ca01ca02fc15d03ca017c26c85f7057e0b545548159031d0bb612487ef196630340b58afc831f1364176405f82ba017c0f281e109b208540c7858d0b46157c40684bf03b60b5412487ef11b2303c65b816b15fd063e04c805f03ca078426c82150ade325c28f89c9074604741b4858f08661a440da832311d5017e05281e503c2136410a818f00be147c25f8d3f05aa047446c879d067a1d2c09c8a72831f072426c8aa90db1017e0e481e503c2136404c89c90746107408e805f06d210cc3ce88d9137e063c19ecba5154a05ac5ef415d867a025c0ae821503ca121c287845c8913014431480e70895121e01681e10ac615a46c0867a867b057410a833d0ad611fa22ec1c908b911fe1cf82e10e720f9a23cc64f0d31117648c86d8867b14340ae8d1d042a079419e84ff08ba2aa40ac84791382168c21886af0d7511e6016847888bb28041d0856917d50cf60ae81e5042a072419e845d0b4615a42a980130db1117622e8a3309fa178222ec29f0742122219ec1c903ca057410a845d0b1615a42af84870a520cf222ec02d014a079410a845d146613f44e084798ac611e452c445d8392143468e829f0742337c2c8847f0c3e1e7435d8a8508ba1aec28688d9137e02cc5c8443385b60b3c2b184be82bb08540f081e50e4e057404b8d8101221bcc04a86f10ac615b4404848b097e163c1b6843289132c841b444338a1a0b3c35d879d0866014432782490fde32d2219c6bb0392143460b80e70c5209243f78cb518e2070c3e2415d83ca08540ae856d0aca123424484ff0a52072419ec2b500e5057610a81e50e4e02940f087291b9e05742b182c106d226d427e8591067a19740e4874108651c9e2c585690919057639481e5014a078410a8dcf0ac612fc28682cf0d7610cc50e84630c9e056458d8c1b02ba311a219c79d08662aa432781590e4d10ce0e486bb0a1a047404c843300be23644df818f17c11ca605281e503c208542d18dcf0ac61ce446b85a30e721cdc25f81c919be1ca43a0c5f71a521314470873d84921dc41f887628e53168c39c850d0d761ca43ce473989fa341a394ccdf0e511cde20b843316411cc66c9845119bd1ca62fb8d29098a238412487ef1442316a393c1c90d31063e05a80b114e62d4c0c78a7a8e47234c5ff470b821a042c43b44db8a1a17243b2418989b612e40c446f9899a15c2365c1c30fc515562a685548d9306040ec46b18a1a048a357c3710c3d197627f86a28ca706d40dd822488c713fc231813d09150fee1b782fe825704ac1fd46438a9a168c2b845938a9a164a2f3ce4906ce35e414b870a87ef11641fb45b79a8a28622d7c5af116d166e085873687870f0c18645938b46367a2aac1cf0ff9029e4af81bb014e082a288c1cf11fd0836106895e8a13004c0068015102e0f9a1b0c5c906d20d841eb83ed19b50ff6283814e86c326541b088fa87f704c434843f986f20fe21edc0a5156d0f0e4b48176877f13e432e43b9842a1efa1d7c3091c110d2e15c83fc85f30d9c5874281948a1f1a088c1110802101c3a8411192f610343a340058052001449280df81be00a400285810772074429c808f0aaa044411a87390f221d0a088c08f0a7215540e888990f22228a06fc029000a044406f800a8223104c3ab40df81160be45f94005800a037c44182350e51001600580df02220ebc0e7834b077e0e0c11a8581011614e44f883c3058a0f6c1fd89fd05021cfc3c880050e810fee1ec85390e7a1d3c697865287b7076c3f843c38016037c04589f1022208d4341865b0eba190c39043bf846a08cc0e785810d9233dc3c886ca875f037c1d781118016022c06f83c30ed2073c088838306960efc16285810a7227c44fe8281113a1e4400288a087870efc1a580df0016073c088808b0fe2076c2c0876f14621e4470943bf8016044404580290aa2137c1df845710f609ec1ed8df2877f226c43c827b078600f4584839f16310d2e67680de8223037c005808b069604421d7c2350016022c1d7834b86962b7a1d7ca2b0e610dde02c86a2869709fc1c5851113f90446515888e800b1a0467c86830cd60efc21387910ce634f4002823913c21a4a06fc0df05f2002c083c08b123e2fca06fc5b701be0264049857905f2002c0e7859b011627c45f981070222) (ReplayFast.packedGroup 6 0xe9e12785ef14050e9653788fc87170e941c588d4874b21ec46f83a50e4229140858b6c874b084c2a681cf0122029a1c5c2130b250d760a180288693084c02f433d83ae278c5dc432b8d9622ca176c1c30fa505965748c2f02ca3232175c18f18f1010e0218d6085cb162c536403b842600ea16ec74d1c0e0434456425b972a043412d88b0821f1f5c087878885b3022c15940b1816202cc55342b580a2266a143c5bb0d49065629984fb0cb617c42d68a3d06560652130c6f109fa36920d2c2490011068625082c0833f31f40c7c3a716ee0e945b940418082063c0cf815b11a60ea4544419f95660ea4543418f9732059c0b08b5e82971ee40e18890807700ec05281e1163a07942b6834504c204060e481b102fe1a6a020c72307522d8c6ec8a8a8077069405281e503c215b42b4856300be092426984d1096e040401d8041031a1fec3fc84bb0f421fdc22a8547077627541308b431bea18c40a581670ba22a441d5849a831b210c4d8404181de1e7c0c68bbf0081063615683fa807712dc26884d30202106c01d844a82bb0eec25d403b883603bc01d844705ea010612480410d3206d44e3876311e61f1a020c24900820eec3d087e519590106124815909762dc40598ad8807703bc073841b096e0b145df8d8d055a143422382f5031e010401d410184920b140d781b303922efc3cf82ad05fe0dbc42081ad0342063c59e803b033e057201dc24901ce0404124828700761fec3fc87a108aa063201dcafd195631046528cb50076125a143c28704920eec40387a10fca32e2143c97112ee243449d85a1071509862d98698834b07842b1805f09a61344234419f8ff61fe425d87a108aa0eec0c6c9270485017e10a805f0a96011c2bc8523049200241ae818d0ada371c0de84b0831b011c2bc824900120c24052826101d20fd41ab83a9097506162bc824900120c2441d80e907ea0d5c18982c90fdd05ee0cf81c881e703cc6088c6f02ce2c02079c0f315b205ac5fe4159850e2272089c1c3022504d64fd879c80cf06c40d24047842a017c0f0804700ce15b42a58097152a14bc2658d2881e705a40b68ab080cf011c04b81e503c2085402f854b00ce15bc2c585a31a3e193c53f8a950a5e132c7258b1d0e5e0bb2033c21500be011c04b80a503ca07842a584cd0ad229fc033813501e606d425282cf02b20da45df8d1509ce11420acc54b012e29fc16781b5108205ec5df833f036a2c7439e40f3826a025c2668479012e152c53f88410836111c5568159067e2efc0798489030a1cf209ac4cd012e04d40da818d0c9e2c743f7824918da30340b38afc831b21040bd8bbf0f3a18e419f83f082f7140c20d81a301de112a09ac09708f2210420d8159177e18e419f817b01e7005c23380f3026905ee3ce8489030a1fbc1248a2111dd05661b6863881e706e45ac4067808e017c54a821503c206bc2a58aad0366379a023c0a503ca078410a805f0a9605642b6856b00ce102441f8aa90bee0f9c02380f302f60aec21d818d06460cfc460818500e606ec16c84c10ec506362fb82bb00b2140c25781a282f717dc15d82d081e70aec16880d10875019e0f2847f1415011e1f3869500ce10ec27780d101e60c8c19f879d07de20e4460887b036a1fbc0238a7d015e26ba079c2dd01a32c940e44067907e0f9c2fb82b502f60c8c3ce83ef036a06ec0de869b022e1fbc6ba80d1057628840c68773165203cc59d8c5518b6019c1e7417b82f60b7603981b500b21b920bdc4150d2a0ecc461817b00e606d40d2879d10f6240c40c42b587ce072408b8323056a163c22642b586ee07220bdc17b0dba1c5c38987190a921c7a0bdc10b100621cc43788750a9221e20acc1e503c2085402f854b02b215bc2c5858d0b46347c0bd83d5101a14bc00b839b1c9606d40a0872f067905ee0f2805f042a152c2b7858b1a3e168c2c681e10bee29fc397864f023a029415a82dd0bd22d0c0bd81691be905ee1b88349004a06b43594159842a017c05281e503c2152c2b4815901260264307852f05ca0bac1b8854b01260264307852f07360df40bd42eb842a017c0f0856902b2152c04980990c1e14bc1cc8d8a85cb0b9446c891d023a1fbc124884319610b96274839901322c8464b836500ae1e741728141036a06e465442e58fde09244e781171085056610a805f099a07842a585f714fe0564172837102f50b96327811d014a0baa16ec64f023a2d0c17282dd02ce06bc6fa42e5960e2a8c38582e482b3085402f81e103ca02942b48159042a15a40f084330832362a219c6290106334c5904345997e18a20acc4cd0a9629fc2fb8345023a193c0ac82bb057e09243b880c9021a1fda0bdc2bb059d0566327811d0fde1ba434a817b04922f34606887b194a2bf43a5816702b10d16266854b14fe17dc5548433068a106469085910392061421f82bb08a30cfc39e443f859e1cc41ae8342868b29fc59085f70b1e0d14694849d00b20ddc3a0443395521fbc1248433083234842c881c90f3a061447c843f067e1a9a21fc11708a110ce374887b0d2a1fbc20a84330b2213bc2d885e5142a198c4634433882a1a542c789ff06ee346c0e1879c868b07242c7837680bf017c2bc824900120c24074818307e90afe5e98bd7059a2a8a0c7ca750631057642182dd15f905662378d1a80bf))) (q (ReplayFast.packedGroup 6 0x12946b440e1846613e42f880e114710c6e2a58d668623134c28742fb82ee007c0e442f9934e0eda11fc4f7081e09fc11f42f782862b32081c4f502050b9e2d183e105cd0bc628f82e7869215ca172c09510250af61098554856f04541d242ab9c920c6a03dc54500f50a1620186768507119c47642658806283212cc5251951095e0fb89e2848f00bc325423b8ae2084c3c9805e844713c411d41ab8ba60f220d4c08b13e1066e2a682130a21065e2798a1283170a541b382f91aea0b92043c1d1032e066c10a854f0352137c0d5857913ce021c22f86330356065c0f281a909be00a40cd81d1031614ac467879b0d3a0fac3148b7515c632fc5d141ab832e07940d484df0052066c2bc821503a2279c60e839b072e0e641b08dd70b162c820d4c18b032e079403981d113c608520d0c27d008d066e0cb821503ca062c0e884dd13c601ca0cbc8c1012e2c742e3818b8392062c6958197016d062e0e88215048e298a0b9c4cd17e105b6109854d039e032c53f4167847a22ea0a2c40f10bd037e19080de8243025c00241198a0e1eb45798dd2814f147c296837f014d044e3af874906161caa081c173022503fe230848a81fb14f457440fb808a0aaa07cc54306ea1462077c0571cc903560a6801a815b2bdc0b08c6a813f298457b40898e22006a03dc2330386090431140799ca22642038c07100f22c7c0b38c1e80f305b40b48abe80e33204573816b180d01b60148a4905cd00fe4d1892f07ee2632019c1b30c2100c619b836b082e0a92010c09b005634aa00dcac3007e006c61b80fd1756110c07e811b1755006e018801b01fa03bc5d5401b80361a3c5b48033167201b407e8bab036230bc08b8cbf01ae2e5c61d807b069e09640d68c2080372b0c01f803101ae008461885df073e006c178836280370bec5618b39186601c455584d904ca123c00d8c3480e3120c1b1403f8d1e1a7a018c0fd022e2eaa010c145167200840d88c2f03362b0c018806d007e01c406b86570b7a06b430680ff01f62da45cb808901aa02b2038c0fd175606c4617819b158600c4194806d007e01c43128103187501c6038842d023100865618b39184a01e430a8ac3184a2ce4010807986521704313862106a6062c0908c3e8043309456180310652008401f8dab140a05b41b18167005601e407c8c330d1e00c45b4869f05ee027c1a881a1187d027e04f88de81f303f45d58257069a0adc1418667050a151c1c1845501361a3c56980e716d219945cb80f906a2126203cc031002a01e4040808316d21a7c5cb80f906a230fc15e8c3304ae0d3415b82830cce0a142a3845b09322b4c332419b869e30ea07ec10501f9066605086da828b0b7c56141218372308207ec68f166103c63028438809f27c46dd823d0d061a3408286010c0a03c412681c1017e088c0d34035837212b200fc523003e050c55e401f8b120f3c1908187028a06d400f81970906066c0db81b9089e0c2469883f51b520c4c627817704be048c1ad80210242013a00fc145036a0f3c29385230a36149419084ff030e0614627830d062200d40cc81ab04be05f400f832d03720d641aa812301fa36620ccc1b5062206640ad8176828b148c0a283cf09fe050c0d489e504320ccc0be43cf8286008a1c5ca371a1d044e11e811286630f041fc41858916161c29741358016200206cc483054902de0e8845c8083010434c408d88062fec6b940378196011c0088015002e00dc05b850d197a06fc0dc84a101d200240318d6d062a262c08f81b3062614fc0bb82c906620d5c12f808d01b2019205bc037008e0044291851b002a005c09a817d092a34c44c583f5096a14fc18982cb016d04d601b80470af205dc0d283110a46146c0088015002e0c24698898b07ea12d429f831302c602de164825509520d5a01bc0470022005400b81b5035e06ec031817701d200240de8d97061234c44c58d6d0636048c1fa853f0626047c190803706b60cc407d8d4d04bd01a62a58574808f011c47d853900d223542ab88e680d301a404b872080d3011c47d808f00d2011c47d887b046a2fcc20388e680d301a405b86fd11e102de02388fb10f627c4346860506ba042c09a40698bb6011e034872110f6011c47583cf016e23c429986fd11a101a604b88d5008e23ac1e7887b022a0ed446f404790f6011c39080b711e208d403483e111aa237c37e83ac80d3168c0348d5f103101a602385a300d2105c6c54069808e1c8411a83cf0216093c30481e9016e23c446a8185119a13dc4658323118d011e2d183cf016e23c420d8047152e213c1c58819039a01a446f887b07e2285c2fd860b1baa112a1f8c0b711e2168c0238a97109e0e2c40c88df039a15141e7853307c2235450b83750bf2378c33c4069845a21ea023c8df008e213c43d822d016e23c446384f7079e14cc3ea88e6808f025c05b88f1118e2354034840f11aa237c2bc80b711e22d5c47b86310b9611d409b8acd008e34aa1e7c3cf1032090443d437986f210a430943cf84720f3c42782130a9a33a21e7c23d10f50eae2a586f8816f0d2443d83ab103202dc6958b1d02861e740e481c30bbe3094266814d11e902de1d5881910f6213c124822d016e07040e487eb028613fc5fb88f4816f21ec1d5881904820d2463081c30f3a050c27f8bf70e2202da1d5c3490aa9) (q (ReplayFast.packedGroup 6 0x79431d8a7f15560aa404b861f067219b419d8d9500e50036004800d003a007c0ff81e500d9007e0be800d001200741368c9b15ea0b5c6688c9e803b05f41098643085e02042a9400d89ba120c5664009801a084c00484dd001200bc006821302fa073c2a7801d008a34dc0aa849f003d00c631d8030803f073c26f86bd003e021431940458426153c0fc84df08be06fc25a4031895629fa00ec1c902fa00340178009006202440e7802d0a9e007431d8c2913be06e40ec401d839e14941e1801d1a6d00c6016854f04260724018883b1466026c014845f010a233c17d4031805a153c0e780930736007410883c30d6900762a781cf02aa06d424f898b00ee14ba00bca23003a03843a54009805e05f40e780170a9e0a0c00482550c7600b42558b2a801305f400b802f001a073c0188bf1005a002441f883b0c3e024c1cd833b126e1ad2004c02d17e20a0c2a781cf012e024454a865f131628246c880088063022c00b854f005e00341098b7f0392233c68f845f02ee13f443f4017802e0e7c00b826b0019005e017800d042605f40e7861f002e07f40fc81510062025c0168093102609a429180688063025c19d83171bf2256c297401782fa187c017800d0426073c01882110a36043c009801701f6025c0228068821f187c08781518f36054425c89f482a300a44d0850d1492130c670410f8e3a0db2034c4b905520ce433e80b0806306d4006820102fa187c0178213039e06bc0a889650c7630a4255833b0cd21e6c6c68029138e071450f402f83ca00360e780cb005e153c702815503ce30640878031001a087c23e80690c861422087c1550a9e032c0be81cf183200c410f879b07d6355c64f4031839e0a8c087402f82fa073c138820b040e15346a4802f0e5a0494217803102f2011400a8c29022e334455b427184e213740e7854d0c0d09d616b8c9e84e306ec0d885de806310bc0658337164a12e4018859119362bd416b8c9f08820fb2022c04506d909b604585be84d7084c1f5426396a62a6a07dc013001e03ec73a425382761b220bec2bb002a073c136801104d605f4004825282fb0aec1368011002a073c0be80cb04a71ad4160417d84d6073c0fe868702fa06dc0f28076849735a434b4237853e083200fc4ff003e09c2110c101049106b60d6869a841b168c1f082f1139107562128429104906763c281150f95065617688a6830b09ac13984b4829f06746cd404d957a00e426e403f812601341b9837d072e3464037826314922684238803e8227288c08e88cf03922eea026c299144e17240498299144e025c3a98099102607bc0268d1903aa26d4131831d1cae1434524818519b229dc29b8113029e08dc3f6404d8532289c04b875303de08344d081950a8226d472b850d1492136c53b81e1098a01340a7420d85320ae41558274832b0a6451381e509b5064e3d686650ba219ac3548e5c83230b8c0234187940e135a087c0150f7e170a046c08d1342153410981cf0ca60832046c08d0fce22d40d4868d0c0a221c45a8233011a043c014813703521a0c2f881cf044a05c44b989870f22070c2be8190811b0d744cb899f09e20d740468193116a061c39d4193812e06a44c389590d060f4c1a3410f811a1f0c45a81a9039e043c4cb808d0d0608cc5218403080e256404b873a821f1a3430286830be21f3c4bf81c3046619fc09c84f9047227840c8408d835215440878097107a261c04b868119f202344038e4e821f06a40e7810f0eaa22e44bf410f835222d40e7810f09e21d6c0c3c2350c6e101c4c3410f930a22e43ac40e181c2043c00581a90d1a18141ec818710e21d420c3c24b0e19043e04b80e1030e043c119822f032a064c43288110ed9065638386c30e01064e0c38050821f002c045885b09f22fca070c1390016022c11b84f9056610344f886830d1a196c3028d2d115e03844fd40df81be04dc087800b09ee022c0c98195046e14ea0cac19301be04dc087800b011608843838233038606a40ca86828443037c09b84f70016022c0e7840b05b21afc11985390352361428a89eb0e09064e087800b0aa2064c36681a908161a2c301801d038e1bec21a4193801613dc06f813708260b6451d823503521a2c301890f0edd043e19089931236064c3678789021e0cac190853104a618243d185ac832713ec190891b1326037c09b85310b0616b4302868303261c2466081a90dc5064e29888e3032605c444b81c3114622ac422822103521fe20d2c579034904a60f784d6816b04a400c40b18bd202c405a42db911a28b41e78e588253033c09442b189a6270214ec2f51c1902d654980b516b9087e24189e8841f187c68e82da8147087c04785511c4e0ac41a6820f0146025c1ae83d90df613d4376420f841e389c1a78029012e0d740f184c50d7d083e1d98e27069e087c0478bf3041e0a644e4837f06ba0a7471f434f85620f1c4b842b185620d361e389768563115c2788e270766023c15885391a1a04dc04b861b000a33b40ed871c856313c431b821f9c4e025c1e3821f0e7d097639f84111275010634c82b100820f7431e861704ba2ad20cccb81021a0662073c0831af6039c01043378286079a199c3e306910cb63ee81c31161056e196815b175205a45d7415b82be056c5de432d973a2e6c0b18ba6803b1f6c00e86c08653) (ReplayFast.packedGroup 6 0x53405d87d300f6141c4c440bb817202ec01b8071011213fc2878311049615b40238097007a251c1e88aca817701bc4c14071817215340378037001a260c1888071006e25ec08a8051017501be05c82bd105a0344119806f032a05b405e8533006e0464712416d80de1f4c29980b900de00dc04b80bd0482330448889470c12216c52b865b0a26011a068c7d300df00dc05c824103d201bc48b80d112f6025c4a38115076a259a068c5010842168c068824901d23482037c32100de00dc08cc09706f501be01b809700de251c13f8989149e19842f28b5712cd01be01b8241096e13240378047012e02e42a58ae112f6251c4b3867313962a0a063c42d0f7a071c0ce83c1121102f627c87d28177259c1d288608173263405d835d130602f44c6800b03521a0c04780b8817b263429c80bb001606a4341866b0cb6023c01b8223131102ee72d898d001606a434686050d0617c432d808f114e26243e98233032a342c33f8439130608e443080bb0051013e116804e817300dc48b8097047e251a004c1430de2024427f81d11a5600244028039030239a412b824a8013011c00482ee8163134c2a68ae080df12f44c3403782fa00dc037879301621d1c41688a712f62c8c4b3406f914e02c40378987105a12f408c40b1857a05f2037c06f130500de0bc8047001a00dc3a488a9042a00f408580e1153a02a60e88344806f00dc006804700de02a43a1882b11462504085803d07a202f42ee8b3e815300dc0068047007a02a43828891101609f41e88b4b0c6a176405c80a1112902a60238037007a003405486e10dbe2074085827d07a22d12054c0a902161d1a054c037008e02a41e883c5126102a60b68241049e182c2ea8e31008d00de01b80470392065402f80c6806f00dc03780b1001a011c243854b1a7e047402f80a9077a29a2058c03704aa02c408e83230b46105c1f08b208163003405880a9812602a2058c733066602c201bc06f006e161c2c5850109b20d242a583d505ce15cc08e800d008e029417083970a5e07441248a691266208407a827b048500de0068189027612ac01b819b073a2aea0cdc00d031204ec255803703ca078c0cd858d0ab620320cdc00d0b22029420b811d156d062602f81e70a4e074c2558377051e159c64b405f801a017a037c06f028613fc0c48a0103de28744da8045001a026458186bd07361efc18e8691042a06942b18130823304644c4418980de05f417b8747128e259c41680dd114d05f60bc898c80df05e44c6806f02da134c248817d1c92179c72d885b128e259c4c48987077a14d42a183fc82fb01bc248816d0e8e39544a383ad12cd01be0378b0b00de00340e487d3122e1d1c41688a705da395402482411222337c4eb406f82f226340378111046e0e12037c8a702f205f44c6800d0fa620b44a3842b00de0f841de417d801a05f4120882c82fb1f4c29a8e5b122105e600581a90d1a18144608861114e30543a340f7801a0d9c2a781cf07be17f414a85250f6a0822046c4f101ed00b6016808c82db1d1c11a88a682af135c43e41558d8a1c9206fc0df0fe905460938004821f00fc00640ff8a0e266207dc22d0f5d0386023800d007a20041248ae881bb042c5228a6b167d03462bc89ba8137028c0844085801a002a018c0310ef101de20385ac80eb0a541a1407189a62b82036c5a306920eaa035c45900e9011614980fe806313d4435402d805200340f2802c805f13f44e8402d82ae133c22f802d090a161c33a854f11ba0c3c15c8d18805b153c33a80cb051a117c0428d18803f0ef45ed401d884e150c200833104f22422006c047001305f4004800d0426007c016802f03ca00c421d8441008a09b400e80d100d61bd4002406b8a1a13745248070803b034419f832f0e72342400e806b0a1a062427287e8808b003401781e5042600240be8045003a0a0c034846509560faa034c157141101162a7802d001a00bc00f803108760794109817d039e011452d83ea808b0344233846508be140c26f84af185201640d14031801a0794109800902fa0b4426f84b3005213fc46781c9058d00be004817d05aa0b3c006821303ca00741b6402d8b0e0034109800902fa0c5418982cb1a76095200fc00d04260fb40068213003e0f5c1ab401f801a084c016801f023a0f5c12d802e803f00b4004817d001a007c167821306d20b5426f8481129500be004817d057d007e016800902fa0b3c0068213005a00240be801f05a900b6006821307d9007e1b4801d81ba137a006c00902fa0e3c1d880cb003a0dc421d8b2506da00240be838f0762110406581cf0e7217342c9800c803b00240be83b106e200240be838f0762032c21d8b2506da00240be838f076211040658d810336003626f8b7f11150026004817d039e00342a7801d08be007c10981fb03fe0c3c4b2848313ce18ec0438a2f07361a241e78c29054e076200fc45f0a9e073c06589e7039e18ec1cd87810d110076006854f0012073c00e80cb005a020453f839b0d69007600e821309bd0076006801d02fa0a0c2a781cf05d200c200ec54f039e084c0b68d2701960e541ea852e801b0af400684d9090e0954004817d039e007410281ff0c76326c57a8aab04e9007600684d9090e05f400e8c9b15ea0b5c66884d4803b002400684d9090e09540be81cf0406)))) (q (q (ReplayFast.packedGroup 6 0x1dc057803706fe0df404d8531013202d437b8be88183025c03b40af8016026c27b807700a611ac2a8808b03521a0c32d8085039e025c002813708e6276423b845304ee289c06080af023a0b7426b8bca818301dc04b805303ca0012057c54f019614ba04dc0531256023c4f886830cb601dc0298d2d026e048203bc00b03521a0c03b862d07a6286401b407780a6241402981a900ee075c01b837b0f2224ea03bccaf03521a142988be9006d014e03b800b0116021400880530aa211ac03385f701030a240088849103e079406587a502ad019e00885010bee015435140538016021400881cf00ee06a4341866b0c5a196c045850108d6154405784f108ae293c6968277026e13b455486a300a60064040803700ce05c40da81b709d634dc40380a31431019e0e780810a02004410c8067035e34dc26b82c314be026c1f440bd8a0210641b38341075e3562057c0850022002c05781a881732fe446440af81461a0c31680371432257204dc367060101de00581a90d06196c03b84c7015e026c05e8d0b10d502be03b800b03521a0c32d84c71a1622da03bc0770172021400887b9001602bc060803680ef01dc005809703521a343028683098e031c448823f1105031e263809b018e08fc42b40c78e1e214a057c46b11d101de00580b9010a031c00880af1b9606a4341853100ee00da057c085018e004423580af09ee0552057c5310172002c04581a90d0a1a0c32d80c7010a00440688005026e026c23b80c9015e08f437540d18efe032437f40bd835203c4346409b8016022c23580b9013623a45f9409b8136014442d80d1001606a4341865b0116001410d83888137026c05e40d18022021205ec0c7010a02f444b801102a1032651a8036818f031c00581a90d1a181406480d108221b52068c89101b61b1a064c00b03521a3430280b901a2032444880db82961df2068c00b0116209c5f940c983521a0c3168280818f002c0d486830172290c00581a90d0618b432d808b04ba342c3ae8a4512b9030620185588173212c00581cf017211ac06085cd0192031c36840c98afe002c0d48683039e1a0467c866b10d1031e005808b03521a0c2c080b90f1e0f4c2bc862d0a9e175c1578453113a05bc3e340c18172154408487b70f2d02e62358085002202e404b80de817302e405ec7f1010902e6042801108d6003c04b80051b36225c35f40af898e11ac0ba80b90f4602f44fb80ae817b22445f9809703e102e60ba84c708d61e8c44180b9015e16d41c385e2815f02e412640a78022021a03ec2330e2a04ca03ac671142d00761e0801c80cb023c3e4405782fe3562022c4ff03ae04f40c086971cd101061cd8668806707440738628805f0b3c17f8046804b1e4c4b9401f8a661962008c02507c600442688d2703ca297409f85290a3e054c0198072802300941f18a5700220a540528099012e00dc52e837d0a5a147c1b98491005e007c277858b0a020d942b784b702220ef4022853300ae16c42d58d11008217b43018cf90612340c05f81df1aea08e403a835f086e357416e40578da60a440c986d0808b04743a5832b17750106008802509220f8c04b8a57052a29741be80a5005e007c27785010a5a050428f858b0ade04441de8099029e0d9458e8373006e15441c182c50a6634441848d75053a0102017c037008a1094124811d005e032425d810d07822f6a017c11d005d0116124811d0fee0632017c25b179d0096008800b005e025c012402f852a289c29683df051e025c00883b90315009600885c9042a288c08e8bc8803f026420e84ab03b603ba00bc651121e1d8200acb89179e02bc57f4011857a00441b38015012e044c0128017023a019401780a3003d00be049809905fa0e5c5038c5701790096008802503ca00ba021cba517260fcc5d0402f852a370417e8974804b004414a841d08920bf405383a2802b00441b38097057a04742d28c9704b60192008c0110a020a5420e801503ba034418083e302510056008850110b2014c20e8295041233fc72480f7004a0f8c00a40259a620bfa00ac093039e00dc1cb86b50b9e032c189811f043a0d640f2811d0b9203d463d830d00ca06a423780db00ee1a0a008c011083a005418f8ac6802b004418f8011052a10741a080750b0e00542828097027e003c02b4015852a004415e84d705860c02008c02f1b26031c00884fd008a07941de868f14d100460178d9306fa004400a82bd004a0a5420e82c501820d041848d3104e60c0426b848f0a9e06140da811903ee07fc29785cf0a16018c189812300fa010c1fa41198196281a060c149005e0df415e82950b0e0cd408c84d70602030429081e704020fba060c58701810466008801506961ad2017c37d0022005415e8295083a216401783430b0e34c40c38300804b0a5420e802514ba0f8c2a685250a5a1ed41a0858b06361432012c025052a107408c8859005e0d0c2c384d70f4a0c7a08cc0971ae9009614a830706020e5c69881bd00ea32f401284a7140e1432089c5c90225034614a841d05e60c92063c63f031502f61de8bde81771e4401b40b983861ea2037c3b1008d00de453806f006e260a038c54b0b4608ea01bc0b9017601b401b809700e209042a2885b02e602f406387ca817b0ef4215407180e220b2036c79300d902ee038882d130e) (q (ReplayFast.packedGroup 6 0x1ae000808680b7074402d406983a223444d980e280cf02ac499405b819e08aa016c12b0031000601b81d10c52000401f809b03a202540668813017e016c033802d0af201ac4f3854f099e01a4343838080d7018c06b80a300d601da033c1d10002002402d81c905de2c7424082150bbd016e01b8097009e100c29a80df00b616ac67c8079010200a449f808a80b7019c02d407983ae01e41138239012e013c01b805b00fe08cc201889d0852150c143859e80ff037c04b804f0a6a00dc20181d700f2089c11c8009010202d468d4079806e025c02784030a6a000402d807f00f20034146848b026e020411980df026501fe06682e5000101e606681d7006e025c027800100c6037c0068d19045236f4318862b0356035a02ac02b029d000600080a70102002401b805b009e100c02a406784660202000c03701de016c27c8533000201e411981390266100c04b807e8003019c20280ef0a66016c00480011139019e031830b080a03bc22b8533022237940e586450ba6065c0b8894c805b162c004802c80b70024013405581de255c000c139000100260048239117e00dc05f805501c2022c0fa80768013025c45f8037017e015400480ef03a20894031817108ae026c070805b0cde17b4682807680b7065c03b4055806e0024077806300aa019c02d806100ee0c2c042802903ae08ac0b886930cde17b40a0408580ee0c2c00480ef08ae14cc04285170396295411385ed04721aac512405b80b60182042c07706160444045405b884a016c3208651012e02041e6804e80b7021420080bf00b6018a042c0770b4a139a02dc30b135237940424055959e06dc0d881a680470f3c07785330102014c05d802300c2045401b8935011e10043244023804604ec02a850100b5038602a8501012202545fc801918ea021a02dcc2903ca31d4070405784fe0992024c0570092016a0a0c06119c6022a09fc01106dd04f625b8c5715c21534094c833097a20c2033c401080a019a023c2cd008d048e16b804682430b7c023403d807a011a08fc4c9008d0466164804682270f1402341118a860de2087c2f3094501061338040807f124401f410d867a33a2083c00d026903fe46686090ef903c6083810d01fe004400680f0821b029c07f410780ee104c03240ff809e104403240f7841e011a07acbbd14f22ea4249897281e30854070407d8216191a000c00100f903be000899c81cb000408740e18002038200bc001002d00fe000803e81bf000416d40db8002059a06bc001134103460008dac8193000411840c780021daa060c0010e6902ee00087f2817300043e040b58002233a057c0010f55028e0008a4881370004150408f80022232045c00112f10216000896e8103000445d407f8002241a03cc001110901de000892e80cf0004490406580021d82031c00113450186000899480b7000442a405780021dea029c00110d9013e0008960809b00045164031800209dc13f899d0286201423186f1009900b600087991c8e2672014c001106d009e00087ec801703fc4cb400583862052000c027000a000427784fd005a023c5f9885b012e247a000c001000a009c01483ff06ba002c71f8559005b0014013835d135a00141ae861a80530ffc1ae8085001606a434185310022108401b85f300f201dc4a84001800a0d74042800b03521a3430286830aa2009c29880010052004442d85a514ca1afc2d680790b5e00c46bf84390da900a6000800506ba009c2a8800b0b4a38fc53286bf020d0006013802d000a025c1ae8029056a014c02d802710b6014406b800b03521a0c32085510a6216940e48e3f0b2216b401b817700c6018412f807f0eda283c00080e8805b001404b8085004e023c2a8802d1296095467882fd06ad00b600581a90d060d740288531012e216c33580851c920a5c5608309005a16b43468605009e16bc02b886510e21dda02bc08f087208f42e2404f810a39241ae80510aa213d402787d90f161f343ba404f9c92141c358894a805b15fc3c687e1108d009e0478539005a015c0138e3f16160192013c057000a00b427e804f010a0a5c0138d2480cb186c4f6405786ba0012016c00506ba023c4f88097005a1fa44ae80571c7e24ac2078bf3045e21ac0e880bb12ed015e002802d012e02146bc8e49006e0c2435c8056805b001404b8085011e27c4341866b006e00b46bc8e490612015c214897312a61f1a02bc08f13e21a0c3208065050a201a016c097011e38fc1bd8bf3000a023c4f8868119f21a0c335800b1096073c72e802c809f00a4002c0850102019c02b804f000a023c00887a312262fca040c057009e00144c9406780ae013c002899311d2028c0478949000a019c208895480cf00143ab405780ce015c0054067809e023c002808b0146019c11e85eb0ead019e00288b2809f0014027832b0016073c47481a90d1a18143408cf90d0619ac2f88005116626643f189f3046619fc04582391cba0394113899713c6153c4be404f8016001404785510136140402a8085012a22cc027808b01720204033409b8136025c0028901006e002c0d481cf0f2200144b8409b93fe002c0d48685000a14c404b89010b2e0014045822d1165022e002886680ef0f2c42e86830c5a36fa029c14700510016005808b03521a0c32d80530182001409b8d2d0d0a) (ReplayFast.packedGroup 6 0x14e1f28000809f15a4000404d8b460002025c563000101262af8000808f0f8c000404589a20002020c56d000100f62b5800080730f840004019825a0062012c025000100ce0f28004805700840548248804f017c002401b8002168c1f180090922004453287f10a0604ec0c08059016e068a00bc00109fe168c002805f02860f94158400d885200da002c001057a00dc00280170236003200bc0010056009c0dd801b049200a40d8814d0bbe134400b400d801a019a015c00503aa009e0068c8b037606c4452400d801a008615e8000801b003425d80210482361a010c00d000a1fdc40a82b70ffd00360008239000a15e4699869b1a5607440148083036a049c0158019001a02ac1f1802101ce03ac0768033035a053c2d4855d0ace1a1c4f78a7503e6009c0948888804f009c61e4033800200a42698030801b0004695802b04721a6c0938d33010600a40068a5309a6204c7398576801b02ac00082390d3606d400d8d2b005615e46998083024e006400681d10066156c343802909a214340d68d71007202b40b0859918cd00e65468aed013e0ea44b9403384721a6c0d686b6804f006c0b18a46801b000411c869b1a56049c015814f1a66020c00c857714ca009c07685f6800b00042d18033007208e400283e51802134c2b9851b001a34cc34d8083024e00ac2ca8019029e21042fb400d8002001400680330f2635a401c87fb003605340618814800b000401c800d0066168c01484bb0196044c01e8af107c21e8400287f9023e068457a8aeb048e342406c4005800200e40068029007a00cc0a1806d03921d8c6b487fb15ae035400240398002003401c80ab049200a41f280a9156d00e6000800d0066168c01c81af0196010402283e103c600040b2856115d2087c6418047024232140878c86808b00042b9854b15d232240918191190a34746414041800200341f280ab0f0d003600085a31abe0f940064039800200cc2d1803900da35a40528787019624cc21e85910902177a01cc0010072168c5268d09000200cc0f18a4d01fa006c044854b00e21e4c1b682e7055a0ca403740398066352c09280fd003500ce00085a300660f945644033800234ac2d1800d019600e42a583ab0ae60f8401987a10ff200f40d08aaf15d604e41528d090ec500e60068d2b0066060c01e82c115d900ce0068d2b04922a62018c50f00a100a6000834900522c7408085de805300040e880290ada079c01585790ac200c401c80330a5e0f5445e86288073000401884cd005215b42bc81d103ce15842b38b1d012e2a5429780390b22015434d81bf04b100c600080290ada07440f385670af200c404b838d0073106c1f34031805200c426c40338a520e5c52c4031800207442b681e7005615842b38579090211ec532852f07262962014c00d0156017c0148031000201040e881e70af21364222854b07aa087a018c001005200c40e88b1d003615e46b8803302c22bac08c8aed09b2152c556402983a2079c2418029156d00ce56b819118c500c60068221035900a60008033012e083408e400980021634013856f0a3e0022013c0010b1a00a42b9854d082e107c013402f82b2047412d832d0782108c5ed40298742105c20e802906de00ba014c0010052158c2c4858d063607843cf402980be000420b858d083e00a2004c3a1139216e41b78001074616344e4804b001200a62b980010a9a009e08e83da8013079400083a30b1a00242b7854b060e03da004c00107461634004805f1591002600083a30b1a0c6c2c4802f058609bc56481e10ac614ba000c0010012009c01f8a1d1606017c19b40278002002401f80e5016a07240438215020e2b42004c001012e009c01480810012019402980c9017203bc29980f10b06181460a40278052009c04080af018e03c407780650a660112014c0f101de00040088029018e009c0318457023e0efa014c029000200445bf40298052000400884de805300240008011001a04d4124805f1919008e1dd85b70489000601c800101e2013c04080650a6a008c004804900a5008e01c8001009e019404080d101fd00060278081005200e4006800100a600c403b8023004e013409b813904c203ba026c10300c500c6000805301b602ec0408535081e343c0688535081e16c42f2809100620132014c02900d6014a014c081005201840348077081e013a034c1cd045a085c12481350072085452585ad0c8e17e40828545013a24ca030c217049204d401c806100d202d40e4838a80d3085c0114061842e092409a885b00c20f3c10a86d71092137c5bf8c8c80c302d401385ff00c5013613280368093042c07d40458b0617d42d68609027210e45288133009100e6026808f00c613d42be857b009e022c01380df00ca002402980db0a8600e42ce84e1014639240a1800d1b5e00a413b81cd01f100e6352862d1489005e2148972801300e4047806301de14cc00480f100ca020411a85a70b5616b42cb85d319f218bc022808d01ae018c004800d04a601a404c85950116005c0304069801a0024032853301e201a4030807904ee02f40604079809e1eec1c840458072023c00480f101de14cc0408065046a00a4120807c8073074419b82150012003440280d7014600e411c8065010208d408583a68073050c00680451a66020c01c851d0219))) (q (q (ReplayFast.packedGroup 5 0x1f7441782d30466389200dc02103920004013806700a604f4012801b113900960508025077602945ba40258012224402c813d00a6072401080a504c600ac1208b70802b31fc0528b7901662b92001cb6716f200cc0af8b62800300840008013163a0724018811d0005004e12480110392003a008c8510025000601080090002004400a88230ece20a40138375077608cc031881b109a051200ac001004e0024008805300b2072458e807f0036028400a83bb19d6052c4ac800d0d41006e3e38025001a01ea00acb8f16ea058c5b540118012224444e8021004e019c58e807f077620540298d6b11690006004802700a6016400082490022224440a889d116a18746c3814d077632d40de8c408023009c0008851004e00040e48249001f00cc0794009801e002402a80268013009c04b800900360052004c0270012011c09f83048013009c004804b012e0e6c14580150af212ac049813100b5002602080090746009c008803f002a003c0198a65163a02640628502802b0084016842d00e200b44728027049200b402380a5002a12ec1e08bdb171a045404b8198805b00b43fb841700ee00e4035402d804e011c12480a500ee063200cc0a50319004e6c38814801f009c027803d001e0c0c013858500920a6c009807901260e6c307852e802700840168093004e0a6c2c28049073600f40278097051601dc052800f009a006401b81c9005e01f40378012805b00d4013828b0536025c00885850092162c049839b005900d60078027009e00f4181401381ea2ed2007c03d001e01a2001c25b0005003e01382b9008a00442c2804f009a012400781c907aa00d400981d30a5e00dc18c839b012e01740198083036a2c74069825b008600ec0b48bb3176e2cb463b8bb080772f7c193803a81070724022825b02b500d6013858d007a0be2007c0270572004402780490b16025c1ea84ab001e04ec34881b5006900760068083005220cc40a8059105e20a408a801d006d020e0068833102a1ffc0138059105e0adc414400d801a141c0108834801b003430e408181422272039c03300e500360a682410a0e00340f680a112ed003609786ad0a0e345c0068976807710944a140058076001203fc69d0009012e02580048093012400240418082001201ec03d000901de04b8116808b01dc022802680fb0bac0cf818f1b4101e60f0800480ef019c08d4071812e0472037c89d1702166a036c92b0a0e24a2035c04d0895013e027800480d30024161864d06fa0e8a000c0b10001019e038800080cb0c6c000406394ae0002030c323000100ee01d800080bf210400040598f26000202ac4e30001) (ReplayFast.packedGroup 3 0x6bc0d98061002e017c304817b0c5a10c401b880700da015c00540138042004412480150026014c00c4015953e2f44019816b173d004e0108011022a20bc432822d039a01d44b640038012008440a889100262272000c0090006052c0108001102a0564009c023006d0006004800300260004195814b03861f1c010876701ba0eec08486d4800707240018021002600a400d80530029006e0e480030026046c5de805104b5004e010801280070024000801b000622cc4c78955022a309c4b840038002006c01081c900262c740558003003e020440a401f8012216c0128009022a007c3dc8c270f8d0096004885b0e8a)) (q (ReplayFast.packedGroup 2 0x2c6c006802700120084419868f152202844b940038472000c0108b1d0d3602ac5658a9103d6008400e81b9163500260058064800b0024002400f80121e82005c04f0001000e01080108003000458e810100e5000601082490022003c00481c1004e00840088249000600040748013020a011408d811704a2) (ReplayFast.packedGroup 1 0x4003800880030084005824900060004002815d001d00160748004801715e4004c0050001000e00180410001000e0018afd037e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22620 : (runProg 6 (evenMask 217) (s22620,get4 s22620 0) p22620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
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
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h56 h63 h64 h68 h74 h76 h84 h87 h90 h94 h96 h107 h109 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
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
  have u10 := (R u74 Z440 74)
  have u23 := (R u87 Z1129 87)
  have u111 := (R (R (R (R (R Z2453 u79 79) u103 103) u107 107) u109 109) u127 127)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s22620 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5429,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1376,Z6268,Z1376,Z1376⟩,⟨(R u62 Z2351 62),Z7516,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3591⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z5601 u96 96),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1731,(R Z6720 u68 68),Z1731,Z1731⟩,⟨Z2599,Z7732,Z2599,Z2599⟩,Z3858⟩,⟨⟨(R u7 Z723 7),Z5711,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1867 u68 68),(R Z6854 u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R u126 Z2818 126),(R Z4981 u96 96)⟩,⟨⟨Z1054,(R (R Z5824 u109 109) u117 117),Z1054,Z1054⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R Z7254 u28 28) u111 111),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,(R u62 Z3193 62),(R Z5237 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5467,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1470 u61 61),Z6432,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 Z2394 126),(R Z7568 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3663⟩,⟨⟨(R u12 Z503 12),(R (R Z5625 u96 96) u109 109),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1757,(R Z6788 u68 68),Z1757,Z1757⟩,⟨Z2645,(R (R Z7767 u28 28) u111 111),Z2645,Z2645⟩,Z3880⟩,⟨⟨(R u1 Z828 1),Z5736,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1924,Z6903,Z1924,Z1924⟩,(R u121 Z2957 121),(R (R Z4999 u56 56) u120 120)⟩,⟨⟨Z1118,(R (R Z5866 u56 56) u120 120),Z1118,Z1118⟩,⟨(R u74 Z2180 74),Z7405,(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z5260 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5513 u96 96) u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u63 Z1560 63),Z6516,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2497,Z7601,Z2497,Z2497⟩,Z3735⟩,⟨⟨Z609,Z5656,Z609,Z609⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R Z6807 u68 68),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R u20 Z2675 20),Z7801,(R u20 Z2675 20),(R u20 Z2675 20)⟩,(R Z4924 u96 96)⟩,⟨⟨(R u90 Z907 90),(R Z5762 u109 109),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1971,Z6980,Z1971,Z1971⟩,(R u63 (R u57 Z3029 57) 63),(R Z5029 u109 109)⟩,⟨⟨Z1182,(R Z6000 u68 68),Z1182,Z1182⟩,⟨(R u12 Z2249 12),(R Z7445 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3375,(R Z5279 u107 107)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R (R Z5563 u56 56) u109 109) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u1 Z1678 1),Z6628,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2541 121),(R Z7688 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3782⟩,⟨⟨Z667,(R Z5678 u107 107),Z667,Z667⟩,⟨Z1832,(R Z6834 u68 68),Z1832,Z1832⟩,⟨Z2720,Z7851,Z2720,Z2720⟩,(R Z4958 u109 109)⟩,⟨⟨(R u20 Z976 20),(R (R Z5786 u56 56) u120 120),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2041,Z7203,Z2041,Z2041⟩,Z3105,(R (R Z5054 u56 56) u120 120)⟩,⟨⟨(R u90 (R u74 Z1317 74) 90),Z6100,(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2280,(R Z7487 u111 111),Z2280,Z2280⟩,Z3447,(R Z5299 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5434 u96 96) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1389,Z6300,Z1389,Z1389⟩,⟨(R u62 Z2360 62),(R Z7522 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3615⟩,⟨⟨(R u65 Z424 65),(R (R Z5609 u96 96) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1739,(R Z6751 u68 68),Z1739,Z1739⟩,⟨(R Z2610 u122 122),(R Z7737 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3862⟩,⟨⟨(R u12 Z765 12),(R (R Z5717 u107 107) u109 109),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1871,(R Z6861 u68 68),Z1871,Z1871⟩,(R u63 Z2839 63),(R Z4985 u96 96)⟩,⟨⟨Z1077,(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),Z1077,Z1077⟩,⟨Z2157,(R Z7262 u111 111),Z2157,Z2157⟩,(R u126 Z3198 126),(R Z5241 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5478 u56 56) u107 107) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1497 u94 94),Z6460,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u63 Z2413 63),Z7582,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3706⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R Z5630 u96 96) u109 109),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1761,(R Z6793 u68 68),Z1761,Z1761⟩,⟨Z2656,Z7774,Z2656,Z2656⟩,Z3884⟩,⟨⟨(R u65 Z845 65),(R (R Z5744 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,Z6920,Z1937,Z1937⟩,(R u121 Z2961 121),(R (R Z5009 u56 56) u120 120)⟩,⟨⟨(R Z1127 u94 94),(R Z5942 u111 111),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2198,Z7412,Z2198,Z2198⟩,Z3318,(R (R Z5265 u56 56) u120 120)⟩⟩,⟨⟨⟨Z267,(R (R Z5517 u96 96) u117 117),Z267,Z267⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z6532,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R Z2502 u111 111),(R Z7630 u111 111),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3742⟩,⟨⟨Z623,(R Z5663 u107 107),Z623,Z623⟩,⟨Z1820,(R Z6813 u68 68),Z1820,Z1820⟩,⟨(R u20 Z2682 20),Z7813,(R u20 Z2682 20),(R u20 Z2682 20)⟩,(R Z4928 u107 107)⟩,⟨⟨(R Z913 u84 84),(R Z5766 u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1976,Z7001,Z1976,Z1976⟩,(R u57 Z3034 57),(R Z5034 u109 109)⟩,⟨⟨(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120),(R Z6016 u68 68),(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120)⟩,⟨Z2253,(R (R Z7450 u28 28) u111 111),Z2253,Z2253⟩,Z3384,(R Z5283 u107 107)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5578 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1695 65),(R Z6664 u111 111),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2556 u117 117),(R Z7695 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3801⟩,⟨⟨Z680,(R Z5689 u117 117),Z680,Z680⟩,⟨Z1836,(R (R Z6839 u28 28) u68 68),Z1836,Z1836⟩,(R Z2740 u61 61),Z4967⟩,⟨⟨(R u20 Z983 20),(R (R Z5794 u107 107) u109 109),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z7217 u28 28),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3115,(R Z5222 u96 96)⟩,⟨⟨Z1341,Z6188,Z1341,Z1341⟩,⟨(R (R Z2291 u76 76) u107 107),Z7495,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3512,(R (R (R Z5307 u56 56) u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5438 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1393,Z6400,Z1393,Z1393⟩,⟨(R u62 Z2367 62),Z7537,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3632⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R (R Z5614 u56 56) u96 96) u120 120),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1744,(R Z6760 u68 68),Z1744,Z1744⟩,⟨Z2619,(R Z7743 u28 28),Z2619,Z2619⟩,Z3868⟩,⟨⟨(R u12 Z775 12),(R Z5725 u109 109),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1894,(R Z6872 u68 68),Z1894,Z1894⟩,(R u57 Z2940 57),(R Z4989 u96 96)⟩,⟨⟨Z1098,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1098,Z1098⟩,⟨(R Z2162 u10 10),(R Z7291 u111 111),(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z5245 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5496 u56 56) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u62 Z1510 62),Z6476,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2463,(R Z7589 u28 28),Z2463,Z2463⟩,Z3712⟩,⟨⟨(R u12 Z553 12),(R (R (R Z5635 u56 56) u96 96) u120 120),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1765,(R Z6797 u68 68),Z1765,Z1765⟩,⟨Z2663,(R Z7791 u111 111),Z2663,Z2663⟩,Z4079⟩,⟨⟨(R u65 Z854 65),(R (R Z5753 u107 107) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1954,Z6944,Z1954,Z1954⟩,(R u62 (R u57 Z2966 57) 62),(R Z5017 u117 117)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R Z5968 u68 68),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2213,Z7423,Z2213,Z2213⟩,Z3327,Z5270⟩⟩,⟨⟨⟨Z291,(R Z5534 u109 109),Z291,Z291⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6568 u28 28),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2506,Z7641,Z2506,Z2506⟩,Z3759⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),Z5667,(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨Z1824,(R Z6817 u68 68),Z1824,Z1824⟩,⟨Z2700,Z7825,Z2700,Z2700⟩,Z4932⟩,⟨⟨(R u87 Z954 87),Z5772,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u7 Z1987 7),Z7173,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3071,(R (R Z5039 u56 56) u120 120)⟩,⟨⟨(R u121 (R u90 Z1268 90) 121),Z6048,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u12 Z2257 12),Z7459,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3390,(R (R Z5288 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z5588 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1703 65),Z6688,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2581,Z7704,Z2581,Z2581⟩,Z3823⟩,⟨⟨(R Z702 u94 94),(R (R Z5695 u56 56) u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1847,(R (R Z6844 u28 28) u68 68),Z1847,Z1847⟩,(R u62 Z2777 62),(R Z4971 u109 109)⟩,⟨⟨Z1023,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1023,Z1023⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z7239,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R Z3119 u122 122),Z5228⟩,⟨⟨(R Z1364 u28 28),Z6236,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2302,Z7499,Z2302,Z2302⟩,Z3528,Z5420⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5451 u56 56) u120 120),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1455,Z6416,Z1455,Z1455⟩,⟨(R u126 Z2388 126),Z7562,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3644⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R Z5619 u96 96) u107 107),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1752,(R Z6781 u68 68),Z1752,Z1752⟩,⟨Z2635,(R Z7750 u28 28),Z2635,Z2635⟩,Z3876⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R Z5730 u109 109),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z6879 u68 68),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,(R (R u57 Z2948 57) u61 61),(R Z4994 u109 109)⟩,⟨⟨Z1105,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1105,Z1105⟩,⟨(R u74 Z2169 74),(R Z7367 u111 111),(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R u63 Z3231 63),Z5251⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R Z5509 u96 96),(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨Z1553,Z6500,Z1553,Z1553⟩,⟨(R Z2480 u64 64),(R Z7593 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3719⟩,⟨⟨(R (R u12 (R Z570 u10 10) 12) u28 28),(R (R Z5648 u96 96) u117 117),(R (R u12 (R Z570 u10 10) 12) u28 28),(R (R u12 (R Z570 u10 10) 12) u28 28)⟩,⟨Z1794,(R Z6802 u68 68),Z1794,Z1794⟩,⟨Z2668,(R Z7795 u111 111),Z2668,Z2668⟩,(R Z4463 u96 96)⟩,⟨⟨(R u20 Z877 20),(R (R Z5757 u107 107) u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1962,(R Z6961 u28 28),Z1962,Z1962⟩,(R u63 (R u57 Z3019 57) 63),(R Z5023 u107 107)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),(R Z5984 u68 68),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2245,Z7440,Z2245,Z2245⟩,Z3339,(R (R Z5274 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5552 u107 107),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u1 Z1666 1),Z6584,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z7658,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3764⟩,⟨⟨Z654,(R (R Z5672 u107 107) u109 109),Z654,Z654⟩,⟨Z1828,(R Z6830 u68 68),Z1828,Z1828⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7841 u111 111),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z4952⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5780 u56 56) u120 120),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1995 7),(R Z7192 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3097 u28 28) u64 64),(R Z5047 u117 117)⟩,⟨⟨(R u121 Z1276 121),Z6060,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2261 12),Z7477,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3439,Z5293⟩⟩,⟨⟨⟨Z387,(R (R Z5594 u96 96) u117 117),Z387,Z387⟩,⟨Z1723,(R Z6708 u111 111),Z1723,Z1723⟩,⟨Z2589,Z7714,Z2589,Z2589⟩,Z3835⟩,⟨⟨(R u7 Z716 7),(R Z5703 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1856,(R Z6848 u68 68),Z1856,Z1856⟩,(R u62 Z2790 62),(R (R Z4976 u56 56) u120 120)⟩,⟨⟨(R Z1046 u23 23),(R (R (R Z5814 u56 56) u107 107) u120 120),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u57 Z2095 57),Z7246,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z5232 u56 56) u120 120)⟩,⟨⟨Z1372,Z6252,Z1372,Z1372⟩,⟨(R Z2318 u61 61),Z7510,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3574,Z5425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5431 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1377,Z6272,Z1377,Z1377⟩,⟨(R u62 Z2354 62),Z7518,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3610⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R (R Z5605 u56 56) u96 96) u120 120),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1734,(R Z6727 u68 68),Z1734,Z1734⟩,⟨Z2602,(R Z7733 u28 28),Z2602,Z2602⟩,Z3859⟩,⟨⟨(R u7 Z725 7),(R Z5713 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1868 u68 68),(R Z6856 u68 68),(R Z1868 u68 68),(R Z1868 u68 68)⟩,(R (R Z2821 u117 117) u120 120),(R (R Z4982 u96 96) u107 107)⟩,⟨⟨(R u87 Z1060 87),(R (R (R Z5825 u56 56) u109 109) u120 120),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨Z2136,(R Z7255 u28 28),Z2136,Z2136⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z5238 u96 96) u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5470 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1471 u61 61),(R Z6440 u111 111),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2402,Z7569,Z2402,Z2402⟩,Z3665⟩,⟨⟨Z519,(R (R Z5626 u96 96) u109 109),Z519,Z519⟩,⟨Z1758,(R Z6789 u68 68),Z1758,Z1758⟩,⟨Z2647,Z7769,Z2647,Z2647⟩,Z3881⟩,⟨⟨(R u1 Z830 1),(R Z5739 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1925,Z6905,Z1925,Z1925⟩,(R u121 Z2958 121),(R Z5003 u107 107)⟩,⟨⟨(R Z1123 u94 94),(R (R (R Z5869 u56 56) u117 117) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2183 u122 122),Z7407,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u126 Z3302 126),Z5261⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5514 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u63 Z1566 63),(R Z6521 u111 111),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2498,Z7625,Z2498,Z2498⟩,Z3737⟩,⟨⟨Z615,Z5657,Z615,Z615⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R Z6808 u28 28) u68 68),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u20 Z2676 20),Z7806,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z4925⟩,⟨⟨(R u90 Z908 90),(R Z5763 u109 109),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1972,Z6983,Z1972,Z1972⟩,(R u63 (R u57 Z3030 57) 63),(R Z5030 u109 109)⟩,⟨⟨(R u20 Z1193 20),(R Z6004 u68 68),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2250,(R Z7446 u28 28),Z2250,Z2250⟩,Z3376,(R Z5280 u107 107)⟩⟩,⟨⟨⟨(R u7 Z310 7),Z5566,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u65 Z1689 65),Z6636,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),(R Z7689 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3783⟩,⟨⟨(R Z675 u10 10),(R Z5680 u109 109),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1833,(R Z6835 u68 68),Z1833,Z1833⟩,Z2729,Z4960⟩,⟨⟨(R u20 Z977 20),(R (R Z5789 u107 107) u109 109),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2052,Z7204,Z2052,Z2052⟩,Z3106,Z5208⟩,⟨⟨(R u90 (R u74 Z1322 74) 90),Z6172,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨Z2282,Z7490,Z2282,Z2282⟩,Z3452,(R (R Z5300 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5435 u96 96) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1390,Z6348,Z1390,Z1390⟩,⟨(R u62 Z2362 62),Z7531,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3616⟩,⟨⟨(R u65 Z427 65),(R Z5610 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1740,(R Z6753 u68 68),Z1740,Z1740⟩,⟨(R Z2611 u122 122),(R (R Z7738 u28 28) u111 111),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3863⟩,⟨⟨(R u12 Z770 12),(R Z5718 u107 107),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1879,(R Z6864 u68 68),Z1879,Z1879⟩,(R (R Z2848 u23 23) u56 56),(R Z4986 u96 96)⟩,⟨⟨Z1079,(R (R Z5833 u109 109) u117 117),Z1079,Z1079⟩,⟨(R Z2159 u10 10),Z7270,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R u126 Z3201 126),(R Z5242 u96 96)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z5482 u109 109),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1498 u94 94),Z6464,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u63 Z2415 63),Z7584,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3707⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R Z5632 u96 96),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1762,(R Z6794 u68 68),Z1762,Z1762⟩,⟨Z2660,Z7778,Z2660,Z2660⟩,Z3885⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1942,Z6926,Z1942,Z1942⟩,(R u121 Z2962 121),Z5010⟩,⟨⟨(R Z1128 u94 94),Z5950,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2207,(R Z7413 u28 28),Z2207,Z2207⟩,Z3320,Z5266⟩⟩,⟨⟨⟨Z268,(R (R (R Z5518 u56 56) u96 96) u120 120),Z268,Z268⟩,⟨Z1609,(R Z6533 u28 28),Z1609,Z1609⟩,⟨(R Z2503 u111 111),Z7632,(R Z2503 u111 111),(R Z2503 u111 111)⟩,Z3743⟩,⟨⟨Z625,(R Z5664 u109 109),Z625,Z625⟩,⟨Z1821,(R Z6814 u68 68),Z1821,Z1821⟩,⟨(R u20 Z2686 20),Z7817,(R u20 Z2686 20),(R u20 Z2686 20)⟩,(R Z4929 u109 109)⟩,⟨⟨Z917,Z5769,Z917,Z917⟩,⟨(R u7 Z1981 7),Z7005,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3046 121),Z5036⟩,⟨⟨Z1235,(R (R Z6020 u68 68) u111 111),Z1235,Z1235⟩,⟨Z2254,(R Z7451 u28 28),Z2254,Z2254⟩,Z3385,(R Z5285 u109 109)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u65 Z1698 65),Z6672,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,(R Z7696 u28 28),Z2560,Z2560⟩,Z3803⟩,⟨⟨(R u74 Z683 74),(R (R Z5690 u56 56) u120 120),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1837,(R (R Z6840 u28 28) u68 68),Z1837,Z1837⟩,(R Z2741 u61 61),Z4968⟩,⟨⟨(R u20 Z986 20),(R Z5796 u107 107),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R Z2078 u72 72) u103 103),Z7223,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z3116,Z5224⟩,⟨⟨Z1358,Z6192,Z1358,Z1358⟩,⟨(R (R Z2292 u76 76) u107 107),Z7496,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3515,(R Z5308 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5439 u96 96) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z1424 90),Z6404,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2368 62),Z7538,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3633⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z5615 u96 96),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1746,(R Z6762 u68 68),Z1746,Z1746⟩,⟨Z2623,(R Z7744 u28 28),Z2623,Z2623⟩,Z3873⟩,⟨⟨(R u12 Z776 12),(R Z5726 u109 109),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1895,(R Z6874 u68 68),Z1895,Z1895⟩,(R u57 Z2941 57),Z4991⟩,⟨⟨Z1101,(R Z5848 u117 117),Z1101,Z1101⟩,⟨Z2163,Z7293,Z2163,Z2163⟩,(R u63 Z3228 63),Z5247⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5500 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u62 Z1515 62),(R Z6484 u111 111),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2475 u64 64),(R Z7590 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3713⟩,⟨⟨(R u12 Z555 12),(R (R (R Z5640 u56 56) u96 96) u120 120),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1773,(R Z6799 u68 68),Z1773,Z1773⟩,⟨Z2664,Z7792,Z2664,Z2664⟩,(R (R Z4111 u56 56) u120 120)⟩,⟨⟨(R u65 Z856 65),(R Z5754 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,Z6950,Z1957,Z1957⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z5018 u56 56) u120 120)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R Z5972 u68 68),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2242,Z7436,Z2242,Z2242⟩,Z3328,Z5271⟩⟩,⟨⟨⟨Z292,(R (R Z5539 u56 56) u120 120),Z292,Z292⟩,⟨(R (R Z1632 u28 28) u64 64),Z6572,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2507,Z7652,Z2507,Z2507⟩,Z3760⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z5668 u117 117),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1825,(R Z6818 u68 68),Z1825,Z1825⟩,⟨Z2706,(R Z7827 u111 111),Z2706,Z2706⟩,(R Z4933 u117 117)⟩,⟨⟨(R u87 Z956 87),(R Z5775 u117 117),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u7 Z1990 7),Z7179,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z3092 u64 64),Z5040⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),Z6052,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u12 Z2258 12),Z7464,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3425,(R (R (R Z5289 u56 56) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5589 u96 96) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1704 65),(R Z6689 u111 111),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2582,Z7705,Z2582,Z2582⟩,Z3824⟩,⟨⟨(R u7 Z707 7),Z5696,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1849,(R (R (R Z6845 u28 28) u68 68) u111 111),Z1849,Z1849⟩,(R u62 Z2780 62),Z4972⟩,⟨⟨Z1032,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1032,Z1032⟩,⟨Z2083,Z7241,Z2083,Z2083⟩,(R Z3120 u122 122),Z5229⟩,⟨⟨(R Z1365 u28 28),Z6240,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2310,Z7500,Z2310,Z2310⟩,Z3531,Z5421⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5461 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1461,Z6420,Z1461,Z1461⟩,⟨(R u126 Z2390 126),Z7563,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3645⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R (R Z5621 u96 96) u107 107) u117 117),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1753,(R Z6782 u68 68),Z1753,Z1753⟩,⟨Z2637,(R Z7752 u28 28),Z2637,Z2637⟩,Z3877⟩,⟨⟨(R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96),Z5732,(R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96),(R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96)⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R Z6880 u68 68),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,(R u121 Z2954 121),Z4995⟩,⟨⟨Z1108,(R Z5858 u117 117),Z1108,Z1108⟩,⟨(R u74 Z2171 74),Z7398,(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5254 u117 117)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z5510 u96 96),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1554,Z6504,Z1554,Z1554⟩,⟨Z2491,(R (R Z7594 u28 28) u111 111),Z2491,Z2491⟩,Z3722⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R (R Z5650 u56 56) u96 96) u120 120),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R Z6803 u68 68) u111 111),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨Z2669,Z7796,Z2669,Z2669⟩,(R (R Z4663 u56 56) u120 120)⟩,⟨⟨(R u90 Z895 90),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1963,Z6973,Z1963,Z1963⟩,(R u57 Z3020 57),(R Z5024 u107 107)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R Z5988 u68 68),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u12 Z2246 12),(R Z7441 u111 111),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3341,Z5275⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R Z5556 u56 56) u107 107) u120 120),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u1 Z1668 1),(R Z6592 u111 111),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2521 57),Z7659,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3776⟩,⟨⟨Z655,(R Z5673 u107 107),Z655,Z655⟩,⟨Z1829,(R Z6831 u68 68),Z1829,Z1829⟩,⟨(R Z2716 u84 84),(R Z7843 u111 111),(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R Z4953 u96 96)⟩,⟨⟨(R u20 Z971 20),Z5781,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1996 7),Z7193,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3102,(R (R Z5048 u56 56) u120 120)⟩,⟨⟨(R u121 Z1277 121),Z6068,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2262 12),(R Z7483 u111 111),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3441,(R Z5294 u117 117)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R (R Z5595 u56 56) u96 96) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1724,(R Z6714 u68 68),Z1724,Z1724⟩,⟨Z2590,(R Z7715 u111 111),Z2590,Z2590⟩,Z3837⟩,⟨⟨(R u7 Z719 7),(R (R Z5705 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1858,(R Z6849 u68 68),Z1858,Z1858⟩,(R u62 Z2792 62),Z4977⟩,⟨⟨(R Z1047 u23 23),(R (R (R Z5820 u56 56) u109 109) u120 120),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2105,(R Z7248 u28 28),Z2105,Z2105⟩,(R u62 Z3188 62),Z5233⟩,⟨⟨Z1373,(R Z6256 u28 28),Z1373,Z1373⟩,⟨(R Z2319 u61 61),(R Z7512 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3575,Z5426⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5432 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1387,(R Z6284 u111 111),Z1387,Z1387⟩,⟨(R u62 Z2356 62),Z7520,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3613⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z5606 u96 96),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1735,(R Z6730 u68 68),Z1735,Z1735⟩,⟨(R Z2607 u122 122),(R Z7734 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3860⟩,⟨⟨Z758,(R (R Z5714 u56 56) u120 120),Z758,Z758⟩,⟨(R Z1869 u68 68),(R Z6858 u68 68),(R Z1869 u68 68),(R Z1869 u68 68)⟩,Z2825,(R (R Z4983 u96 96) u109 109)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R (R Z5828 u109 109) u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2141,Z7258,Z2141,Z2141⟩,(R u126 Z3195 126),(R (R Z5239 u96 96) u109 109)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z5474 u107 107),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1495 u94 94),Z6448,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u63 Z2404 63),(R Z7578 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3689⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z5628 u96 96) u109 109) u117 117),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1759,(R (R Z6790 u68 68) u111 111),Z1759,Z1759⟩,⟨Z2649,Z7772,Z2649,Z2649⟩,Z3882⟩,⟨⟨(R u65 Z840 65),(R (R Z5740 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,Z6906,Z1928,Z1928⟩,(R u121 Z2959 121),Z5006⟩,⟨⟨(R Z1124 u94 94),(R Z5874 u68 68),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2194,(R Z7408 u111 111),Z2194,Z2194⟩,(R (R (R Z3315 u96 96) u120 120) u127 127),Z5262⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5515 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1574 u23 23),(R Z6524 u111 111),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2500,Z7628,Z2500,Z2500⟩,Z3738⟩,⟨⟨Z620,(R Z5659 u117 117),Z620,Z620⟩,⟨Z1818,(R Z6811 u68 68),Z1818,Z1818⟩,⟨Z2680,Z7808,Z2680,Z2680⟩,Z4926⟩,⟨⟨Z909,(R (R Z5764 u109 109) u117 117),Z909,Z909⟩,⟨Z1973,Z6988,Z1973,Z1973⟩,(R u63 (R u57 Z3031 57) 63),(R (R Z5032 u109 109) u117 117)⟩,⟨⟨(R u20 Z1194 20),(R Z6008 u68 68),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u12 Z2251 12),(R Z7448 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3378,(R (R Z5281 u107 107) u117 117)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5569 u56 56) u120 120),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u65 Z1692 65),(R Z6644 u111 111),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),(R Z7693 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3786⟩,⟨⟨Z676,(R (R Z5683 u109 109) u117 117),Z676,Z676⟩,⟨Z1834,(R Z6837 u68 68),Z1834,Z1834⟩,Z2735,(R (R Z4963 u56 56) u120 120)⟩,⟨⟨(R u20 Z980 20),(R (R Z5790 u107 107) u109 109),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2053 u56 56),Z7211,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3107,(R Z5209 u96 96)⟩,⟨⟨(R u90 (R u74 Z1328 74) 90),Z6176,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨Z2285,(R Z7491 u28 28),Z2285,Z2285⟩,Z3456,Z5301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5436 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1391,Z6356,Z1391,Z1391⟩,⟨(R u62 Z2364 62),Z7535,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3619⟩,⟨⟨(R u65 Z428 65),(R Z5611 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1741,(R (R Z6754 u28 28) u68 68),Z1741,Z1741⟩,⟨(R Z2612 u122 122),(R Z7739 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3864⟩,⟨⟨(R u12 Z771 12),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1888,(R Z6865 u68 68),Z1888,Z1888⟩,(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R Z4987 u96 96) u117 117)⟩,⟨⟨Z1082,(R (R (R Z5835 u56 56) u109 109) u120 120),Z1082,Z1082⟩,⟨(R Z2160 u10 10),(R Z7287 u111 111),(R Z2160 u10 10),(R Z2160 u10 10)⟩,(R u126 Z3202 126),(R (R Z5243 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R (R Z5485 u56 56) u109 109) u120 120),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u62 Z1504 62),Z6468,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2454,Z7586,Z2454,Z2454⟩,Z3708⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R Z5633 u96 96),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨Z1763,(R Z6795 u68 68),Z1763,Z1763⟩,⟨Z2661,(R Z7779 u111 111),Z2661,Z2661⟩,Z3886⟩,⟨⟨(R u65 Z851 65),(R Z5748 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1951,Z6935,Z1951,Z1951⟩,(R u121 Z2963 121),Z5014⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R Z5956 u68 68),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2210,Z7419,Z2210,Z2210⟩,Z3322,(R Z5268 u107 107)⟩⟩,⟨⟨⟨Z269,(R Z5519 u96 96),Z269,Z269⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6536 u28 28),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2504 u111 111),Z7634,(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3756⟩,⟨⟨Z631,Z5665,Z631,Z631⟩,⟨Z1822,(R (R Z6815 u68 68) u111 111),Z1822,Z1822⟩,⟨Z2694,Z7821,Z2694,Z2694⟩,Z4930⟩,⟨⟨(R u20 Z926 20),(R Z5770 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1984 7),Z7007,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3048 121),Z5037⟩,⟨⟨(R u57 Z1248 57),(R Z6024 u68 68),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u12 Z2255 12),Z7457,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3386,(R Z5286 u109 109)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5584 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u65 Z1700 65),(R Z6680 u111 111),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,Z7701,Z2576,Z2576⟩,Z3806⟩,⟨⟨(R u74 Z685 74),Z5691,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1838,(R (R Z6841 u28 28) u68 68),Z1838,Z1838⟩,(R Z2744 u61 61),Z4969⟩,⟨⟨(R u20 Z989 20),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z7227,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z3117,Z5225⟩,⟨⟨(R Z1362 u28 28),Z6212,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2293 u76 76) u107 107),Z7497,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3519,(R (R Z5310 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5440 u56 56) u96 96) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6408,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2370,Z7559,Z2370,Z2370⟩,Z3635⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R (R (R Z5617 u96 96) u107 107) u109 109),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1749,(R Z6779 u68 68),Z1749,Z1749⟩,⟨Z2629,(R Z7746 u28 28),Z2629,Z2629⟩,Z3874⟩,⟨⟨(R u12 Z777 12),(R (R Z5728 u109 109) u117 117),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1897,(R Z6876 u68 68),Z1897,Z1897⟩,(R u57 Z2945 57),Z4992⟩,⟨⟨Z1102,(R (R Z5850 u56 56) u120 120),Z1102,Z1102⟩,⟨Z2164,Z7298,Z2164,Z2164⟩,(R u63 Z3229 63),Z5248⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u62 Z1516 62),Z6492,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2477 u64 64),(R Z7591 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3715⟩,⟨⟨(R u12 Z564 12),(R (R (R Z5644 u56 56) u96 96) u120 120),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1787,(R Z6800 u68 68),Z1787,Z1787⟩,⟨Z2665,Z7793,Z2665,Z2665⟩,(R Z4429 u96 96)⟩,⟨⟨Z859,(R Z5755 u107 107),Z859,Z859⟩,⟨Z1960,Z6955,Z1960,Z1960⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z5021 u107 107) u109 109)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R Z5976 u68 68),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2243,Z7437,Z2243,Z2243⟩,Z3333,Z5272⟩⟩,⟨⟨⟨Z293,Z5540,Z293,Z293⟩,⟨Z1659,Z6576,Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z7653,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3762⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R (R Z5669 u56 56) u120 120),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨Z1826,(R Z6827 u68 68),Z1826,Z1826⟩,⟨(R Z2713 u120 120),Z7828,(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R (R Z4934 u56 56) u120 120)⟩,⟨⟨Z958,(R (R Z5776 u56 56) u120 120),Z958,Z958⟩,⟨(R u7 Z1992 7),(R Z7185 u111 111),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3093 u28 28) u64 64),Z5042⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),Z6056,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2259,Z7466,Z2259,Z2259⟩,Z3434,(R Z5290 u109 109)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z5590 u96 96) u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1706,(R Z6704 u111 111),Z1706,Z1706⟩,⟨Z2585,Z7707,Z2585,Z2585⟩,Z3830⟩,⟨⟨(R u7 Z710 7),(R (R Z5699 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1850,(R (R Z6846 u28 28) u68 68),Z1850,Z1850⟩,(R u62 Z2781 62),Z4973⟩,⟨⟨Z1041,(R Z5809 u107 107),Z1041,Z1041⟩,⟨(R u57 Z2086 57),Z7244,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3121 u122 122),Z5230⟩,⟨⟨(R Z1366 u28 28),Z6244,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2313,Z7503,Z2313,Z2313⟩,Z3534,(R Z5422 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5465 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1464,Z6424,Z1464,Z1464⟩,⟨(R u126 Z2391 126),(R Z7564 u111 111),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3651⟩,⟨⟨Z493,(R (R (R (R Z5622 u56 56) u96 96) u107 107) u120 120),Z493,Z493⟩,⟨Z1754,(R (R Z6783 u28 28) u68 68),Z1754,Z1754⟩,⟨Z2642,(R Z7761 u28 28),Z2642,Z2642⟩,Z3878⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),(R Z5734 u117 117),(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R Z6881 u68 68) u111 111),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,(R u121 Z2955 121),Z4996⟩,⟨⟨Z1109,(R (R Z5860 u56 56) u120 120),Z1109,Z1109⟩,⟨(R u74 Z2175 74),Z7400,(R u74 Z2175 74),(R u74 Z2175 74)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5255 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z5511 u96 96),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u63 Z1557 63),Z6508,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2493,(R Z7595 u28 28),Z2493,Z2493⟩,Z3725⟩,⟨⟨(R (R u12 (R Z572 u10 10) 12) u28 28),Z5653,(R (R u12 (R Z572 u10 10) 12) u28 28),(R (R u12 (R Z572 u10 10) 12) u28 28)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z6804 u68 68),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u20 Z2670 20),Z7798,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z4922⟩,⟨⟨Z897,(R Z5759 u107 107),Z897,Z897⟩,⟨Z1965,Z6976,Z1965,Z1965⟩,(R u57 Z3021 57),(R (R Z5025 u107 107) u117 117)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5992 u28 28) u68 68),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2247,Z7442,Z2247,Z2247⟩,Z3372,(R (R Z5277 u107 107) u109 109)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5561 u109 109),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u1 Z1672 1),Z6600,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2522 57),Z7665,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3778⟩,⟨⟨Z656,(R (R Z5676 u107 107) u117 117),Z656,Z656⟩,⟨Z1830,(R Z6832 u68 68),Z1830,Z1830⟩,⟨(R (R Z2717 u84 84) u120 120),Z7844,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4954⟩,⟨⟨(R u20 Z973 20),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1997 7),Z7200,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3103,(R (R (R Z5051 u56 56) u117 117) u120 120)⟩,⟨⟨(R u121 Z1279 121),Z6076,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2263,Z7484,Z2263,Z2263⟩,Z3443,(R (R Z5295 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z404 1),(R Z5598 u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1726,(R Z6717 u68 68),Z1726,Z1726⟩,⟨Z2596,(R Z7727 u111 111),Z2596,Z2596⟩,Z3840⟩,⟨⟨(R u7 Z720 7),(R Z5709 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1861,(R Z6852 u68 68),Z1861,Z1861⟩,(R u126 Z2815 126),(R Z4979 u96 96)⟩,⟨⟨(R Z1049 u23 23),(R Z5821 u109 109),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u121 Z2117 121),(R Z7249 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 Z3191 62),(R Z5235 u96 96)⟩,⟨⟨Z1374,Z6260,Z1374,Z1374⟩,⟨(R Z2320 u61 61),Z7513,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3579,(R Z5427 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5433 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1388,Z6292,Z1388,Z1388⟩,⟨(R u62 Z2358 62),Z7521,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3614⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z5608 u96 96) u107 107),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1736,(R Z6750 u68 68),Z1736,Z1736⟩,⟨(R Z2608 u122 122),(R Z7736 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3861⟩,⟨⟨(R u12 Z764 12),Z5715,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R Z1870 u68 68),(R Z6859 u68 68),(R Z1870 u68 68),(R Z1870 u68 68)⟩,(R u63 Z2836 63),(R Z4984 u96 96)⟩,⟨⟨Z1076,(R (R (R Z5829 u56 56) u109 109) u120 120),Z1076,Z1076⟩,⟨Z2147,Z7261,Z2147,Z2147⟩,(R u126 Z3197 126),(R Z5240 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5477 u107 107) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1496 u94 94),Z6452,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u63 Z2407 63),Z7581,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3691⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z5629 u56 56) u96 96) u109 109) u120 120),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1760,(R Z6791 u68 68),Z1760,Z1760⟩,⟨Z2651,(R Z7773 u111 111),Z2651,Z2651⟩,Z3883⟩,⟨⟨(R u65 Z843 65),Z5741,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1931,Z6913,Z1931,Z1931⟩,(R u121 Z2960 121),(R Z5008 u117 117)⟩,⟨⟨(R Z1126 u94 94),Z5918,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2196,Z7409,Z2196,Z2196⟩,Z3317,(R Z5264 u117 117)⟩⟩,⟨⟨⟨Z247,(R Z5516 u96 96),Z247,Z247⟩,⟨(R u87 Z1590 87),Z6528,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R Z2501 u111 111),Z7629,(R Z2501 u111 111),(R Z2501 u111 111)⟩,Z3739⟩,⟨⟨Z621,(R (R Z5660 u56 56) u120 120),Z621,Z621⟩,⟨Z1819,(R Z6812 u68 68),Z1819,Z1819⟩,⟨(R u20 Z2681 20),Z7810,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z4927⟩,⟨⟨(R u90 Z910 90),(R (R (R Z5765 u56 56) u109 109) u120 120),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1975,Z6990,Z1975,Z1975⟩,(R u57 Z3032 57),(R (R (R Z5033 u56 56) u109 109) u120 120)⟩,⟨⟨(R u20 Z1199 20),(R Z6012 u68 68),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u12 Z2252 12),(R Z7449 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3382,(R (R (R Z5282 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5574 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1694 65),Z6652,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),(R (R Z7694 u28 28) u111 111),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3789⟩,⟨⟨(R u74 Z679 74),(R (R (R Z5684 u56 56) u109 109) u120 120),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1835,(R Z6838 u68 68),Z1835,Z1835⟩,Z2738,(R Z4966 u96 96)⟩,⟨⟨(R u20 Z982 20),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2067,Z7216,Z2067,Z2067⟩,Z3114,(R (R Z5219 u56 56) u120 120)⟩,⟨⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z6184,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R (R Z2290 u76 76) u107 107),Z7494,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3501,(R (R Z5304 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5437 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1392,(R Z6392 u111 111),Z1392,Z1392⟩,⟨(R u62 Z2365 62),(R Z7536 u111 111),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3620⟩,⟨⟨(R u65 Z431 65),(R (R Z5613 u96 96) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1743,(R Z6755 u68 68),Z1743,Z1743⟩,⟨Z2613,(R Z7741 u28 28),Z2613,Z2613⟩,Z3866⟩,⟨⟨Z774,(R Z5723 u107 107),Z774,Z774⟩,⟨Z1893,(R Z6867 u68 68),Z1893,Z1893⟩,(R u57 Z2939 57),(R (R (R Z4988 u56 56) u96 96) u120 120)⟩,⟨⟨Z1088,(R (R Z5840 u56 56) u120 120),Z1088,Z1088⟩,⟨(R Z2161 u10 10),Z7288,(R Z2161 u10 10),(R Z2161 u10 10)⟩,(R u126 Z3207 126),(R (R (R Z5244 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5491 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u62 Z1509 62),Z6472,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2458,(R Z7588 u28 28),Z2458,Z2458⟩,Z3710⟩,⟨⟨(R u12 Z551 12),(R (R Z5634 u96 96) u117 117),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1764,(R (R Z6796 u28 28) u68 68),Z1764,Z1764⟩,⟨Z2662,Z7780,Z2662,Z2662⟩,Z4077⟩,⟨⟨(R u65 Z853 65),(R (R Z5750 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1953,Z6942,Z1953,Z1953⟩,(R (R u121 Z2964 121) u122 122),Z5015⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R Z5964 u68 68),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2212,Z7421,Z2212,Z2212⟩,Z3326,(R Z5269 u109 109)⟩⟩,⟨⟨⟨Z270,(R (R Z5529 u56 56) u120 120),Z270,Z270⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z6560 u28 28) u111 111),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2505 u111 111),Z7639,(R Z2505 u111 111),(R Z2505 u111 111)⟩,Z3758⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z5666,(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1823,(R Z6816 u68 68),Z1823,Z1823⟩,⟨Z2695,Z7823,Z2695,Z2695⟩,Z4931⟩,⟨⟨(R Z943 u23 23),(R (R Z5771 u56 56) u120 120),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u7 Z1986 7),(R Z7031 u111 111),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3059 121),(R Z5038 u117 117)⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),(R Z6028 u68 68),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2256,(R Z7458 u111 111),Z2256,Z2256⟩,Z3388,(R Z5287 u109 109)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5587 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1701 65),Z6685,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2579,Z7703,Z2579,Z2579⟩,Z3808⟩,⟨⟨(R u74 Z689 74),Z5693,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1844,(R (R Z6843 u28 28) u68 68),Z1844,Z1844⟩,Z2772,(R Z4970 u107 107)⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R Z5800 u107 107),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z7238 u28 28),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R Z3118 u122 122),(R Z5226 u107 107)⟩,⟨⟨(R Z1363 u28 28),(R Z6224 u111 111),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2294 u76 76),(R Z7498 u111 111),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3524,Z5419⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5441 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1447,(R Z6412 u28 28),Z1447,Z1447⟩,⟨(R u126 Z2386 126),(R Z7561 u111 111),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3642⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R (R Z5618 u96 96) u107 107),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1750,(R Z6780 u68 68),Z1750,Z1750⟩,⟨Z2632,(R Z7749 u28 28),Z2632,Z2632⟩,Z3875⟩,⟨⟨(R (R (R (R Z805 u72 72) u76 76) u79 79) u96 96),(R (R (R Z5729 u56 56) u109 109) u120 120),(R (R (R (R Z805 u72 72) u76 76) u79 79) u96 96),(R (R (R (R Z805 u72 72) u76 76) u79 79) u96 96)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R Z6878 u68 68) u111 111),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,(R u57 Z2947 57),(R Z4993 u107 107)⟩,⟨⟨Z1103,(R (R Z5854 u56 56) u120 120),Z1103,Z1103⟩,⟨(R u74 Z2166 74),(R Z7322 u28 28),(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R u63 Z3230 63),(R Z5250 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5506 u56 56) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u62 Z1520 62),Z6497,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2478 u64 64),(R Z7592 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3716⟩,⟨⟨(R (R u12 (R Z569 u10 10) 12) u28 28),(R (R (R (R Z5647 u56 56) u96 96) u117 117) u120 120),(R (R u12 (R Z569 u10 10) 12) u28 28),(R (R u12 (R Z569 u10 10) 12) u28 28)⟩,⟨Z1788,(R Z6801 u68 68),Z1788,Z1788⟩,⟨Z2666,(R Z7794 u111 111),Z2666,Z2666⟩,(R Z4461 u96 96)⟩,⟨⟨Z864,(R Z5756 u107 107),Z864,Z864⟩,⟨Z1961,Z6957,Z1961,Z1961⟩,Z3018,(R Z5022 u107 107)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R Z5980 u68 68),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2244,Z7438,Z2244,Z2244⟩,Z3337,(R Z5273 u117 117)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5548 u56 56) u120 120),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u1 Z1663 1),Z6580,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),Z7656,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3763⟩,⟨⟨Z652,Z5670,Z652,Z652⟩,⟨Z1827,(R (R Z6829 u28 28) u68 68),Z1827,Z1827⟩,⟨(R (R Z2714 u84 84) u120 120),Z7832,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z4935⟩,⟨⟨(R u87 Z961 87),Z5777,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u7 Z1993 7),Z7191,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z5044 u56 56) u120 120)⟩,⟨⟨(R u121 Z1274 121),Z6057,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u12 Z2260 12),Z7470,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3437,Z5292⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z5591 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1712,(R Z6705 u111 111),Z1712,Z1712⟩,⟨Z2586,Z7713,Z2586,Z2586⟩,Z3833⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1852,(R (R Z6847 u28 28) u68 68),Z1852,Z1852⟩,(R u62 Z2789 62),(R Z4975 u117 117)⟩,⟨⟨(R Z1044 u23 23),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u57 Z2089 57),(R Z7245 u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3123 u122 122),(R Z5231 u117 117)⟩,⟨⟨Z1369,Z6248,Z1369,Z1369⟩,⟨(R Z2316 u61 61),Z7508,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3572,Z5424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5466,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1469 u61 61),Z6428,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u126 Z2393 126),Z7566,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3658⟩,⟨⟨(R u12 Z500 12),(R (R Z5623 u96 96) u107 107),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1755,(R Z6784 u68 68),Z1755,Z1755⟩,⟨Z2643,(R Z7764 u28 28),Z2643,Z2643⟩,Z3879⟩,⟨⟨(R u1 Z823 1),(R (R Z5735 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R Z6883 u68 68),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,(R u121 Z2956 121),(R Z4998 u117 117)⟩,⟨⟨Z1115,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1115,Z1115⟩,⟨(R u74 Z2177 74),Z7402,(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z5258⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5512 u96 96) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1559,Z6512,Z1559,Z1559⟩,⟨Z2495,(R Z7596 u28 28),Z2495,Z2495⟩,Z3733⟩,⟨⟨Z599,(R Z5655 u109 109),Z599,Z599⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z6805 u68 68),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2674,Z7799,Z2674,Z2674⟩,Z4923⟩,⟨⟨(R u90 Z899 90),(R Z5761 u109 109),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1966,Z6978,Z1966,Z1966⟩,(R u57 Z3022 57),(R (R (R Z5026 u56 56) u107 107) u120 120)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),(R Z5996 u68 68),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2248,(R Z7444 u28 28),Z2248,Z2248⟩,Z3373,(R Z5278 u107 107)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5562 u109 109) u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u1 Z1677 1),(R Z6620 u111 111),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2535 121),Z7671,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3780⟩,⟨⟨Z661,(R (R (R Z5677 u56 56) u107 107) u120 120),Z661,Z661⟩,⟨Z1831,(R Z6833 u68 68),Z1831,Z1831⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7849 u111 111),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z4956⟩,⟨⟨(R u20 Z974 20),(R Z5784 u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2030,Z7202,Z2030,Z2030⟩,Z3104,(R Z5052 u117 117)⟩,⟨⟨(R u121 Z1280 121),(R Z6092 u111 111),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2279,(R Z7486 u111 111),Z2279,Z2279⟩,Z3446,Z5296⟩⟩,⟨⟨⟨(R u1 Z405 1),(R (R Z5600 u96 96) u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1729,(R Z6719 u68 68),Z1729,Z1729⟩,⟨Z2598,Z7728,Z2598,Z2598⟩,Z3854⟩,⟨⟨(R u7 Z722 7),Z5710,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1866 u68 68),(R (R Z6853 u68 68) u111 111),(R Z1866 u68 68),(R Z1866 u68 68)⟩,(R u126 Z2816 126),(R Z4980 u96 96)⟩,⟨⟨(R u87 Z1051 87),(R Z5823 u109 109),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u121 Z2119 121),(R Z7253 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 Z3192 62),(R Z5236 u96 96)⟩,⟨⟨Z1375,Z6264,Z1375,Z1375⟩,⟨Z2348,Z7515,Z2348,Z2348⟩,Z3589,(R (R Z5428 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22620 ok22620)
