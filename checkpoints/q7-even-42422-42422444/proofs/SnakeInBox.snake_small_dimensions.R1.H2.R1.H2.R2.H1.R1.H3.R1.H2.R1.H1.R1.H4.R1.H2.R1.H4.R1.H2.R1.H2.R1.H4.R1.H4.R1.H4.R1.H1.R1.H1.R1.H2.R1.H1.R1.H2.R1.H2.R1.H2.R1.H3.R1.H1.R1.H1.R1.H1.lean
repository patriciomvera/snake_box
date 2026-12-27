import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s36117 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457353) (lf 828755799991205910) (lf 90117)) (node (lf 11611185285) (lf 11543429164) (lf 11611185285) (lf 11611185285)) (node (lf 48933703852041) (lf 8486511182484352008250) (lf 48933703852041) (lf 48933703852041)) (node (lf 7181475939) (lf 7305541231908302716936) (lf 7181475939) (lf 7181475939))) (node (node (lf 352267) (lf 3482023) (lf 1044942876427452448) (lf 352267)) (node (lf 1062944631225090188) (lf 136354475212896) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724082829) (lf 1008922871877861460) (lf 114912724082829) (lf 114912724082829)) (node (lf 1630362445917274154) (lf 8191147077034557440008) (lf 1630362445917274154) (lf 1630362445917274154))) (node (node (lf 1543675923) (lf 1106026) (lf 891813892698193962) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 8412697168098940895260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 990910679573217476) (lf 1130500272888872972) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1693419988264583256) (lf 7305631306099873546252) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 990879889489084556) (lf 109960491778120) (lf 7969903274725300846660) (lf 990879889489084556)) (node (lf 14161600707) (lf 1116987273641803820) (lf 14161600707) (lf 14161600707)) (node (lf 6241820701) (lf 1130507971483648042) (lf 6241820701) (lf 6241820701)) (node (lf 3326223) (lf 855771894291628052) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597573) (lf 3424597) (lf 8191237156723686408214) (lf 1597573)) (node (lf 3288653861) (lf 109963645616186) (lf 3288653861) (lf 3288653861)) (node (lf 128107132035269) (lf 954873079279550536) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474425541) (lf 972852292208459784) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 112711552966797) (lf 3416479) (lf 1044931881579446308) (lf 112711552966797)) (node (lf 12819226791) (lf 8486276978811053899804) (lf 12819226791) (lf 12819226791)) (node (lf 8707854109071898132620) (lf 1117018059967332438) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307430383788) (lf 7674737322161552801800) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1237015) (lf 85771235967004) (lf 7674728336952530599984) (lf 1237015)) (node (lf 1126004372998078618) (lf 819749697295401004) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332287348821) (lf 1130512368188047382) (lf 53332287348821) (lf 53332287348821)) (node (lf 958557) (lf 7010555458514021908492) (lf 958557) (lf 958557))) (node (node (lf 12819112095) (lf 1008922871206674443) (lf 8191327260602071187536) (lf 12819112095)) (node (lf 97926681115943860034904068) (lf 8265096208204882935862) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6510338135) (lf 999895882152001584) (lf 6510338135) (lf 6510338135)) (node (lf 3293467) (lf 972868784883023892) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 7305631313796454940698) (lf 1409392645)) (node (lf 102816082649251) (lf 126457259802696) (lf 102816082649251) (lf 102816082649251)) (node (lf 50033081294923) (lf 8265096220299510841420) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407277777123) (lf 828747002958528520) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1187975) (lf 10470088732) (lf 828759099599880230) (lf 1187975)) (node (lf 1466531) (lf 8412553052910864777244) (lf 1466531) (lf 1466531)) (node (lf 5436416017) (lf 1117015860944126048) (lf 5436416017) (lf 5436416017)) (node (lf 679987) (lf 747674506507747340) (lf 679987) (lf 679987))) (node (node (lf 85232590831888008332066826) (lf 918834388870463542) (lf 891820490707484740) (lf 85232590831888008332066826)) (node (lf 12819325087) (lf 9150485875051465343020) (lf 12819325087) (lf 12819325087)) (node (lf 136903762026697) (lf 138004682457114) (lf 136903762026697) (lf 136903762026697)) (node (lf 25636356158) (lf 7969885229540465754124) (lf 25636356158) (lf 25636356158))) (node (node (lf 1297089471455658000) (lf 1026940568519524359) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 125908377182341) (lf 9150593966940080570422) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332690051153) (lf 1130525565012131902) (lf 53332690051153) (lf 53332690051153)) (node (lf 3375405) (lf 891820483057057812) (lf 3375405) (lf 3375405)))) (node (node (node (lf 581639) (lf 3359079) (lf 130857454223386) (lf 581639)) (node (lf 90673421184014633310388236) (lf 14227947604) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 51132727140427) (lf 9150593979034708475980) (lf 51132727140427) (lf 51132727140427)) (node (lf 9076843046387410583718) (lf 828753600028393480) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5435957257) (lf 14228185172) (lf 7305793449980110340134) (lf 5435957257)) (node (lf 11437512784544503578662) (lf 8486421093999130017820) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5839151123) (lf 138001058430984) (lf 5839151123) (lf 5839151123)) (node (lf 2023543) (lf 7231799293808627335180) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 1008908580441292858) (lf 999913478834339920) (lf 1286173)) (node (lf 104465954111648) (lf 1008900880974135340) (lf 104465954111648) (lf 104465954111648)) (node (lf 122610245001371) (lf 138004682539044) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178761) (lf 127553415331860) (lf 3178761) (lf 3178761))) (node (node (lf 11208532131) (lf 102265050841116) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520195) (lf 8265096210403906191418) (lf 127007083520195) (lf 127007083520195)) (node (lf 123710025113761) (lf 138004682899536) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277119) (lf 999917870841004052) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 155655) (lf 3244363) (lf 7674638250666331865110) (lf 155655)) (node (lf 1026915284114751620) (lf 126455380754476) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101460473106039078920) (lf 9150611983537613340730) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7181459491) (lf 693629111150739464) (lf 7181459491) (lf 7181459491))) (node (node (lf 1400971) (lf 3252619) (lf 6272640672762163413028) (lf 1400971)) (node (lf 3288719399) (lf 15435907174) (lf 3288719399) (lf 3288719399)) (node (lf 121509793849485) (lf 9150611997831264501844) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315742821) (lf 891813890416492552) (lf 7315742821) (lf 7315742821))) (node (node (lf 3422773267) (lf 16644137080) (lf 7453340383171314171946) (lf 3422773267)) (node (lf 2039993) (lf 8412724189696705167388) (lf 2039993) (lf 2039993)) (node (lf 120960776315076) (lf 138004682342412) (lf 120960776315076) (lf 120960776315076)) (node (lf 136905775456473) (lf 7969732107153134878732) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2214846491) (lf 981896878281670732) (lf 8191327254005001420868) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 837769592020877366) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832853197) (lf 1130517867088445482) (lf 14832853197) (lf 14832853197)) (node (lf 3277077) (lf 999887084514967572) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3408215) (lf 8191246163922941165590) (lf 1204363)) (node (lf 162730942447652) (lf 119859250413626) (lf 162730942447652) (lf 162730942447652)) (node (lf 128106595131529) (lf 1035937872303800392) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307766132933) (lf 5903633718300100444168) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 7527046286980976582794) (lf 3539325) (lf 127555698196516) (lf 7527046286980976582794)) (node (lf 401455) (lf 7527091322972686172188) (lf 401455) (lf 401455)) (node (lf 5436465223) (lf 1008926170412744794) (lf 5436465223) (lf 5436465223)) (node (lf 16040902830) (lf 1044946173351772168) (lf 16040902830) (lf 16040902830))) (node (node (lf 10256632915856606773254) (lf 837764098019508268) (lf 7674737344151785357360) (lf 10256632915856606773254)) (node (lf 4094124061) (lf 7822257251347178405932) (lf 4094124061) (lf 4094124061)) (node (lf 66526963769431) (lf 1130491477735243802) (lf 66526963769431) (lf 66526963769431)) (node (lf 1711431637323710524) (lf 882806691430170636) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14966579355) (lf 1035944469373550599) (lf 1071978771064275024) (lf 14966579355)) (node (lf 117111747289283) (lf 9150539923744552026166) (lf 117111747289283) (lf 117111747289283)) (node (lf 6376087631) (lf 138001461477438) (lf 6376087631) (lf 6376087631)) (node (lf 3244321) (lf 891806189405683732) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 6272640667264605274138) (lf 4630683653)) (node (lf 837764100167843978) (lf 13690912844) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 58829979639883) (lf 9150539935839179931724) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407277777063) (lf 6493974564656153624584) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1433739) (lf 11543863340) (lf 1044931881713664038) (lf 1433739)) (node (lf 12282388627) (lf 7527172387765978988572) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556881) (lf 138001460928574) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023635) (lf 855760899175251980) (lf 2023635) (lf 2023635))) (node (node (lf 120407194837147) (lf 981884783653765174) (lf 999906881764573252) (lf 120407194837147)) (node (lf 105015911309471) (lf 8265060173910305767468) (lf 105015911309471) (lf 105015911309471)) (node (lf 136354476007636) (lf 138001058627616) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162371) (lf 8191327223218675843084) (lf 3162371) (lf 3162371))) (node (node (lf 123705863938193) (lf 1117012562409111563) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670170696942895236) (lf 9150620988537844842550) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 53332287299617) (lf 130855038001220) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522861) (lf 909835981346619412) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1630343) (lf 3539303) (lf 7305658338692754096160) (lf 1630343)) (node (lf 97318390292645) (lf 15301640278) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132458688525) (lf 981901273039814740) (lf 51132458688525) (lf 51132458688525)) (node (lf 128108608659657) (lf 7969741112153366380552) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 9731940489) (lf 704523) (lf 7674737338654227218470) (lf 9731940489)) (node (lf 101717107859607) (lf 8043735265026314502172) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698569923) (lf 1130514566271811592) (lf 14698569923) (lf 14698569923)) (node (lf 8121147447) (lf 6051225687487578062860) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944730714125) (lf 102263910383674) (lf 127557845844056) (lf 15944730714125)) (node (lf 140749837828256) (lf 8265123224305089069100) (lf 140749837828256) (lf 140749837828256)) (node (lf 9224371956933029609626) (lf 138001058676774) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326217) (lf 792718200033984532) (lf 3326217) (lf 3326217))) (node (node (lf 11476983971) (lf 10469687324) (lf 11476983971) (lf 11476983971)) (node (lf 126457260597382) (lf 9150539925943575281722) (lf 126457260597382) (lf 126457260597382)) (node (lf 141302345441489) (lf 138004280361054) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178821) (lf 7231817313704694988822) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286739) (lf 3457357) (lf 972878684648833046) (lf 286739)) (node (lf 88859811120685952352403462) (lf 109963377180726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514274869385) (lf 8043699260418551283784) (lf 110514274869385) (lf 110514274869385)) (node (lf 15504007363) (lf 765686706262409224) (lf 15504007363) (lf 15504007363))) (node (node (lf 42334217805837) (lf 3449251) (lf 7969741127546529169444) (lf 42334217805837)) (node (lf 4228243495) (lf 6862963500321660567580) (lf 4228243495) (lf 4228243495)) (node (lf 114912724033677) (lf 1035947767908483158) (lf 114912724033677) (lf 114912724033677)) (node (lf 893005) (lf 127555697967112) (lf 893005) (lf 893005))) (node (node (lf 14161207443) (lf 900805696709787676) (lf 891813893100847152) (lf 14161207443)) (node (lf 34638576115755) (lf 1026906484061798428) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232641470487) (lf 138000520839188) (lf 52232641470487) (lf 52232641470487)) (node (lf 141303956054201) (lf 7305658327697637818380) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2080595991) (lf 1026932874555457612) (lf 1044949476047454278) (lf 2080595991)) (node (lf 46734412161093) (lf 8486340043499488362550) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101304989) (lf 130853293170730) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 891802890870751252) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597587) (lf 3211609) (lf 1044949472826228758) (lf 1597587)) (node (lf 25841543503907) (lf 12483117114) (lf 25841543503907) (lf 25841543503907)) (node (lf 128107668906121) (lf 981894677043822664) (lf 128107668906121) (lf 128107668906121)) (node (lf 1062977070778040516) (lf 828744803935240200) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 385041) (lf 3441023) (lf 7969930278730879074340) (lf 385041)) (node (lf 11879702701) (lf 8412535038512355262492) (lf 11879702701) (lf 11879702701)) (node (lf 6375989319) (lf 9150612001129799385178) (lf 6375989319) (lf 6375989319)) (node (lf 24696946736) (lf 1044953869933281288) (lf 24696946736) (lf 24696946736))) (node (node (lf 819742003734659206) (lf 94565113888779) (lf 1044949474571059248) (lf 819742003734659206)) (node (lf 34638576148527) (lf 8412553061706957799468) (lf 34638576148527) (lf 34638576148527)) (node (lf 66526426865737) (lf 1130496975293464602) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105581) (lf 972878683977744396) (lf 2105581) (lf 2105581))) (node (node (lf 8191210140627843104918) (lf 1117009263874179083) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840344261) (lf 100062672371766) (lf 125907840344261) (lf 125907840344261)) (node (lf 105784551419033653416149022) (lf 138003608961118) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309863) (lf 999895880608120852) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 828755800259641370) (lf 13221568645)) (node (lf 33538393350187) (lf 126457528238156) (lf 33538393350187) (lf 33538393350187)) (node (lf 120410282221763) (lf 112157300277324) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407143526567) (lf 1044923083607244808) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 783713206245867654) (lf 12482723847) (lf 909828290939273254) (lf 783713206245867654)) (node (lf 12349489316) (lf 8265042150715703230492) (lf 12349489316) (lf 12349489316)) (node (lf 114912656949392) (lf 675614718748180488) (lf 114912656949392) (lf 114912656949392)) (node (lf 2056371) (lf 936825693675880460) (lf 2056371) (lf 2056371))) (node (node (lf 120407194820755) (lf 1035927979182309430) (lf 936857586492899398) (lf 120407194820755)) (node (lf 17248542905) (lf 9150503889449974857772) (lf 17248542905) (lf 17248542905)) (node (lf 1794139) (lf 999887086058979360) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 738672804676943892) (lf 3252619) (lf 3252619))) (node (node (lf 1335331) (lf 123154362876000) (lf 1335331) (lf 1335331)) (node (lf 47833655337027) (lf 918836584336949306) (lf 47833655337027) (lf 47833655337027)) (node (lf 12986944728738332016672) (lf 1130525565549002822) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3391803) (lf 127556636950548) (lf 3391803) (lf 3391803)))) (node (node (node (lf 900799099506311300) (lf 3457387) (lf 1044931881311010848) (lf 900799099506311300)) (node (lf 130303739125925) (lf 123159932829786) (lf 130303739125925) (lf 130303739125925)) (node (lf 51132458639373) (lf 1117009263874195540) (lf 51132458639373) (lf 51132458639373)) (node (lf 136355080093924) (lf 6494019600652427411464) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 10805715081) (lf 14630871130) (lf 1044949473899970598) (lf 10805715081)) (node (lf 105015642841239) (lf 954848890023739420) (lf 105015642841239) (lf 105015642841239)) (node (lf 51132995625029) (lf 138004279656456) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986798679) (lf 828747003226963980) (lf 7986798679) (lf 7986798679))) (node (node (lf 33537319477261) (lf 918844284206678088) (lf 15973810360) (lf 33537319477261)) (node (lf 6644342851) (lf 9150566939844758159404) (lf 6644342851) (lf 6644342851)) (node (lf 6510321755) (lf 1130514568285077542) (lf 6510321755) (lf 6510321755)) (node (lf 3260685) (lf 909811792090447892) (lf 3260685) (lf 3260685))) (node (node (lf 15235113123) (lf 126454307012636) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 102261695627322) (lf 48933166964805) (lf 48933166964805)) (node (lf 9445746397716005191888) (lf 630578715964833800) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3342661) (lf 7305631311597431685142) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1106053) (lf 3260753) (lf 7305793441184017317910) (lf 1106053)) (node (lf 1035923583015338118) (lf 119858981978166) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107668906183) (lf 954873077937373256) (lf 128107668906183) (lf 128107668906183)) (node (lf 13134604257418382426148) (lf 882780298318872584) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 95118293082253) (lf 3187075) (lf 1044928583044513828) (lf 95118293082253)) (node (lf 16040468655) (lf 774704903586414620) (lf 16040468655) (lf 16040468655)) (node (lf 130305886822541) (lf 1035951066443415638) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315497005) (lf 7305793433487435923464) (lf 7315497005) (lf 7315497005))) (node (node (lf 1243008891726479364) (lf 981870489734168604) (lf 130854233178160) (lf 1243008891726479364)) (node (lf 11584825526706189451290) (lf 7822239236948668891180) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 65426780905495) (lf 1130494776001740822) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153058410315055288) (lf 7453250294686092181516) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 6375596055) (lf 116557292945492) (lf 1071978770393186374) (lf 6375596055)) (node (lf 55531042021381) (lf 7822338321638029361206) (lf 55531042021381) (lf 55531042021381)) (node (lf 8265136760400524181660) (lf 1130512369932877872) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3162395) (lf 792724797103849492) (lf 3162395) (lf 3162395)))) (node (node (node (lf 872488965) (lf 3359067) (lf 6125039693076896153626) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 13422477384) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262138234951729288) (lf 1026930673317609544) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1062977070777794724) (lf 7969669054559328321544) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 385031) (lf 1105931) (lf 130857454305316) (lf 385031)) (node (lf 3959873587) (lf 7822257242551085383708) (lf 3959873587) (lf 3959873587)) (node (lf 53331750395977) (lf 1026943867457142880) (lf 53331750395977) (lf 53331750395977)) (node (lf 974947) (lf 675616911396077580) (lf 974947) (lf 974947))) (node (node (lf 819742003734659206) (lf 837769595577647158) (lf 936853188446388286) (lf 819742003734659206)) (node (lf 4228309023) (lf 7822320301741961707564) (lf 4228309023) (lf 4228309023)) (node (lf 12691900407449987498056) (lf 1130512368456482842) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 7986733119) (lf 7453340366678639755276) (lf 7986733119) (lf 7986733119))) (node (node (lf 1297054836638056464) (lf 126452897726550) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 125907571875973) (lf 9150566945342316298294) (lf 125907571875973) (lf 125907571875973)) (node (lf 123160269373598) (lf 1130512370872401982) (lf 123160269373598) (lf 123160269373598)) (node (lf 3195179) (lf 118759604551700) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1105927) (lf 3424613) (lf 972878684917268506) (lf 1105927)) (node (lf 33538124898317) (lf 119860995244116) (lf 33538124898317) (lf 33538124898317)) (node (lf 981896882577490058) (lf 9150566957436944203852) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 135805189808295) (lf 7969732104954111623176) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288473613) (lf 13422878792) (lf 127555698212902) (lf 3288473613)) (node (lf 1499191) (lf 918820091662532636) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 1130493675550572552) (lf 5839167571) (lf 5839167571)) (node (lf 1126035161941164210) (lf 130851279110156) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 8043492070650799079562) (lf 900822189384204346) (lf 130855172767814) (lf 8043492070650799079562)) (node (lf 12416589985) (lf 8486457131592242069548) (lf 12416589985) (lf 12416589985)) (node (lf 12765570287955625000986) (lf 1130500274499485732) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3482023) (lf 909809593067159572) (lf 3482023) (lf 3482023))) (node (node (lf 3422871587) (lf 1117018059967332363) (lf 3422871587) (lf 3422871587)) (node (lf 98530627489893313900199942) (lf 8486421110491804434490) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025179345) (lf 1130517869235929162) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522875) (lf 127556905418772) (lf 3522875) (lf 3522875)))) (node (node (node (lf 109960827576452) (lf 3375473) (lf 999900283084193824) (lf 109960827576452)) (node (lf 130303739076749) (lf 136354072559706) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114897932) (lf 981901274113589332) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 59930564976683) (lf 1044928581165465608) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 14027071633) (lf 15301927012) (lf 828759099868315690) (lf 14027071633)) (node (lf 9076653869361651925158) (lf 1026906483659030556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632852) (lf 1130491476795719692) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130743) (lf 6051252709085342334988) (lf 16712130743) (lf 16712130743))) (node (node (lf 88521223397517) (lf 981894678989979720) (lf 7674737355146901635140) (lf 88521223397517)) (node (lf 13624713411) (lf 9150593961442522431532) (lf 13624713411) (lf 13624713411)) (node (lf 6510321749) (lf 130853024735270) (lf 6510321749) (lf 6510321749)) (node (lf 3211535) (lf 127553683800084) (lf 3211535) (lf 3211535))) (node (node (lf 6778298373) (lf 102266124582956) (lf 6778298373) (lf 6778298373)) (node (lf 48933166964745) (lf 8486484160886587736122) (lf 48933166964745) (lf 48933166964745)) (node (lf 9445746397715736690848) (lf 6124949611188743929864) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3260743) (lf 828753600967917590) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155653) (lf 3490121) (lf 7453250300183650320406) (lf 155653)) (node (lf 15369347237) (lf 119858310889516) (lf 15369347237) (lf 15369347237)) (node (lf 12101460473106039095364) (lf 1008908578226700346) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 7181492323) (lf 7969624018563054534664) (lf 7181492323) (lf 7181492323))) (node (node (lf 614411) (lf 3359091) (lf 7969930276531855818784) (lf 614411)) (node (lf 1062946280693858444) (lf 126459138850916) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121509793849541) (lf 9150593983432754987092) (lf 121509793849541) (lf 121509793849541)) (node (lf 13355929156955920744490) (lf 1044931879700398088) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1812111379) (lf 1138794) (lf 909828291207708714) (lf 1812111379)) (node (lf 1515703) (lf 8486484144393913319452) (lf 1515703) (lf 1515703)) (node (lf 120960776315090) (lf 1130507969470382092) (lf 120960776315090) (lf 120960776315090)) (node (lf 206716307161204) (lf 7969714092754625363980) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 120956816408716) (lf 1117002667811340360) (lf 7969930296323065118788) (lf 120956816408716)) (node (lf 15235342531) (lf 7379535399074901999670) (lf 15235342531) (lf 15235342531)) (node (lf 6241755165) (lf 1130511270018580522) (lf 6241755165) (lf 6241755165)) (node (lf 3178773) (lf 891800691847462932) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204359) (lf 3473749) (lf 1044942875756363798) (lf 1204359)) (node (lf 2617548809) (lf 112162668904506) (lf 2617548809) (lf 2617548809)) (node (lf 114912455598217) (lf 9150539933640156676168) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108474425509) (lf 999873890375335944) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 6346382602072256233604) (lf 3441021) (lf 882806693040783396) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 774704904928591900) (lf 16040452263) (lf 16040452263)) (node (lf 8707854107422429315212) (lf 136347495776342) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958118) (lf 7969885227341442498568) (lf 1958118) (lf 1958118))) (node (node (lf 47830836371475) (lf 1116978477548142603) (lf 7969876242132420296752) (lf 47830836371475)) (node (lf 1126004372998013082) (lf 9150404810258172526636) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 48934106603593) (lf 1130514567211335702) (lf 48934106603593) (lf 48934106603593)) (node (lf 893021) (lf 7305703363693911605260) (lf 893021) (lf 893021))) (node (node (lf 14966595743) (lf 1026937269984591879) (lf 1044953874765119568) (lf 14966595743)) (node (lf 112713432342723) (lf 8412670160794827784246) (lf 112713432342723) (lf 112713432342723)) (node (lf 6510338127) (lf 1130525564072607792) (lf 6510338127) (lf 6510338127)) (node (lf 3326235) (lf 999890383049900052) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2483134469) (lf 3162463) (lf 7969714100451206758426) (lf 2483134469)) (node (lf 6862972516324592599178) (lf 13422641224) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829174317131) (lf 8412670172889455689804) (lf 58829174317131) (lf 58829174317131)) (node (lf 128108608643271) (lf 1044919785072312328) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1302673) (lf 10470121500) (lf 7305703377987562766374) (lf 1302673)) (node (lf 1466515) (lf 8486340029205837201436) (lf 1466515) (lf 1466515)) (node (lf 101553310987325458780586000) (lf 1035953265735155812) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13651122103079349665842) (lf 765688905285664780) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 85232590957989897477251082) (lf 954863185889493046) (lf 909834889216999492) (lf 85232590957989897477251082)) (node (lf 12819292335) (lf 7822338316140471222316) (lf 12819292335) (lf 12819292335)) (node (lf 136904298930377) (lf 1130493677161185312) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249018081) (lf 8191246158425383026700) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805829789) (lf 1026940568519524363) (lf 10805829789) (lf 10805829789)) (node (lf 8412670172896167502018) (lf 1026920777712959542) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 53332690018385) (lf 138004280098878) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391789) (lf 936856480001851412) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122439) (lf 3408231) (lf 1044925284241145888) (lf 1122439)) (node (lf 90673421238059478307651596) (lf 136353669906516) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162635) (lf 1026932872340865100) (lf 59928820162635) (lf 59928820162635)) (node (lf 9076870068535266164902) (lf 7231871349203642138632) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3288604689) (lf 14227767307) (lf 7674728331454972461094) (lf 3288604689)) (node (lf 101717107957927) (lf 918820093004709916) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698586323) (lf 1130507969201946632) (lf 14698586323) (lf 14698586323)) (node (lf 991351) (lf 7305586270103599759372) (lf 991351) (lf 991351))) (node (node (lf 18143888236565) (lf 1026922976333217799) (lf 127557308973136) (lf 18143888236565)) (node (lf 140750240546992) (lf 1026915279752052780) (lf 140750240546992) (lf 140750240546992)) (node (lf 120410684874907) (lf 1130496976098770982) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211529) (lf 738675003700232212) (lf 3211529) (lf 3211529))) (node (node (lf 11476967587) (lf 109961632350236) (lf 11476967587) (lf 11476967587)) (node (lf 109964519030918) (lf 8412670162993851039802) (lf 109964519030918) (lf 109964519030918)) (node (lf 123709890961617) (lf 127557845295192) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309887) (lf 127557845057556) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 155659) (lf 3260747) (lf 882806692101259286) (lf 155659)) (node (lf 3691307043) (lf 11543593004) (lf 3691307043) (lf 3691307043)) (node (lf 114912455614661) (lf 1035930175990972474) (lf 114912455614661) (lf 114912455614661)) (node (lf 15504023779) (lf 720650709317615624) (lf 15504023779) (lf 15504023779))) (node (node (lf 1663115) (lf 3375481) (lf 828753601907441700) (lf 1663115)) (node (lf 4228259887) (lf 136354877866086) (lf 4228259887) (lf 4228259887)) (node (lf 130305886871693) (lf 1035944469642133588) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742797) (lf 936849886690279432) (lf 7315742797) (lf 7315742797))) (node (node (lf 5570256915) (lf 774704907143184412) (lf 1071961176327831594) (lf 5570256915)) (node (lf 1531963) (lf 8486511165991677591580) (lf 1531963) (lf 1531963)) (node (lf 52232775721031) (lf 137999044263956) (lf 52232775721031) (lf 52232775721031)) (node (lf 136905775325369) (lf 1044925282898968588) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214846487) (lf 1008918475777507404) (lf 1044953873959813188) (lf 2214846487)) (node (lf 1613893) (lf 8043618185729653817398) (lf 1613893) (lf 1613893)) (node (lf 14832853149) (lf 1130522265135022122) (lf 14832853149) (lf 14832853149)) (node (lf 3326229) (lf 127554086502420) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335435) (lf 3424599) (lf 1044943975268007958) (lf 1335435)) (node (lf 162730271342600) (lf 123157785346106) (lf 162730271342600) (lf 162730271342600)) (node (lf 128107668971721) (lf 109958277021768) (lf 128107668971721) (lf 128107668971721)) (node (lf 130307766132901) (lf 6051207670890045292552) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 7527046286980775231620) (lf 3359103) (lf 130854233079844) (lf 7527046286980775231620)) (node (lf 3288702993) (lf 7822239228152575868956) (lf 3288702993) (lf 3288702993)) (node (lf 6376005711) (lf 9150593986731289870426) (lf 6376005711) (lf 6376005711)) (node (lf 16040902830) (lf 7969930263337716285448) (lf 16040902830) (lf 16040902830))) (node (node (lf 10256777031044682629126) (lf 900814492802809900) (lf 7969885249331675054128) (lf 10256777031044682629126)) (node (lf 4094009373) (lf 837764094462738476) (lf 4094009373) (lf 4094009373)) (node (lf 66526426882121) (lf 1130493676758532122) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105595) (lf 891813890684928012) (lf 2105595) (lf 2105595))) (node (node (lf 12819095703) (lf 116555346771975) (lf 130857454665808) (lf 12819095703)) (node (lf 125907840311491) (lf 1008906378532274230) (lf 125907840311491) (lf 125907840311491)) (node (lf 6376087583) (lf 138002669437008) (lf 6376087583) (lf 6376087583)) (node (lf 3277089) (lf 891809487940616212) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 828753601236353050) (lf 4630814725)) (node (lf 837765199679471754) (lf 119860458373196) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 58829979607107) (lf 981896874993303628) (lf 58829979607107) (lf 58829979607107)) (node (lf 135805324288199) (lf 828750301493461000) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1302663) (lf 12214919222) (lf 855785095410728998) (lf 1302663)) (node (lf 12550824099) (lf 7822320292945868685340) (lf 12550824099) (lf 12550824099)) (node (lf 123709085524113) (lf 1130480481410842632) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023603) (lf 882782497342128140) (lf 2023603) (lf 2023603))) (node (node (lf 102814874558611) (lf 1008906381149601846) (lf 127556503666756) (lf 102814874558611)) (node (lf 860289795624386718) (lf 8412634126500250615852) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 136354006204616) (lf 1130507970812559392) (lf 136354006204616) (lf 136354006204616)) (node (lf 3187075) (lf 1044953870201716748) (lf 3187075) (lf 3187075))) (node (node (lf 15100813469) (lf 1026943867054456839) (lf 15100813469) (lf 15100813469)) (node (lf 8412670172895966150788) (lf 7527172404258653405242) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944728738600517712) (lf 138004682801220) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424567) (lf 936857579513495572) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3359083) (lf 1044926383752790048) (lf 1122313)) (node (lf 97318390292621) (lf 15435874390) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132727140421) (lf 1008922871206690900) (lf 51132727140421) (lf 51132727140421)) (node (lf 136904835915977) (lf 8191102041038283653128) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10805715085) (lf 1138774) (lf 7969885243834116915238) (lf 10805715085)) (node (lf 135802102669479) (lf 8265096193911231774748) (lf 135802102669479) (lf 135802102669479)) (node (lf 14698569875) (lf 1130517864806744072) (lf 14698569875) (lf 14698569875)) (node (lf 974951) (lf 6125012663782550487052) (lf 974951) (lf 974951))) (node (node (lf 18143888187405) (lf 1116994970222805003) (lf 130856380727384) (lf 18143888187405)) (node (lf 1597507) (lf 8412697176895033917484) (lf 1597507) (lf 1597507)) (node (lf 9224362949183415074970) (lf 1130507971215212582) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178765) (lf 101165404733460) (lf 3178765) (lf 3178765))) (node (node (lf 12013854883) (lf 119857237147676) (lf 12013854883) (lf 12013854883)) (node (lf 126457193447558) (lf 981886979388653626) (lf 126457193447558) (lf 126457193447558)) (node (lf 123709622460577) (lf 130856782831710) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195205) (lf 7674539171474529533974) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548883) (lf 3490125) (lf 999900282413105174) (lf 548883)) (node (lf 127005875298467) (lf 112162400469046) (lf 127005875298467) (lf 127005875298467)) (node (lf 119311039013063) (lf 8265060189303468556360) (lf 119311039013063) (lf 119311039013063)) (node (lf 15504007331) (lf 792708304429285384) (lf 15504007331) (lf 15504007331))) (node (node (lf 80999653353768227677749252) (lf 3473785) (lf 1044926384021225508) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 7379472334386467536924) (lf 11879702699) (lf 11879702699)) (node (lf 121510062301325) (lf 119853881704534) (lf 121510062301325) (lf 121510062301325)) (node (lf 892973) (lf 130854232850440) (lf 892973) (lf 892973))) (node (node (lf 12013756563) (lf 918820095219302428) (lf 936849889374634032) (lf 12013756563)) (node (lf 34638576050203) (lf 9150611967044938924060) (lf 34638576050203) (lf 34638576050203)) (node (lf 47834326425623) (lf 138001460477972) (lf 47834326425623) (lf 47834326425623)) (node (lf 136904835801273) (lf 1044926382410612748) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 4228112411) (lf 112159515033676) (lf 1071971073811677254) (lf 4228112411)) (node (lf 55530505183301) (lf 837769593363054646) (lf 55530505183301) (lf 55530505183301)) (node (lf 14832804045) (lf 138004682588202) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 936838887815544852) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597603) (lf 3227993) (lf 1044953870872805398) (lf 1597603)) (node (lf 32438747504683) (lf 136351925076026) (lf 32438747504683) (lf 32438747504683)) (node (lf 8560262142083443769540) (lf 9150566955237920948296) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1062977070778040484) (lf 7231799291609604079624) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 647185) (lf 3473791) (lf 1044949473765752868) (lf 647185)) (node (lf 11879686289) (lf 819740901202378780) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 1035947768177016922) (lf 1712209) (lf 1712209)) (node (lf 202317387923504) (lf 1071975467697504264) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 86871553228934) (lf 94567328989228) (lf 1044953872617635888) (lf 86871553228934)) (node (lf 34638576148511) (lf 8486340038001930223660) (lf 34638576148511) (lf 34638576148511)) (node (lf 66526963769417) (lf 1130500273828397082) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105565) (lf 999900281742016524) (lf 2105565) (lf 2105565))) (node (node (lf 1318945) (lf 119855827861590) (lf 1318945) (lf 1318945)) (node (lf 112713432342661) (lf 1116992771199778870) (lf 112713432342661) (lf 112713432342661)) (node (lf 123710025195679) (lf 15973417077) (lf 123710025195679) (lf 123710025195679)) (node (lf 3457321) (lf 127555160375316) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 7305703371390492999706) (lf 11074117765)) (node (lf 26941055131661) (lf 13691076684) (lf 26941055131661) (lf 26941055131661)) (node (lf 981896882577490058) (lf 8265123241897275113548) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 127008828350631) (lf 6125057697579801018376) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187857) (lf 12483354682) (lf 936849888703545382) (lf 1187857)) (node (lf 1507506) (lf 900805694495195164) (lf 1507506) (lf 1507506)) (node (lf 123159329734800) (lf 1130485978969063432) (lf 123159329734800) (lf 123159329734800)) (node (lf 1859795) (lf 972854491231715340) (lf 1859795) (lf 1859795))) (node (node (lf 120409073901723) (lf 100064887128118) (lf 972886383511928902) (lf 120409073901723)) (node (lf 12819243169) (lf 8043735273822407524396) (lf 12819243169) (lf 12819243169)) (node (lf 52232909905995) (lf 138004682506272) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260675) (lf 792716001010696212) (lf 3260675) (lf 3260675))) (node (node (lf 2617548835) (lf 123154631311456) (lf 2617548835) (lf 2617548835)) (node (lf 47834058006599) (lf 8043699252721969889338) (lf 47834058006599) (lf 47834058006599)) (node (lf 12986944727638820388896) (lf 138004280164422) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3440955) (lf 936859778536783892) (lf 3440955) (lf 3440955)))) (node (node (node (lf 900799099506311300) (lf 3506539) (lf 882806692772347936) (lf 900799099506311300)) (node (lf 97318390243469) (lf 125358956118106) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 8265123246295321624660) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108541542600) (lf 828755799051681800) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11879456905) (lf 15033171975) (lf 1044953871946547238) (lf 11879456905)) (node (lf 105015642742935) (lf 9150539909450900865052) (lf 105015642742935) (lf 105015642742935)) (node (lf 51133264076869) (lf 138004682309640) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986798647) (lf 7010456379322219577356) (lf 7986798647) (lf 7986798647))) (node (node (lf 51129505521677) (lf 918844284475113544) (lf 8191237178713918963774) (lf 51129505521677)) (node (lf 5033746499) (lf 8412724198492798189612) (lf 5033746499) (lf 5033746499)) (node (lf 6241869909) (lf 1130517866820010022) (lf 6241869909) (lf 6241869909)) (node (lf 3293453) (lf 936833390257324052) (lf 3293453) (lf 3293453))) (node (node (lf 1351717) (lf 10469851164) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 1116994970223034426) (lf 40136939708425) (lf 40136939708425)) (node (lf 8302034753247350751392) (lf 5534653800828964536328) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3162439) (lf 7674566193072293806102) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 7453367393773962166294) (lf 1138821)) (node (lf 1035927981061849222) (lf 125356540198966) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502125705) (lf 8043735289215570313288) (lf 119310502125705) (lf 119310502125705)) (node (lf 13134604253569890156580) (lf 891787497707831304) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 112710479126669) (lf 3219847) (lf 7010555471708161441828) (lf 112710479126669)) (node (lf 11745452199) (lf 8043555121041219354652) (lf 11745452199) (lf 11745452199)) (node (lf 8707854109071898132676) (lf 123152416637014) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676941) (lf 7674728314962298044424) (lf 15906676941) (lf 15906676941))) (node (node (lf 10182981046450943836164) (lf 981870490002604060) (lf 7305766433879904206896) (lf 10182981046450943836164)) (node (lf 105015911276699) (lf 8043600165833586163756) (lf 105015911276699) (lf 105015911276699)) (node (lf 103367511432038939215151174) (lf 1130496975025029142) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058409375531192) (lf 7969759128750899150860) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 6375858207) (lf 116554004594699) (lf 130857454583878) (lf 6375858207)) (node (lf 97926681115943860034904130) (lf 8043699250522946633782) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1826911) (lf 1130514568956166192) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 101166210138132) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 6272613645666841002010) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 119860189937736) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8560262142083443769480) (lf 9150611991234194735176) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1892455) (lf 8191029983444245594120) (lf 1892455) (lf 1892455))) (node (node (lf 647199) (lf 100064618266635) (lf 6494019617145101828134) (lf 647199)) (node (lf 3691405347) (lf 837755298369716252) (lf 3691405347) (lf 3691405347)) (node (lf 5436448841) (lf 9150612004428334268512) (lf 5436448841) (lf 5436448841)) (node (lf 974931) (lf 693631310173995020) (lf 974931) (lf 974931))) (node (node (lf 1269787) (lf 900819985864507399) (lf 999903583229689918) (lf 1269787)) (node (lf 11732412989545260630046) (lf 8043681230626878980140) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12691900407449987481672) (lf 1130514567479771162) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 25636552798) (lf 7305793435686459179020) (lf 25636552798) (lf 25636552798))) (node (node (lf 10625756950164884652048) (lf 9329000534) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125908377247941) (lf 8412724203990356328502) (lf 125908377247941) (lf 125908377247941)) (node (lf 15034212510) (lf 1130514569895690302) (lf 15034212510) (lf 15034212510)) (node (lf 3244331) (lf 15570763796) (lf 3244331) (lf 3244331)))) (node (node (node (lf 73735) (lf 3457381) (lf 999900282681540634) (lf 73735)) (node (lf 33538393350181) (lf 123159530176596) (lf 33538393350181) (lf 33538393350181)) (node (lf 119860392116362) (lf 8412724216084984234060) (lf 119860392116362) (lf 119860392116362)) (node (lf 9076870068535266394310) (lf 1044925282630533128) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5435957261) (lf 13422911560) (lf 130854233096230) (lf 5435957261)) (node (lf 30239992635415) (lf 8043699236229295472668) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107603027) (lf 1130494775062216712) (lf 6107603027) (lf 6107603027)) (node (lf 991349) (lf 5682272791614206427148) (lf 991349) (lf 991349))) (node (node (lf 8043618172539944263818) (lf 954865384912748602) (lf 936859785516154954) (lf 8043618172539944263818)) (node (lf 17248493745) (lf 954857686116761644) (lf 17248493745) (lf 17248493745)) (node (lf 12765561280206010400794) (lf 138001058660388) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3514795) (lf 936831191234035732) (lf 3514795) (lf 3514795))) (node (node (lf 6644097059) (lf 136347495776267) (lf 6644097059) (lf 6644097059)) (node (lf 98531217785703672605851654) (lf 918836585679126586) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345490649) (lf 1130525565817438282) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309885) (lf 972891874627551252) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1138699) (lf 3408241) (lf 127555698163744) (lf 1138699)) (node (lf 792728653582860428) (lf 125359358771296) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082885) (lf 9150566961834990714964) (lf 114912724082885) (lf 114912724082885)) (node (lf 58830516477995) (lf 7305703361494888349704) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14027202705) (lf 15436144742) (lf 7305703380186586021930) (lf 14027202705)) (node (lf 9076653869361651925142) (lf 85769021210652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726246480931749908) (lf 1130493675819008012) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577781943) (lf 6125039685380314759180) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506840682637) (lf 981894679258415176) (lf 7969885260326791331908) (lf 121506840682637)) (node (lf 14161584323) (lf 1026915280154820652) (lf 14161584323) (lf 14161584323)) (node (lf 6510321741) (lf 138004682555430) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 738678302235164692) (lf 3244303) (lf 3244303))) (node (node (lf 11611185315) (lf 109962706092076) (lf 11611185315) (lf 11611185315)) (node (lf 48933703852101) (lf 981886980462428218) (lf 48933703852101) (lf 48933703852101)) (node (lf 9445746396616225063072) (lf 6272523563778688778248) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3293511) (lf 7231871356900223533078) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 7231916392896497319958) (lf 286725)) (node (lf 125905692565637) (lf 123156845821996) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101460469257547055112) (lf 9150593969139103825978) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 6913024067) (lf 1044912088490803208) (lf 6913024067) (lf 6913024067))) (node (node (lf 1155211) (lf 3391859) (lf 8191327234213792120864) (lf 1155211)) (node (lf 1433647) (lf 15301689444) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 8486529211176512684116) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 855785093397463048) (lf 1941613) (lf 1941613))) (node (node (lf 1812127763) (lf 16644104312) (lf 936849888971980842) (lf 1812127763)) (node (lf 16711622839) (lf 981870487788011548) (lf 16711622839) (lf 16711622839)) (node (lf 118761551708356) (lf 1130514566540247052) (lf 118761551708356) (lf 118761551708356)) (node (lf 1693419988264583256) (lf 1044923083875680268) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 120957017759884) (lf 112159246434380) (lf 8191291225207982391364) (lf 120957017759884)) (node (lf 14161633475) (lf 7527109351664846848054) (lf 14161633475) (lf 14161633475)) (node (lf 15101305051) (lf 1130512369530224682) (lf 15101305051) (lf 15101305051)) (node (lf 3195157) (lf 936836688792256532) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335431) (lf 3490133) (lf 7674737329858134196246) (lf 1335431)) (node (lf 3288653833) (lf 116560715481146) (lf 3288653833) (lf 3288653833)) (node (lf 128107668906181) (lf 981894675970048072) (lf 128107668906181) (lf 128107668906181)) (node (lf 130307497681061) (lf 127552475791368) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 7526974222789667537028) (lf 3473789) (lf 891813892295540772) (lf 7526974222789667537028)) (node (lf 16040583343) (lf 9150359765465805717532) (lf 16040583343) (lf 16040583343)) (node (lf 8707854109071898083468) (lf 8412724223781565628506) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040902830) (lf 8191246156226359771144) (lf 16040902830) (lf 16040902830))) (node (node (lf 47832446984211) (lf 819749699509993516) (lf 8191237171017337569328) (lf 47832446984211)) (node (lf 1126002723126591642) (lf 7379535393577343860780) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66526426882133) (lf 1130525562327777302) (lf 66526426882133) (lf 66526426882133)) (node (lf 892989) (lf 7969786150348663422988) (lf 892989) (lf 892989))) (node (node (lf 10671579287) (lf 1026937269984591883) (lf 1071975472529342544) (lf 10671579287)) (node (lf 117111478853827) (lf 8486457137089800208438) (lf 117111478853827) (lf 117111478853827)) (node (lf 6510338079) (lf 138004279984176) (lf 6510338079) (lf 6510338079)) (node (lf 3178785) (lf 127554489204756) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630618117) (lf 3211615) (lf 6272631660065350516762) (lf 4630618117)) (node (lf 783720904639398026) (lf 136352864600136) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 50032947060803) (lf 8486457149184428113996) (lf 50032947060803) (lf 50032947060803)) (node (lf 135805726957799) (lf 6051252706886319079432) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1433745) (lf 11543085063) (lf 7674638259462424887334) (lf 1433745)) (node (lf 12550856883) (lf 837755299711893532) (lf 12550856883) (lf 12550856883)) (node (lf 123709085556937) (lf 1117018059967381604) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056439) (lf 792710503452540940) (lf 2056439) (lf 2056439))) (node (node (lf 85232590957989897410068490) (lf 100064618528822) (lf 936856486981271620) (lf 85232590957989897410068490)) (node (lf 12819292319) (lf 918828887755554860) (lf 12819292319) (lf 12819292319)) (node (lf 1117015867454554312) (lf 1130496975696117792) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2105593) (lf 1044943974596919308) (lf 2105593) (lf 2105593))) (node (node (lf 15100813471) (lf 1026940571136852058) (lf 15100813471) (lf 15100813471)) (node (lf 7822338331541218279556) (lf 9150611981338590085174) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332690018337) (lf 138004682752062) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440941) (lf 972885277557686292) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1237127) (lf 3424615) (lf 828753601639006240) (lf 1237127)) (node (lf 90673421238057828838834188) (lf 14630469718) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388921869) (lf 9150611993433217990732) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870067985174806694) (lf 7305658325498614562824) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436088337) (lf 14228217940) (lf 7969876236634862157862) (lf 5436088337)) (node (lf 105015777091751) (lf 9150503880653881835548) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916739) (lf 891787500862357512) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 7674521151578461880332) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236557) (lf 1026922976333217803) (lf 130855843856464) (lf 18143888236557)) (node (lf 140750240546976) (lf 94565114232876) (lf 140750240546976) (lf 140750240546976)) (node (lf 9224371956933029675210) (lf 1130500274633703462) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227913) (lf 747682203089190932) (lf 3227913) (lf 3227913))) (node (node (lf 12013838499) (lf 112160655638556) (lf 12013838499) (lf 12013838499)) (node (lf 1035937878814244998) (lf 8486457139288823463994) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 123709890961569) (lf 138004280311896) (lf 123709890961569) (lf 123709890961569)) (node (lf 3350935) (lf 127558247759892) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286731) (lf 3342667) (lf 891813891356016662) (lf 286731)) (node (lf 3691372583) (lf 136350985551916) (lf 3691372583) (lf 3691372583)) (node (lf 119310502125765) (lf 7822338331533634011208) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369789635) (lf 738665108095533064) (lf 15369789635) (lf 15369789635))) (node (node (lf 1155085) (lf 3408249) (lf 7305658340891777351716) (lf 1155085)) (node (lf 3154468903) (lf 16643981418) (lf 3154468903) (lf 3154468903)) (node (lf 121510062301381) (lf 1117009263874359380) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315742765) (lf 972878683709308936) (lf 7315742765) (lf 7315742765))) (node (node (lf 10403111059) (lf 819740903416971292) (lf 1044949474168406058) (lf 10403111059)) (node (lf 34638710399019) (lf 1008892085552283676) (lf 34638710399019) (lf 34638710399019)) (node (lf 52232775720983) (lf 137999446966292) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303956185305) (lf 6272640659568023879692) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 4228128799) (lf 1008918476045942860) (lf 130857454567492) (lf 4228128799)) (node (lf 46734143692867) (lf 8264979114614571089974) (lf 46734143692867) (lf 46734143692867)) (node (lf 15101305045) (lf 1130525563669954602) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 747687700647411732) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3490135) (lf 7674755344256643710998) (lf 1597579)) (node (lf 162730942431240) (lf 125356808634426) (lf 162730942431240) (lf 162730942431240)) (node (lf 119311039013001) (lf 1117002666804428872) (lf 119311039013001) (lf 119311039013001)) (node (lf 128108474179749) (lf 6124994647185017716744) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 139275) (lf 3383707) (lf 7674737337554715590692) (lf 139275)) (node (lf 401453) (lf 8043600157037493141532) (lf 401453) (lf 401453)) (node (lf 5302214727) (lf 8486529214475047567450) (lf 5302214727) (lf 5302214727)) (node (lf 7315529777) (lf 1044949471886704648) (lf 7315529777) (lf 7315529777))) (node (node (lf 10256777044239291965446) (lf 918828891043889196) (lf 1044943977012838448) (lf 10256777044239291965446)) (node (lf 1423171021246398492) (lf 8043618180232095678508) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 53332287332425) (lf 1130494776270176282) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056429) (lf 909828289194442764) (lf 2056429) (lf 2056429))) (node (node (lf 14966579351) (lf 116555346771979) (lf 1044957173836922968) (lf 14966579351)) (node (lf 125908377182403) (lf 1026920777310191670) (lf 125908377182403) (lf 125908377182403)) (node (lf 6376054863) (lf 118759604789336) (lf 6376054863) (lf 6376054863)) (node (lf 3227943) (lf 936845484885409812) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 7305658335394219212826) (lf 9463472261)) (node (lf 1417261) (lf 123158993305676) (lf 1417261) (lf 1417261)) (node (lf 99739700883462732043010058) (lf 1008918473160179788) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805324288167) (lf 7305631303900850290696) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1433735) (lf 12214255627) (lf 882806693175001126) (lf 1433735)) (node (lf 12550824083) (lf 900805693153017884) (lf 12550824083) (lf 12550824083)) (node (lf 123159329734856) (lf 74774642589704) (lf 123159329734856) (lf 123159329734856)) (node (lf 2056419) (lf 891789696731086860) (lf 2056419) (lf 2056419))) (node (node (lf 120407060603027) (lf 1008906381418037302) (lf 130855038550084) (lf 120407060603027)) (node (lf 12819308721) (lf 8486421102795223040044) (lf 12819308721) (lf 12819308721)) (node (lf 136354476007624) (lf 1130512368859136032) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195139) (lf 693636807732150292) (lf 3195139) (lf 3195139))) (node (node (lf 15100813457) (lf 1026943869403299936) (lf 15100813457) (lf 15100813457)) (node (lf 8412670172896167501956) (lf 900822185827434554) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 12986944728738600517664) (lf 1130514570432561222) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522871) (lf 972886377069330452) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740205138888510980100) (lf 3391851) (lf 7231916398394055458848) (lf 9740205138888510980100)) (node (lf 130304007577771) (lf 868438) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162629) (lf 1026937269984608340) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835899593) (lf 1044926382142177288) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11879456909) (lf 14630469639) (lf 1044943976341749798) (lf 11879456909)) (node (lf 135802102669463) (lf 8412670146501176623132) (lf 135802102669463) (lf 135802102669463)) (node (lf 981901281160872082) (lf 1130522262853320712) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 974935) (lf 6272586616372495335436) (lf 974935) (lf 974935))) (node (node (lf 33537319477269) (lf 1116994971498381370) (lf 127558248497246) (lf 33537319477269)) (node (lf 4765294659) (lf 8486484153190006341676) (lf 4765294659) (lf 4765294659)) (node (lf 9224371956382669815962) (lf 1130511269750145062) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195149) (lf 855768595756695572) (lf 3195149) (lf 3195149))) (node (node (lf 15235080355) (lf 123155772080156) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 1008908577555529786) (lf 1646665) (lf 1646665)) (node (lf 141302345441441) (lf 138004683014238) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227973) (lf 828750302432985110) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548899) (lf 3178833) (lf 127555698081814) (lf 548899)) (node (lf 127005875364007) (lf 116560447045686) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035271) (lf 918844282260521032) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876069) (lf 101164196724744) (lf 1876069) (lf 1876069))) (node (node (lf 81000833945388945089052676) (lf 3506553) (lf 6494019616045590200356) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 7527046286976412385308) (lf 11879702695) (lf 11879702695)) (node (lf 130306155323533) (lf 1117012562409111638) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693645) (lf 7969849198544423469064) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161240211) (lf 954848892238331932) (lf 972878686393663536) (lf 14161240211)) (node (lf 11584834534455804051498) (lf 6863008545114027376684) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 52232641372183) (lf 122053643190292) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153058410315186392) (lf 6494019602851450667020) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 6375596059) (lf 1117004865827602443) (lf 1044953874094030918) (lf 6375596059)) (node (lf 55531042054213) (lf 7527172402059630149686) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832803997) (lf 1130507971886301232) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 972867685371379732) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 130857454190614) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 112163608428616) (lf 58827831877675) (lf 58827831877675)) (node (lf 7969930299079227113608) (lf 1008916274808094792) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1044961022799544484) (lf 7305586267904576503816) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 253963) (lf 3506559) (lf 1044953871812329508) (lf 253963)) (node (lf 97318457409680) (lf 9150404801462079504412) (lf 97318457409680) (lf 97318457409680)) (node (lf 44535523156041) (lf 9150621008329054142554) (lf 44535523156041) (lf 44535523156041)) (node (lf 202317387923504) (lf 1044957168468213768) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 100065692762246) (lf 1116987273641295883) (lf 1044957171152568368) (lf 100065692762246)) (node (lf 4228341815) (lf 837764095804915756) (lf 4228341815) (lf 4228341815)) (node (lf 12691792317210438565960) (lf 138001058578458) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1941725) (lf 127555697999884) (lf 1941725) (lf 1941725))) (node (node (lf 53328528793629) (lf 123154362794070) (lf 53328528793629) (lf 53328528793629)) (node (lf 125908377215173) (lf 8412697182392592056374) (lf 125908377215173) (lf 125908377215173)) (node (lf 15034212570) (lf 16846274744) (lf 15034212570) (lf 15034212570)) (node (lf 3522857) (lf 108863999754260) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13221601413) (lf 3375461) (lf 891813891624452122) (lf 13221601413)) (node (lf 33538124898341) (lf 136353133035596) (lf 33538124898341) (lf 33538124898341)) (node (lf 112163810721930) (lf 8412697194487219961932) (lf 112163810721930) (lf 112163810721930)) (node (lf 135805726941351) (lf 6272631650169745866760) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1140957193) (lf 12482723851) (lf 972878685722574886) (lf 1140957193)) (node (lf 1458340) (lf 9150485866255372320796) (lf 1458340) (lf 1458340)) (node (lf 123159329702032) (lf 1130488177992351752) (lf 123159329702032) (lf 123159329702032)) (node (lf 1859763) (lf 999876089398591500) (lf 1859763) (lf 1859763))) (node (node (lf 120409073868947) (lf 1116992771199516683) (lf 999907981276201030) (lf 120409073868947)) (node (lf 17248542897) (lf 8265096202707324796972) (lf 17248542897) (lf 17248542897)) (node (lf 52232909840411) (lf 1130494776941264932) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 882787994900283412) (lf 3318163) (lf 3318163))) (node (node (lf 2885984291) (lf 1117015861950873696) (lf 2885984291) (lf 2885984291)) (node (lf 56630687899719) (lf 8265060181606887161914) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025212121) (lf 130855172218950) (lf 123710025212121) (lf 123710025212121)) (node (lf 3473723) (lf 972888576092618772) (lf 3473723) (lf 3473723)))) (node (node (node (lf 109960357789828) (lf 3539307) (lf 891813892027105312) (lf 109960357789828)) (node (lf 130304007577765) (lf 126458467762266) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 8412697198885266473044) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136355080093896) (lf 7305676339897124077576) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 14026940553) (lf 15033491552) (lf 1044957170481479718) (lf 14026940553)) (node (lf 135802505322647) (lf 981870486714236956) (lf 135802505322647) (lf 135802505322647)) (node (lf 48933972254741) (lf 137998104690700) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 7305604284502109274124) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537050976269) (lf 954873077803057159) (lf 7674737351848366751806) (lf 33537050976269)) (node (lf 6644359235) (lf 8486511174787770613804) (lf 6644359235) (lf 6644359235)) (node (lf 6241869901) (lf 1130525563401519142) (lf 6241869901) (lf 6241869901)) (node (lf 3326221) (lf 972862187813158932) (lf 3326221) (lf 3326221))) (node (node (lf 6778298403) (lf 136349911810076) (lf 6778298403) (lf 6778298403)) (node (lf 48933703852103) (lf 8265123232001670463546) (lf 48933703852103) (lf 48933703852103)) (node (lf 9445746397716005191840) (lf 5903588682303826657288) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3211591) (lf 7969714098252183502870) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 7674728322658879438870) (lf 1204357)) (node (lf 1035927981531652230) (lf 12214681654) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128106595147913) (lf 8265096218100487585864) (lf 128106595147913) (lf 128106595147913)) (node (lf 13134604257418382180388) (lf 909801896485748744) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 112711552868493) (lf 3375485) (lf 7305703376888051138596) (lf 112711552868493)) (node (lf 12819226795) (lf 8264916049926136627228) (lf 12819226795) (lf 12819226795)) (node (lf 8117504253868195217548) (lf 1117015860944044118) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676909) (lf 7969876220142187741192) (lf 15906676909) (lf 15906676909))) (node (node (lf 1243039678052057092) (lf 1008892087498440732) (lf 1044939578966261808) (lf 1243039678052057092)) (node (lf 105015911211163) (lf 8264961094718503436332) (lf 105015911211163) (lf 105015911211163)) (node (lf 103367511432038939215151126) (lf 1130500273559961622) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056411) (lf 1044928581433901068) (lf 2056411) (lf 2056411))) (node (node (lf 10805829787) (lf 116557561380948) (lf 1044953874362466378) (lf 10805829787)) (node (lf 97926090784102505085681668) (lf 8265060179407863906358) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690034775) (lf 1130517867491098672) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244315) (lf 891803990382395412) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483101701) (lf 3440987) (lf 828750302701420570) (lf 2483101701)) (node (lf 102816082665643) (lf 123158724870216) (lf 102816082665643) (lf 102816082665643)) (node (lf 8560262142083443753096) (lf 1117002666804592712) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1612353544697692230) (lf 1044917586049024008) (lf 1612353544697692230) (lf 1612353544697692230))) (node (node (lf 81605370723245044590002182) (lf 9060401163) (lf 828755801064947750) (lf 81605370723245044590002182)) (node (lf 1499315) (lf 8043618171436002656284) (lf 1499315) (lf 1499315)) (node (lf 6510223437) (lf 1035951066711900256) (lf 6510223437) (lf 6510223437)) (node (lf 811091) (lf 720652908340871180) (lf 811091) (lf 811091))) (node (node (lf 50031738724379) (lf 900819985864507403) (lf 127556101013566) (lf 50031738724379)) (node (lf 12819325111) (lf 8265042159511796252716) (lf 12819325111) (lf 12819325111)) (node (lf 123709622493385) (lf 999883787524096026) (lf 123709622493385) (lf 123709622493385)) (node (lf 25636552766) (lf 7969876222341210996748) (lf 25636552766) (lf 25636552766))) (node (node (lf 10625756950164884652048) (lf 136348502523990) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 117111747289221) (lf 8486511180285328752694) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967062686) (lf 1130517868430622782) (lf 14967062686) (lf 14967062686)) (node (lf 3260715) (lf 972881979022753812) (lf 3260715) (lf 3260715)))) (node (node (node (lf 188423) (lf 3506533) (lf 7305793443383040573466) (lf 188423)) (node (lf 26941055082509) (lf 125358553464916) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 8486511192379956658252) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266394278) (lf 6272640657369000624136) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2214731785) (lf 13691314252) (lf 1044939578295173158) (lf 2214731785)) (node (lf 34638307581975) (lf 8265060165114212745244) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704933395) (lf 1130496974085505032) (lf 5704933395) (lf 5704933395)) (node (lf 958565) (lf 5903633720499123699724) (lf 958565) (lf 958565))) (node (node (lf 8043618171440365453450) (lf 981886982408585274) (lf 999910180299456586) (lf 8043618171440365453450)) (node (lf 17248493729) (lf 9150539918246993887276) (lf 17248493729) (lf 17248493729)) (node (lf 122610245066955) (lf 1130507971080994852) (lf 122610245066955) (lf 122610245066955)) (node (lf 3547567) (lf 972859988789870612) (lf 3547567) (lf 3547567))) (node (node (lf 3422904355) (lf 94568469331996) (lf 3422904355) (lf 3422904355)) (node (lf 98531217821735768226848774) (lf 954865381355978810) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025179297) (lf 138004682850378) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211583) (lf 999913472794427412) (lf 3211583) (lf 3211583)))) (node (node (node (lf 106507) (lf 3441009) (lf 130854233047072) (lf 106507)) (node (lf 1062946280693907620) (lf 126458870415456) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510062301387) (lf 8412724220483030745172) (lf 121510062301387) (lf 121510062301387)) (node (lf 1630362445917470794) (lf 7453277314084833198088) (lf 1630362445917470794) (lf 1630362445917470794))) (node (node (lf 7674638256168252833928) (lf 15435874315) (lf 7969786166841337839658) (lf 7674638256168252833928)) (node (lf 9076626847213796245654) (lf 1116978477548617756) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311307530437) (lf 1130494775330652172) (lf 119311307530437) (lf 119311307530437)) (node (lf 136356019617974) (lf 6272613637970259607564) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 87971467575436) (lf 1008916276754251848) (lf 8191246189211708604484) (lf 87971467575436)) (node (lf 15235326147) (lf 9150611975841031946284) (lf 15235326147) (lf 15235326147)) (node (lf 6510321693) (lf 1130500274902138922) (lf 6510321693) (lf 6510321693)) (node (lf 3260687) (lf 747685501624123412) (lf 3260687) (lf 3260687))) (node (node (lf 125905692565667) (lf 112161729380396) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120437257) (lf 9150566947541339553850) (lf 44535120437257) (lf 44535120437257)) (node (lf 1859683) (lf 6493884492663606050824) (lf 1859683) (lf 1859683)) (node (lf 3342663) (lf 7305658333195195957270) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 548869) (lf 3195211) (lf 7305703369191469744150) (lf 548869)) (node (lf 15369281669) (lf 125355869110316) (lf 15369281669) (lf 15369281669)) (node (lf 12101460473106039095304) (lf 1026922976736215098) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 6913024035) (lf 675614712372822024) (lf 6913024035) (lf 6913024035))) (node (node (lf 1269899) (lf 3473779) (lf 1044953871543894048) (lf 1269899)) (node (lf 3288719403) (lf 136354743648356) (lf 3288719403) (lf 3288719403)) (node (lf 112713566560397) (lf 1026937270387376212) (lf 112713566560397) (lf 112713566560397)) (node (lf 893035) (lf 882806691161735176) (lf 893035) (lf 893035))) (node (node (lf 3422740499) (lf 16643981323) (lf 130854233129002) (lf 3422740499)) (node (lf 16711622839) (lf 9150566931048665137180) (lf 16711622839) (lf 16711622839)) (node (lf 120960574963908) (lf 1130525561656688652) (lf 120960574963908) (lf 120960574963908)) (node (lf 206716307144792) (lf 7010501415318493364236) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1302559) (lf 112159514869836) (lf 1044949475913236548) (lf 1302559)) (node (lf 15235375299) (lf 7822257256844736544822) (lf 15235375299) (lf 15235375299)) (node (lf 14832853205) (lf 1130514568553513002) (lf 14832853205) (lf 14832853205)) (node (lf 3227925) (lf 972865486348091412) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597575) (lf 3359063) (lf 7969885235038023893014) (lf 1597575)) (node (lf 3288637449) (lf 12482953274) (lf 3288637449) (lf 3288637449)) (node (lf 119310502109321) (lf 1008916274136924232) (lf 119310502109321) (lf 119310502109321)) (node (lf 125909316706469) (lf 130851010674696) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7527046280383705464964) (lf 3506557) (lf 936849888569327652) (lf 7527046280383705464964)) (node (lf 1450033) (lf 6863008536317934354460) (lf 1450033) (lf 1450033)) (node (lf 5436465227) (lf 8486511200076538052698) (lf 5436465227) (lf 5436465227)) (node (lf 1958062) (lf 1044943974328483848) (lf 1958062) (lf 1958062))) (node (node (lf 47832447049751) (lf 837764092583575559) (lf 7453376415266868084784) (lf 47832447049751)) (node (lf 4094124077) (lf 7527109346167288709164) (lf 4094124077) (lf 4094124077)) (node (lf 53332287348809) (lf 138004682424342) (lf 53332287348809) (lf 53332287348809)) (node (lf 761917) (lf 1044931879968833548) (lf 761917) (lf 761917))) (node (node (lf 12819095707) (lf 1026937272601968724) (lf 1044957173300052048) (lf 12819095707)) (node (lf 125907571876035) (lf 954863183674900534) (lf 125907571876035) (lf 125907571876035)) (node (lf 6376087639) (lf 138004682637360) (lf 6376087639) (lf 6376087639)) (node (lf 3211553) (lf 792726996127137812) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483200005) (lf 3277151) (lf 6493992588950267789338) (lf 2483200005)) (node (lf 837765199746654346) (lf 116561923440716) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 58829979623499) (lf 954875278302806092) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407277777095) (lf 6125039683181291503624) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1302667) (lf 11543830572) (lf 7969786164642314584102) (lf 1302667)) (node (lf 12282388643) (lf 9150422815860589019164) (lf 12282388643) (lf 12282388643)) (node (lf 114912724066449) (lf 137997837049864) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023651) (lf 101164465160204) (lf 2023651) (lf 2023651))) (node (node (lf 102815008792731) (lf 100064886964278) (lf 972885284000301124) (lf 102815008792731)) (node (lf 105015911309487) (lf 8043699245025388494892) (lf 105015911309487) (lf 105015911309487)) (node (lf 123159866671304) (lf 1130500274231050272) (lf 123159866671304) (lf 123159866671304)) (node (lf 2105569) (lf 1044949472155140108) (lf 2105569) (lf 2105569))) (node (node (lf 10805813393) (lf 119856096428122) (lf 10805813393) (lf 10805813393)) (node (lf 8412634141899923931268) (lf 1035927976967716918) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332689952801) (lf 1130514570298343492) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457325) (lf 999906875724562452) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1368199) (lf 3457383) (lf 7231871362397781671968) (lf 1368199)) (node (lf 90673421238059478307602444) (lf 15033172054) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 42336231399437) (lf 1117004865827848268) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835916005) (lf 7674593206973476683784) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5436219409) (lf 1106006) (lf 8191237165519779430438) (lf 5436219409)) (node (lf 105015777091735) (lf 954848888681562140) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916691) (lf 1130512367248523272) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 7969669056758351577100) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537319477275) (lf 1026922978950807610) (lf 999917876880851032) (lf 33537319477275)) (node (lf 140750240481440) (lf 1116987273641639980) (lf 140750240481440) (lf 140750240481440)) (node (lf 9224371956933029675162) (lf 101166210785318) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260681) (lf 765696601867108372) (lf 3260681) (lf 3260681))) (node (node (lf 15235063971) (lf 116558702215196) (lf 15235063971) (lf 15235063971)) (node (lf 1035937878814244998) (lf 954865382698156090) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 123709890896033) (lf 138004682965080) (lf 123709890896033) (lf 123709890896033)) (node (lf 3547567) (lf 5903651740395191353366) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3375437) (lf 936849887629803542) (lf 548875)) (node (lf 6912663591) (lf 102266795671606) (lf 6912663591) (lf 6912663591)) (node (lf 128106595147973) (lf 918844280918343752) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369789603) (lf 747672307484491784) (lf 15369789603) (lf 15369789603))) (node (node (lf 24740957921293) (lf 3424633) (lf 7674593222366639472676) (lf 24740957921293)) (node (lf 4228243499) (lf 6715389547731715719196) (lf 4228243499) (lf 4228243499)) (node (lf 130306155323589) (lf 1026940568519524438) (lf 130306155323589) (lf 130306155323589)) (node (lf 893029) (lf 999900281473581064) (lf 893029) (lf 893029))) (node (node (lf 12013723795) (lf 837755301926486044) (lf 882806693846089776) (lf 12013723795)) (node (lf 34638710399003) (lf 9150593952646429409308) (lf 34638710399003) (lf 34638710399003)) (node (lf 48934106488855) (lf 137999849668628) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956185273) (lf 828753600296828940) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6375612447) (lf 1026932871938015239) (lf 7969930297422576746566) (lf 6375612447)) (node (lf 55531042021443) (lf 8412553067204515938358) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101305037) (lf 138004279935018) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 792723697592205332) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3178841) (lf 7969930271034297679894) (lf 1335443)) (node (lf 1400875) (lf 126456320278586) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 8265123239698251857992) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307497435301) (lf 6493929528659879837704) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 253969) (lf 3408255) (lf 1044943976207532068) (lf 253969)) (node (lf 401425) (lf 8264961085922410414108) (lf 401425) (lf 401425)) (node (lf 6375989323) (lf 1026940568922259546) (lf 6375989323) (lf 6375989323)) (node (lf 24696946768) (lf 8191327221019652587528) (lf 24696946768) (lf 24696946768))) (node (node (lf 84023517546408279781031942) (lf 1008900883591462956) (lf 7969930285327948841008) (lf 84023517546408279781031942)) (node (lf 1564735) (lf 8264979109117012951084) (lf 1564735) (lf 1564735)) (node (lf 66526963769429) (lf 765696606900404250) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056413) (lf 936849886958714892) (lf 2056413) (lf 2056413))) (node (node (lf 14966841503) (lf 116557561544788) (lf 130857454731352) (lf 14966841503)) (node (lf 117111747322053) (lf 1035927976699150390) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054815) (lf 138003206307928) (lf 6376054815) (lf 6376054815)) (node (lf 3260711) (lf 972874282441244692) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3440993) (lf 6494019610548032061466) (lf 11074084997)) (node (lf 26941055131685) (lf 125358016593996) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291233317385788735498) (lf 1026932871938097228) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 128108608413863) (lf 7969714090555602108424) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1433759) (lf 12214951990) (lf 891813892429758502) (lf 1433759)) (node (lf 12416606373) (lf 8043681221830785957916) (lf 12416606373) (lf 12416606373)) (node (lf 1008921229187940496) (lf 137997836255240) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056403) (lf 909804095509004300) (lf 2056403) (lf 2056403))) (node (node (lf 120409073885339) (lf 1026920779927552054) (lf 909835988728627270) (lf 120409073885339)) (node (lf 12819308705) (lf 918828889097732140) (lf 12819308705) (lf 12819308705)) (node (lf 1117015867454554312) (lf 1130514567882424352) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3227907) (lf 720658405899026452) (lf 3227907) (lf 3227907))) (node (node (lf 1008894837821505680) (lf 1035951068658057312) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1630279) (lf 7822338323837052616762) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600452128) (lf 1130517868967493702) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3359035) (lf 999907975236206612) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79174032212100) (lf 3441003) (lf 7305703374689027883040) (lf 79174032212100)) (node (lf 95119232770189) (lf 16643981398) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 116555346788436) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117020816129425608) (lf 1071947979906400264) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14026940557) (lf 14630838362) (lf 7969930279830390702118) (lf 14026940557)) (node (lf 105015642841255) (lf 8486457122796149047324) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 1130525561388253192) (lf 1744981) (lf 1744981)) (node (lf 974903) (lf 6493947545257412608012) (lf 974903) (lf 974903))) (node (node (lf 51129505521685) (lf 918844280247222279) (lf 130856783380574) (lf 51129505521685)) (node (lf 5033730115) (lf 981879283881033772) (lf 5033730115) (lf 5033730115)) (node (lf 1810525) (lf 1130512369261789222) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 891797393312530452) (lf 3244301) (lf 3244301))) (node (node (lf 12013887651) (lf 125354795368476) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 1026922976333447226) (lf 44535120453701) (lf 44535120453701)) (node (lf 141302345375905) (lf 16846274792) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260741) (lf 7231844335302459260950) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 130854232965142) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 12214517814) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912455614601) (lf 9150503904843137646664) (lf 114912455614601) (lf 114912455614601)) (node (lf 13134604257418382426180) (lf 855758700151996424) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 81000834017446539126980612) (lf 3539321) (lf 7969759141945038684196) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 7822194192156302082076) (lf 12819243183) (lf 12819243183)) (node (lf 121509793800333) (lf 1026943867054456918) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693613) (lf 1044939576281907208) (lf 7315693613) (lf 7315693613))) (node (node (lf 945853788618670227) (lf 85771235803164) (lf 127555698294832) (lf 945853788618670227)) (node (lf 11584834534455804051482) (lf 7527091331768779194412) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 65427317907479) (lf 16846274580) (lf 65427317907479) (lf 65427317907479)) (node (lf 1153058410315186360) (lf 828755799320117260) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 4228112407) (lf 116554004594695) (lf 1044957172628963398) (lf 4228112407)) (node (lf 55531042086981) (lf 900819988146356278) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832738461) (lf 1130511270421233712) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 999889283538255892) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1089541) (lf 3342681) (lf 6051252716781923729434) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 116561655005256) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8560226109437932765320) (lf 9150593976835685220424) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1062975421309026468) (lf 7674521149379438624776) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 385035) (lf 3539327) (lf 1044957170347261988) (lf 385035)) (node (lf 1466419) (lf 7527109337371195686940) (lf 1466419) (lf 1466419)) (node (lf 5436465225) (lf 1117012562409242714) (lf 5436465225) (lf 5436465225)) (node (lf 958547) (lf 130857454075912) (lf 958547) (lf 958547))) (node (node (lf 100066162565254) (lf 837769590141796363) (lf 891817192172601406) (lf 100066162565254)) (node (lf 4228341807) (lf 9150422824656682041388) (lf 4228341807) (lf 4228341807)) (node (lf 12691900403601495457864) (lf 1130507970409906202) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 140754267504860) (lf 130854232883212) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 53328528777233) (lf 123151745466379) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111478853765) (lf 981884781439172662) (lf 117111478853765) (lf 117111478853765)) (node (lf 123160269373598) (lf 1130511271360757822) (lf 123160269373598) (lf 123160269373598)) (node (lf 3162411) (lf 114361557975060) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221798021) (lf 3391845) (lf 936849887898239002) (lf 13221798021)) (node (lf 24741897609229) (lf 14227783764) (lf 24741897609229) (lf 24741897609229)) (node (lf 119860459298954) (lf 981896876067078220) (lf 119860459298954) (lf 119860459298954)) (node (lf 131407143297191) (lf 6493992579054663139336) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214731789) (lf 12483387450) (lf 999900283486847014) (lf 2214731789)) (node (lf 1507492) (lf 7822338307344378200092) (lf 1507492) (lf 1507492)) (node (lf 1728595) (lf 1130491476527284232) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 127552744226828) (lf 1728691) (lf 1728691))) (node (node (lf 6862900449933387776138) (lf 1116992772475125814) (lf 127556637884486) (lf 6862900449933387776138)) (node (lf 17248542881) (lf 8412670155297269645356) (lf 17248542881) (lf 17248542881)) (node (lf 12765570287955625001034) (lf 1130496975964553252) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3350935) (lf 891795194289242132) (lf 3350935) (lf 3350935))) (node (node (lf 2886000675) (lf 125351439925259) (lf 2886000675) (lf 2886000675)) (node (lf 56630687883331) (lf 8412634134196832010298) (lf 56630687883331) (lf 56630687883331)) (node (lf 123710025212113) (lf 138004682817606) (lf 123710025212113) (lf 123710025212113)) (node (lf 3506491) (lf 999910174259494932) (lf 3506491) (lf 3506491)))) (node (node (node (lf 109960827576454) (lf 3285391) (lf 936849888300892192) (lf 109960827576454)) (node (lf 130304007577741) (lf 14630600794) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939107644646129676) (lf 8486484175180238897236) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136355080077512) (lf 7969759126551875895304) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 11879587985) (lf 15033171979) (lf 130857454321702) (lf 11879587985)) (node (lf 7010591510958326464662) (lf 1008892084881113116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632900) (lf 1130488178260787212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130791) (lf 7969687071156861091852) (lf 16712130791) (lf 16712130791))) (node (node (lf 51129237020685) (lf 109960223178824) (lf 7969930293024530235454) (lf 51129237020685)) (node (lf 13356277955) (lf 1008900881645305900) (lf 13356277955) (lf 13356277955)) (node (lf 6241869853) (lf 138004279902246) (lf 6241869853) (lf 6241869853)) (node (lf 3162383) (lf 999883785980035092) (lf 3162383) (lf 3162383))) (node (node (lf 6778363941) (lf 100067101294636) (lf 6778363941) (lf 6778363941)) (node (lf 44535120453641) (lf 8412697184591615311930) (lf 44535120453641) (lf 44535120453641)) (node (lf 9445746397716005126304) (lf 6051162634893771505672) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3227975) (lf 7674584207470803320854) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 7969876227838769135638) (lf 1335429)) (node (lf 8486322024707295297670) (lf 136351656640566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311039013061) (lf 8412670170690432434248) (lf 119311039013061) (lf 119311039013061)) (node (lf 130307766132963) (lf 936823494652624904) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 112711552835717) (lf 3391869) (lf 7969786163542802956324) (lf 112711552835717)) (node (lf 16040452267) (lf 8412490002516081475612) (lf 16040452267) (lf 16040452267)) (node (lf 8707800064226900869260) (lf 125351439925334) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906480301) (lf 1044942874816839688) (lf 15906480301) (lf 15906480301))) (node (node (lf 1243039678521843716) (lf 1026906486276390940) (lf 7305793455477668479024) (lf 1243039678521843716)) (node (lf 1126004372998078634) (lf 8486322023603420708908) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1777753) (lf 1130507970141470742) (lf 1777753) (lf 1777753)) (node (lf 2056379) (lf 828759097855049740) (lf 2056379) (lf 2056379))) (node (node (lf 10805829783) (lf 1008922873824018516) (lf 130857454616650) (lf 10805829783)) (node (lf 97926681079912863791333380) (lf 8412634131997808754742) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338139) (lf 1130522265537675312) (lf 6510338139) (lf 6510338139)) (node (lf 3277083) (lf 936839987327189012) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630585349) (lf 3473755) (lf 7010483408616565243930) (lf 4630585349)) (node (lf 102815948431523) (lf 125357748158536) (lf 102815948431523) (lf 102815948431523)) (node (lf 1663051) (lf 8043735291414593568844) (lf 1663051) (lf 1663051)) (node (lf 1612353544697692198) (lf 6272586614173472079880) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 1187979) (lf 136348502523915) (lf 7453250308979743342630) (lf 1187979)) (node (lf 1532083) (lf 8264979100320919928860) (lf 1532083) (lf 1532083)) (node (lf 6510223433) (lf 9150621011627589025888) (lf 6510223433) (lf 6510223433)) (node (lf 811059) (lf 738667307118788620) (lf 811059) (lf 811059))) (node (node (lf 85231410240267290920763402) (lf 900819990360948790) (lf 130854635896894) (lf 85231410240267290920763402)) (node (lf 12819325103) (lf 900814490588217388) (lf 12819325103) (lf 12819325103)) (node (lf 136904298930389) (lf 1130525562596212762) (lf 136904298930389) (lf 136904298930389)) (node (lf 210014640521278) (lf 7674737324360576057356) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1297089471455674384) (lf 1008926172627337306) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 125907840311429) (lf 1008906379203444790) (lf 125907840311429) (lf 125907840311429)) (node (lf 1843297) (lf 1130522266477199422) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 127556100014100) (lf 3309867) (lf 3309867)))) (node (node (node (lf 319495) (lf 3539301) (lf 7969885237237047148570) (lf 319495)) (node (lf 90673421238059478307651620) (lf 126458065109076) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388921925) (lf 1008918473831350348) (lf 44535388921925) (lf 44535388921925)) (node (lf 8781695141208057757862) (lf 6494001586253917896712) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3288473609) (lf 13691347020) (lf 1071961176059396134) (lf 3288473609)) (node (lf 65424633159703) (lf 8412634117704157593628) (lf 65424633159703) (lf 65424633159703)) (node (lf 6107619411) (lf 1130500272620437512) (lf 6107619411) (lf 6107619411)) (node (lf 958549) (lf 828744804203675660) (lf 958549) (lf 958549))) (node (node (lf 8043618172539877081226) (lf 981886982677020730) (lf 972891881070067792) (lf 8043618172539877081226)) (node (lf 17248428193) (lf 981879282807259180) (lf 17248428193) (lf 17248428193)) (node (lf 122610245066907) (lf 1130514568150859812) (lf 122610245066907) (lf 122610245066907)) (node (lf 3383707) (lf 999881586956746772) (lf 3383707) (lf 3383707))) (node (node (lf 6644129827) (lf 100066027552796) (lf 6644129827) (lf 6644129827)) (node (lf 98531217821735768159698950) (lf 8043735281518988918842) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 141302345490641) (lf 1130525566220091472) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244351) (lf 127557308121108) (lf 3244351) (lf 3244351)))) (node (node (node (lf 221195) (lf 3457393) (lf 7305766425083811184672) (lf 221195)) (node (lf 1062946280693907596) (lf 15033253984) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130306155323595) (lf 8486511196778003169364) (lf 130306155323595) (lf 130306155323595)) (node (lf 1630362445917470762) (lf 7969786148149640167432) (lf 1630362445917470762) (lf 1630362445917470762))) (node (node (lf 1204243) (lf 15436177510) (lf 1044931881982099498) (lf 1204243)) (node (lf 9076653869361651826838) (lf 8265123215508996046876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510599237829) (lf 1130496974353940492) (lf 121510599237829) (lf 121510599237829)) (node (lf 2039929) (lf 7010483400919983849484) (lf 2039929) (lf 2039929))) (node (node (lf 120957017759898) (lf 109960223342664) (lf 1044943978355015748) (lf 120957017759898)) (node (lf 13624729795) (lf 1035922479409578028) (lf 13624729795) (lf 13624729795)) (node (lf 6241820749) (lf 138001058709546) (lf 6241820749) (lf 6241820749)) (node (lf 3293455) (lf 765699900402040852) (lf 3293455) (lf 3293455))) (node (node (lf 15369281699) (lf 116559775957036) (lf 15369281699) (lf 15369281699)) (node (lf 48933166948361) (lf 8412724206189379584058) (lf 48933166948361) (lf 48933166948361)) (node (lf 6913040483) (lf 828739306377019400) (lf 6913040483) (lf 6913040483)) (node (lf 3408201) (lf 7674593214670058078230) (lf 3408201) (lf 3408201)))))))
set_option maxRecDepth 524288 in
private def p36117 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5a467c531b9532355e15286a68f6f22643db4cfb9aae33ec67f5221809e488298cc71d1b0e48746c253178072025298ac8890f594c4e06f80d919954c46110822519b1355e12e82531aad4c3e3d4930d91121d9209bc065026d4c2e074806ea61335c490e8d6ea60f017405e92c9025d4c1638e85150b7a35d2981c0e701794c0645687cea5ff038c06f8cd699f7093c67d52fd8e3e1b4436281a1069e0bf41a552fb91361db28eac6c30e52475444152f98e7e22ae39491d511554bde8de8854a5eb4b646ef52998d864a6442a52f381de4bc602980a2a5df226c3dc52ed83960da2975c18902ca02f404a92e98eee22643b552e7810a013405152e58e5e01340c147578ffa02f43ab87808ea31d44971c77b01794b861b680bd07b61dec96fc8890fed4b7602f80611add4a56042871d25294b6e1b9851507bd4b6638e85bca5af4b0c6a352d59b3648746cc5283810e4a0a969d21d1ba147de02791f6a5a31b4416952cf81160342966d2c901794b1e96380bca59722243c852c98f2222243bd52c78efa485409452bf80fe020469852bb91321e32940c0bd25021d82951c2a100ce0b9410b529790ee1e7a92ac72b01d60da254cc72d0e3e2a6495d808524aa4a8c150929704fa07a412552a3a4aa358495d92a31af6088c679804d23f9495695d8a9904e6369c02992a324aa35ec11292bea4ab019c15081e124aa085a962c19102514b0e0bc92a8a58308946d352bfa3fa33ca95ec89b0f354aee54c929725731cb438f827f0506022414e92b6a5472a64396871f017e031415992a304fe0a0c95bc1e304954a8e54c82b31b4e49cc39580eb01d20da49518cf2a56b117438e921d090e12046eb8dcb1bc20db41f7874b256716f46f647f391321fca3a5c4a900c2065405e87770ef61d2c3a888150fee130c2ce83d8a563226c3bc4a99953236d2957c7a503754ab60dc80bd25574a043d252a98e3e1c74953c08702b54a9636886c500ca019c17e9276a5470b94950c2251af54a2e3c988770f5d4a1e3c688990ec12a661818a992516364c397927324ee0d3c1a68d531b4e4a1c071824f04a63584684808500a6028c68b806f02c205fc67981a724b600ec07f929f83724a7608c929b8f4e49fe44d878495331c7c54c8db5060649dc1a580c525352a6654c927ea5370a8414b8d7b1b4e08941108cf31ac2013c037527f8e3a06bc0d581a7034237b4693927f1bba48746eb851516bd4a664568882a52f0d346da528b8e3e022494552958902115a3d8c08b08b51d563aa87b095331cbc395871d018e06bc0d381a11bda35046a985a70b3e155493e8ddd08ae2a645b08181090217da949c04d00dd4a46457928f914221b2946c29701da0ad2941c71f0e3a4a0a945c29d048d4a262138074a50f061c38f871d0312062c6a08d27250b021c941c10d02bd4a0644c8776a4ff35046a9927d0e5e1c742aa817f153549f60b18d16a4f71c7425884af24f3375c90e8ddca4ef1c7c06580cd069549d69358d60a4e71c7c938c0c324df03141a5526d80ce0a84935c1e1042d01d6031807490ff019c15081e104311d663ac887ea4d31cb4366804f00a218da933c6e324cb1cf48df8700a4c701448f1525f8e5e1b3c92f526181e201ba92fc3b50a014976259849aa4b71c7c38e9259810e057a8e0c6e32381495e8df8702a4ab0b946da52538a6612fc9165251875e1f362c985008ebb1d743e641ed83d607b436c524f8cd61c523adc75b11294936445875f8ebe22ac925c6e30e7d492615e82d2a47f1ca42e7923f113d491e37c8745060e1c62922c1e300a60822921c6ef0e7d49062e5881f247f2284426523d8b121cda410c89110411f5e42088530fad20e64568838a477072c2fd4827915a209a91cc71f06420c8c1658244a46f1b348ec5235853a090a919c29b048948c62c9869b0776126a917c73b0d5e22ac4568878a45b1c042e5884f911e2244427522b8c621cd428052298dbe148c26c84f6a44f007401883c4a44b0c84192808903c60a74122522380c603cc037522180c610c403a521f86fe114a90ec08b06fe116a90dc7430ced0c9638f8324a4330fd475352178ff2485643b879287cb0f94321864b0db1484e15f82d0a4231ca442c88911145483e0f281e70db1483603483e2a4171c4c2a7520980c603e42168070a40f163c2505205834616da901c7450e354806078819f039d47fe07891fd80c601ba8fdc0f100c6109c03848439132210a8fcc58f094947de031842f00e547d634f8736a3e719dc33986f70e321cac36c51f180c603cc03951ef80c610a403951ed913220522f7c2990d51114e04584528bcf17bc2f38736a3d7177c2eb8736a3d3135406185b8a3cf33a42aa8ceea3c3022c1bc91e0a3cb068c2f085b8a3c7018c07a842300e1478623d8452a3bf105c1f151dd882e13528edc20703fe00d28ecc5970e6d475e2ba84470d16155c394883923ab22b444e51d38d16111c34051d18db61c0c30c91cf911a215e4508856a39b097c3e3c7290f8e220445251cb8d9e472634f91c78b1e1cda8e2c575088e156a8e1c5710ab1132e26580d0a3831c0c39e91bf911646f645688aaa37704540ac51b98da61b24330865b0546085a382c6db0dd21c128dbc4e509ce00d28dac5710b3a137c2ab51b3841e08a2380c6db0e0146c625d84bf18c1) (ReplayFast.packedGroup 6 0x36de687803700d6033c6db86a71a8136de0c38291044606cc067805b0e564d1c3c888890fbe0d9c19d86a7062626da687c03700d634b40828d0f267d1d96189833a806f06cc090806b036200dc6968d6b0eca343e0b18d0e9a27033c35347658eca33f40358d2d01ba061c06780c70e3e0f8c1898d6304964d640f192e71ac91d960358d2d00fe03740c380cf018e1c7c0b281b907c61eac18988771ac61dc4123824d0072024a1f1c10500fe351409f4037836601ac06e8187019e032c02d872f0e560b7469b8dbf00fe041401b8161030206e41b387a90f564d6444488771b021d3c3b287910efa0a3409580bd1a2601b400b83ed07a60dac1f18db89a27030c067803d26de357201bc2dd1b7e04846c780371a2600e401e8d031aba4bc411293629a2701ac69b810500fe06cc09081b101ba032c063805b0e5e1c74395806d0ec222643a4801706d6116c2da8dbb0bf60dbc1b98db71b7210341f140379b1e01ac0d9812103621c7401b85b50b7e344a01bc0c3018e00dc01c803f1a064c246db4d1380d634dc06e818700b601b43b288890f52344c0dd4dbf819e031c38f81d103ae4c9a6c7c1b3024201ac0d8871d07da495c6de8d8f1b6e0ffc6df85d90b69363e0358d37020a01fc0d98121036203740c380c300b6363c095878d11321dac3d28d13037616fc267845d09224c5c6814d1382c6344a984c4910149363e065871d0b6a17646df850f1b1e36e292bc3ed01960fdc1fe8db91b6e363e1bb83e29a8b1c743cd889b0f4e06ec2df85b49a1b18ec35549b79b264d346b0406ba612495c0ce81a9019e4d3c9b289b71b1e01aa4dbc72f0e56020403e80831a8a33fc6c39319252a14542fb8d890b8e26da035c06b269e4dca035d36926ca01ac92b81a7030e033c06580c700b61c7438f8d0d02ba00bc01880ff08b604a43c988770efa1fe405e828f043236ec6e2863b0cae4b6c6dc5367851e0a1c6ca4d0d82c24d940d38187019e016c9b48d0d017a0a3c9b34d0d80d6495c0ce818700b61ddc3bd889911121e943c88129025a040468685a103754da60ce8dd3819e374a9b2c1a9019e1a9c6f64de9819e12b46e88ded1a9f195c355406b9a9e06a40358d751bd233e46f64d4f9a9e4c2603592ad819e1a9c6bd4dc38e3a4c226a7c0cf1a9e363e353927a9a9f069c6a78dc519f2370a6a7d34f1a9e363c67c8d929a9f353c3fb88890ef606740c380cf00b6020414780bd1ba703749b54d4f9ba64d3c16c819d034e061c06780cb018e016c38e871f042e00bc019815d08b605846a78dbb1b0e0374040828f25594bfe3d281b89ba70b646e99256a4eb0b6406780cb24e9374e06780cb00b6087431d92db1ba6375c3278dee9ba7195c6e98cf9819e1ebe32486aa80d7495c0ce806b19f21ebc06e92ff1a8d1ebe67c9369033a06a40c380cf00b608941118d47256e1ebc43b87930f564d9267cc19d044633e4067936d26ea1a9c6b05375a69a4dce06786a71b254dc643b87e09a8735149a68d4299f3030c06780dd01aa350c67c936f84e60ad29b6d369033a06a40c380cf00b61ebc43b87930f564d949b5c6a71aa54d960c380c700b61c7438f8129037203fc9b25369834e033c92b82dd26cf1a9c6e252ab817a4aac0df5257819e495a9b2c16102b94d8e6ca82dd1a391ebe14681d701021df43d780bd042218ec3559361a4f637b29afc71f26430a5c99052b1802e02f4958874c8eff1dfc11b87bf90921efa95bc71f1ab235f404492b6a6b74d6c6a0534d83c64d329aec065035a04ca9adc3131b251fb644487ec8ffb1f943fe5359810a1c7c1358246a5d34ba405e53578ef202f28f6c0bd098647b43bb53558076016c06e816300da4d4e3c28118a6a335f41898d94a69f022499a534d8e3e02241348248a5470784951534b862604fa9a4d30d0edd4d1e0828128a68b0c4c11b53438ae2137c2ce855899ef019c67b5341810208da3e7c6db0f9d4cd638f93348fa322843e8533f80b603740c581b902524cf696587a8a6770c0c17d533990361f943ba47738f7e21243b952f1810a03b413992f0a66f07cc16a533583d20a6c1255257a506495a999c295042d49de3818d1f8e522234450889e8f6722043d9415b82b649dc68f533180de0074026818502b949de19a8a1ca4d70a6435352578d4e349a68fc71f14611d6e3ad882499ef0a549354cc9844235720adc71f1462056c50e47cf8dc61c0a0add2d126621bbc38e872b0e3e0c2467b8cc91a6e021c5468a770f9e0d9c0ce815b039629fc2cf925724951f3e68f82b90e5e1cac1ac8d4b24ee0c5c3e787d9115a1f9c44588b70e0a492c28f85c50a1a166c2fa8c9aa4ef1cbc1938329141627cc139818499ef4cc4377871f069e49dc1a68cf7034e0d2c1528a9899ef0ae4397817f1a6627cc1948cf7062e014c98587d319aa224411287cb05c14cc636882d4a65f22bc41dc8a110754cb653b85a714d9223e448888ea6571dfc05e4d1f9a6e4a0c68f52b986a64ae2994c82d10a622d240fc8a1103d4c9e1258d80a64b072c1b353238dda168439f531f810e1c7c98f5321834e0d2a98fc249048e00bc067925aa5070694941531d85720cd418b47858f0a226c3b151e7a3ce3352984c4b1095e4c22973c2271aa9342e07492e699ef4c746858cf502c633da685c16b02ca342a98ecd0d1a52)) (q (ReplayFast.packedGroup 6 0x22c38e845b06f20dac142921d24f6065403f805b1b964ad405e4dcb8ef622243fb927b00b6375c6e583f30b4e0f626e2c7511b8a1d2a6afc08b0e3a357a6e2c7511ba606c40ca807f1b8a4ad606a80e11a713716147927b00b602f43bb877b1132222440a87f725821c7490e8dd7011649ec01b84591bc2357e07d8d5f08b5116602d83f701161c742d3859f07b2130c1b5845d08b106c63a881b10e95360e6b587e1844a36523a5ca991b8906c66e9808b0ea249ec0ca807f00b61c7439692b5050a115c22d845d006600841b5837925fa4d3c14a87e11b0635f43a5803f07e6037c0d880bd011a1ddc13f88990ed61fa404b839f19f6185410452fda56a4bf41499308a52b037c07092ad252a3672984c75125834b046bd52fd8ea2364a95acdd30ea24bf493e92b4a5fb022c01b871f01a6035407081b104964b9e01280d0a56b1d441978b891ba649ec0ca807f00b602f43bb88990ed64ad295fc039012d4ad6045807f006e1c7438f8d93048e092c126803303c611646b0845d256a00f404b8d089ba71d442aa8ddc8ea31d4435382990546368c6dcc2251ae935b6253805b06e635b26dbc05b1adb0fdc1ed47519b721a9c1518299050a03242aa819500fe1c746e9921d08ae4a5423d845b06d64ab4351863b1b6e016c25887511ad94ab606f80d51a0135b602d87f707b60fcc6b682251b2d49566be8de7844a358a6e9c2a3053236026dcc6a705460a6414280c90aaa1c746c0921d08ae116c22e836b1b7237466b982251b3936e63a58db79ade08946cc4d819b3608946b84d4d8e3e022412580250e5a1c7c0448247049603440f18d4c9abf009c0684d5d81da49526a6c0ef0505348638f8089053e092c019871d08b52fae14f86a68e9701fc07083f70e9501ae38f8d8701124cd414f824b1ae2078c1118d5e806f033c01b86a71b6d00de067806b03461a9c6f68d210e3e1c746a680cf006e0384353806b033e349c6f08beb0a1a16846f385eb17e9353697380cf0d4e01ac0d08d4c9ab717ac26a4d459bda14546934d219a2600dc07080d51a7234846ee4d399a124a546f04d2180d6068c68983e38aaa37b20d8cd8d19fe36242aa92951b0d01ae6e98037806e01ac06781b107c634e46a78db687c706c40358037269e4afc0c380cf00b635141f1819f0342068c6c08d5d017a1de444d879b1a42353c6c98d271ab63712690cd211b0a36e46adc105062605121f1c1871ba206bc0d68d131ab60f8c95652e79a264ab601b927da69e364a6e8c0371ba2344c06781b1153236026e8cd13006e06c46ae8d4500d64d3c95f818700b602f454c877911361e6c95f818724fa050c6c98d4d862637123c0c781017935160d88d450346344c9568dec9a8b06c401b8187019e37440d781ad1ab64bf46a28d4f07c737141898d2707c6354a6a2c1ad035e06c40358037269e4afc0c38d4d1a8a4b9a97ed34f1b0a353c6c94d819b020a3c6dc8d4f1b8936069a78d811b0a353c6d852e79a4236146dc8105269549f693e8d52a5a722243a752b79b6237126f4c5bf037d37466898ded03624ab26aec0cf0e3a1a9c93d8dd11bd23572956c55524f31c7493c47e1a63215546c641b183621f8468992ac83634adc3f08d13036206bc6e241b180d62a640d852b78fc2344c0d58dc4a55b06846e2527588ba115a6dfc7a5037d369602d812a9ab7344c93e8d131aa51f8601b934f1a26364c6898db700d600dc9a792bf1b4a061c02d8db1017a1de444d87b906261f8411b824d1ab51f866898db7062601ac01b934f257e36940c3805b1b6202f43be88770fc2033c06581d1269e36c46df82169ab7356c92bc0c323ab033c15a4dbf85b20cea6dbc06b1a8136c61478d929b530b6410b4da59a260f3c01b934f00d6061c25884a91a8635046c98a991bda378494a8dc5034606b468483131aa6349c0b283e29b1f4c3440b4d5b9ab6033c3538da688970cac8ea4015851e0c4c0098015028a112c11d4d5b819e1a9c54c8dc5006e4d3c54c8d351ab601ac01b934f257e061c02d8d5326b6068c6f6927b017a1df443b87e10676089c93a4d7f875618da6aed21d1bb5356e06786a715321cac0d983669a87375c2568ddc9a6f1ddc05e4d35a6ce0a2c6c04037819e1a9c01b4d299b4a191c6cc47ad86262fd201bc03703561eb45c4cd7b052237123d6c7ad006e067c0d58b89019e031c38f8d7b1aa637146f68d291b26092c0f182231ac134a60358d4100fe061c02d927b017a1de444d879b018e1c74189927d027e050c00980030aaa377490e845708b6375c22e837925d6372c68483f3252a1d2c6f04d0fa5a6376a681cd2d044a34ca3d6c037033e03746a94037806e1eb25c4c037035a1eb66898d26806f1b443628121006e4ab4681832f060201ac11287ad1a5234d41ac8d328f5b088c11282dd0522061c067805b1712351c6a181d706260cec3ef88890f5a08446868d529713088c11282dd03462e246d883591b452e260678b8906264adc1ac8d7f269a356a5c4c71d0e3e2e245c54d03a55a00dc6818d4b044a36a41ac8d949a07033c0908037255a4bf41128d49069a351a442c8a1110a1b0a5c4c71f0b4e2e2201bc037019e1e363538a98806f0374035818700b600dc68782251b6e34dc6ca8105268e4cfc3c6816102ca22646c78d030ec201b4978803d1ab9) (ReplayFast.packedGroup 6 0x372c3c943cf92ba1d5c33c934f0f1a4a0c69a8a291b62372c3c6871d0e3e021c01b815f01fe4a0c1e78d4300b6346404180bd0ef622243c88d271a8a04aa68cc05b1b0e348c6ed80810a2a4b2233cc6790e3a00dc2de895d17121d5c3c68087250634d438e871f006e057c07f83cf1a86016c69280bd0ef622243c88d1912ba1d5c5c4878d25061c7438f8087006e057c07f8d35079e350c1128d1c9a4b020c6ee4d1d9b364d8c68e8dc101064c1a4aecd5f12ba34946b786a30c8e35da692c75712ba1eb404380370e3a1c7c0af8023006208943ab8d991a520faa4aecd5f12ba19e43ab8d350d4e0a7c6928d808cf301ac01b871d0b7a19e269ac03701ba037c96b92ac9a4b0dcc25680831a721c7438f8087006e057c07f928300b602f43bc877b113622243a6879124aa349468ccd19260a04aa692c71d0e3e021c01b815f01fe016c0eb801700760894688495d9abe1d5c3d6c06b1a051d5e935874b24d600dc3d682950eae1e323d6d26b171200dc38e878d0eae16f4149879380d619e438e871f010e00dc0af80ff2506016c6c98ded12ba020493d879310ee1df43d680bc8eaf1cbc38e871f0ead1eb606e80d50f5928a60cb8d2692bb35ec02d8d2705ba04a23d6cd53258634223c6c06b1a811d5e04392a902be008c06880ed01ee061233dc7f30ec119e60cb819b1a4a4a0c69f41b180b6020c3ab8d6c80d700dc03580d301ba037c0d88679255a351c0428a99054a0d3c9524679836201ac06e867a836319e43a581b100d6037c33c8da700d6035498b8679a4d601ac06f803701c21e346ca81b1862606c4225c71d0e3e28a2035c06b1532355c035c44b0cf21c74395806b24f61eb49848dec80d7357c03586790e3a1cac9848d351b72257269ac44b12ba08946e14d0f84a62cb2035c44b00d600dc38e8dbd1a1e373c90e8dd9095e4bd2687c44b1abe01ac2588dd11bbd25766af86791b2a112c01b8d0f12ba12bc6c14d0f889601ac33c84b11ba2368a67ecda71b26022499a92a08f5b01ac6f0478d9b3a35f414f8d4c8897112c54c8d570897343c3a58d4b1a1e01ac3c6807f00b61eb433c8cfd269e34d405e877911361e6c0d8844a9a97343c93e8cfc9a1f357c67eccfd1af608943d64cfd80d633f43c6c1930312352c3c64cfd9aca343c33c93670f5a06c403f805b0e3a1c7c05e877911361e6c3dc82251ad60c4c4af8145028600440b08237049a094c1278cfd25e635526b2cd650f5935ce22e84d09a1f1eb40358d728f5b4c6c33c8da70cf236540c98beb0f5a35f2035c03700d612a496c8d0e9b770c4c16e8b8a92bb1c7496a406b80d62a644ae4d83a5b2368a4aec95d00d6360c9a792b70e96064c03f805b017a1de444d87b90f364d3c0358dc49b07257403592a092bb19e46d3806b9aae357c01b871d1b7601ac33c895d252a35aa4aec07f00b601ac4ae828b017a1de444d87b90f36360c035895d1acb1a9c14f8de692bb19e46cc8d4f252a3592035c06b153200dc38e8dbb00d61d2c035895d269e4adc03f805b017a1de444d87b90f3619e46d38dc59b26360e1898dc492bb19e4960806b9aae19e46af806b0326360a035c67900fe016c0359367017a1de444d879b0f721eb46e28313044a35aa3d6c07f00b619e49b380bd0ef2226c3cd822f036200dc38e871f26a225740a280ff020a04cc68e406b8cf21eb40358d39051235aa035c7ad00fe016c05e8de71a420a7c03547ad8cf236546be8d21053e1eb26e2c1b100fe051400882ad046d37066d185151a391eb633c807f00b634e403580bc8cf319e414a86a70e9619e414a87ad0d4e019c0d880370e3a1c7c6e2831312be034407d8de09b7716f43c647ad8f5a36ec01b871d25651eb66dd874b0cf20a549a78067036204ec01b871d0e3e1eb407b80d126b6257a3d6c59b0f5936ee95a86789a934cf40df47f799521684649478d832606546e0406b9a1a1dec44487f70ef2226c3cd8d6d1b6e01ac6dd46798cf20a5c3c647398db6470233dc34d06a6352233cd365006e1c7433c85bd24d64d8233cc19300fe016c9358b89017a1de444d879b032606c403f8dc508970c4c0a281031a2d042e22686790cf61ce42c1810b0212112a9b5c89b100d4da6044829301a1115e0458456a6cb49ac3a54d0f8e3a12ac2538d0ea6b303dc0e747ad89661cac39785f703621c7438f8ded1aa637142e387aca697016c9a5406b832606c403f801306e60514189806aa59302f4964812a8363372c0d8534d817a1ddc3bd889911121d843fb934b80da001c1ec4d4b8e3a36f48f28d4a9b071a9c1528d82a64f1c743d852a5a54a03426b9c2251ae54c66033829501a14c5e6c984591a11374638e832f0e5649ac6e89309a3ca0d9a97ec3fd0985353e1518d4ea56b0a5435352958d4634a61128d288ea3064c03f875090db21b44509275915e1cea6e9c29906cd372e01b92d89b8b364c04493351af6088c4db4d5f85461a9a69cc28b052235923a8c10505ba4c1a22cc29326b106c63a88ded03621d446e98dc50e96065403f8d39052a4a5469c829508b134e695a828f1abe116693d828f00b602f43bd88890fee1ddc44c88150ed61c7490e8dd71b4e1164045871d1a72094c93a92be9abf00dc6af927b00b602f43bd88890fee1ddc44c88150e3a48746eb84591bc137163a88dd31b8a))) (q (q (ReplayFast.packedGroup 6 0x566043815882af021c0ab415d810e05722b6c71d0ad90f9e03483e687d301a41f44a2986fe48324dbc04f23e1257607a91f6901b01448fd4807806e33ba3f1c03719d91f8601b8ce68fbf00dc66f47dd806e336a3dcc03719b11e7e01b8cd68f3700dc6694799806e333a3c9c03719a91e4615280d08f1b1ea40dc47898d361cda3b6c0650ed904d603281348eff01fc0818163027d1df624884d08ef70d7439b869b04111de63a391c6826301940cf81308eef1d1c8e4476d809a49823b2c69f09351cae0c9805f05ba4d1a362c1a30bba073a1f5c06907d512d696587de88b321243f1444b8b422d7a0afc7e5101902f611d834d002901be44c8798802b01bc00a8087006e1c7438f844b033a057c011801d24c233a46718083033a4aa40b092c3250600dc38e8cdf19a64c4c6658ccf051601740cb804108b2024c3b6889b0ef21e2405e8ceb095e47946774459806e0934129931f19b9112e395806f06cd1126080812880df01bc368835905a508ee01b8ce080df005403780f300c6021c397871d0e3e4cc2037c03724d633ca00ac06f002a1b4433c82d4802b08ec6af801480df1cac037836687c7078410442ab818616f211bc03719e101be00a926b04760c040798295269e019c39682b525260a0200ac459002a01bc6968d33006e335433c82211a550056037801508b235ac6ca803719c619e46644071853e1aaa00ac06f002a116401b8cf31b4e19e46bd82211ac10056396806f002a022414f871f048e092c0f18283004a007c11b930b0e3e0a7c044824b03c601c211bc0372616337a038c0372622336a00acd1300de34e40c9807f006e00546748d711b0e017c0eb831308961ddc6c38d9b006e33a4397871d0e5a1c7c13f8d0504a6036459682370f72226c3bc80bd0b52376c8f28dd9094212a45938dcd096a11bc59284111b8d0056037871d07c611648f2877d00e211243bb871d23ca01bc69c819300fe00dc66d877b23ce33bc02f81d7095e005444d87790fba02f40328313032601fc3b282d9026203fc0a2879f10ee1ef4155823688930c4c0378d39032601fc38e872d0e3e09fc3c686c504a603645968927166a15542248d75017a075c3bf478d806e1c7438f91e71a1e332a038c31301f21c748f280370e5a1c7c3678cdf1b46018c2aa895f0cf209f46ac8b2d04ae340402680a700e2478c90492511a22365c6cf84f517bd1df638e91e51a72064c01b8cdd1afa358c6c6805f095e15543bb803719ba018c38e91e51b1a03e403f8cff01b202f43be8877108e1e340e785bf0bd616c46c5850d0a16346c6c281330062477a3c6d2e523fd1b363be80bc87c701bc1f1845925b21b323c4c4a726051b363668777809a47fa3a5c04d00c64c2a366c72f0e3a1cb438f827f09421b3418986c50e9636746ef82530aaa2cb2362c72d04fe1c7438f8d011a0e15543628b2c8e971c7438f8465164e2f4c12985551b451b36396827f0e3a35f467f8d8d1b1215542328b470d8b33ec33cc04f23fd1166037844b8e560d9a1f1cd39032601fc01b8cdb19d6337466f805f01ce129c18981d7017a1de444d879b0f7208dc1268253049e332c66c808500a60f8c0758ccf0146040c0b0813e87c70c4c38e85bd07c501be225806f1a263502180c04f244501be2258459060208ec06180cb0d9a1b1403780770042107432e83ea88b3344c22543e38e561cbc2fb80370e3a1c7c8f38cef19d6335c2e38bf4860349ac3a58301089649ac06180cb0d8a1b3433280370eee33ca180d26b1bba112c9358b890d8a061c368867906020f8c0d1878908b21b1436686651a8601fc01b872f0e3a1cb438f8cf31af6349c6f08dd71aa64d6c16e810501ca2e4c5c58b91260e111c1ea8b851bde2e0c214849a8f13350c96e872f0e5a128438f8d7b1a4e3784684879105ba11941898b8487c719e4225926b25ba033c063871f07c6364c123824b049a07443c44679889649ac06780cb018e1c7c0cf81ad047619e43c68d928f2301fc6f09317136e354c23280db00864baa3c6c78d04951e2603f8d271bc24c5c4db8dd7020a1e42225c71f08960224149824b004a1e4c11d80f30f111eb607d80d08f1b03cc3c6479388960a4c353479186e6010c23280db012e005c969876e8f1b00943c4c01f00dd1d5e9748096889749ac3a5926b1bba1d5c9358d4125b20f8e18983e308951dee36886c5060200dc38e871f19b6334c67191e71b7519e636286cd0cca03cc397872b1bda15546f786790bee378438e871f06262fd42e38d528eef37bc33cc42f0ce649a4039423b806e33ca085c065026600749304015900e1ee43cd8555006e336c6718cc703ae0c4c00a823b0cf2051408581428eaf49ac6c9407980a201e233cc2370022075c0a28d710aaa35d222dc11900d721dc3c44037806e2a646ab8037806e01ac6b58d5f0e950f3e02d80bd00b61dec44487911b5204a2035c7570fc200de1e7806b1abe1c7404580370e3e116c3c6406b8eae01ac1e7445b82be00c422d406b80d600dc993803124b6340a1e7c95d0f1a4a0c514895d079e49e44ae8679269e1e3438e871f010e00dc0af80310eae34d46d883cf00b61cac0418777017a12bc2538ded261237823bbc77711321d84033805b1a2e375c01d806d07da37bc32783e68cf325745c487570f5a19e41178cfc8cf3) (ReplayFast.packedGroup 6 0x16a439d51bf866a1c148df873ea5d3165c0508184a5cb0a5c1a54d2d9a5a0da296ed1bd0e7534b669685faa5b717fc30c52d989b2148427c52d78c7e20dc42a52c389b24b0a96ac5a126464b4e2e692c590a222d2961c521264613e441088b0a58316346e752bf8b1a140295bc309256b0afc16952b38a024abe3698630a55b138c92852a989c61402952c53f24d14a8630b929d90b221ba1e6d3270e6d0f0e1e1802107994a563a28736a52703bc053528380aa121c93ec379078949ee36a8636a4f3209444f526b8ae21732934c58709c6140a341c6890d05498640f88570c2e1af427b525589c6141a91bc20305a948d615f82d4a4671624050814f03051a06346888710921a02915c3b50a1148963a385f0a44721243e052198d3647ea904c3bb0c6d47ee2c2871d1b9d47de3a381cb06c947c61978320a3df162c8f151e7909a172a8f1c14f0acd477e1da922aa3bb183c01a51c78b121e228ddc69108e937be307860d006937b627185649bcf020c0408de18d0e1a022adc5730ab5377e34287369a3f347c3804ddd857e0c7a6edc1e304891a0e04180810d0509960fb82649bb3223c4374dd7a68620f46e8c88f0e011a0e30086829b9f1d1c39b455b89b6156a6e6c08501d603426e5c5890ad5371e1bb840d24191b0e31f88610d85371602a80a49b874bec3fa41c9833a17e42af81c90b6d37060d18dbd81f203426ddc16b012536e6145833a9b6f0a2c6d8d32b08b20cea6d4c5910309369e01f83f307b619ee33d806c9b4b368c89583ff223d368e1f983f92245367e02680a49b3b069408681569b371a7c25145f98abe2d7a2f9c5f90e6617ca6ccc2970569365e0498d1b0375365608982bf02ad364e0798d8d80a247ba6c5c19705ba04a21e5c62d078e0f2c21285870a05362610482c105a5361e1bb920c9b0b036c022846f012d360e0ab92a7022a15926c0c5e90e6d35f621680769af706ac0994d77835e16ea6bac0fb056935c616e8cc887070e0c1c086d89adf17ac2664d6b86fa0f121afc35f0e6d337613b8cdc9acb0af41684d63881e0f9a6b0c4ab1009357e03281ab01a1356601c83fd08de01b46aad3490129354e0d681389a9b0d6c39b4d4b8e1a19da6a3c01d23f9351695d92ae9a87006c8fe4d3f85320ad23ddc7bb25961caa69cc3550e6d34de2c987369a6b0c4c0c9813e9a670d040684d2d852e06bc3d64d2b835e1e42694c5c90985349e1b683d89a4b06ac03287909a4704cc018920c9a3b06ec04a8d1ba5f61e9a68cc37d0791345e17a82f10db134463c3876e99df33bc08c48a9a61a1e1c96588a900d9343e23780949a1317240dd4d07a42a005a682c62d1a071c4c33b4d0184f21cda67fd301110d33f601983c699f71c4c2a64cf3a41e0822678c5c50a1a06ec99e812a99df4aec3c14ced8a2a04ba675c805255d33a627a811a99cf0a943544ce3a53a06ea670c2bf0649337e1b683da99bb12540534cdb8d1e214a66cc8150985335e1d8869b246e18c266ac62d0791334e0d58136999f1dbc3c3811899970ddc1e348ad81de124405348a98236148c095437d86fa0dec36c48a780a609e424c80a6914b065440242ff913e21442e542f785ee1b2c17f47bd8f7a4dc419d43cf80ce0f3a3abc07d0ead228e06b92ea87cb01a41f241b1895a06c2450c0812689227607092fc8ea30a443a8489b895e4b6a44cc10326a9224638f92248893062c224488983163692440c4a91b6d21de03e92be90e300dc8f3486b88024862036c05b00d9186e36e861a827f01fc09f409780fa025a11cc0810471050603f8140828b01fc0a243db80c20f6a049c07d01250f6603083d887bf01841ef43dd80c20f720a1c07f0285084602f8210825f0174097412b80ba04aa096c05d025904a602e8128889b020c226409580fa025227dc6df09f513e636f84f8889f020c22747038db61c0a383c6db0e0d13de36f84f68c3b1b7430e46178dba185a30cc6dd0c31219644888649057224441547cb91221f2a42cc89110b1214e450889c8f8722843e1474f91121d3a419c88910651e1e4448786900b226469b474991321d223f3c89910091f663f387d88f931f9c3e447b58fce1ed2428c85310a121064298840905b214c416482590a62092409c8531025200e429880290cf220443848619102219a408c88110212006440880090b7220442d4753915a1d4a424c8ad10d520de45688608fcb1f9441b481b8fca206a3f8c7e50fe10cb6424832c908f21dc423483590ee20d23d5c8770f551d3644d874c8fd7226c3f5472991521ca244fc8a70e51227644f8728910f22743944883914a1ca23edc8a30e511b0e44386c28ea7220c361432d8fb60cb200bc753002d1d3e3a780168e9b1d3400b47498e92005a664c31303260a3c19d4cc7820a0174962477f83121dfa5e9c06726652e4e04492329723022491a4b8980d2477a5c1c0f523b902ae04280aa814f0214053421780ce085a22ac08b08a9087e033821e8437019c10d421980ce086210ec0670439092e044824a84870224121424581120912123c089048d0926044824886431c7c19045678e3a159a2b4c71d0ad115ae38e856a8acb1c742b2413980ca04e203bc06300ed029604280a48147021405140a9810a02a2099c065026501ce031807286471c7c191431f8e3e0c7a5afc0872375)) (q (ReplayFast.packedGroup 6 0xc9c36d808b010a01ec0448087134e227c4298851111a1c0429489bb057215f411a81f120a2400478b910306660cc40478165270a129c25785ce934f022c04286850d321a3488489a7135e164c1dd84a2934f16fc0638087134e411c4e285b9027a167c82d4933919214bc2be83270db624cc9d393b09dbb22343834933864e1b6c382888d1266214a46fc3270db6225444f8705274d11ae237845f1e5908a69ce83091212237c114846b11913b6e39487d926392646042808702f911ae042808908d63bf44a7868f1e1a243419489890b0215dc4a19047129126263718f7e88d72644064802b042e0d641a682a71dfe3c3478386850d3e3b74235491f8b0615dc4c4446b8dd2022c0428087123e244c49087030c02223444988570eb2185c35a846b08de3ce47bf830f1db53c1e374808501120a040f98703111a215c76e891f0d1e41644904eff810a022477ec69d207d3b7677e8eff06263c1a4c8c085011209fc13d86850e6a1a7c34e8990932714f4280499183e61b6c9d489910d721ba44a0894f121a1864194858324212646381888d10ae264c82c89911dba247a4c9c92113263b7619493b684530c2448489390dd208a44b3c88d0e0508a646f8929273a0c2448489391e1a243c37480c9010a0224015808710ae085c38188930f661d6478a81f312ce09fc153834d06b208a477f8f0705ba3d3c0b181691db9259e342869d12d241644b34f15810a022413d8281054e1a143584f0d810a0224043817d03060d6439a827e91bf237c46b4eef810a021c72ec595030538fe0428087275537ee34689689a87149468f491b9ef6059475f48df861224249ce88df1cba426c04480c90056085c06380bf010a350c7908359069e073c71f85850b1e3bbc9da891b01223c546fd82251e19246e0458089121a400c48d4f219dfa2434490903d057215bc36d81f09a8702fc6a14ef38db60cd48e04edb9db63bac16e8ef29e0f02140438fe71dfd3bbe2b783270db6254c7dc86e90b0e16142c493a313261a6468f4e5da73a0c2448488df064e09349d6801b20760d648ff8e5d1c7e08d477793b9208938fe064802b042e02240439049209e089471f4e5d803647fc1ac88df019200ac10b80891e0e3c847d390891cba089c85d5089844608847384fa7819200ac10b8089211242541128e549e433c1c1ae873700360d64015824d041218ac7904f15810a022478a81691f4d3c8604482ad21fd3c1e1a78359064e0934042823506263c8478393b992a6248437493b89e43095c1278f20a7730d7439b8685003600ac3bd8993276f160c7bf503ba73a0c2448488df20754ed6489813d13114ece063808b010e16ec2b452778dae0b5281dd03b213708d4481503b9dfa230a777c085010e095c1278eee9e0f3c1c129909a9eff1b6c93b4efd811240ec77e816502d23dfa77ed03b010a022476181631df94eb606480c701160d2c00a4fb99f72248246fc085010e237c9d5c5910396060246fc085010e4eac46f859703054eae064802b042e0c9c36d8085010e1a649d593a90b2a162c472817d069e4eb429793b18fb64ebe4478706a75b022c044894d137e400c4e953ab810a021c2b78182a2131a344c950bf888e155a823c08b010e161c9d54f4f9e9a3ae40b28f4ea00708d4223910920060b7485f5045810a02240438ee9208a094c82353ab89c615aa9d4c085010e060a7f3d3a905ba3d347f3816b1db5190632086d8a753021404390391eca05ac7754d2f8112021c18c8d2f19fd1f5643387d4a077021404480871dda40ec0b58f66a0b3180430c503f84060a0281ec335121922ae455873c83e30c9c0f84fb9827a271a7c0c6d505a924ce343869312653bfe0428087207a3ee47c081691dfd40f682c903e9ed709d415a4ef1810a021c81e8ef102d63daa44bc75d112d4e9e3468952a74b135425053498b3e156243bc03900da4d2443b53a3935e14bc4e953a1928614bc4a6539f8eb613e29cec029018e04e29cdc759110549e693c84f6a7331b6c68f50599eda05ac7794fb982c605947644f0382d23c0a798cfb920b205a47985397853607a410c5395852a4e2a9c9c055014d4e4635c86bd0a3507c63468235110e4c0418a41ef83de07c436c538fa36a14a42ce883b109a17329c6c081050e4caa9c5c1e104314e262ee85baa70f017c0e987489ac70ddc6b15385820a4b229c1c083095e201279cc45f08de3ce29c0c1a7063a055a9bfc6eb0e794df607b81a101a14dee2c784850e6d4de68f0856709fe178c2a7537781ee4dd60d180d0a6e7451c1fe915ea6e30a4c134936f83c6090a9b6c68f25b54d9e30e9365a39e1c0a9b1c46508be3b2a9b0c6b126b71d64449467b8cf60f62997d32f0ab11e1608c878500d94d561128ec0a6a303e40758ed0a69f00e42328094a68f1554226477384a6024c3b99340a68b0644082813ea67b214444f4ce9809233a299ac089053a0342999c2a1042d4cc627a8534a62f0ffc27a931700d94c7e08081051d754c5e3c2811aa627125426952c980ba4b22988c0570069184630886fb0db14c2e06286a6a61318dc34d869d015508e614381d5049e08e2982c1a5021a04e2966c18b259a04b2981c67f25fb0cbc117831e907f210445a883f10ce19f435c873aa5eb09dc979c0ed014d442e11a910aa5d70cf4162831e8b53) (q (ReplayFast.packedGroup 6 0x4522820d15107e6451266ac02700323352780c07d007202543b7876b2596201410681289a2305ac6884ef59dea41040b48f009deb05ac0b18ef4a54318a439b52978dc61cea945c2dd05224b322dcc5610b714a2634f80a1094949f61dd8676a3c7165428351d786e611328e0c0cb004647640ac50bb8b0e1cda828c629078d344604a8d110235413e03280631c7924360318e508ba30c242e8905122d91a9634b890c8ba317440668067238219ac82786a521b5413e85d904ea383431446c51a980d246a41fb83fd1f8146a603480631c360fbc70c510b87ee0ff48a051099b860252881c6f9060e096287cc3f71d69437e34e87369f2b3e841118f94a18b12fc47a50c389b213da85dc6f9060a400a6d3c36d1b4d4236034806700c63994846822721854296034806700c60fd42008e64a11f019c0318e67211e089c862509b8442088c73f509591ea236429388e68ba30c242e850898fd60e72838c94b041e273a827d04f119526e6034806500c63abc71d850f1d4917462e8905100ca01a4033916722aa404c86b850f20e21bdc37c89b9041e2512838c7450e3104be108928b025d414606585ba8ba3033406585d120a218ec838842b0d5216ec8d450718ba2032c2dd87131e724582828c5d10e26032c06088fb0cd613542dd91608ba3147c06680cb11ea0c2482888cb0e8a096436486cb11ce16ec2e8832f0696490c45a88510b9615bc2b8857d11de478c46045d191ea032c060913b066a234c1908365027606cc0e785d1029e2134477883b2685414637c82589fcf3f9c1e4504f841e23ea824c5950b2e0f12822c22521e940fe47d88d907aa239a81ec69d040640ee93d82d0a007019c03282bd05f940061118eac9fcf01a4033860b0cc13ee603480631d12088c8524fa780d2018c744822522213ce606084d49e4310c403b4f1f8ece1fe41fb934a9b7306346dc4f17834a04ca78ac58b03093c361b683f107b13c1e02689d29dfb01449444ef18042009c0168033236e141272ec4a708be11341ce87ed101137ee327938a9a7b41c4112906a84db0a6c13682b48d5703143554773890e1dc61bc84528abf157c92c413f83da085a002c31304a6001409f800300221dca002c7a1252e1efc3b888a1000a024a3b9c2870ee534be1a7831e870f0e1c36c4d078ac2487a54cc28d0421274e0748072938b0e1c22a49bf9106219c33e49af80ce086401580d0934f1c7c39b499d872a26463008616931b16442fb496d83424cd24afc6870b3e257c35e86bb10db21b433e496199ce2a624afc59f0d0e20fc4a1495b8af24b0a23cc32b08f1255e39a817e928f182c4a348118c6618c402b927c88f31a640488883102211e24a8c68f0c024a8433e494f85860b524a1c5710b3e155a4a0c6030cf924fe34f80a104fd24a61d383b9006923fe02a80aa91af08a403d89290e8a235c4a888ff129e255c2ff868f010a02249b6861703e60a0434f82d112821b2c1c983970e3224fc2a0894292af24a446b88ff129e1a3c3a2885710f608a406480c7069625361b182a70d6123fe77f807a91af235c47f49499cc243341f990ce91af083c06486a511ae00ac10b80c706960cd486f492980f624a477f86709273243c30c4929819208a43529170921f216443e48df841e4362461c6f704b31d1438b407b80f6237c4b6822912721ba438188c30db624a46fd888d10a624a406480bf010a022415a82ad1e3e096487c48c39292258471f890f0aee160446149498af215c4461c95b208e257a03dc8c300f5251e3348630924b083c85e490d83ee1872472c4bb0d5d237e3a282290192031c05f834b056a0d8a467c08b010e162c2b448c9866a44ea199c0bf09a901ee114808b010e249403d894d066625248238943128e23242cd87050ad923269d383270af21b7c44f8825010a021c29084d9119e06cc27c817d121a058c7784333810a021c199890d1cba2322467d33d0b992326199890d124a0c9c0428087030625344a3859d1286136c36f85971282475c4a94333827a25342b88551124a4e9c19380c7010e16dc4a393430b3a210469e889e80f701ec4ab8229066638fc486813d119e2492199c74504520324063808b010e25242c285690ad60d2c364871927120d9203dc2290116021c36d88c9064e01ec19988c3274e24344a688df1286160447289490b0a15a44a3859b0dce24ce96e888691cb250c2c093a7064e1b6c443884911c923c6683844891cb04f44a18581274e0c9c4a982351a5e1afc33f48dfa08e252409e88cf8112021c828823512a5230e46480c9018e240c1a5833501920224353910a8e0b1b5c16945cfa37a1cf2199ce3f011602249d485970b1626344df89d3046a111c881408f904a13da03dc8c900f6023c77788c2811f08a404783330b9e15e447245cf9322239429781b3064e1b6c045808511be21442e984b30e0a223442986850d324424235c59709410cce114808f0192031c044834b0d4e0cd48858920811f16fc19386db274e243477793a1128615e444f882510a20214043808f036605f2047c579011602142e993a90b2e162c4a0894909b611ac27b407b919e24cc2be88c9064e1b6c114939d00f61a5c429888d011e1c14294899c811f4e7411488c912661b6c2be832700f61a5c39487d90572411c19a8317027a23c203dc6e90afa) (ReplayFast.packedGroup 6 0x1cda3abc8bd0eae228c6c085e90bc64eda6c0d3a71147228c1fe84c100d23f2a3abcd81114600fc1fe84c103a622f430d83ed019a0304034806500b20094820900d215a3ed40cc84d1229e41d422e869f092a12bc06e82451e564404146875704a60ad48884d818982360406680c100d20894111912d1ed642ba6c0c8bd11460ff426083ed0e264cf46c08e1381823e526c0c0691f5d025e12e8096914713040e988a2937b089488f48a380d23f02400c801120a224c38346638512228a260c1d307e6186c9e780651ea9074e1f681d30c363e0c060806509820fdc26893cf1eb513060e980631f06186c0328e070a2a26141f680c100c61344204c4bb1c3d074e1f688bd00c61e640e984c10b1e10246c08fde8813186c7c188bd1c2a074c26086630a2a0e2c28f87131c26102440088930e0e26f2709c8bd1c2a384c2604f8d844a3b12709c3ed0b1e1c4c70983ed0cee18b47c78067044a089c7c64f8f80ce3e641118f8e9c27018c3cc8e0da67a3532331c58f00c61e641f680651b023d6a260c1d31c2a0fb445e84c10cc6018c3cc83ed1e721c4c7068fad267a353427f920a9c1b019c1128f9e8cc7030433144c180c6030426a8e1e83a7186c7c184b11c2a018c1fb8e251f9a018c709862d1c1a13040e94e1380fa020c6f884871c39074e03180671c1e074c9e080651c0e066402c92e3262a4ed4108822105ba384a9dac0cd00c618ec3548e269f9b3e0c1fb8e1500c6389445e87131f113e0e70a88bd00d2018c70d8fd10e26019c7ce83ed1f0619da7e2c8030805386639b87110a9d385670a83ed1c32018c11d88bd018213546c0d1751b013ed62f58f389c2b01a40318e151f6a0fdc7db4e1980d23f1470c8fb49f8b018c70a4e1980c608ec39a83ed004e006445e84ff078a1ccc2c491c10906123430d806507ee403c8ad90570a2a15544d948bd917a0fb401380191f9a163c2c683c51c323f12808c6e70e01386603480631c32386c1ff8fc09c330fe41f88e189f9b404445e83ed0182133c24690951f8b01a40318e211f9a0fcc7e248bd917a40427d7c22522513e861129132917b4f5c45e93b507f23e841128fae9b4708946d14fa180ce3e829ebc06900ce4f5c7ce53d9844a401a9ebc8bd00d23eac11293b4a22b089488a53d5804e4c9c1a78014a76b0fb403480630f32386c71083f11c3245d49da53d387da42529dac0c11b9e1352808c06920224ed47e684011f954ed61fc83f71fb540460348063276a386a45ec61b00d2019403188bd20223a2471893b91d19404603480652022454c80693d18a1a239a808c06507f240449e7c51511cd4a9603492a5279b4f341fc83f722bd4f368a9840122a14f2e031928b27960fd475648bd8c360d6c45e5195a2fe0ffc8ca53c987e60fe48c548bd8b360d642fa88bca5170fe49e448bd87da3ce41a693cd117a425403280631c9e3aac71c85c722ef14544da48bd8962019c032805907ee0fe484190ef205e45dc06e8515117a4a2a9e6c3ed1e7201a484a90c5231d4f2e0318eb0a7930fdc8d153c7819a03049e384d0a2eb03048ba53c7a3ea0ad29e1c2a7044a42329dbc0370e6d4e4692687cea5bb163c1e252a580d2018c7448e8d07ea3a2a3efc06322e61f7a72ac25304ba39528bac48f09a145ce0318027264e02f2892c71307da152a856c0c108fe1342852c22321593f76013801907921a6c1e24fc7a2e60d348924f9589a21a6c33b4789804e00641e4878907893e4e38092dd11153e261f686769f0b0b748ba4f0180d2019c87590a521d1382e8c884012329186e705806900c6386c7808fcb08020ff48d483ed1f0a018c0348e1b1f9a3f447da871300ce3e74482854b0776239c47c86e70e0222344458857104e4e44111861a9f0b01a40318e1b1fa246a40338f9d07da009c00c83c71f0718b41118f909e03018c0348e0b1c363f3c1f680c1274e17642f08fcd07fe3f04473852b0a46241447092a51f2a1df40348f6f1f0605f49db8ecc9c170fb40608e0b07ee0fe47808fe31fbe3f942ec84d49e033e4c47a83ed1c160fcc1fc83f71f263c047c48fb71fb61c4c2ee8f8501ba019c7cf80651eb6016447388b9120a0f4c9df829124cd3e2606585d91f8a3e247d1d2690b793e5606580c1004605643be8da89f13019c66a8f949e03018c3cc806700ca01647f08fdd1f463d7c7e385eb0bc617a47c493c5091e11ec7808f772382159427e93c2a78b03042684f01820a062c06e845d08f612447eb8ed5095a059478053c399aa088c7cb53b782ca2302705c0631c463e4c1f68e0b0ba242542a68e209c17018c0328e071c2a01649db8e0b277238842ec8e1f235212a407293c1277e01f4041807f1be2387470485610ee54f0603180671c1e0a441448e139c2e0d3470953bf83161b343d593bd831606fa9ddc1db03b21d4a9dcc50f11cd4ede2ee85e1276b38841fa8e1ea75b1d6c3804f9380c616fc25f8f93274e387a9d5c7f925be4854971800b02554e9e1f68f38a74718043448618a743182c31953858e0e1024401c80311294d2e33b86750c1618da99ec0cd018219dc34e82b49f87088c8584f93897e0fb40608f930cc713547ef465f8cc61b1c32f4f93897e0fb406080691f2613547e54f93897e0fb42e883f31e723f0c33b80671f3e18b41118f92a59b0fe48ab52c38b76))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4033806507fa12fc0dd87a90f0e20a468882251ffa438467190ec9a2301a4032911f225a401c671ccd5020213bc08d478983b601a403187e10182019c6888e0119c6433c3c4910b0b2236a47dc88a71b9d338e70084bf03b610041fe8d110416074c06e803b07da3854080818b19c5385603480630fc2019401380192032409c815871320923832700c20b0982076c0e9806900ce01948a890e9204a04041a68f85267d3446460820b8982076c0e9806900ce05840b5820b21d23cfc68892f1214934460348067080f3ebc874420b83a605ac0b081db00d2018c3f083ed0182019c032801907fa1004105900d1ffa3b8c80c90272056029424b87131c1a4f62105c02302c2032c0e981db07fa34440ac816b098201a403187e107da0304033801904163c048678f1121c243b43898e01014a028c70684870932385420388289c2b01a403187e11c021cdc3898e0d019609f466a862d09fa486c2dd85648417074c06581610046076c1fe8d1102b210040b5806900c61f841f6820b1e563cec7a28f410e26380470682251e45380601380190b1226f627f83c4896f1624250420b8196008c0ac81db03a6030400c80a501461a7c10592f105ae162403480630fc23532105c20b0182006405283fd00d2121c4de420b9c02032c0118157061601a470a84b7041538560418225224d3806034802305120a44146911b270243ea105c0c10032028c126818b02020374034805926ae4b1c97782251052082c203934121f534460b1816100d2018c3f080c100ce006477a904d20aa41740528497093235341129052917f12fc48e4789898201a48629150898313040c5806500d2063c81480630fc20fb49d391eb0bae1e247aa8185118113061f680c109821352414d3c300d24234111909c8983076c0e988290f5222fc26080dd007601a403187e107da019c0328d111ffa04044548ce521d53446260806900c61f841f680c1044a339446084d1019a030403492e909220ad46d24ce58bc63e5245fcda90f122302414c5bf03b603740dd878981960584011806903a6076c2608ef502b216140b58f2b07da1e248ba8f3b07fe3d047a285d90e26399a3c4c06500d23b8c03187e123d61cdc7a185e927a23d02260c16302c201a403187e107da032c060806500460064052858f0922125426081590f1240648f58f9522fa4f448bd478980d2018c3f080c10032029424a84810922163c05183ed23d63e542b285090dae238416a83950e1f080c47c44c180d2018c3f083ed20ba3e541ff905e83b7076c473437182d60dc2203c0c1003209bc05144058102075c3a6437181ae02520edc06300d2019471a8e8907da13042038ea103b63a8c435850d0a560fec7528e9906e21012288c7870f39101616f806900c61f8406587371f463f721b8c70f12090b7e01380190b1a4b720edc51f00c601a42038ea10982019471a8e8903b6177475281990a2e144425583710a7e0b7a1b8c9051172101403180691d42074c0328e350202019c7328ce51d120164024870106b2222c73d93bb0512039c97192c70e9e0b6c1b8875283b7147c0318069080e130474482df0b1a14fc48286e703b6176c75285a7080a23bc1c5925483b7018c03484c11c9a101c75087e10bee1cdc2cd81db071b12ec46e41db8d0a2414373806900c633940e980cd004a1a6c34f88f9118e240412284050e02180473a81db111a474412a816f10a50b7e03180690fc20fb42a58d110e261d0c2c787891179076e0e9804900c601a42038ea101ca019471a818b098216fc08080671cca339402c81bb0f521e1c965811b089213641c682db05be146c414882d110a22540ed8707117e1d3a6ffc16b1a39101e203806300d23a9a688c8e107da01a40318027003223741e283911d31101e0e9806300d2019471a84c11bfe393408083ed0182134422e858f080e3a8c29188e10a12124470088018082035c688440780c601a42598e890a3e1c4c40084069bff018c03480651c6a17842f58ea50a1a3a8a401c6310c371b4c28344c180c601a42608e88880b1c0440184048983018c03483ed212a3a8c184854c83a70fb4060861b09aa13040e98e1e917b01a40318ea70eaf3a7c1f78eac8c3713040e988bd0c3601a403187571bfe386c0318e1f0bd6394438985e910e23e3c1f687370b36399a6ffc7570982074c45e806900c63a247438e4b07de17ac74547578eae13040e988bd0c360fb40348063031e385411d8e891d0e12c41f7836d1d16178c7cc8f9d1f2a37fa7cec7750182018c02c802300fa035c022878105220a342688e851ce6117404a816102ca39069c08e409f33018c0348e8900ca38c428a84b1019a1ff41ef863b0d523a4a70ac4c100d2018c70a8e1a9f2b17a439b8f55818212542684e158c36166c0d988bd03a613047c78f5507da018c7128e151ccd36061448d809f1f178c70f4f8380ca018c71983ef1c6d3d5630d88711b9d387e03191a91c3d21c62cd80cb00ca018c01380230e3a1e6c993925b0a2a21c44d94e678e621cd470985f69cc71c1c9ad86ae9c2b018c3898e249b030a3473848a387da0194031879b1c660fbc71b8e3d0bc617a438988a28eaf13040e988bd07da01a403380631cca398473183ef1cce39b42f185e90e26018c03387dd11451306034806709821d5c7ce48a39c26) (ReplayFast.packedGroup 6 0x19dc918854a879b076c1fb84b307da175c0e981011176010470c84ff079a1c4429f8985121a262c91886769317018c3cf80671c8e0fb40138019078e18a43168e4504423534724498589fe0fb4013801927aa17b42ee898b078e4a841fb80631d5243e423285151309262e2ee80db011a01f425483f709660fb4066806700c6016401292070d3e09144c58e6d1d5239e487c8373051a10140cc9356931701f4033806300b234141ac898b1cbe3a0473e8e711b0206641b98e4c9317018c72a88c68e2313fc1f680270032009438893d506ba0d6439b898b078e1a7c3bd8d0307ee019c031892c93170fdc03380630c5218bc496ce6d1d06088472d471189fe0fdc1f68063004e00643cf890d0e261c441e3862912591c46259923113150f362eb81db1176386427f8027264e39d41e683bb0e6e1c441ae898b87ee3e2448643cd879a262a496c01907da009c1e3808d00c624343168e0d1c8a0a0c724825d125e12e44964e75804e121422a43cd83b6175c1fb8027079a243473d8454879b175c0ed88bb1c32009c27f83ed003239d41e386290e8e009c1e64e759c32009c99383ed0776486c9bd4e19811a0fdc1f6806700c6009c00c83c51fba39d499384831c3239fc3898cd51cf6391c7228e0d0442392273dc027264e39ea73fc3ed07ee3f74013808d1cea4c9c00c83c5090638644868e7b8bda4dea70cc3ed1c3139d61f68fdd004e00641e284b30196030473a92070b2e153c0e78713121939de3b58373270d39d60138019078a3f742504e739c1a397a70fc0e50316040402c8e1f037d399e2a885b6931712ec25f898a9ccb15840ac4e4f8316038c9644e4d880a4d5a720d3410f7e4e3270fc7a90f4a4b2c40283d30255380e8b980c10e264cf426a85e31a9917860c581011a9217824dcc7a9037d17862038d8b1f8d177e2ed87368baf0fb44dc81db0bc20fdc1fc83f30bae460c16f88bb0e8e17ec2ef8da386b244ba2efc067044a43ba2ebc9b90bc2076c9e78e030bae177c1f983f9006e0fb40338da303b626e42f093cf1c060fb401b917523d538560b581631ded380e1f681db07f20fcc01b918922ea0b7c6e74da3a1ca4f1c6d149b987da030426a81db0bc20fdc1fc83f32306019c87793cb07da032c4738515234216dc9348cd51f8517862f093b903b517860ed85e107a6239a2f0c06303a6178445c8e4f00ce39a445d81db1c060b7474a818b00ce018c7348101019601641a68e7f0512038c36692c90f5614544dc8de90b75380e45c818b00c6019c734810107da0334060805908921e3c70a92c701ca035c0718eab1c0639fc3be8e9d06da01242028e7704d60ad270ac06700c639a414482911cfe0d3474a45e19176076c2f080631d56074c08084a900ce018c734805906b20d3c73f8e950512039c16e819711724b1a2f0c1db07da030426a80630bc24f3c7574d4b8d36476245dc0631176019471881db279e385445d80631a963a2c952806700ca3a3c2ee84bf0ba2275470f894b05ee0cbc9c84e1f8ba2275403180651c62019c73082dd2721385645d80631a963a2c0ed84a903a6019471880591c9622e40c580e5097e385496584492556018c033820d1cc1385603180651c62062c0338e6100b2008c3d492e303760a44146816102c63a147208e729a970fb40608d4b09a9384e28588e69a97018c03288bb1c62076c9dc88e71d1a14542ec8e8e8efb03043be49bd804e006424b89bc9177076c1fb806304760fb403480670032009445d92a52082434c8b18223044a429c8898cd50c5a13fc10482751a961cda45dc1db07e60fe4031823b07da033406080671176451c8668223044a428c88782b504ea26763c484d49177018c11d83ed22ea030426884d5091a373a414c47b09a11e262f485e30e6d101e0cc820b8a2a04aa0edc40703b6074c0328069201a04041f6820b0f123ed48a880e1133a17748aa8199095622ec4148353222120a6034882891770194034900d00ce433c02c82f7226e0a4416e88bb258d2676203806907da082c032900d0f123ed48a88067219e12fc4ce8e13065e0b7417b894a9c2701a48888353226d26760ed8069080e20a60338225219d1e260ed806500d2101c806820b07da4f348a98f390bc24f448aa44078416076c1f6806906b2101c414899d225610043c49128933b20a4203820b133a076a700c47b23c2344693483c4933b0fb43c482251e011e268ba878890530fb420381db04160d644ce8d051051338e06580c10032073c05285e50932373a4cec35900d2019c480d0ed044a44b2203c20b03b601a41f68407232a3ed426044078416076c1f6806919c6101c389854d03b601a41058ce3080e018c3f085e50bda1cdc0ed80690416338c20385e50e26241428f835900320094342834f0396267447087cf105222343158857120208224cec8c10db6032c01185070dae138c47388ef02b21b9c2bb83211a3e0ca446949018d0a1a7447c899d1201338e1f68ce30612384a671c3ed0f13030426a806900c61f842f344c1a2fe0ff48c84407880e10041ff9178880f45ec1fe918e841701a41059075080e41bc03480651fe2019c8348303069a232c16e907e880f076c105806900ce0894834420b83b601a403380650982082c3c4840703164f647fe440783b601a4033840703b6074c06e803b07da)) (q (ReplayFast.packedGroup 6 0x1f1c1314d458a7a138c95f4d0383ee1a5c96d4cfb852a0872672c4f50239338e9a68001001e19ea66ac1e1043533463478616972737643804a998daa19824e9c6b526b61c1a4ded28700d9267e15f83209333075c54c491d8ae624724c2c6870d221a3c631492f8d262d6a48ec5810afe2b6a486ce151e06410a47ac58d0a0522fe52c857713cd13061fb84c090d722fc756886b1d6122fe9458e0a9177243c358455f822a157a3c8c06301d21e42451c04d085e274a3efc42d1e0d1f760748d9e8f972a5454f8397152d1ee6134862d0f3f078c104479b8b0a1df627185668eaf1b8c7c9470b86de117c22646bf864a0d2a356c64707cd198e0f48b928bc303c479045df8322351466345d78e7a22c43e5886505c21afc31f45198bfe4b5c9b644cf852a0862246cdcf039d120e0798f20871b01d416fc0212419076e34a861683a7074c4cf85291331074e2978525136905be34a91d0808f030403283ed03b6011c0b782df07f20fdc81784d502de011c0ed81d307da019416f83f907e6407c1fb902f0efa3b9c1c68ff502d636a4460438d87da0b7c1fc806507ee40bc1f9901f22ea018c3cd85e685bf019403183ed1c720fd41f88e371c6645d49e982df1c2638ea16fc06500c61e6c8f5416f80ca018c02388bb03b60fb403382df02de120c7168e291f6a0e341ac904f1c5e34142ef448380ca018c3cd83ed0182009c00c83f70906133c1c68ff320620f141e3835d09fe4a82241c3ed07e60fdc24180cb018201942cb848d039e3fca246c0651f6a12347f7448387da030426a83ed07ee0194031879b00ce0e347ff90311a0a1c4c7068ff7044240220b7c2df00ca018c023879b1176076c0e983ed00ce05bc01d83f307ee14642f084831e723ffc81887131c1a175a241c45d07da0194031879b00ce016439a87330b124704241848d08fa3fec8118ee11fd2406c701807d095a198c80244838b2611741f6806700ca0e347ff90311dca3fac2418cd500fa0dc4081902d1cee3fda2f0c51907da17844de8493071917861f680c109aa0fdc03280630f36019c1c68fff093235342ebc225201114661f683f700ca030403380270032133c1c68fff20620f1c316851882df06cc16f804703b6074c1f680c100ca018c013801902de37cc0b585d7099e0e3471b83c5117e13fc0c245d783a6011c032806302de37cc0b581b305be0fb406085d7117e135471b45d78b2e06120b7c063008e019466882df0a3e1e6c45d81db03a60fb49d3838d1c6e26f482784bf0e2638344ea8e2f0bc2175c48e816d02de1c1c44686ad10a51786827806300ca019c71683ed004e00641e3862d0bbf088471545d780c6011c03283ed1176076c16f93a71c6e413c389838d137a1e6c7068e2f097e0284156892e85bf011c0ed81d307da0b7c2eb83f30076178c2ec85e90bd616fc03280630f36030439b8ce522ea3fbc8108ee101ba063c6b98dfe8baf0b7c0328063008e1e6c45d81db0f120fb48ba88a285bf011c45d81db07da0e342eb904f0e26262c0ed8047071a019403183ed05be1e6c6e745d787da076c023838d05be019445d83f720621c4c02381db00ca0fdc81883ed00c61e6c45d85d71c1a40222ebc04700ca076c1fb8067044a3ffa28cc2231fed0e360328f8307e60fdc80e40478a32175c45d81db071a0fcc1fb80470bc2461c38983ed00ce438c01b82250e1644848c2933d0baa177a28cc5d703b60fb428c45e18bae0fb47da83ed0182178426a45ed8b26141a2f0c1d3071a076c1f980470bae22ec1f680670b7e17642f680dd0e16439c11285e08e174f3c0ed45ed80ce419c8408e03044a41b21c6c5d703b60fb41c685198e1615321c6c0470bae22ec0ed8063071a2414389875711ce176428a8eb4808f175c28f88bb0716011c2f68713120a14649c2477b82561e3c93f811c8a33175c45d85ed0e262414023851f03b61dec47385190e02224c3ac83ed0e2619dc1f683bb0c5a23749e286910d6a0a9c112908e8ef7175c45d91250bd91c462b984db09ed17b62eb83ed0bda16fc2a685ed0b7e076c385d3cf0ba117b62eb88bb03b60fb4013801911ea17b4385853f1fce40fa2f6c905071b175c28f81db071a239a1e6c68f0d5d0e3628a85191f25011e1c683ed03a60f3425f88f505be22e4072818b03b60fdc033806308ba0f440238e051cda12642f682891c3d17b60ed806307ee08dc45d8d4d1d050f460208dfe808f175c45d871307da011c1dd854a808f074c1e685d711761c4c48283ed097e23d416f88b901ca062c0ed84a907ee0e2c28f810111f2239c1e885150a321c0444688570bda1c44023877b0f3e4e1c6df479f8fbe019c0318e728ef70fb416f806700c608843ee8df91cd612642ef471180ce018c02c8e530f72383472b8289277d17b60f9868f0c390f360ed83f707da175c45d83cd0bda1c4467d890c8e23032c0608063004e00649ea81cf06ba1c441e283c709fe1cdc314869d014e3812388c35927aa019c0318019004a165c39b84990d3e37e46fe877b044237da2f6c3cd03b60fdc1f685d71176018c16f871127aa17b44c2879f1c0926163898985131718a433b4985a7aa1cda3cfc1cb19c51c461f682df07ee019c03180270032391c3cf890d0e2638347248711078e18b41108e448e23018c1fb8df5090e0fb448687130966) (q (ReplayFast.packedGroup 6 0x44a61568b48a24f1d04358512583c219823a0c87b10f24a3c8de873b0e821ae4981504390f621e494791bd1bc24bf482151218dde1cea88fc3912451446e3a487e9073d442e30586349a871b9c6a14fcd88ca1aca780cfcd2215250e2cf8f01128544560bf818301d6029a888c4db2389443e00f80330789442e885857b0ae230fa885cc410aea31ca82ed05d112218ca880cc0d0af63072834d0690d161a345a350fb89b64d22876d0ed0d161a345a450ed98be1a645bb414b8c1e18340a5492f8d0e24ba856c6ef0e7942761569066a0bb1b5430783249c7315e42b98caa983332ac26d8c82818f031c82e4983810a022c05f93a491b3011c46c4979930638e460c897885970b2c18f4983a15a42744c150e98ae231ea856cc6b190614ac60e509d8a4a14c46134ee7a41a197a638c08700560c924c1cc370a4632724bfd0d5222a3a324bccc710a4e308a4bbc13305ed25c695b8ee7213a0f041da83ad0776165415f93a905aa07fc856814b0366011c4b8897f12fa260c4bc857b088e4e3c4bb509d8b2a138c0a7909d0ad5439e301867e9dcf165492a92b71dcd438e03180690182438a773cee70b2a141c9d486d709ca139c16a82d323b607fc10380c1019a029c1228d2f0309438e26984369dcf1a6c2ca85090a0e15349d486d309ca139c90486310856126c77391da86470c8419180890595438604380890645431629485331471052e165803502960c92857ca3d0a56299a856d3a9030a05fc9c9814b018200d2165c2cb059a00d2853c7b1094542961498244a147046c94d81baa13b0eec84ac37908a9423e223895ea11b167478091b4a04f1a1c81350818c064c0c9bf507f8d0e1a4c5b7502d8d0e40b2837d06f0d161a345a8506f97021a64633506d838e0d9a834cb6f0d32315a833d3610f9d417e9068660a0bb033c0d79238a0ab1a6c77050538d363faa827c5a10a521d5a826c83f0aad41262d3873aa08719f435c873ca083215419785cea07f208443e502d8d262e02815c5790ae231e2814c57d0af62b8a813c6910d262d3a812c6930d1e2dea810c57d0ae22c12791c59f1e45184e37d86130db1407e2d3859f19390c961928321053a091264bc5a7192d40761c58506a037473c38050198db64ec2804d00915ca15ec58750098b0615f463050078b0e138c02b8506a00b492c09d91f09fff2d4c2b88b549ffb3ff42b8857715d53ff6639857d15d13fee344936513213fde4a092911d093fd634b88529fe72644047c08f10b93fbe2c08fee982b0e5c1ca8c149fe315cc2bc8ca89fdf15cc2bc8afe9fd71c7c8ec4fe989b63e7a7f3c39724c13f760fb91d09f9b15cc2bf857918a53f2e07580a29f8f08847604fc18b421cea7dac57f11052abe2bc8aae9f5f20dc4454fad90c218f273ec6390c660efc8ee482d90a220b441286ed09b2168473e4f9f8dbe49e27ced2fd0e793e6602980aa9bf3162c6fc4387870a0e1a5a5c68916953e56162833d06413e4e7c986970d2a2d3a7c9cb7b0d32318a5a5c68d0d162d2a7c7cf8f1f262b5c2bd8aea9f2715f42c18c409f1f15fc2bc858115b93e2602980a49f0b2bcc2c18c489f07473c3834edda4c23b727aac4eb02aa159a7a2c71f058a18427a1c37f08a93d0630086891e7f484430c49bf8c021a244df4f3b8dee199279cd1b70a053cae37685a725f1326e2d38c9a909f173442787009e4716846474f1f8b260ef42834f1190de21644c84d1f8dce347a781c0310f613c0641d91e69def12fc3574ef5898e0342773c0270f613b9626a80f90301259e30186e5110a259a5c9c6e5172634c2771ce851ccb39944584ee18762251a757c2fb1d4b069408681589d2b03e426a4e8fa51e3a2643d86ae9d0b1bac39d4e83a6da1ac4110863e9d03167c2d08c68983314a42998c189cff136c4a14e7d89ee146c1f785ca9933169c64c4e7b93c639e69b98e8c9cef20e44254e75a49a1c02739c3d50c7939c644a87069cdb0ec431b4e6b9bc2219c459873c840b0efc10286369ccb223c3e74e5f833a034272ec853111a1f3a72dc68f1efd395e3008e489cab4a7430c4e538a5a14bc61e4e4d872a4d9a724c6e323a1391e44687009c8b12fc35a4e3b83d20a6c1254e398a5a14bc2908c2c9c6f14b42908a388baf1bac10785d69c6714a452b4e2f90923782716c68f1989347e2948d1e9c571f846a640058516001223cc58308f138a637791be8797015c1e54d9781ae365a678c18f19e133960248ce48bbf03742ef43d181ae0f4270fc6eb0c7938660708f1e8f230dbc72e41b181c206c2260c4b30981025e04287908087010c04b440580be101270ad3c92329384e0779312907f1a1c41f4d0f81b6343a706c0fb09a1382e14b937c9c07068c9c44dbb808236ea6acc0db1ab1228614788a09137018444d49938b1a264a6dfc5871b7d1ee602b87b88e17129c38545b9835216e26ffc1a91cc90dc602083709bfb165c9444d41833e04ca69dc10d1e2d34c634389409a4315e496c4cdd81de3372224c05d089121c603f80831a7602046988d211a81201e38e871f02ba00c495387b1034e00523f0c0cb00c601a43f0871d10e216f4403455f8352157a2fcc1a90bf137e60a785670dae0c926f9c7350e6237ca6fbc29f01a137d625e85ca9be714f42f84dd9839626326dfc14f0ef9367e0f082169b03) (ReplayFast.packedGroup 6 0x19f287dc0c70b221c7c15f82d51122051c0a781cb0e8e1cdc2c881850d4216f487d5129a1e644cc1128eb0a24f4d843834939872e24e2620c573188143ee2c88737092a2632876c74721d93a2642b8e88a1db1a8439b508fa2ea221a812c6ed204a1cea82ec6ed0dde2eca131d22304c5408e18483648e871bdc3a14ff3872a3fca3a1c7430a86493a539c6ed0b4e137c997873a928722bc39e4939872a305a264d00b0e26408a0a5c4c901a1031e49c80c702964adc65d8cb916e61cfe346909c818f0afc49c814b1286031c39f857114e51cfe4a180c70b2a417449c814b05aa1cfc834c52914d11cfe3718f230e02222c44a91bd10a21cfc2e6832f0366377492281849287250c0a5893920ba29cc6388a5c9a3f1b6c68f505d92724adc0a58a8692730afc49c46138c2600d25c0c6e305aa07cc8e8493992722e0453f5059829e0c825c0cb810dc624e47ee8a0496c3169c5b050058b4e4012829c3a90a0d413602b83c7193b00cc1044b8185aa22440a792b7127207cc6558cc117023274376901f1ca94096994851c9ccb399494b5005911a222c41d91bd200a15627eec6010d123f7273ac6e31ce93e0e7c186189f274c8c9d788b0818f138c063493982960b540f98891029e24e47c98e7f112204ec41e8a6d0dc607cc8294f93a04a1b8c826869714ee1b8c8128f92a0a718048e8504d96de410e3448f92907b14a441e50258a52299249cd2b712722a3495b8a0d0ae2094249cd2b717020b54448814f03e62dc465b8601127108b6156822c97031a5c3448b809fd34ce42614f418fce1daa12ad39f0e0d094634b86dd04a2214c4438f4110f62124358824f1c890946128887b10ae4a3c82c82551c893c467888e449c830a1c7204f938e02473c82c4f3d8a4a299a77bc857266e41623dac85f0f6a46ca2e7c5cf10f1211e36688470b613b86969873e859b0b341924e558e764bdc82c425b83e60b42128c6010d62094412d8e551c8924e649c8b3a9cff1a1c8124e778dda24ca738c5791ffd112e2cf844a9ca7167c2d08a649c8b180433f40c7829e47bc06385ba9baf48444c84cbf8af215c463a4cb5921e1ad2620c3951fd130d63018c318de6083c31f4387870e1ec2610c37d078d2d2e5a58f9298371b747a04c198722460c8c084651e792cf6151813e92e3455451b4957a2e628f20a5c14b12870afc0a788912426267c2c5814f06a20d3c4ab89a6907b1b9c6eb4741865e377226dc32f045e37720a5c14b09b61d045bb87c58d2642723a0c687213a2812359c43f24b9052e359814b09b625c43a087c516de41fc84e47418d363b843a0907f107a42745a9483da0fe0afc2978707111a224c445928f0eb246f48408b3b16d91d0634d83b10b2e0afc2cf8c71125e1d02359c4db12e21acc41cca770f8b31c453046b392e2136c81386b314b214bc84e8943168d1ace4b884db18e2257c2238a4689b7136c95b8a8c89b7136c53884db02961acc829869b1dc21d145b88b3d19691ace26d9069256e31645b882bf097a0ab441c86b289b7052c26d87c50d363b8441e8b79197e2cf615f868d16730ab4358887b22fa21e241ec74520a51f1626d89711e024adc6308c19088e407c82644db8296136c15f90530e8a40b434d83b10b2e167c3a0c95f087e1d0424d853389661aba26dd2b712be12e62238a54829725c495b84db029612e46548c7918622dbc72986e30e02224c3ac907f167912e60a584db057e25c437184b9186a32045bb85310e0e374444687c5103e1c441c88c5f05a60b542cb905306ba0d440f981851bba023434982ad045e098225cc6e30ae2167c63892531841052e26d92b712e2323461e8cb7198215e40a5859f0971136e26d883d12e214cc6178b6918e61a342988b3896770ab4358453392e214cc59d4b3d855a3912299d07f0a661c1c44987591ded2cee59d8c1b0d1a14bc59cc707055a4d824a1c4bd1cc520f626d92b7057e2dc46198cab0d1a3bdc41cc741103b168464a454f897a14b615689d289b725c426d852d0d36153c343881d213a2d5240ec81d0d0e165c37185311ba220f443e92670d5e1c0419784b3111a267c40f813b0e2222f42ad481d8d0e427459e454f8dc60afc2b8859f18e224bc929905d167114b615f89711e0214b4876881d16aa153c620481da1da1b8c40e85311ba221f4298883907221c444128e70907344a4358481da1da0afc6098b3d0a9f111c15690430d6114b6371859f24a625c4638908f1819136e95b82bf205a136c5bc82ad0d62407c3a044dba05a0afc2cf9127097e1d04357414b8ae2414c34d8597057e453c4b8852d0296136c21f854f071618b43889213103a0d4441c899f027643ea2a7c59f0ae24d2c24d8891096604ec2e58e7721f5136e29684db0ae21a6c73f8943107a12cc41082d50e2218b41f783fd0a9e01d424d921d1d45449e81682bf16824176156912698e3167c2bc86e30a5e374441e88b121f6492c09d832f133d22f621f838b0935052e296859f0af20afc8a78c7120ba04ec87d883d1076208442687110b960e2c1fe84b30c6222f40a544b98972319a8bfd27f0fe945f694791bd21010c161829248a2eb20e42ac51738a46299a8aac52714ad453e10382d48e37151c38d44b9872212e429692410e2144be2d08e84a25b24a43184c298dd630a2895c3b90c69)))) (q (q (ReplayFast.packedGroup 6 0x21c3a3869d0d3e4f541e3802727a54f560d480870e8e00649e9d32701fa34cc1b353d18352055a9e7c1ad026d109e0d987470b1a014421380f50bf614f403a53cd80620f1a9e5c18b1a9204a2213c1b30e8e16342135137a19e0b7489b442780a2498c03984270bf535f607a8d7c9a13039468453c983d20a6c10b53c7819e04e29e2c37f07d534a61fa8d28a7871abc3858ffc8b47168c39d53c1854608729dfc2a70d6949ae2ce926a8eb71d6c8084f938a523e4a12ac4d90a4a09529ddc6d3138a15aa9dcca050a5e27fa9dbd18914194b6e2d88141257a21124b3d2db12ce215c4a6c32f10f625329dac4bb07261abc48781daa6db2ffc19a8bba92fb1ce44be9066a5ef25f439e4fc59ff63ff422f86ae92fb0cbc4be4e83833612ac6d84345868a0d82737c861116539767e2870092cf4dfc97b936c8f7b0c0c92445538652214a230c6db0652160c72e4311860635920eec6e30db6180c3e787391cca419c3e2888d1126066c15482af251e21843ac8de71a6219fc31e863f0d5e12bc0308373041e1e0473781dd02be0c344b38e5d0aa6118422641dd862207743de93408c33180442d88671d061862944d28906ce0a9c833523d8e3a48f2747ce8f0cf94ec602b8f1a8faf1f5c2ac49d58a4a275438353af847a031a6dec19d010e36f29d5c19d02ad005e1b7804b002d4ea60f6821aa74f193c6b152a58076040c0b180dd02824a9403653a583321434929539f89623c329c7c4a90a1e3c329c6c0f500c606bc0685389895a0dcc1ec53878816361a9c0c103031205029bec10d1bfd4c5e01d931686af0d5c39b4ced833233b29bcc36d07e24dde27a839c8efb161c3be47ff903e1ffa9b9c3b50d3a251a270c10109c214726fac57b1be94d9609e9342923315c42be8918a69b0ae4170530f81ba06e4987806ca69301a4031843708fe438a8c3c3f3230d26ce4a585a10b3e26ca99fc5a111cd4cf62bc852f109d45de9ad8702a0e30adc3a950038a2a19ea741ce4503e608bc13e49d5911a273e40f90c2939b1bec801494b929626d606686a692fb0a9c1b1494b929627542e8804712fa01a403289b5139a19b481a9177233526d6023897d136a273c375806713a24dfc1978e8320e20c2486d4e8380ce019418382f693a317fc34788af116222cc42b88650eb23a0a4dac06900ce19ac32f494b936a273c3728703111646f4449875910c22234947806700ca3a149bf819b065e1f144e8833512960c0c17b49d180b22744737c6e50d0e34c4301867f0d5e419c257863f03ae4ce24dac04712fa01a403380590cbe19a44e68e6f0cca26d437d894b13a21f3c44591bd11261d64446928f10ae1b8c34786010e7a4a5c7ee93a320ce19fc3578ef3033616b40fa933981ce3902737c6e3008e25f403380690cbe19a44e6868f00c617f48e89067044e088473751e7876a251a28cc6eb0a31453e05091e69ffb1a248a74e458d1239126ecc7471bb13fbe7f78ffc840b1a7c10249918d122642904c69b2411025e0d78096808703640215337882a38326ddc0d71b7547062c591c0a4471a7491152a98b0e4aa2963c05d258d4cbe20f93789b6f06346db449f80ba4eaa24ec49f0e6a1272994c18b24a538661fe803f00d919ee70c83f7242a222400980030cf53fd636e8ff4a64f0acc15880d0a62715d43ed511f8afe447a981c2c305a54bf60f9861ca5df0a649bb52dd839a0d9a633c6870d22319a96cc28305020ac412552d78b3e490a969c0850116128a955ce151d61001606c8004a54b4af43b146558caa1b62950c1cb1b51440688085790afe304a93cc6fb0cc143761e090dc9a3f15ec68f52238c1e07f4319501f833a4962655c2c924b1207680f881d195543f685a8eb1044643ca17fc5a105fd328e0f88ca2a12f081c911508d857a1842176c2ed0db1097e11a825e9e4b15c48464c61875a13942834c4998c2320c2bd8c4898c315e42bf8c609e37022c93c4f099e1243f47928257213d3c26784824f04ba3c6a784cf0904a6425a948ca290cbd47060a691c0848f0a4c123528b80a201d2944c32f0e71343e0228d0ea50f069c92c527986f200d292ec20f18fd494e080812aa247439474e82252245493e14e824a870b0e142294d7b85fa35ec17c524d864e4c72922c451093549062c584eb029a48e622a856aa4474474169521b8df60b1c36c5213807601b28d3c8490cfd43161bb911ca15f4314857519785fa44d608886d8a1f3465c87c91a6a23b0b041618034a1bb0eb488b42c7858e4372456c0551159437616480349d2f447474b822521b938f671e85151d4d411675a90452269484615182189d031aec27b4c6b9d0231aa905c59b23b9445e4a782d5058200d279cce91222e089486c4e538b2a3ce2639c203050511ae050846a98d731ac2d38c729c6f394c53885a714cd25c671b897099c7018467152078b1605242b551f197ba169c5ef505d8dc641728f3c5971b3547762c585648e271c4c8a251cf8aea3caa8e0c4eb0acd46fe3488f7e9a670cfc69951b38b22373a52cca590a4a2992279c6e30dba3fec2798e5ca3530cbc39e51a18dc63f728caca610a4a29b28c2d18514c146068c08a628a6314c452b518993fe1494500518594da148c5215181948a148c537517d9bb637728bac67722d145ce2d39296a2ab0ddc1f3514f8c02) (ReplayFast.packedGroup 6 0xe40f880d70b7e06f43d392fb02e6024a0f8c18903163dcc69d93d71eb505ce3a381b30bf6371c28f838b13d227d43738701111a215c35289ef0e6e18a47ef83f71fa1050e2c68427004e06cc08387470bf614f429f81091c4a0234950840924fa2792084c08d2542278a083c427011a4a840138747020e042401c814302e606240c78f4f1a763dda0b9c74701ae109c013808d254206cc08381090b1a00e40a185f50a7a14fc56a851f096616fc0de87a725f6025404986990a59050e0a181b30e8e176417a85f91e9a0624987414383164c3a084c1b30212176417a8e0f1c36102c4f141098b1a17d4711853d0a7e13f46c38acd1c3614547038d3b1c121e6c9978793159d041e25981b3084e023495080270e8e0e2c2c685bf020e34ec2fc851f0a7e13f42ec81091e9e050c7038e230a2a4e1457e4143821200e406b81bd0f4e1e9497d8093049a27a40308d3b07da361c3cc80d700fa0f4c1708805028605cc7b4414382e63d82084cd3b07da361c259838b1eae3f3c4f489f50a2e3972083c3ed1b0e06cc06b8427011a4a84013807d0e8e16342df8107031206f43d487a70f4a4af497d81091c3600e404a80930d32050c2fa879b1f9e147c29f91e104da3f220a1c24d08ba016c0c4858d0bb20bd428192691eae0e149a281051f9227ac185844508821d3c40281d104620a141218fa88213035c01385bf0b1a109c0838189037a1e9c97d936b257a023495082f3065e0bc408485d905ea383a084cccd0f36388c8f084b11c3a0dcc2aa844f0282050c2268003021211a40f8809285e30bcc06b80270b7e163421381b3020e06240de87a725f64af43d492cb07da1e6404692a10e8e00e41fc809501260cc42fa879b0a7e478419b85df05e206ac310813301fe05022efc69903123d7c1368f58866f1a641fc8189268a04142ef83270282222437a89f50aea4e62198c5d9035e3e8a179c06101ae009c2df858d084e041c0c481bd0f4e4af43d283ed011a4a8403e833713160bcc2ec926923c2383c1fc8fbd1faa3d7425693450bbe0cc44024e0f9c42381c28789e893173d8408281410aa2478431085d91c4a201e1fc8fe2866f018406b80270b7e16342138107031206f43d392bd0f4a0fb404692a100fa0bd43cd82f323c23efc3108af502860f4c19b88048f27155470e46219fca15547ec42f58b1a17640d6850309ce04ca179c06101ae009c2df8189037a1e9c97d87a5084e1e640d9807d0e8e16342fa879b0a7e478417a8e231fae00e4256809305e6201217ac06101ae06240de87a50f3201f42588805050a0bd470b8291051e383c7138e11079707a4324821885eb035c0c481bd0f4e4bec01c809305e709340b9426d8aaa11a45838143064e40620b9c285036605cc4c5836682e706cc6ba8360820f0fb46c38799011a4a8406b807d03661d1c2df8e091ede016c1fc8f751ef217647bb818f096206f43d28805020e0bc47b6826d06c9041e7a6851513d1009e0d9874702c205940b5817307da361c73b80270bf23dd41fc8f6e804f39dc013817307da361c2138807065e05840b2879302d61d1c2c685bf0a3e14fc27e85d907963dbc7bb818f09623de41788f4d0a2a041a178c0650356334c09982e705e60bc417a8343005200740189197029618841e343cb82d634ec1e58f4f831e062c7af43cb82c205943c9816b05c20fb40d38d8702d605847a78fe509623f42170cd3b07da361c7b38f511ed2069c170856508f60de461983cb1ea53da67f285151fa13d4e7a985151f56089c7c84f539f62089c7cb4f51834e0fb47b082e10aca11ec1bc8c3307963d4c1138f509ecf069c69d83ed065e041c7b08f4f85c2159444bc47b21290b869538159134e0074018848f20a1041e02d80d700fa06fc53787a90f4a4b2c402812b025a083408386e90e02225c1704e77804e05cc0d9842702c205943c9816b0e8e38242fc853f0f120fb49ee45f98b1a17e26efc6ff0ced375e1a580c509a117e62fa85f90a05262e4c58d4c84db0a2c148828f1ed23d947b380fb04da3532403c1610e8e06cc2c6802702e60fb421381650f2630cc1b34793900e1e4a619c737091e38325a0c291100926fe01c806c82e705ac21387470b1a1e6439b8b4111ea14f428f89bf0d0a05c40b99018985b030c2684b418366035c213816b02ca058404687470b1a16fc27e84e70bea17e4704803900da1d9c3d593bd037e3d3c0c38132937f05ac0b2816103661d1c2c689bf0a7e491c2fa8503279e0dec2fc920d1ede3d347ba850f147126fe013848f02d605c40b9816502c206cc3a3858d182e02445a08c3d212a26fc2fa850324d217e461984471ee126fe616858d09fa176434e8c3b0dba30f473b85a7186626fc21f8564804f05c40b9842703661d1c2c685f70bf6166c29e853f1bbe4f6c3428027185a39dc5a08091182e0eec6eb4e778d0a1a746ebcc3b0dba39da013c58d084e06cc3a385fb0a7a4f6c2fb8dc702d605940b0808d1ee606a46eb869d0d3e009a6ebc42703661d1c2c685fb0a7e377c9ed868502e205cc1c593d907762a1c54686dd1bad4f764c58e24a7b705ac3cc8dcea7b329540488a0ca7af0fdc7ab4027804e4f560ab93cd803a4f327b9cf6f1ee60fdc70453d385720c5a6efc42702d606cc3a3858d0bf61e6428f817102e6377c80c40278352)) (q (ReplayFast.packedGroup 6 0x13542158ed2825b1afc76082dd030e030c0678cf50f2a1cac0968ebb0352089476a82231d8a143428a8ebf1aea3b4c7668275082626723cac6bf1d820b7406787950eaa088c1128ebf1d8a35d41348ec3133218ec2f78ed8a53309a46ba527d83de092a928c2dd1d91482607180df23ff3af47ef8df08417061c0d581a7035e3ae498f820b1da9469e327821885bf106c16f8072a32f33e476b50bf8a2a0f726adc42b1ab533e63248ed88d7f3b5c67c8ed883d301fc96341d184d20ad20b9c2d9042d048e0f48ec30102078475f8eb902e60a8428a8ed5035e074431d90bf0d7e3b3c0918ed101f6089c76246bf842607a40f582a1035e0aac2b086bea17f00ac973474da3fa37c2091c37300c200f46b681b10fea048c3a6417383d23b0c0f08ebf006600ac0128ed902e634ac76a85151d9a195c1f541739db20a1c76290bf02e545de0d58138a26b195c76c4fdf9dae3f7c884cec1221208847ec51098cf23afa097c2a31db100360cb805d05ba00349719307262a0044108400d8016003409750bf8c923b5a673c10f226905ce07d8ed1217e03cc6f882231d8203140b98ecd219208620b9c0f71d7a03cc6f8818b00b603ec76880d307ee05cc9868e671d92339c76c50c980660faa85fc4a709523b3c9e28ecca177105476b50a9883a3b5a851c01b011602fc7678ed700e610bc768841d07963b32849c06301e6034281bc30b204305840ab4e6781020a3c9714b8986fe2e226c6c37d26210f2e81080e500c2129c0418d8d1d8a0a241e5903725c536366c68ed51b264d8c76580f301ca129c24191fd1da60074694881725be4e3c9ae8eb89b1b364c9b180e5094e171c261881725be4e2428584831da50f2e253837325be0f6c31d80e500c2020c14483cb1daa063c2e38805102a399c6c650518d523b621e5c3cb206f062c0c48eb91f8f34ec75d43cb8512018404184a701ca4d5c9b58805102a0dcc96f83db0c760f2c07284a71da634a49b1842900f2399e3558ed8879710c49108ebf1f8e3b341e585bf1dfa01dc76580c31cce1c2a7e3c3e90c9e3f1a1e5c4a7102a3bf4765936307de130a144c285050e0a247618ec107963b62810c3ef1d9601441f680749b1b12a42618d8d26c5406e1a68ec69fa712c47e98ed49fcb088475f4fdf9db20a8c3248219003e47fa7eccec506b23b1a7ebc2e51d8d3f5620880789fa712b42548ecf1da2022c9c64fd18ac248727e7d3971d853f261138ebe9f7f061c09b46418c8a19027dec40f0d59026604c81849d3b3ef474e83f723053ef61f783f31d553ece4f389ed0a5e27d27d8c22721693eae06e81b89f534ee45064fa58b2e126a7d1cfa31fa6119c7684fa388de117c7674f979e1209b45514f918316143c096487781aa21da0a9c153133d3e1e964849f1efb004c1ec4f7ba15243641118e90837b3c9c0de8e049a7b34f47284f799afa1e4a712cfb31c4a08947d24f778226055a711c5791c4530a63768c289d3f0fdc1f78e9e9eeb03cc03c481190220f0a48bc5810b0631122e9c4bd0ba5245682389150a4a245a78cc4d90a4a13e2776c69b1ee9243611a808b010a022404380911e323bb4223813d12d109b6486826c9eeb164c1dd92d29ee714f447a4f718dbe24ca7b7c71d0b0a1cda32dc6cb0daa196a3e0c25f046a469c3e04f638a7a494248dc91b1ec53be677c903702d23dea7b6c69b13060ec49694efb82d23bea7b4cce111ad2a663658a989ecf16142b5489b82ca06ea082c191020a145444d87f9242a04aa670c089010e338273ec69b1cf93d9636582d09ec31a6c318461b8b260eec30d92089ebf1a2c2c18852957f3d7c55f857915713d7e2be858117c1372e01884e91b964f442b24f5da0362642587caf30af22c3a7adc57d0af22bb27acc4a509420e2c21f895086470c8c11f82ca864700d40aa83229eaf1a746e74f5381da02927a8c60f03fa4822654d021161a15dc6544f4f865615f44294f4d872e2642789c68f0d610c0618083689dd72a0425e8a549cef15849024e5d847a0c7a434c68f26cd1d763ae88689c6b1fcc4174559829e3e52187c30f0ab1389e24080ef09a1388e2bd8a469c43072c2fa4e1da532185a70dc5bf09a5385e3f987e8892312446e24e1181b64e2423291089c1f065c9294e0981c23862703c04926f1346e3778335065222aa67ec19d26b118661538618999b0a84936821703d60b4265ac1f72745097e193825e8e271c4c8c142efa4c2391a0f6c6d90cca07b41774ad5803e33f2177c2a105de085a567cbd319ee262e16082d0925b1a7410193a09113164c1dd85008f3732d430e4799841e4d323c9c92d0f26089411190a08f27424c11390c88c73016c02e80611c69188638e90ba8bf3167c94b45df8dce167491645178202062c85144698b0a16440ac444f80a64a4a222c33505720c52213c4df217d1026374870287a71a6c31c433782d6058c77543318a1e4ca217ac29f04950bce2c9850885e31b7c2c08852846308c476042e1804201ca136ced31eea05947c342319eca05947be41f1a2ee1ad20e0c0d702d60dc468d81c0837b08947894173807a01b20a1c02d078d042601c8092820f0414095402781ae009c083804109de16fc0e087a90f0e047a083c1b3084e009c3a3858d020e17ec29e853f0212050c3a381b30bf6371c04692a10f32) (q (ReplayFast.packedGroup 6 0x3fc00682a5053e3b2476182dd06261e541768145096215446a444cf85ba0d347644117805e465c08b9209099e3b1208bc13b232e045c017865505360a847618ec90f420bb232ad1970ca9045e0d58ecd021e008c014802f001a12c476c8ed50546087c06882c9022e13ac155495d9fae085a329c10f1d7201fc0c88d0500ba36c2176c10f1d7201fc0c88d0500ba4cac22c8cc88393044c08a86528357043c75c81ab03923b0476382dd1d9204441768f20839344d40e443e5825e085a176d0a9003a01d20e4c03107d506ae018920d039248543b382ed1be206ac76083e51d8a42ec76892091c323b2c9d38ed687cb00bc14a8d7083570bb46f881c9242a1d9c11281ab1d8a02cc1f242ed83921e5c40d83ed1fbe105c208841b1d7a3b447658ed30b920bb44ae41ab9dae105420781ab1da107260878eb91f463b247e380bb03160f9475e8ec51fbe37c49aa82a103913f1e0878eb901fe04a27d1c10f1d7203fc0cb812887cb33c40878eb91a0a03fc01880230052003467a80d12126034c07b8df11d7a062c09492c7242a01fc00087671d7601b4089811507da0f9476b41c98052008c00680d1021e3ae40178cf50332062c0c88ed51d7a3aec0e481130ca608626b8ced90cae08623d0c2d904351e563d084591ae1043e0878ed905463b0400e80c505323b143a6c2250e99043e0878ed88c831e546f84111869a3b12087c111021e33d482886411dad3e367628f21844a37c232cc0230052003406980d08ca7194c32c86d89a9f0c2c1254655805e0862328c6510ca935262de8ed49a0b0a143538ed8910310549064007832e0174105800706fa1d8498687f3257604a40098ed91a9e3b3425488811cce18ec7e7437d841633d470c8ecb06fa01b41f683f71d9a3b5c32783e6800f065c0038003007a04a475f8797272a1ff431d8881226a3b324e2cec9032e3ae40c98fc6937b003409944058ec60d3420a84211d923b34765829106da26f476181d7080a03fc4e28cf185323b624e2c9bd1d860d3476487670f561d843db800d1aea0d641268ebd268222840c6830b1d7640840dc49bd85264a62176c7fd1d96082c0068cf5137a3b34254938f1e1a34a475c850b08ba3b544e28133279e3b1c164811105d926f676b8ed90c8e4f124aec20b09663b3c7d184a70985250e21780fb00ed1f961108ebf12ba3b5a3a8c0dd00d91afe80d8ec883d30fbc970412d893e0f62038c0f500ed00360388df1001a0fb47c64071801a04b476881e91d9a10041fe8ed31b8e3b2a006c12d1da2082c0f48ecd0d7e3b0400684ab094e3b6476a8ecf035a06bc0d4837f1d723b2475d82dd00e237c466392151dae1d9c7de81ab9c323b2a038c12d1da200342538ecf03d23b340388ed3016f106c51440718d7e3b040968ed1001a12ac76a81af1d9206b475c82dd03463af40d4931f041617249e5400d825a3b4410581870ea23af40068ec90356069c0d78eb91d764c7c76a85c700e23b4c2868cf10256059c3cb881b0fca130c29c85350d220bc4371894280e301c46a48df0801b04b4768820b24a201c46f8800d0ea23af435f8ec100be061c14886cd0f5602dc75c81ad1daa171c0df40b78d7e3b0402f812d1da2082c006818705224b8c98a82dd04220044963400d825a3b4410581e91d9a1afc760808300fe02dc7678ebb06fe06940d381a91d723b2476a800d0a1a483420d8ed280e304b4768820b0d7e3b04038807f0002002c75d81a5034e3ae476489bd1b1501c676b81e91d9a1afc7608ed90c8e341414680711d8534160f48ecd1db2191c6b18ecb025a3b4410586bf1d82017c0c392e3261a38623a8c6bf1d8244246f882251fb1082e07080e523fd07a60968ed10d7e3b0402f8187019e12a40f48eb9035606940d6819f1d923aec76a8ebd052201fc07292e325be1d446f883f7041634142858ed31db234341ed836d1dae10947654d058d7e3b040f48eb903563b241488187034a3aec03f812d1da2067c75e80e500be1d446f883f709524b8c96f8f211a0a49469288ed89a0b0f6c111836d1d7e3b1c76b8d051d9549460678d0c84171afc76081e91d7206ac7648291030e069475d807f025a3b440cf8ebd01ca017c3a88df107ee12a497192df019e082a3a8c7511f193e461f78d269e4304b476881e91d72067c75e81ad1daa171c76985f307ea28f23a8c12d1da212a40f48eb9034a3aec03f81870d7e3b0402f819f1d7a03940d58ec905224b8c96f81ad1daa033c1f68f211da6142c105c3dd0c7641420f4c12d1da212a435f8ec1030e1d4475e80e50416145476a81af03523b2475d931f05220b740f44f2188623b5a5f5cbeb1d85082e0968ed10ea23af425480e50cf637c41058ed31a93030c7908ed68ea304b476884a90d7e3b04884819d034606846f88ebb1daa3b2407085150ea1082e0968ed109521afc760850f04163af4884819d034237c475d8ec901c21d42105c12d1da2061c07285c91a92082a096c12d1dad082e35f8ec11f22082c92852d3885e030c06782b509aa1ddc616412d825a37c42178f8d818601da096c6bf1d8204b476487959d8e0d347c6412d9dae1afc760818701860a440968eb9034a06b40cf8ebb1daa3af403f80dd25a61e943ca52d38d7e3b0402f81872706201476784b11db23b3420a837f0d591e560df85bf0b8a) (ReplayFast.packedGroup 6 0x3b0c09487b9242a3b2c3b38e18825b04b40b98ec1001e3c82096cec51dae06c40968ec1052a193c172412d825e3b4476281b100d2003409684a71db23b3c14c92ce825b0c740968ec3051a02040078df11d8e04bc768820b1d8a06c403481d100b60034971931513320b6476c829901a208a41a690e0863b3b1c762834d138904b60078df1044604b20d8c12f03610ba6268811509aa1a7c6e74289884220a20d8cecd03a2003476882e91d9e0a24761808926d24c6476080651d72003c6f8831d03620a4435f431d8316065c26742899d9a07440078df11da20ba47678d6d0ff61d540b98ec1051a266414481b105b23efc75c41739dae00340b98ed885d33b44006808b26323b0476681d11db20a6406880651d722fac144c4a9001e37c4105805b1d8e0d3476489c505ba399c98a899885034f2467b8280825f04bc76c41d18c761a8c76c400f801e3b5a096cec51d7e0a4c0e84071853e197a007ced9001e3b3420e86ad004201d2007c0711da23f7c75e83cb1d9e0f3c75c8023001a003c28a8ed5025a01fc75d8dff0ac236a42db412d9fbe3af41e78eb900e23b4410583db1d8a0a2418e8ed3086212a40c5805d25c64b7c17492211fca3b02007cfdf1d7a0f3c75c80711da2082c1ed8ec505120c7476984310952062c00783e51f0d003e1ed8ec505120f3c75c80711da212a47ef8ebd0316082c18e8ed30862003c09683e587de4a2c765431d8952062c1fa850f063a003c7c3431d87ea0c721edcfdf1d7a428c76c800d07b501c6217807087b70a6484943cf804626f218ec18b0a1e04b2176c4a907de337a174c4a900ee3bf403a80c51d96007c1f7836d043218ec1ed42e59dae43248d3429b87d600cc9088ed8835733ec07d8ed1000f3b1c16c82e905ca0bac1718eb9000e3b22097c1ab01ea37c40978ec51dae4d5406287ae835704bc7628ed7001a05cc76082250fca37c20b9c2a30c9226ba0a5c0f91ab505161bb8fbc825f3b5c67a80fb053217bc09784d1022a3b1c07d8d4d0d3e0ad2097c6491d82250c6f883ed08423b2c01f8ec706b23af406e8751080a088c75f411589a2163c26a4111831e4e0a087cdf1021e044476280691d9a12b476780671d823b1c06680c119ea088c75f82b504ea38ac8f5847d09a5043e08a800d021e045e14c87ac822b00b40458ecf1dae12b47668647082a0f9a088c06726a9043e75e8df11d8a043c05980bb044a3b0408882d9022a16fc2ec93cb037e1aa400187a90cae19249868ecd100e1d4208ac00d0b7504466f8810f1b3e3f22087c2a326a9008e0068029004600c40d58ecd022e3aec08784b1095a12a476c8ed51d9e3b442b084530b72052c26282a305323b0476280711e41043e76c81151d8205cc76a80230052043c75e8fdf25de3e32087c12f028a1964088810f1d72341407f818b2591044608892090cb233c47624111821e3ae408a8ec10222062c0cb8ebd1d923f7c6f8822506a63b12088c10f1d7204547608ec705363b240d58ecd0a1e3b4c0888221044a1e5475f429b821e3ae408a8ec11a0a03fc16e812f028a4b1a10fc5610b7904be6788ec5018a0454760801d0e9904560978659022e3aec08a8113021e3ae468280ff005e33d414d8df11fbe3af40c58ed90ca2051410f82d9258d0a6e0878eb90536196468280ff005e0bb41e781971d9200bc4ae42ed83563b341fb81731daa045c75d8031001a020c0008ecf00da158422987690b6e117440d85bf09850a6e0b98ed50cb2045c75d81ab1d9a043c75c8d0501fe008c014802f001a3b446e08ebd01a2062c07a8df10536143c76985d90b6e15847678083079d0a6e0b98ed5022e3aec0d58ecd021e3ae468280ff2592338c04183f31d9e3b2c2b091e082e700bc1768ec105360a840b982ed1d820a6c150810f1d7206640d58ecd0a2a045c75d8d0501fe196498380811d860c7471d429b85da3b0414d92091d8a0a5432c429b9d9206ac76680ff021e3ae41f28ced25960bb476081990a2a017468293071cce3b0c14d814487cb0bb476082d9005e0f92176ced905da3b1414c81450969133e75e83531d91051608b8ebb006200bc04080831d86051476744b585da3b1414c8659021e3ae40cc81ab1d9a145468280ff25910bb60878eb9033206ac76685151a0a03fc90482251be23f7c75e8ed9259200bc0408ec305ea045c75d81ab1d9a043c75c80ff06160c7476482dd19da12d46dc4145849605543d8411783563b340878eb900ba341403f8191022e3b042678ec50d56482431d81451daa145425887810ffa42fc1ef83ed06da3b2c112928b1be105161768ec9099e3b1432a81171d8206ac766865305da3b2401484cf1d8a1954011800d241203440878eb9032201fc02e8d0501fe4d5c95e8cc905b20d2c18587a10289332603f81171d82043c75c8191099e3b1490482211d7e06ac7668d0501fe4c1c28782251da61e566f892211dad0bb62678ec5022e3b040878eb905ba0bb2267ced9022e3b040878eb9032201fc0d58ecd1a0a03fc0118029001a0a6432c80d101f63b442548ec7099e4b1a355cec50caa3b640118029001a1aac06846539fa63c82176c6552412045c760802f0f2a0bb43298d4f1d851e862a882aa8f2b06ac76680230052003425480d11da203d47904655a4123b6408b8ec1021e3ae40c881ab1d9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2aa434a8ab0828712f435a401b8036050a10cc219272e0a5413d4ecfa44644b23ebc7d727a53b3613d93970f250a46347868715090a3e148828f2179197636586d10dae49f20f7c6d50d961b4436b81ef1c760bd432e4ecb933215aa764c11302b93b1e19a93229d8b0cd49214ec3897e12ec629489b8312226a6b0c6951ac120b6291882c9d8306249524ebf8dda3f026e5c4511b953af6343867e84bf1a3412f44278aea109a75dc18b1f553ae630a90fa800b064c0024ea3895a475a750c0fb09a9353e3a38d4e9d3b12a47c84e9b8d3e48f274cc59320a526fe06a89be9d13142c9cf4e7182c64e026f6c5871bd939be0d29284892303bc24844f38d1213ca6a1c6df1a8522a608088a89ccf1a247f94e558d1239522a7c6990a9d39362c492448a6314c48c04e398b7e39c2719c6891e2130be1bb83810a0d309661285a1185d22ee0758dc49137035c44d41078322041a24fc515093e083c45d449f841a127a084c25302110a7e14f8dda87b70f6c74e83f907ea0fc474d43db87b638cc1ff83fb1d4138ce8bc84011d310f6e1ed917a9c57163c34d84c50762126a655c7451955388621784291bf90a86150821c85df15ec1cb852f05dd155e2e58557096610fc7d245d38af6174a70cc0c70d3e3faa303c5ff0c0e446a413c5a1066a4be23c6d34302ce49aa28ec4d90dce14bc2bc8701267a22344458895103e209c4288f192186147427085cb0092062c08c80e50f0e1e326fdc66b118537c62a092ac9b83030c2dd46cd834616ea22dc45b0d9920b62bc882c8d571a443554db9856e22126dbc9d11d0934b63a385911a5a47da6d8c577027a423a6b8d3610e0535b62c8923a9ac315fc7f34d5b8716251a6a7c5911c41352639293bf06d1341634f89a699f317fc6184cf586561a4c3ed43db87b6463a679c71d09c6401c6794cf18cce440a676c687224d1f1e0c7818d1ce9024619580910b061f1c133473b855a1cea60fc6dd0dbe307a671c6991e9d25c63478e891321173e2e786ae8a6325c4295853092e328dc2928a3892af25c44ab8a5a99bf4dfc737863e99930a5c15a80c325c90c4e85e83132195331e314867299570c2416886cb0e31329e2be8a9699230ae44424beb8a52404259bc18b03752c3e3a29022938b19249e049bd86560ca459b49af80d243120e9c1d3120926660ab815d035215921c1c383241925760178033221e39f41e440a981d602a24a1c747134d22ee258851507bd02ce29a882f10661fcc3d483d9017602cc0dd481d8962171428583d91c6a14d2403c4af0b8a16c23fdcd09253633a23f2c103262d1f5625793468f77014c0c1479983ae1eec450437d846a0df23aec7990eba30c23e0c67f0faa0c52309c2bd211a184a3dccdef04060bb23d7c2d3201e0b0c09a47ad84061e8639a90dd24f60b523cac4eb09d2476a3aac68f1c991d36017801d0411013e02780748e771a4c45d8d028d7f0ca49cc46ab897a1aba33dd0f72172088c75b46598cb2418c85b85c72165196632c867b044641ac2e390f48cf739442e38eb48cb3400487846359f0218d232ac39703b5194e30586692255193624084568c83022c9ba40d381a63c9c785824f1e39133e3988362896b13148fc446b99221684653442187ce2a04531852114dd10161628caa87cf0f9c79e8a5a87cf14bc71943e5948e29342978a5487b73a741fe8ea2879f1a7c26843cb858648da1bec68721cd0c761d782f285db1a7431b42eb89be4012108c3b504210b9628f926885c70d74974429b871610fc8a7428d8a4a082a12ec2d504af0e2c97e42118a9a140a105c4d9072e15fc27b41eb875e15320e8d007246906c610082d483572c3c2c0857d1905065e34f80c682e738e48748c82825f1ccc398849b094603bc051412d8d3e11aa094c81d0e75048e34986030f81043e255819b1009034e06990ff04ae4282069c25d04a64262011c733030900460728d60801f1ef467b400781ba400a001cd05001e000c0038ecd1db23b5c32385ee801f000c0088ec1001e3e32008c0071d9a3b6432b829a800f0f3c75c812d001e12a42588ed126a23b640878ed48007000c0038ec11fae0f3c75c812d01a603140078df1042e08749368ebf044e3b1476b80fb01ee193c7688ebd1d9a048c33d40078006003c3204003879e3ae409680d3001e37c402d8ec9032e004476280fb1da2001c76082dd04463b5c0018ebe800f004476280071d92003c6f88cf71d7e00f409681ab079e3ae407d8ed1032e034c02d8bd327923b5c0f58ec30c9a399c986837c8023001c0078df1044e08940088ebf03c23b02008c12d018a003c6f88225042e3b02003cec90022001c760400d8bba39da003c00701023b0c76b8cf9272d001e16c83cf1d72065c09680d3018a003c6f8805b100a4b8c3d292df2596003400381291d8a3b2c1138ed71d7e37ec9c58ecd0c760bb2006c3cf1d72065c09680d3001e37c402d8023001a3b449a880fb1d7a3b146638db71d7640dc7d54129801e37c409680c1017e008c67a80071d8a3b1c17182eb1f9207846c64007801e001c6f8401185b20f3c75c8ec9032e04b4069800f1be2016c11182251d7e3b5c76280fb1da2000e094880525c64b1c3b093150006004470c806d04223b2c1fb863b1ac63b32094c12d01f63b441e78eb901a6003c6f880810016) (ReplayFast.packedGroup 6 0xa3648284090dd22234449888b111e207c3ac91bd051a4482387c20905a90a3636d853d11c2239c28f87470fc2166c2d388ef0b0a1cdc1468685039623042c086bf19ea234c4638d050d3a3ad2146c53d11c2239c3a387e100ce1cdc2fb86850966131421586b511ba0a9c156828d1ef21c3c4634ed99dc623ea76bc27504113b562a192469da713647334eb59d6a23e410588dc9d6b239c29288e09d5b1b5c47a4ea78b0e495274fc4a907b13a2e2a881409cbf1b5c2834e3d81421a7c1414d43815e01b2177c69505dd1d6e292875b0b02350a6fbc2bf20b1370e38291e29b771bdc38c4dab8d123bda6c5c6870d5d36162bb85528c0f18143034d438a4a430a59ec2271cd1251637386e912892a961938329154913062608ead230e4642330c6d50d961b4436b8661167a196a58ac0571b112a4e1938329152513062608e9f1d4d2a9e58a832b154d200e34d83bb0b26200a69ac3b11ec11c5633683b50a821c543988733256531962ca8508824304843574b918d8e1b242a091de91cb1a444724007a2da455c2588006938b4a747fe4007a2ae41ec8b19015000e3a4248dc9c512352bde57f85a715ed1d963ee8d0b0b1e1d925a8c0871cbd271677c816b02c63ba2276c5850b1a13b22aec97922d1097e3e4825e870b15741c24165a0f23ccc0b2905a914b0aac2f9439f8f1e1fac1cf480b8dba1b7c64447af8a7a1e662c685088e9f46dc283467f89ea2072337c71d0db211b627584e9006907261f081c900690c6e56b8ae515b224746a1424f8e0622349478d71049e19fa151c4971b890a0671e8eb484df3d0c2b242699d3a370c6c241e5811237da0ebc07f1149069e0d3831b1eed05f607d82e91a7d04e606184d4824311b422f867c823b160c2bf8aca81db19bc8b440eb9f0a16042bf8ae481d30cac5944047942a287c2928a16801f44347a38253226100167db80ed256a003c6ce9057020601fc92482d705a64e74161800522264bc49b88cf71e5e441486981d700be011c92b8138808f01041618065049a080488e836b0e9e1dbc6dd89c4800b0b4c161800f249200148bb9138800b0b4c16182d724923edc07692b5001e367482b804701d23cbc0b48005220a4f1c9b7404785a60b0c16b924901da4ad40078d9d20ae3edc10080470272030c0cf91fd20ee2264745400f81da4ad4807811d001e0214075817d2226492416b82d300a603a47c481e5049a09bc405910520ae1d2c74581210f32434c10b82a322c905f600780ed02274bc416b400f85ae3edc7978041023a403c08080ed256a003c12682d305864eac82b81690226444c06c817c8227047407692b5001e0b4c16193ab20ae4924126900f04ea09a4140910521a60d4c3cc9138801f3edc7978041023a403c08080ed0226444c00790d306a644e46c5878f24fe04640b49057033a1caa089c11d01da4ad4153811303c64dbc5c880c5019e073c3a383628e57365416941139e5e3edc08e80ed256a4414395816920ae4eac08982d28e57094c06c8fb70082403c080817d999e024a074c0ed00a603a4051411d9f6e403c83b80ed256a492416b82d3023a3cbc042805301d24bc405291131016038c82b81630e963a2c01d8b51024308943d79138823b062c080804102d6035c94f40eda56a3edc0b0872b05a641dc161811d201e03b4797813f0082035c5a8913881db1d2c076411d81da1cac95a874b023a05f2076c72b20ee05847db8e8b00760374076913916a204848074b51831a040494f40ed8e560b4c16182d7256a03b409fc17d030a162c94340ed81d203b4924926d05a60b0c36a86cb256a014c042872b06d21cc4399874502fe4a1c0d3834b019a0a9488e813f0406458c33b867107c2199209fc0531b12029c1d584511f4903b6139928c81d336ac06280ed01d2444c745924905a61b5c365813f044a434a405cf771d92032c2c48dcb22391e161d18e4c8e570b4c16182d70dae49240b08fb70396070c09c900f02021cac82b808702f23cbc02081190f0e01ac3b7876716fa3a2c3c280d5137e024c405824d22be2d448f1854696fb19e416b472b85ae1cac33c8e8a8e573edc08082d72492058401d81190f064aec0378b7d22721cac69a90d3279244125bec353222608943d7d26d21a5048692481210f5d2d460f28057041218b48b1480b87fe2d4402b91448f0b3cbc74580d51f6e01040b083ed0f0a4c14098817c8f0b3a2c7db900f02021e1208ecf151cdd011e16b83ed0402011c03a8e8a808f011c16982d70402492495a939d223a0dac16183ed03f6047427782031f6e00ec405915107e6451478d83c322b611740968d9d20ae27147db810302c6354c08c91610f061f9c3ea480b8076011c88e836b058626bc982837f027235048a2905722b606b483b8391020645840b187d5023201ac4054b5187f20ffc8a889af2289047608e8fb6938b04e40cf9076823b0fb403a8e8b0076271408f811d02c20404081900f1b3a415a4e2c24d07da01d4745803b0f0e1dbc5a89077138a3cbc06a809302c205a49d59056938b0fb403a89c51d152d463c3876f049a0fb403a8e8b1b763cbc4e2c273222608948b190d3138a45923ffd0af1489148e2918c650d322df2291c6970d2a2d42201c52324521ffc2014ed187061992360c6dd0d1e154a18bc7d110760c5c36091c2852b)) (q (ReplayFast.packedGroup 6 0x2ba264dc1c702fd273e38e84e30db11fde64d87f68693273c4574347868e0d2406842f985f20bf41a38d5e85cf0af417382d28ad716ec0d4856a95772aec2d38abc97eb15cc2bc8bf48e9f3d7c9898ae88997132c3a780d09ce70b1419e8eaf1f2914762d0851c81231a6404845f58b0a17ec2fa85b30995394e2928a5c9c9716042b98b009c8f15ec2bc8c429c633d6c2c08b08983b0cac178493b8f9e223449d8c1d147d136e44591bd111a4a3c72284db0e79307642b8c1d03ee27ea60ed3a314851d2675890fd1f622f4c89946198c323074565411d8e920474606496f839616443a386e300b217ec19784b31b4e0a9c0f8493d854e38c249dca3f0f9e224c49d869f093e290a49dca11147e1f3c44987590d1e24ec44591bd111a4a3c42b824d0616290c34786e31cca3fec9d18e450e7a3ff478986af0956075419c80e708be25bc720493b861624ec49e8f130e723994357828b01ce3a0a165c919059538c61978da6862f0ca419a92d70b3e04f418b88ae9c27068493781ce983b18642be8c1c9c170c9c7fa4df9984a167c2d38c269bdf02842cb81809ba30cd48de93012486166c6e893d2942328445224dd182761df26e6c163263936f609e85771db528465088ef31441369e3a393249b371f6445bc8b70e7936360e587472511358634789889a730cd437492649593072c71f8ac91a9d016602c93908f6b1ed46814d338afa3dfa696c057107934ae11a8e4490d30e2c4344d1f8dae4afa673c5070ce2139c2728cd1840207ec01a4c378cc20b4a611cc23186e119422f8f28986f450c2378f2c98473cbc8ad8467228908361068182982f1b4c36b8ed082b305643a692348e9f07342fd401980321d3a0f2c01903c92d4600c8b508cdf006433741c980320722236c01908d92b4600c8ece9593006469647ad80321eb23cac0190f291ee600c87b88c830064320495d803225723d0c0190f41184e00c86129533006496749b5803236324d9c0192761045e00c811686470064191496d8032486a4a8c0191bdd0b2e00c82ca929700649934945803236f249cc0191e3524a600c90969233006469949058032394a47cc019223923be00c90dc91cf006488b42c780320b1a470c0191de9237e00c8e7c91bb006449448d9803225b2469c01926d1232e00c93349183006470548b98032373242fc0191a55213e00c91da81a3006406844cb8032132a01ac019006920f600c91b6900700648dc45d1a51e218a146cc17051a174461b47e18dce14946e847498b0215fc56446bb8f221aba30cc5810af22b422f8cd830ad1023e39383970a261ae435d808f19a1177e34f929485df15fc1cb82ef0d721aec04781da8ba312f48c145139ac2391a12fc25f2745127e3ac868f0c321ac212fc25f10bd118e2238950887707cc65542bb864e3dfa146cc23127230ea11fc0191bf247bc11f846c841b407c0c241e98d3647e20e9c3a90f9906de37d83ea836b1c049ad88e4824f339c099401980320c2447388d9024e252c00c85a10ba1049e00c8543024d059e3018e72824f0064092c745019b1c64065c6cb05a503061b6839c80d30f3c15a40678d361de2032c74725d9018e33b87928033006446c40598b36353a00cc28d129600642b788e7120a14a43738beb111a225441d885103a6164c2ca858711ba2304477859d107a46d4935922d02ce118c68f40258d22274a00cc0cd0876074c146894b01960304034806700ca018c00c85f1004a370c0e785df0a3e10ac48288f91196239c46089450afa049c0da81b700b23fe4718900d201e402c10784a91b4d0166465806900ce016486791371f723e9c1aa8e1280b3232c473812511be22344a286db1172252c06585150a2648b496184a900ce018c02c82bb1cc2083c10681e885770db42548059007e38246d387610bfe1d2415d8884824f01a4033806500c641dc8398e4b20ea41947f6884f01c212a41b68127093d009621d80cd003217c40e9838b075e109448288f911ba1a5446586e90e0622342db885725f9006621d80cd0fc201a4033806500c600640128f391ef6082413a8d3905ee0b4c54c88d2819b0a3421d81d3076a40f44a580cd0196030415a8dc3039e0d8419785df0a3e499c48245df80d2018c9548435120a239c4778919096614a42ef46719cbe0b5232cc2d50dae478a2dbc2d50dae140a21dc1d30cb20a3428384e3087616dc33489b31db224122dbc6d30d9201a403385b70ce1196621d81d300d2019c1da84250a0619c436486d30b6f26d4332443b83a60a340338063060610ec3c981f30cb216dc1c5890511f2251443445b78196019c031850709c616dc4d990448cb3200c1da90e2887710ec3f0806900c6006401283591a9a366c21b83b51dae252c065806700c616ec32c443b818201a4031843908760ebc26948df928a1c020e9c28d0a920a340e988df129601a403189051182238447386e70afa1d6c1c5843509664cfc9164e138fc2033406087371ed60da26cdc0cd018210ac20f8e1326920ad46cd84d2939b0ca46d848df82c2237a47dc3510e6d237e146894b267e2414470851d11cd234e47d88df1195231e75682d48be3273433845339a024a82146c28d11960c0c92488cb051b0a343a387e1118e166c48288e70812169c44988ef0eb2161439b85f10d0a14ca463ce651209) (q (ReplayFast.packedGroup 6 0x1ec4918474f8e4e1d3c5858ad6a0c72a5c2c18b42a0b7416c2c185751535416e54a8577168d3e9e0188156917b215c9478991117a3ff2725ce4b18ea15dc5764c6d98da160457c4add8aee15d456e4e3d858a372c16349418e462504742843f241507ae93481eb1d4d04b671e893f1bfa04b40f189b323823c0a5cdc6e71f4d2aa65cd8aa90aea2ab282ccb190af22c7282bcb4f16b62d9488f8b3e9f833f042bc8581161940e60ff8018988f311c2bf857918bd3e9e29293ad1f4d13ee42b881f0c2e1af427d4db99e0e39826bfc2030d3e0b546dc86d51afd36e61018eff05aa239c36a82049b571b6c380888d0c0236e46d5474f8d161d3a18dc72306353e9e1019038997f3e9c65f8573194940e681c90c2a0a7318433883c111cd41466528577161141162bf8b489b273c1c6c98282979f15ec5e748f984063bfc81e82d1074e0ee447c503987161ee212dc60110ae22149d182b704b540de9e28434936b07ec4da47ad8f5a3bfc10187b9246e31841e088f8a0571a6c16a934b075623e246fc60d109e237a1e9c69b26960f4a49dc93b05a540a62719238a0470eec3d750218d0e262280fc0c717c14076346868b13f9406e4f6852913d140561dd92a8a01b370c77783ad1251401693693c91bb9400e16b8b151b85197632e827c988f311c2bd8c809fcb3f945884f4f980e144c5ed4f1f8d4645aa723ccc307aa30e20b3d11f02ce29426dbc5811c8d2b6e3468f4e95872b0c56d47b9929e1ee417686d5036124ee36b8f1e8b6716142d948cf8dfe24ea11fc8cf047d0bbe29782ee92bb1bac6db410981aa0422015c02b12b934a60728d2883bb1a1c0ee48df8c1a237a477c8ef0f5f3bbc3d74f619dde3d826b6c7471ad93cbe7778f2e8b6f16542db4b918cda2e426e5c5891b953c2e01892408e5f1cbc0c2460d8c1a3c2a405c6db1015155e2b88556a0031a3c9e1475d8de61d72747c6871d1d3ffe0ca92da915300ec454495d803e2572403c18f100d00460c780109feb1a549da4d29895234a200bc083002d1eb677f87ac8f733bfc3dc4323a1c20c8a0b3c6f102cd24a649482d695730cac5ad40e995720ca40744ab995720c9c54b4ff3a60604d27f6cfed06560c9c5624ff186522a3a7f6cb3506522a8a7f5c6011fd523be77788ee9fd713648388daa9fcf28942928a269fcb2b8c2898af087270e541c98a469d6f0fcc75b4fdf94a6160c4f94e998dae3a627ecc4cd1cf13f5e36a86cb0d4e19927e9c7cf093e224a610c1b118413f3e1db89929f933bbc7e3c659173a0b527e0cc810afa2bc27dfc1f3203a1872634cae70aee31a27dec5710afa2c0274cce991e3d3ee6558857717693ede560857717ed2e8e5d1857917752d5e5b9857916ad3e8e7f88fa29e3f3c7c47c4fab8a3e17ec2104bdf97be15c45f04fa7997e31f27d1d02b19013e4643d88af25ee1ac2023c0472031315e62b8b050aea2b8a62bc5770b06315a7c6cf7f0dce1ba450b4f47a0523d1c2c18c5e876f0edc7b9c83d1ee50c0633c83009f0f2c241958b729f0b3e14560832b16613e161938329153d3de65ab832b15d93dde8348a7a9ed729742c089ee9e6707fc7ad48a7875e339a3d7c65923c6081c79940998a7a16542db88f50f5e1d1c0e592a10d9e3c8439b8099114d3cb677b8f2984e64bca77dc3b50a093ad609b8cd3033e0d926d8c4df0b4e36c2329c2070ca539f633083e111f1397679685831e51391e2bf89e498ff162434f84a5013e027448c8322987f1a6c75a431b923a0c6c2c18b0b8aee30fa570cae10af216045854ae198fe15f45774ac38ae22b7248bcac3122e2b82574cae915e215fc5714ae98b02160c623431b8e4e2474574831a99330ca46de4c979cba034262dc9ef0b06293a0b2ce3702ca45744f289eb088e27ca5decf23192d051e4cf8ddd028e4ebc068423184620cdc77d903895772aec5de4baf8dca2eba235c46b0b3e3262621ce471cfa316a5decc4315d92b0e48b8aee95432b0c550832916652b0e195832715852e965de852f17490b360aa82cc8e1f00cc010870e834f069c1694f619b860b4c5cec3b7074a23e25cccb99173a15fc5d04bbf977e15e45d34b998af615e45cc4f5f91f20b4a595ca150b02277a557caaf174215f45554abb8b0215fc56f45b3838a16ca3abc6e324ce1d5c5958abb064e0cd45474b2b8e4a1afc19591f10eb62caa7adc2c105a9200e89288029e8f40a45864f3d9e7a2e642c18aaa9e7b16042bf8aa89c633d6c7188c7c975f1b9c3748bae9d9f3b3c13e4f3383fe20f2797c59518c216dc28184e7109d0aae15585f69737160c2bb8b9a9e5b2c042ba8ade9e5315dc62a4f278d3648f2790cd6d115a4a8278ec6870d262cfa1a0c0cf068245f278dc5851d952abe2c08aae9e33141400c8f118b1a153271cce391ffe15cc5b44f0b87563d8277cc94b25b93bde02981849deb0ddc82f4ee9a3ba367262ec6870d262dfa622cc4518ba15fc63f4c738d3a31ca568c69d15a13b6e98d80149db34c2c26a45b38b6617da76bcbdd0a522f82768d3c509393b3e7c4827e9d6b0eec95788889ca7394c5344ae18afe2b82622c5790af63112757ca7b0a5e2972756c46d0ad93a0e01980210411310e2c18c42992f325c6524e7d8afe31f2121c0330485357e75393d50ef90bf615e933a85cf0b9c17e4ae98aea) (ReplayFast.packedGroup 6 0x163439b86750cee23ac033862b0c3e17ac168836906ca1b5c365817d266e07b21eac6670d8e0f546c391631d220ff48a546c788f21d1c2c686670476216c39b46499942169c6584645875224ea23cc4790bcb2a042938a6e8bc30c0c4739235045111e62a685e506060b9c23c861b10d61784906461b9db246ba23cc54d08f21a1c3f186770c16186c26691b10d8e344c3228649024e43bc82e85cf205e0b7450f46c7899a46c48d245e58a9a3c7c8b486770cce3a342f291530c8e45aa333c04f05ad17961fb83f322be451c1dd84cc8bc30ddc77842e7809e4a2c16a86d70a09001e955886b099a123c69b400586121d144ae87450612001c00282e70e321bdc78f42e7800e0b9c1cac309256a1d149858d13039e2c3c1b487bd25c90b9e00383090e8a0b9c58783630d9a03dc0e7819d0efa37e48b742e786120b9c37b88c312ae08ec95a8745034e1ef47098d7706d22b3c60b81670db22ec451e42e78e8a0c2435186871b660b9c6138acd0afa30a47c88553256a2f32173c74506120b9c58783630d9a03dc1f4916f039e45640cf8515202d0b9e17383091fe6405c2f08b0f0d9a0e522f0cd77072b45bc1f482fd8a2a4562003c3090a7e36bc2f040058e8a0c240028cab0e32480c36486cb0d8e1c5c8f940058e8a0c2400386f71186255c11d80050bca2c3c1b180f71d42073c689819f02ce0bf45678c171e76371c2f68394800b0c2400386f71186255c11d87450bca2c3c1b186cd01ee3a840e78d13033e06740b382fd0efa2b3c60b8f3b1b8e45bc2f680050b4e3b0a2f2c309034e35dc3be8d571c6e45ba003c7450612001c587836301ee3a841f481cf00ee033c15a87ad0ce60f56748916307ee455a003c309256a0c241738ff30e8a35dc60a83e91c260da426482b30f5a01dc339800685cf0c2418882bd0df20d0c9c582e6872b001425d84bf1899096e36a838882cf1b541694125824a1d1c0b3851f0a62033618480cc82cf04940b38a45024a059c1ea830304b61a1c4fa8a6f14c6160436f83950e3e019c52a911f207e239223cc6a30cea46ba12dc25b14c50f56343812502ce152c6d7917500ce4ad43de80eb1b5a0e564fa8a1f1a3628ca12dc9f514de2a1c2c08ed282cf0c24065816706121d1c1ca8667183e28dc3438a39147e1bb412d439586121ef43a386a322d636d433989571e661c4c749821b256a132486d85e5252a18ac11190aa82cf0c2406583090f7a1f4c0b386670e8e4ad4343839513d2285c51386ef06520bc47c8439589b2073450d8b2b1ccd073626c86df0d0e1bd41ca8f6b13de346c51641678e8e1f4c18487bd0ce63ccc389821b256a132412481cd00ee08ec03386df0d0e36dc23c816713d2346c51341679b6e059c1ea44798dbe277c509847913ed059e19a81668fa70c243de87470fa61bdc333871912ae08ec343874714ae297437686011f223fd442b8a472746163c8fa81f713fd1f4e95a8a15144a297c3aec3350bad059e3ae8167046a24944f843d594460f54517416786520ae43ae8235062a059c3e9475d8eba28220b3c82110ca059a1cac6df0d0e18041ca8e671c3a160415c89e092af488416b4125824a0c0c1848a4514de417454084bf0d0e16849174125824a291409289570a8e45ac76c915f097e2a02092c547024930e611a8b5c984b16042b98b0684b7136412d8f90982b3a8474a836897631b5c36886d503da28a42b6916f0b3e30923aec6030eb92b666ab81ec904f209c56c4b0b876a19a432991e722161cd481c4827951a0c243a2882712bb147c0664827861237ec78f89f3061237ec2a1854114fe209c33680cb81960962413c29112ba1b7c7e087bd15124adc5368a1d14621bc4413495d990231bc6458c870b42257223cc4bb072211e2413c329104d2b6656c8a8d0a3e2bfe184812495b3100c54648eb8c5618a468f82d090b723ac33b48238f5a19da201c7450612100c06647178c5a22240278fd88807290c3de8309256a100c53f871706121d1420184bf10460da41b292e5034e06bc09c877d1c6e4582411c4bf1d2a001238bc4030a8d1c4e10182d688071d1418484030199178618487450e321bdc36492030b1a4afc6638736880714fc2018a6087ab12ec1ea440386121d14201871289930da466483648807132418487170a7e2ba441184030f7a1d1442d85e50bc208ec39b88eb8c560b5a42dc365065e28742eb8a888807318c64f8c391c8e12ec1c884029047185460a86730786452a38bc3090b1e1c5c34d8dcf0d4636d238bc745061219cc389c0cb0e2d132629f8a610612230c33388eb130a2a1418488c30cce14fc47583c315d21ef47f98745182a132456c8c150cce14fc1e185eb0bba178438991491d0e208c62884bb1855208e86185151046450442d864f0c3a088c8664ad9982a498443d8a6d1486294c26c84bb1a923e7a475c3091186199c542868f0b1e1b7c18488c30f7a1d1447585dd0bc2071411d91f505a61b5c15f8d951fda159c56c8aff17e22ec46de8c9295ff136456c85811f3e0e545214ad995a6310458248eb8612230c3de874506d20d94241823b23ea366416980c3057e4b921eac39107aa100a30dc1eb0c35236e475852b11b51ec6625857715b1186e3d8861a95af15ec2ba858315fd1ec677683bb0b261a6c63090a700a600647a880a301de)))) (q (q (ReplayFast.packedGroup 6 0x14c42a586db26960f4c1ed86851f1e02a451484a51e1230644fe4387843248d409286ff0a62069c383888d103e223c37184970716377c33a821908f21b6c36c90271f1e129480c90c3070e27a236ccddf0dfe08a432ec3bf2055129607487da892f049437f821926961cc4342928888f3182c1aa82ec87ab4b6402a849705463d4c6b580c50cb90d5634e81250dfe152c29887e306aa3534639827d00aa48d4799824b018a35fc05243558d3a08a4799923525b2015424b82a32506489c2cc80c31b82055c7564219834e04946ef86ff0cea182c2a585310fc60b3c316862b040e080c1aa80671b9e02ac2b7858504320d3c2f381c50dc61c04446883b07aa267c09d8b5f0db2192c1ed8a351476444451b43d58dfe14c4380888f204e152c36d834b07b628a43ed80e9070e30644f243878d7e0d6e19589f886971b6c3ed8a93144108661aa81251bbe18ac37f854b0a621f8c6e785850406019c10380ab034e0c0c10c85f30b361bfc298854b0dc61c0444591bd069609b40d485bc869744844ef4219824a1bfc29881a70a960c0c1aa8ddf0c561f8c6e7820300ce409c10380ab0e8e18b41ea8c2d06ce4a8c1a584690062483410c434b84da448c4f189e70722279210cc74706ce0cbc2c2856f0dfe14c42a58219022a0cfc35383871d6504561a580c502290d560928ddf040618b40d382cf0dfe19d42a585310fc60d543288e951bb634bc389435586aa04946ef8203040e18ac31681a7059e1bfc33a8f330a9614c43f186db06b611e41b387330e0e2234395831f048a031405184a507e6278c4fd8a3d19c628d2395c6ff0a6219d42a587e30e270fcc249c6ff0a621c1c44686db0c323c744298a930f8a2c9223cc1250dfe14c4197926687e711e41ed435b8406081c18181250dfe152c29887e3099a0d6c1b3812f0dc63b6451484d5018a367c6ed8ddd1d661a1c1c3861913c61afc51043879b4a089487283f321d50d6e266845d09660d4447d8f270ade124c37191e91c6e42147a48fe1245a07021aac1251bbe080c103862b0c5a069c16782290dfe19d43058f330a9614c43f1835b06b24bc46a683d506aa192c1ed8f1d25110d563378599070e12720d3c2d7024a1ef41aa81a70e8e0d8c93686ff0a9614c44bf41a7834e0d540928ddf1e661bfc2a585310f7a194410b897e8ca3031448041a786aa04946ef82070c5a1c4c95a86ff0cea182c2a585310f7a0da41b0874724da069c6ab86511cf60b4c13686cb01561994514812e8ca304e493784d486ab04946ef862b0c5a1c4c95a86ff0a9614c497883d50ca21d1c1aa81c50e563cc473d435586aa0d92328c65111d5240606781ce91d71bfc2a585311cf60d541b28733094a1b8c7c7901d27320cac264c32913f10d563de835509910cce266833311bd216e14c8ee690433b6432f48038d4e197a3e9c209056a00cc9858ee68ca303dc8ea81ce88f3192c1c143d58cee383475080670a9614c43f14281938a4e8a10cc9e3146e28e44fd8a3b06561b7c7954039807600e4001417d81ba06fa069c05705ad01a6092800508f21634034851f02fa142428f83030b1a1b1c10c827909220a0428f8279046e0f543c993c904f6034c50643d58e8e30ca13ccd8710d50866181858d0e8e19dc1dd86291b9e18843b88015069e49cc26885fa82fb147c23c866707aa08ec0be8219257e13949068e151d2108663339387259a3a42034c125000a11e42c68069001e09e410c867104521d1c2c686c7046e1cdc18180fd0a12141c2f584e509ce1c5c673884f0ca108a61818ce1045119462df86a108ba125432847178da61b24401465199aa19442f7867ba31a3adc8cd46519c4a34f40e081bc843309e4248828104320eb41e085e08c3f3ac47d8913284330c0c9c3858d0d8e1d1c11b8737091e1a8456a82190a03198416a421984323b342f7867a8503225c2c682810c5e3b6c6e7428180ae16343638747046e1cdc24786a115aa006c13a883d0a0617ac1b392a3004f34f401381bc84f316342808676820b163431585070d9e373a007c125000a11e42c680690d8e187c00784c101fb30bc906400f8b1a1b1c11b8d870e8e163439b800f075a0f0431785e0801f1634363886b09fa1d1c39b8303001e0b5491a86cb0cc208a49d48e990d4203f408282770f2504163be86a323360fdc8d540fd86b21e4a007c58d0d8e21ac27e87470e6e0c0c16780570e2e003c8e4827904ea09c40fd93cd003624e409a81050bee03f41b3885f2546197a082c63b10d6177469793ab21f237b41408651233640d48cf810520c1003e02b87470d421d343cf83e309324dec09a865f001e355c6e986a6801f21ac2ee8d2f275637b40074717859e1634363874706061f4c8e486fd18410a0643585dd21f20a0438b90f1044a44c23e9c30300ae21ac27e82090dfa483a3bece51004e3812007c86b06b2177487c82810e2e40c400791910a2a2d9a140cea90502390c2aa8c948e2f0fdc48046c7809e4a2c338461f80d219dc23c858d0a0307b428086cf0a0d14062c687470e6e18ac33841ed875a0f0431685e080d311e42c687470cce08ec39b83d503da48349c384e50a0217ac1b4836501f60a5c03441ed8cce08ec0be874703da4aac2f5836906ca03ec14b82e9056907b6333823b02fa12448b48f350bd6009c83d417d8e8e) (ReplayFast.packedGroup 6 0x30da0b3c00f06aa07bc39880a90e5a0804101869f279a07ec00d883d0c2603ec0b3834b0cee3ce20b3c00f06aa07bc34f873101521cb41008203279a07ec00d883d0c2603ec1e3837702ce15341ca8f3a83df02a40f792d1258107be10081fb040605941a586770f7a4ad416981ef0cc209fc04289ae85db4e1c76c82ec86ab02a41aa873506d31c1428341cf839e02fc6734355801e07ec05483550e8e1634960836906c6250c36792b91aba493c95f8ecf0bd6126a1aac00f03f602a40b282a286971d146dd41658a9a1d1411083630ca2068445c827f256a493a007c1fb015209d4158800f046e4b040b287bd05a6085c36586d51dea1982176c65b05a5059605488c302c90ace85785e482cb1534954816485471c1428241658b6a38dc8b6400f84ea080c05486770e8a1bdc38c800f09fe0b4c3689294801f4bc405482750566080c33b87450dee1c6429f84d5093a147c3108ddf0b6a1ef495a816506a6308c151800f104d05961698ec90b6a12740b242e9919e2912151cb951796232460885a7181d00964fa89e509760092149d0cf07ee434a13ccdf922cd092e18480ca84430c243a2836884330c247b28258839b2f4c99983668383070484d8e59044a427a0e0d0c7167a4242092c1251cd1069e4c0897312b224ac488890d12f5049687283fd21dd03c64bc8e78819b44ec80982dd21ad02a607880a9230a0334333804f071a01dc181830905aa3d6c33080f30a96086c89990b5044243ca078c0cd1e0e02a48c28667009e4a2c03b830905aa48d47ad934b018a030c07880f30a9619dc125869d1b2a3e5a066c0a9024a461406683111eb61d240548125019a32ac18891850fc619dc0e08229104e069c0e6806715d2409c91a826c839b3f0491a8fed1f1a19dc34290270cba4d2a0d3c125019a32ac33b86750c163d6c05491850fc6073416a92350d96069a0e6c0a9104e4614383889504f2290a0e0c2d7019b02a48c2812503e603346f1882713e6290c5368a610b021b9c3f0875519ea2a141018a0a819b070409280a9230a1f8c06686770406019c413902715d246143839019111a207c82b832b13e503360e08747024a03320e0c0a9230a04947e082190f7a0a441498203038207341c5882713e629b43ad8a608527049410c829103e602a45468a4314c22a14371875485230c2490142198152086433b82031f8246143de81c1104e1c1c44a827994da29844168a7e84db3fb480c4219824a2bfa0e0cad318562cfc78e8b97187a0cac37a8f7e824b02a428f84030a95047664e83c8822b0ca46d840fb99ee49b41b140a981523c1c09286ff0a62152c027807500ee48d47ad801d018a030c07880f30496055c136827b1e12277207cc3e9255502ae1e284cd06ee21aa054c0fb024a1bfc298854b01523ac43f180ab062242d416b80f900ce0b5491a86d50c661cd41e9822706b244ca07cc0ab024a1bfc2a58531015203ec799831101f20b5c1aa9235023a124a07cd10b043643f2055c0fb1e66049437f85310a9602a43f18207040603e4313862f0f7a07040338811078a02ac913919d06ee3d2c08a91a310d6119451a41159b9e1d1c7068c2d0bce0da41b38469059e224408a41c18dc61bfc298854b0e02223c0e0811d0c323c749338741069507069e48245052644a208ec61b04f103e607d8203040e049437f85310a9602a43f186e3043216fc033902701563d2c07c811d27323f8c0ba89e281f3462c75892ab07fa28a48d1919d08ce134407c8fe30382421a10cc12501f61ef437182030dfe14c42a580a91d621c0444781cd0c323c741a5900521e6089467641cda3163ac495583fd23461334306920c81f70a8c05481250dfe152c29887e301f60c4446781cd07861de42478278839b02a409286ff0a62152c07d8311119e42d4758918b07fa0a4411389d281f70a8c3a381250dfe152c29887e301f6015c1e183c92392327207dc1250dfe14c42a580a91d621f8c8c581cd057e1ef4467900525560ff487991a3241a1c3c17480fb1f41073609286ff0a9614c4054918b05461d1c3f18219119e4aac9068033004208248e483930399086618182188547049437f85310a9602a41518311119e1b8c1768701111a207c1c58f5d1c6229748618a68854702a409286ff0a9614c43f183d5057e0a8c02b83c91a320ddc3de88cf200a1bf4410886a8547049437f85310a9602a4758918b04320c0c15188ce87ab049437f80a90a62152c1ea87bd00ae0bb446743d5824a1bfc05485310a96086418188cf05da0f241e18dcb070f16d471b91ac85db3ac48c582a387fa186c8d142198152086409241cd943629740e68a6884331bfc298854b22d1069e176869d07aa373a054c219246a049437f8531034e0c0c3718701111e377c2a587e3070e019c3a382190cea182c79986db0546409c12480a9071618a439b856f0b0a1d5c3ed40a9a04e1bfc29886e30e02224c3ac888d0a964d2c39a83d306b202a478484790e4e047479e906305e2239469c8ab688f31bfc298854b1e12277435f89f887a71d1c2fd8e0d185a375c1b342a385da1a746e792d90b0a22ec24888a505450e1e0d38387069e04946ef86ff0cea086423c8f330ca209146ee83590a9614c436d84930e0e2234447881f07a60e2c36c90271f1e23fc2528f09218628021e9c6ff1d2a)) (q (ReplayFast.packedGroup 6 0x2a481e8979020903c600280ef013631946b680f081df0014632809b1ada25e4054816101de1cc49a58203059e053c7d28a2907b605920a7c6750fc60fcc08240ef800a319404d8d6d12f21f8c0548d4b01520014632809b1ada25e43f180ef029e437c082414f81de0014632809b1ada25e40548735269604961018105946a291451e854f13f503be0548675000a319404d8d6d12f21f8c1ed864f024a03bc39b862b04f23f0c75540ef98ca25e433a83db0c961f8c39a934b059e0e0a04dc0a9000a319404d81cb0b222b2418185310fc6019c61684d101de06046a78591039616f40a783d2813702a404d810482cb291451b8a3d0a3a28e2082c005099a1a6c2cb81b51eda40f481d89290c46031c0b387050711026e0028c6512f21f8c266859701521a6c39b835d0136008a054c677000a3194082874712f2079c07d816512f2284446780a91bfa031a0f3c00518ca04143a389790cee1cc439981b525560ba4181855c836b133451484a30137026c26a41678272133401884511c4e49647724105800a319429887e302ce47640828d6d092a4a82082c167000a31942988e190cee06d407d8a11020a0c420dac1b5020b19dc00281671c32319429887e30b2e47d474181050f7a28420dac00518ca14c433b8ea10c3d059e00281671ada068626880ef2541059e0028c650a62133433b80fb0152233c0b2c30322d102a6266828c804b16542cb83c2800b02a40028309004a0b9c78886c6804f07343288216804b00141848303004a009c0b281ff05d101a61958988804f02a4002802500660c240b281ff03ce078433b823703422b542c980270a061b2482f915510d6123c3bc8d4d039e44a2013c0a9004a05940ff81a115aa164c00283090cee08dc0fd83030582147c27e82b1241e1a14242849900d21b84380888d10ae3efc37e854d0cee078c0f0801f02ce009c1a785dd1a5e3a5c6f68f8513123ee419a8fb683430014184802502ca07fc33b80330152068428481050b1a073a0d0c00502ca0c2401281ff0cee07ec0d04165800a0094019801f0bc1041690692aa804b00141848303004a0ba4054800504520414012816500ae20f40f68309077618bc11b82b111ea073c26691a3146a12f451e4165800a0c241818164804b02a4002810503da08a418482b3046e009402b883d036a23d428181cf0e66164c6658006836b0acc082802500ae001410480a9059e07b4184823706060ac434f8c210dfa02a401280050452041402b883d09fe07b418482b3046e0ac434282cf04121a7c61086e10a3e01a4380888d10ae3efc18193cd078e0ddc2a687471a0209c44d98275036a40147658e5d1efe27bc1948a2c836b147c32f8d13037a389401385dd1a5e357c72e8f7f036a05d456f40258152001408281ed0452253c93b8025044645544358231006a23d41de84cc846300940548005020a07b4111915510d649dc1d488f50999088e0548005020a07b4181822300420b549068660844702a40028229129e04140f68303006a0ddc280402581520014181810503da0c2411b82290a3e153427f82b10e8e0b5491a8e9904620154176821b0f260a9c1ac877d004a088c6ca8ec9185a16ca176cdc70cc108c611482d51d3248d4181894f24ee0c2449c89af1332198410d8793054e0d6497a877d004a088e48d822304610ace08280a9000a0eb41e082290bc218bc41e83bb03da0c2411b82b111ea073c266827923450ac600283090152153427f8dce83db0c240f68676854712cc4e94165a46a2842082c10524ee0414002830901520a8c3384105800a08a418480a91d4e0414158801d00420acc28282f30a1213b426681cf01f60592159c105000a0c2405482290562081c10081a181520014184854d0b1a0c0c07e85070e2e0684002830301520c242a6858d01fa141c38b86a30cf501a60348826856320f478c42a39e221412082c00504520c240548677040e041441e854d0a0900163338004852734ec17b4279897e12ec52641a1947e290439d89fa800b001416b400f85263982002c00f0152001402b87bd00f606840078b15000b02a4002858d06d101ee670807a83df29bc2d38a78834f0a5c6ba4005800a0b5a07dd18b1d620ff48d140f98b6a0f6c13c400581f202a400280fb001e19d4151805722aa07bc61f83ad099a3d7c435904719c2069a0f7c1cf01d903ee05480f90696073c00780fb00ae07bc31683ad07760bb47af904719c2483443581a683df0d2c8ba41cf85661ffa0d0c3ad1ebd059e33b820907c600cc42d87d281f702a407c82a2801f003c16b40f98a9a001637f80a9000a209a007c0a901f2003c1018673046e4b0413a84cf10fe3ce207cc00f0402080c054867301f60a4407c9155034221ac266869f02cd06863ff86a3235d03e614880f882cf164c1d489831ebd03e69548165056603e20b2c7ff1bf216d48d640fb81961532007c0a9001e28a40b2820103f6022c7af803106f220f495f853f0e8e208c11b92c10c2609d426780fb25220a944014165801e059c05481fb0402022c7af8379107a07bc2a681650442133c0d08735039d07be95487cd08ad059e15881fb14521ef41698bd31fad003e007820103f6080c054835503de1cb4398869f099e006c9e683c7107a184c1bb80fb02ce0e341a586771aae197a1c6c53f0cee) (q (ReplayFast.packedGroup 6 0x4062077c2d503da001436b82c11f9e2e7437186710a0a1ccc2b7851f01de053c1748f8506aa1c04136888c829f15bc7bf40ef8d0a18840778f770dc603bc3808a2d177a223473a8e291076053c9b641ed85aa0b0c36b800504f20ac4104834f204e07b478d843f13120ba455082371fd90ac636a82c30582001446e86370e6a397a12ac2b10dc609547c787470d423dba158c31b0dc609565a5898901d23e143818255111a13ec1cb8a48805b0ac40168b13160e2ad457e8ae50dba0cd48e7402d805a1b741ad8bb31b622ee21adcdbd14f100b60168bc51962192435b8335027a1f5a1aac35b13c10d3e48b81dd15d10cce34d83330c65088e1118a0c869712e453c41cf86460e8c0e743339cda19d2130c2ad04c10c86349821685cf1eec88a42318af615e45a14047975e108438088930eb2011c1938a05141608c43558b168463011c193823114110836173820d064208c4599854f17b10c8659a854f17b508361a58c0083c316540f08321041a0ccc061925919350cce053939306650d2e1188c0280a7014c794433380a61962190c74d129d0c5e5ff8cb51805026604c800485db0bb45f241e191de16540f042bb85762d6a176cbe704622e1a09fd019027e3dfa174caa7064e3fc2173cb8d0d562e12159c20f17f10ac61588b070aea2b92158c5830aee316214ac7011116223436d808f1fd62f6a149cbdd011e2f42146c669125909e632986691cf9011e36d8853111a1024023427188321992136c6e90d7e382c4ee425b9e9e2f9a11bcd310ba230d2118c4091f5e30d210dc21b19aa262a0a7c295029e2e3a111ca050a52280210bc2ad1ae103ce21980f3087108268138f8f08420822108c65106cd07b618d8baf042207b49db4211a04e08265d7870111261d64430826d27322a8461a8b3b13ed07b634982bb1fcd079e7de905083c307fc1038019107a08420e7c69f19c237741918153047a238472641cd8d0e38b200fc01f014503ee36f80fb1b2106d6574891d111a223c3a741a185260c82054c6b9015106166c586b3172506063578167896622f209ac1350b0215dc5a94165a06e126a0a7cbb526ca2eb20a6ced70a4a14bc5f6413f8dca1ba45d241398a26288a09aca970ae62a6a092c57917fd047e2bf8be0823b27d42be8a80820b2e7428240fd8ae6160457a40fb991a30e45f440f9988a311c4a08f0081eb1b5c12d40f381ea134a078cc2518f615dc57940ef8d2e1a5454a8b27162e2d2418b8b4681db2fcc6518b6681a71b7436f8a5c815715f462940a98dba3cfa04dc8bf0b0215cc4f54075980e0c9c5bd40658b76159a031caef06562d6202bc32b064e278202ac2d704023d7a027c32719fe493201ecaa5137a2b1a016cb131962302464c8bc48057403c89c82dd21a5009698d8da6804722441a08158803704043bd40078f42414a002c007000a013c03a80771e0e48d400e81c701e6008c09f8366800f0014003801b061200942cb802b0a8e072c03291f70f7a4ad4990817e80573bbc3228dc2804b001400d8309004a01942c881cb05ae3cb49504025800a006c18480070a8e370c06584fd0e1216543a2830905a61b4439b8dc301a63bbc4d786d5201a0b5c06590030ce609d456c83628037001c002801b0a9a072c71f859100ca47dc2a58dc3249206140bf80d326be46cc32292f48037001c002854b0036408c00280070a96006c2a681cb25d216540bf92a10e8e0c0c33b82372366126424a85ed01fa17dc260855f119e3ae461d401b800a001c2a5854d25421d1c0e585950452006c3d787ad20a6081c45680a70c5e17dc06186210b79006e00280070a9616542a681cb25421d1c11483030cee08dc8d9801b00aa2b5497a81cd00c63404826401b8b2a19647538ce71dee113c15580a6800f2bfc002809b0036165c0038ac9004a0eac7b68928804b001404d801b000e00ac56481cf0fc6009402b83c9005a00c41bd803d0c2603b201ec09b004a015c002801b000e00ac1e4837906ee0dec56481cf007a0ba443581390b7646b48ee8e3680573bbc32240078036026c002800703961d1c9748f20800f00941148303000a006c2cb803d0136073c3f1802b000e352c46f835d02fe05341c34007839e015c08e800705d100ae2cb92e906ba47d2003ceb11fc600ec3f180570b2e058427783a90a06047c48286c90da6139c3c381e120be04d43d4915520663aec003835d210d009600285b70a62026c01e802b06221d2200dc0050136006c797803d004a015c29887e30c5e46cc0558124804b001404d801b1e5e0c4401e910f0a621d2200dc0250786006c56a85b71a5a140a01ec03d013619dc31682d6807b026c11486770c5a197404d86770c52001479785310fc646cc01e91010a6204145228a37173628e201ec005060619dc797809b244e04d431485310fc646cc266862d02c209e4755902f21623f6c01e810102321e1c3d48ebb044e368c841409b8f7a02a404d800518ca14c43f180ef0c6a080c0788067018e2842078c0050152026c31a820318ca14c407780f11ada0412078c1a1099903be00280fb25560fa4906892d221600c4306844f25420cca04dc7bd000a319404d8d6d12f202a4077903d00f624a40a7873101e23e947268a2901f1053e0028c65013635b44bc87e30152352c078c0f1000a319404d8d6d01de) (ReplayFast.packedGroup 6 0x1f1450542ef8a7a0c72113c6e3044d0bb63e786e305da0bbc26d8aa285df46844f942ed8dc60bb417791a11de62aca177cef3151d0bb65628fdd152105be07391ec815302a42b88577153902a65b4857d1535008e00381f301521c9430a816f00461b8c8e8860118be413c62840a98c2a001c0f980230d1e02a400381f31cae3d1a0b7c00703e6008c37187cf02de2254300885114fe04146fa85a114d90b2e2d08af48047008c00381f30d1e1b8c8e8860114a5008e01186e9000a1a5400381f30db605bc3818601111a215c30e838b072e0b2c05482ed03f60804530853d24d23dcc4dd8ce1138e248408a896885db00147f682bf0682224407d8d4505d32ae457842cb95d2351462b4023800a1a5400381f3059602a401181fb04021a5437187cf02de2234300885712a618747b98397174d008e35082e923f60afc01142cb800e07cc79e8aa90a7a4aa4160c6e310d10ac615f8890852b1a444c44293a0c615fc2c08a9484fb2b5c561427b8b0e40a2138c57115b9095610187b8849f1d1c2d941d389ca074a124cb910e29089e346824e8393021c0e441598d0e4a22090c68f12cd02fe05f8ef881f7056495340919f4e1152013c2ad0121001e002831101f6001c02386ff0f9e22344498857251e1d644c280271f9248d4165825513224e8c1c58121084215247229067045e0a9c11386af04f612cc3a58eb3087a191c21a41218f9e223442b89910c02261444591bd11261d64430928f0dc609244c48e450e7a04841868b8518622f6212ac0fb004e0b2c0028fc902c21b8c37f842114c2144c0dacc5f0a3a3142013c04701f61f3c44688571126001c0da92350526009c4c8849f07161cd43384027808e26140da87cf11261d6444680070db63d1c12a8989004e0a520a1c10513e620ec3608c0317f61e345f8410594fe14a45364027800a0c4416a82d70dae1b2c36a82c1045204145ce86710e6a1ccc96c80270fba09c4153814314560ca4586427184fa1e4c17a8270852b06d4188800511ae1f3c449886105aa2e747538a1d1cca33e42354105820a0b52149c9850f9e222c8de88930eb2223494788570dc63e3c4c482930c02264439e8e4502420c3451142939f1e1f3c44686ff0db609541498fb30d82300c1778be685271b8c12d86bf1fc906d600292350562011c4c287cf111646f44498759111a4a3c42b86e3065a06d4176860113221cf47328e4502420c340a791f1052a0a4a196c7470f9e223494786e30b0a0bb430092891cca19f40e2859b087e17c2176cae9232a3f94360825a856f1aec7fe40fb8622011c52780fb000a0bb47e482b685db03ec3e7889510a2222c8de88930eb2001c126804718860adc0b092351d5e26144c482ed0d5634e45dd42ed8dc62ffc4b28963065a050c2d185d305520abc3e3932a856f48d43e7888b237a011c34882b708c22ac45848ec715f10ade0238a2c81f703ec00282cb05620ada165c747008e072c4c29288856f011c3e7888d0db62aec56f923517ae26142a940fb8d221d1c07d8691008e48d415b8ab11de62b0215bc461145902a60548f7e84cf15fc1cb8e810a25001e188800504ce01ec7e3800684cf01ec15b82cb069a0d6c52387cf111a215c1a686a50d2e07dc3e182ed0e4e11c4156826685db1f3c446834d0d2e224c3ac8e0b05da48d45f0435b8f9e223442b86a5072e001c1ad857914990d6e0b087cf111a382c91a8bd50a3a2f421aac6ff07c90d364ff86ff1f521b8c28989fc85970adc16580471d5e310c1a68b4b13120c9c91a8bd6869b0adc023869913120c9c2a7923517fd0bb61568142856f0adc17643338e824e42176c7c5059627fc4fe86e32312144a165c047140d0ade00282b18a7a231a13cc087011615a2003c6ff246a001a136c951139d09567a38ae30aa62f6a0dac6db0e0606d47bf4249988e0774622420da5d63e549cb820c84831a1c83341a1858a0cf497586630341083675282f6841742547b34209867a493a0f6c1dd1541053e5238525149104e61da8669221503e62e086ae81df160c23b40ed884a1512023c02d0f7200b477f80ec805b48d4016403d84820b2a016c31100f600b4002827905a900b6188803d11de1bfc7c08333005a409c09c402d81de00f447786370e621cd416a80470dae1c1c446888b0fa24a3c8de80f90e4e409c0e5802d02fe15fc09d87c5162e4c745934047a04e1b8c94481cb0e02224c3ac90270dfe011c10640ef862203ba09ccd8d0dc60c849dc40fb83964a22077c07b01db00141dc83a711cd00b63718217005a2c62075d027203100f61889235007903a6852834d063d00f603d86ff000e001482a8f81066500b677982ec800f03a400380ef05aa28cc15b86d7007a202c29180eb113e209439487d920ba00b45318a1f066a4c7497c8a870276166c52a80fb0842082c07640fb8b0a159a077c00701d20b5416086d7000a3f3c291803d01de1b7454340efa012221c519802d1ba2287a003c0e9000e03ac82e803d05aa0b04002827920de209c12486a301f628cc441886701de0cd445540ef96460df45e440e985aa07b40778b4b0da2053c3e788930eb222343e188571696095407493b71fce07dc35282ad064e13d435a826708de291a074cb4b0dc603a42b790ed1f1d03a680c80e91dba04e419483270f95053e7c28abb1ca6))))) (q (q (q (ReplayFast.packedGroup 6 0xc141ddcc490f7a00641ca8c4287733f4c7d143ab991215e465d439397d215e4602438f96ba15e45bc411f871e047c5ea438f8af22f3a1adce2314b5084e5fa8bde83832dd42bc8b5883572ddc2bc8b5a829b2ca42bc8b2e81db03b40e08e31004606ac7f7871d1f1e15bc7e085df029a08161ad839283833e3c34d856f038206ac7f7871d252907062b780ed155e081419a8abf03823fbc9d992970b363d54109802105db213c0234213842615bc7f78f8f01da2abc1028335157e1a6c0e092970b363d544d393b312a218dc1ca812f909e114409742139fde3e3c0768aaf040a0cd455f832f0dde0eac1df832306420532102c0ed155e1bbc39e81c181da2abc1c788b081db0ee40d583bd077206ac39180ed1c620c440f986e323a218047e040ed8df60ee40d58f8f1fde15bc34d8f6d20aa182c1dd82a7055a05341028e3d0cde0bb40fe8213244603b44bc8d9303810ef657081dd1f810eee39190668773440c1dc8e31077619ac00243bb9fde1c747c7856f0776177c0a643bb8e762b821dcc56f1fde1c747c7869b25290ece0878cd8875b19b400243a98dda41221d3c0dd19d50bf68b782fd202d0e8e2b08452873f15442da433d8aaa3ffa106c33d060608321ccc69316750e56101804687271a5c59d438f911e10221c6c3f7007300e403643899dbe0b747874387866a28ca1c1c061010612b49714133803a04ca1bdc54300090da60d98b0e86cf021404584a086c32ea42bc8bc086bb0a34002435b921e32d21aac39712e108c626c86eb0af216842908ebf0462409445788b1116a207c41588511a42146c2e6804908920f5c1cf43518dbe3ed21a6c3b50f5d0d26506823514650d1632383e88687129c22f889c862f4aec3f9851509623df42034267833e099a032c58b00c90bee86784b121ad0bde1018d648597167c16541e38cda440a04ec34506c2078c1a1809c85db1a7430781fd0c6d0b8e783849c858b1c742c485de85831bac66f41858e02224c3ac818485771bac770429b8d264e6c59d42838b4209fe2e592c51d09048e0f98122841b083437d8e7284fb32342bc8cc083eb0ebc6fe914f096607d2139c97105363a3a04ec09d01a105360a68b550b022a72104c74d1af621fc9c582fb019e04ca0f1c27f0506078c104427185ee133c1b08e3b02f209fa133cd3b00c9096e36e868f039d08c61a48ebe839f1bc40e741f5887e3c920f0c4b31eb1073e2d08932836b08c48228b5481572b5c0554181858a0baa02bc057099227720a6c579194d02ae13e82710155030670b80c0811f1a3c0c04019804607d4003808f00321d1c2c892a11a0209cc01240a7839616443a3871d1a023c5200cc1f5000e023c10081fb03e6008c0538eef0b2a0b0400c40a78dfe10840fa800703e61c1c44688572746207c011816114c2099c0da408f83ea001c0118615011e164405386a11285029e2c881cb1dee1d1c95080a700a60bb2047c07b0dfe07d401180c7011e147c0a6926903c1053601180c70dfe18545a583551f52053437181cf064e311c7bf408f8046031c37f81f50c2a2d2c03d800703e63e0c38386b90c02223442b861d0716023c75381e0811f1c1c4468023018e18545a58c4704b63dfc15d8e0b011e2d3a0fac6ff004607d41968005062e10841968005062e0b8a196c0a10e8e47240e5872e862f165c77788a685c71a7c2cb80050a920b8c71087e30e6e4ba41af835d127e4f244bf42e38d3e165c6f2916905c61cda0fac023000a07d410bc4c51bb2166c73241f5804600140fa851f07ce0ebc63241f58c2a39fc01187cf111a215c00281f51f921b8c0f993a3042e282a0fac6151cfe008c06387cf111a215c0b082bb03ea1cfc1968e0b062e14745f8432d8af229fa0fac00507da11743e78023111a222c4498759237a4a3c0b0832d03ea2ddc28e8b6483eb3b741cc838f0dc636ac833926720861a0c94b84dd055e0aa40cd86af03ea12ac46292b0865b15e42b9832d16ed0aee371834d0e7e14b45d38c8117ce38a42e082ba869b2c6469c8b2885eb302c1938b7e82cf1cf42e78167115d0bb6938906c839f1f3c4498759111a4a3c3718fc482b7224c3ac86aa82870ebc0ad402380461f3c44982ed0d3e127c0a1415b8e8e472c4c9414385da1f3c011800513e6056c0a182bf039e0ebc0a98ca914ee0bac536415399c2001434f815305e9073e0e7883914fd073e67080050d3e3a6c0a9878518fe0ecc0e783512569054e67082bf000a131c48c8153192d08f611e80d08287008c17689f302b628743e7889510a22234371834d1952050c72d434d8f9e222c1a68a31065237421a6cfc10f9e22343608a3082b7001434f87cf111a163c3a391c9239647ec4a1815b1ec60d3409e8a30869b2fec63c85810d810bd63c28c7e85db1f3c44591bd111a1b8c011845d0dba185473f82ed000a0fb43e282f5069a136c1ad8d850bf22cba1adce650f9e224c3ac86af09561b8c44591bd0e7a066c833828b01ce223494786831ff61b7419690010afa057c2a989270f010d363e7888d10ae0bd49d186010f8a001417686151cfe222c8de88930eb24a3c37186dd069a36142d48e6520ce136c75e86af0b56039c49381d51c810d3601185bf07da185473f845d065b1b8c7fd87cf11261d64446928f1cca419c357900101ce12ac3f38cd885eb) (ReplayFast.packedGroup 6 0x55e0c4815686030a640ab90c080a30de402884231c010a767cd81891a12434c06e87e5219a4e1c8f090cf0aa20fe4760424383123e6c0818ff90486398406e88a90fca1e74866814104a715448f042439ff23e6c0819263219a33a43c192bb06622e24867415781c606e2057c5bf01163e6c0cb8041048641942f5819d16a20a1418080af033606648658ff9053a230408690bd2182094c18a809302c2055c1a38130862b43543b792df1d12225c8664301a1aa01f4045830101b2430408b90da8603142c258806125c6211c96f85511d124784866424380fa12c40308f9b032e063c06b816b19d606ec14287a915324b2c0d28ff90a2a494a119cf9b008201f425880610b7e040c0ca8169049e43542f5906501ae226c6cb8ceb0f4e093414292bd02821dfc2a8830b0466114c12190bc849f3e6c08184b10a163ffc2a891e1219a062e744917f19d1048e28a8122818303041bb81f92419061e7cd81ad034606a47fc90652096058c59b40c18b7e434c7cd90cd0182062c0c382df1cc2382407087670f56093c25590d70bba06a4832904b02c606ea127d0d31cc238243b4881b0b7e049c868889d08ba093c90f42df832e0b7a0c5c0c1219a16fc86981970316177486b84ab06020b7c73043019c12049c3b490d11036227422e8f428317030486685bf21a64194180841b1452062c7fc8d3b0355062e86690d321a2117c253808301ca16fc7cd819700ba062c1e88f0f010a1d940b0823519d50c06730812721a20a7e514827d88324362139c41b1a45049e7048d8f068503067cd80c11ff2040486690d321aa049c138ce611c121d8c93f8ce4824f433486990d507f63e6c27a8a370217107486c40c184e2067c085819f219a434c2df8d691cc238240608769087a206c1a190d1278a192c321812684e3433486990d507f63e6c27a80490be606b4138859102fe16f42a885610f224342138d065219a43547cd84f51f3634ec4f38163209500fe01f875084cf498c730425f99ba1e220b9c45d090e05cc2614247a17a0424860401383162cdc28780130f4908ee93190cc846f26fc06a8d54846b0a14068412b9cc226fc79c8f7b25e23c3a009c7f325760f64009812a83f3103c86c417d831e20643d5817c818338243b4881b068607e2022ce9d008a11bc06042138b92170c832920521ad07e651490d083c3382422f836f21121d8a0e3ce350a6d04de0cf9249026d07066a08ff88357065c6a38efd219a412c7cd816326ba435c03b83ed085a106c86982fb01ca171c0d581b58e963c3a03bc19700ed06ae2378fe91a1d065e98590da83073b048254173894e43420a2c3ff07f2433486c8145219d010e43b8043049a094c845829f217905267cd816b0371049682581239a763fe208fc6dd0d1e221a076c60101423d64259827280cb4154002402d805a1f14032402d805a312400280ed00ca047c54590550756053413e411f80ca0e6443d928f06fa09f2016c0ed00ca00b400283091bf6311408f866d188e08641568122823f0c240028dfb188a01943908c43060a17fc6818b9910aa0ae437987531c460d6c2bf84d9189900b6184830501da15bc016871d252a1a6c03280051bf6047c0d58bbf032e0ab40fb87b4823f15bc016871d252a1a6c032814d17460ae42b7802d0e3a4a5434d81b481db00b438e80ed00ca09342b781c1252a047c063869b02e604940028309060a37ec0a48cb510aa20dc61a8182823f4adc08f41c180ca093407680c7072506d60768065049a031c09281ab046a1d140da832f06ca0d8c0e382471a7e441a0dac7230e4e0c543e087d90d7222da0d5ccb90af2321a0cbccbd0af2322a0c1cbe50af230020b9c0ed00ca09340638be70af2300a0a4cb870af22e32016c065049a15bc0a483110306065c0b98019005a32fa0cbc309252a1b4416841839e020194076869b032e3e8c65f8213029b0ab40fb825e82933c0403280ed03e6052434d81971f4632fc10982ad04bd05260028f0100ca03b43918149197e053484e8172829b1d143368cd6829315bc04e81730e8a0c2494a8301047502763de801880cb06d40d5814d1afe1a7c0328173077232fa032c56f01da05340da81c1060607840c193b30d3e01946f7809d0292252a032c5590e3a070c1ab835f04ce09c403241838142158c0c141e18ade4ecc0e080ed03c21b2436b84eb062206d40a680ed229e1c744da41e18aca481c2dd41c1838206d40a68d7f035605cc00c8cbe838306ac39381c100320d8437781e107260cd40fc813b1b364c720fcc56f01da06d40a680a10305070607681b5029a35fc0d5856f0e4e0eac5d186e31d5e1c0444687d1038204940f0c1b501da48cc0a64125824a2f8a0e0c71d0d3e111498e822f027624fc1af8dee829b06ac076838f018e05343de8ef320b103e639180f9252d06ae0f082c5038206d43a280ed1c721c746a58b570aa238640a681ab06120eec1f681f9060a41620fcc6010e461c8415c82370de6083c61a86c310c6219442b887d2746185c35781f909e21e421ddc7450ce61c6a0f0c1e1058b0c246fd800483c306d416280ed0ade177c6bf8cbf01421a7c4b08015087e3e8c300856f03c23a3a0dac1b5077a2e642b78f010e3a03b41dd874521be310c623872327661bbc184800500aa3e446fd84e9251e31144e88940877b)) (q (ReplayFast.packedGroup 6 0xfec179848b09120044825811302162b2a089cf9b032e35a4046c16320ca068c24640519f36435400d8f0f0082121c86684f50092120486983fb08ba00448258103032e0144051816119d21e2c3f883a10c2a362416b40519f364354026827080830cc402090cd070a3e6c008904b0206006c78790d5032e35a4052816119d21e0c037805120ca05ec22b8f0b277615440a0819103263fe48658d17026101467cd90d50022412c0818ce90f0e06243fd90d300a206b412140418036015478740118022435c2b081a90082058495a92a68083010486990d500363c3c00890d70ac21dcc8668f9b011a3fe40808ce90f061fcc9c78fd1219d023600890d7035215840458197021a39bc6a9834712ed004602090d300363c3c86a8f9b0b86044c099817920ca063c04680e503761ea496593a51ff2069400890cd090e1152008c0e50b86063c0dd87a90f0e1e940458f9b032e33a4004800b046a0042099c11300363c3c21f804121a602cc86a85c30b363e6c3ee84870912433417984f5244a2baa089c01b1e1e10fc02090d30166013486a85c30956022c7cd819702c21f7422e8487219a012427a83fb0226130c40b92df25961fb44198e89274a0e741d0853b219e3fe41b580231b3a06dc16382f882270104869801b1e1e05840738113218102ce73080e10085010600d8f0f032e12040208161068501060cb801b1e1e12041a1801b1e1e010486b848121aa05e48328455011b17147cd836b06f20dfc86690cf09ea0fc428580b280831584326401ba1aa3e6c04680410036419406b816b03ae01e486b8133209615848f090cd09ea055c7fc85170b7e16e20abd37d1b5216e2099c01b20ca075c86b8f9b02d601e486a81030312090c0d680510f0e33a414e90cd0f4e478495e8e8a80a31ea40ab401ba1aa022c7cd801b1cc2035402890cf07f226fc099904b02d21f94123807904a64332099c01b087e060c86b856123ca10fc00d818321ae158473090d500a2433c1fc80d51f36434c03c816102ea05dc9be920505123fe2028c43f0036060c86b8e6100a23f44825405186fe3e6c0b483610745006e00d805100ef105c03b40518036011486690d51f36434c03c846f02c205a4825819d1ff201447e890d680a3036c255850d06ed01160cb8fd480374354867801b219a014486983f50465006e86790d5052a04cc7fc850f1f3613d41f88045003504ce0cb819f026601ca14ac3ed046610bc86c401ba19e0db47cd84f5036601046b381010a1e0a541608f0d0176006a160c4f500821fd43fc87eb24fe20d41ce8ce90a6a15ec2398175247d0a569d292171d1108ce86790d51f36434c03c80db02c205a40ba8177209606747fc82891cee435c2e18232851316fc11990d70ac23c0c6ff42338a1e12a418b8815105e130c14a8538833b06749be9201021a11a491241d7887e060c7cd804121aa065c06b818f02d6171468e80790376117402887a9219a4b7c74490cf082e13420c1ce6101aa010a092ce270233105486c40af882628a2021d0d521a2022c7cd8e610076016c0cb804321a610042e184ab00da1d843b387690fe64aec41a881b274a130c7fc845d0232433427a8e890a6a433c90f855124d202bc06882850b5e03044d088048233435402190d30b86398420084ab1f3600ec03687691036130c22e876125764e947fc8767106a022c02d81970ee2154493480af01a20a140eb904b021a04641e1910f145226cc86780470a1614e208cce6121aa434c2008f9b007601b43b088430fe6170c25581f9219e142c74f83dd0b620dd40cd82c0815f3e6c0cf81a503064192021d0d51cc2065c05784d31f3600ec6b4845d090211f423d847f1e1e43341ff806d046e1d8c0b592fb20ca0d7c860804321b502be86a8f9b1cc202bc262847b05e643341ff84f5146d02be730819702320a244148f391ef6102c02990cf1e1e02bc119904a823343547cd803b219a0ffc03687610fe63a24867809586fe220486c40799f3604948698f9b00820e3486a8079012a04647309353137d0e3e1bc8d11243d046608c838f0852436204ac3f506c2433a03cc38d21aa046486980db1f3601040cb90d108ca02543b7878702360ee473083bb07da01e21ddc1191f36010486990d521a211941dc8e6101b602543ba881b094e065c26185211c223f5486743b9880208da1c6d0d301b63e6c02083b91cc20e348688ccf269d0e361dc8e610232434c06d8f9b008202341d590cf26a60e321dccefd0233434c8668d0f0ede1e1c7cd804102323e6c092c101020604921d1c08b1f3601044df823708ba487c1d18551048e412a1d5c40d145101560cb848701160de402a9392872711ec1898d6f20c90e3e0cb807886ef01f47cd8197020206649649253050a1e3c5a892fb06e241921b0c3ed1451091e7cd816902061d843b1806f25f6091c0a0435b9f36412c0b48e6101aa065c8668d590fca434c86a83578bd6134a123cf9b02d2065c0c990cb11b2230412343159f3604040b5804119de4ca2189c1970626398421684d086273e6c0cb80dd06261d9c3d5831502c205ac7878343814a0cc60108454862b065c26985bf0bb206ec0c790d6862703747cd803b032e01b41f684d0853b3e6c0b1810321aa0a746748e6100a243320abc19715323e6c3ce877f02ae430446982970625) (q (ReplayFast.packedGroup 6 0x398401d80dd0ea203043b3828b051e1eac86081e501aa061c0d48f0f0b92412c13590d302c61f9445690cc8013436c04990cb032e35a406c800900e60a2c14790c103ca004c96990d880273e6c86b90db032e024c86580d9001201cc14781e50352412c0b18103035a3fe40c6809521aa434c04685c90ff63c3c00990cd0166433a004c09521aa00348688f9b00ba00240308ff9219e037c869808d1e1e02cc86684f508be01aa06fc061219e43547cd9387082e48348668ef109ea25d206cc0e501ae434c06c8f0e80e7024c865818d012a435400690d101063e6c0cb92e3100a1fb43d280d51e1e013406f8161014a11740df85bf0b9201cc8698b830846433c70390cc81bf063400690d1010620143d280d51e1e342486980d99146436206ac18d0291030602d92810ea102de0b081731b8902ce2088f0680d70034868836f1f3601241ce87e90fde1f9c035844d023615440b081631d4a412a04bc467100100fe02d83ff01ba4a0401f4093812a435486b800d21a23e6c0cb8093219a012427a836f012e39841ff803f0ec61fac1ce84670165025e7cd809521aa024c86684f521ae0034868819721b6025c42f8f0f010e119c40081032095024e05b8267016e025486a809307f202be9c390ce812703747cd803b21ae06bc0cb80b7119642f43a8876325f602bc787816b0126042412681a7218102be0cb80ae816f435c0cb808d01673c3c057c0850143217c86d4095a1ae006e00d8004811b3e6c0b5807880ab035c06e8db91e1d006e021801b0086433400690d10b7e176486981271cc210c486c4043884a436200dc01b003f10ac86c401ba19a003486890d321b210c47308e090ec21f9c1cf870a802315ac2da400d9f3600440069065003e3c3c0b58079015e007c787800d20ca3e6c0b58079003643340248011062611746be8e61129208da020c3ed1e0d007e020848121a60034832805521ae171c255801f219e039422e8011008628a4261841b02fa398202ac01f219e003483280111f3628a47e883ed0836412c7308ec10aa2487200fc00d20ca010424090d31f36006c866808d209601fc081818902c6025405080550116065c14280d1035e432c147828b218209ac00f8244814300340468041091205fa04ac4a900c20394024845a811b0154020848b091200446b487370bb616e202ac0410902434c00d90cd07de12a4006906501ca11747cd90d700aa063c2e381bb0986058c40b904b25be048c74e4041811a0104869800d20ca00447cd8043012a433c90f8a291a0e154420d904b1d82398204ac08d001a004404a8e610fba02842ea817f0ac2115a050c0951cc21f74046800d0b7205fc2c58456812b01048698043011a00348328f9b012a16fc2dc88992095025602090d30036433470487670f5612a4030808d001a4194072808b1f36065c0c380d1050a025410f904a812b01fc0c48163074d023600690650082434c07290d7031e171c0df80558036433400887a9261a38247308055016e433a02ac7a50086006c86687a9261a382473092df21ae003483280111d3a048c18b805183563fe2021c01b219a0fb41f78a29219d0106006906506260042006c011032e0034787804109020d5a020c01121a6010414f90ce8083006c86680431cc2382498680e100b600440288ff90082067c825807f00aa065470190d680ab12a40458197046a4b8a028c4a90022014400d90cd00863984704876125764c34070805b032e101c86b85dd0b721904825828500fe064497140519f3603fc08081c0808706d4006c01b00223e6c006904b02d201e46be804307da28a44a440438022006c7cd800d209605a403c8d7d1cc24334024823708ba0d6a006c07d00223e6c0208ff90202003486b8199008625141428095219e0bec28a92c901aa036473090c109064362021c01100823fe400690d703323e6c080805d00fa006c866819721a601e406d8161008612ac8678a2916a20fb420d8419050a4a04095404387de12a401cc4070a2a1e5c3fe8d26803700447cd80551e1e0eac867801b21a601e406d816b02d24194825880d1cc2003c01c876100823fe418b800d21ad01060868d408037004420f83928023006c7878043009a014400890cd090e10441c74011811a0584028837f00860044825804121ae06547cd810300363c3c86a8ce90f064aec03793a502823fe42a884530902434c3fd8130811b014400d8f0f0086013402090d70022412c86a8f9b032e0294240848705e6434c86683fb0b8613d404685350a76143437f80c11ff23ecc900816320c902367cd8103106220bc93f92bb19d24e940b1813280a3006c7878043009a010486b90d51f36065c867850b00a2029422e8481090e434c8668e9d1c2e381a028c04121ae43548678f9b0022412c081801b1e1e05840c580552199010e02090d70022412c00d8f0f21aa10fc0cb8e61008602cc06f90d3218212040928053219e0fe402881611c36093a028c50b1f36124400390cd09ea071c74440419f360044825810300363c3c86a81971ad2010424084870912122c86990cd00a202840898e6101c2023498b41138082006c7878487219a1204869845d21aa3e6c08990cf1c0e1fa43f687f3102e4e3c69481339ff204c63b690648227010400d8f0f00a202847cd90d5090e433427a848121a6) (ReplayFast.packedGroup 6 0x43441b9930d25be004c86980e51f363a7c01c92131cc10026009800921a6171c072818f1371007e00b8013011a3c3c00490d30b8e003486881271b71005e004801321a6171c072800d21a212bc7cd83ed002e433c00f90cd00920dbc22f81270986398440b841b0fda4ddc86a401f802e07e4867401787da004c0468f0f0012434c2e380e5031e0034868819706e6005c866804321aa142c74f87f925be1eac40b80b71a11005e00690d106e6002400990d30b8e0394257845f024e130c730881700724b7c74f40138012063c00690d11f36004c8668049002e007c01083ed085a104c73090cf01ba01b498683828043007c00b8013219a00240c7800d21a23e6c020803f00423c3c06b846706e201ac3b7876b25f61674965811100a24ca402d90cf1ff239840d282728043007c0098021219e01543ef89488043008400f4055802e3e6c00990cd009200240c7800d21a201541c192df261a018201fc03f003e005c00690d1002643341b78f9b00920024257818f00ba3c3c01090cf00aa0e0c02892df261a4dac226839100c301b49c480391cc100860cb8d69004101761b7846706e23d042264021a41a00844ce8495079e4a4a028c017001a434400484af031e020c030805526ad010601f800d21a2004c866836f00123e6c82585551ce21e8c0af87d508ce0e447878ec11b7100fe7cd8013219a0124004800d21a200fc825810302c61554028811a807f007c00990cd0012063c00690d11f3635a401f85bf00d63c3c02080dd01c63984860804d04bd01067cd800d21a200240c78013219a00fc2df806b1e1e007c0208ff90fbe0172035c46707a1017600f85e30b7e005c7cd8013219a012400690d1001212bc0c7859b0106398402d83a725c605849868ea500da15944a484e92419010600f803f0bc617a42df80171f36004c8668049001a434400484af031e020c0cb81010a2e025c96481611e1e1454867920d006200841c08999014a3414051403f832e135200fc017001a434400990cd001212bc0c780831f36435427a803f1cc20174825801f0aa201ac0208ea518ca28dc1f890cf1706435400990cd001a43447cd800900ba412c0358083095e063c00b803f1cc2010400f85511d4a43640d988a31b5101ae00690d10106004c8668009095e063c00b803f1cc23e6c27a836f07da105c40e90ce803f003486880830026433400484af031e005c86a803f1cc23e6c27a85c500d620bc03783ed003e14d2037d0d51f36003486880090026433402e904b010612bc0c78017007e39841b78197008201bc403884526d635cc226406f834a166c0068d690a164c14867920d07d20e043088f451dd21012035c00d21a2020c00990cd001212bc0c78017007e39841b781970fce210c226880708ba007c268405d8206058c2aa8ce900a3144473840398012142c091851500a2435200fc417085a433c28590d4802f005c00480050232433c285801f21a9005e05880171cc200147cd8013219a012400690d1001212bc1f6806d0ec21d9c3f988351a4e433c20990d50b8a4cc200bc00d21a2004c866836f00123e6c00b83ed082e10b4867867f21a9005e01c8ff91f36005c07f81031e2e412a00bc0391ff2017486089b7211602e40588013219a00240c7800d21a23e6c0cb806b217a0a3c0ea90cb21b6005c6928ea10f56021c04285bf066e06ea035c0391ff20174860808921b600348688009095e3e6c08b8ea1034a16fc8258163067901760cb828b050e432c85e90db0112349201cc013219a3e6c004932900ba398418a8f0f1e0e3e6c080800d21a212bc1f684170072433a02ed2150ece4b2c3d480b11f36004c86680490012063c0cb806d07da37a426a40138012063c7cd801300d63fe4037932925961ea402e80b103710176004806b1ff201bc7cd810100ba0fb400690d1095e063c04192c91c9e03748608f751cc101be28a80ae80d701741f68013001a434400484af031e020c9318e6100b60374035904b010e069486c809321aa4e1c03990cf0aa20dcc7528e6f00de0e9c1c185bf0b3a4b7c1ef863b0cea1c3470c84cc8127016c00690d1001212bc0c78083032e171411a83a680e74e1c867926300d6412c039800d21a201749318e6101ba016c1f68013001212bc0c78083074e4d5c2df936b1d4611742664073834a01be0438197046901ae73080dd1f36004c00690d10012063c2aa8e7100de4bfa02ec05d2096021c03581a504ce003486880091f36065c02d803b01ba01b43b08235022101ae0048f9b1ff2498c730803b01ba01b43b08317015d0176004800d21a23e6c2aa8ec104cd004e7cd816102d612447874009801a434400484ad094e433c8698013270e4332009d0d7012a00348688009095a433c25390d321b6004c86a8f9b00ba398401d87510ece1eac3b187eb0ec21edc05d819709ea0dbc1ce845d08ce110c2208f0f1d82021482581a903ca034408b90bd060243040b082391f12422a02ec00d21a2002425690cf094e01dc86940419f36435427a800d21a23fe40808f07012e3c3a009d0d5032e0fb40a28e6121b20b843564009812a435486d8009028a3984009808d00823c3a009d0db012a435400481451cc208ec86d809521aa00241f683f1219e0d1486c4009a1b6024c865818d012a435486b800d21a2020c7cd81970012)))) (q (q (ReplayFast.packedGroup 6 0x3312008c0b3065215f430a800507da415405d866d04921a8c69a86d3017e032489788af116a1f4440f885100da29842c485a10b7e1a1c7fb8011039d03262c4866d1a6a17f436990550d460ca42be85a10dda16fc75f88af15121a1c4368853002310fc0088dea817f001405d824901664154194857d0b421bb405f80c9027a29ca064ccb318ee030e3438f70817f16fc2da80b3000a415405d86a304920fb430a83290afa16848978deb115e22d48de88870fa2207c41d88510d0e4d940368c78817702cc002905507da18548278a8b225e22bc45a87d1103e21440369055209e2a2c89788af10764d9453c8a63004e4052059c0bb017e0ca42be85a1000a02cc0618ec5115e030452740c394a219ac8818a12817700140598a51017e02ec1248a46817f413c52a40bb865215f42d086ed0a4249d440f82f121861a146ad40b3a25e22c44478beb14aa0fb42be832904b644bc45787d1103e22d4428806d148e0924527406d865215f42d0852109b208c427c8dcd0b990126293806c807300e416280b2807328bc05d8a2b01861bac05f851f017628ac46a88d11d0a22bc45888b3116a207c41588650eb2214435580c9000a009c512802d144e1b7c69085cd09b2430c01c84e10092409430388850c7e076416d88f081931bac25f922f0e4609fa060c6dd19b502fe05980c10e8a02fa061c5a1144d030614880b2817f00141848cab058a19b40f98a2f024228b205dc0b3000a1d0c2a18a2f1daa283c10780bb0cda28b421d8518817702cc0028543052102e60138904816f16341db8508816702dc51680b3111646f44498759111a4a3c42b8a27146623445188601252e4e8c7228f13079a16b42d7822703aa4ce205bca33016e02cc4498759073102de1ca89f881671f3c51940b183e60c42057ca650aee27a2046c6870f9e1b8c1208989112634cc39c8e650516160c3ac808d0d5d029619a90ac81433f247b08c65059e0972036c4bf0dda168403640398de200e204bc6e9064102463a3809080f73bfc03d40958e8e132a01ec0c90079024e67081468123030c05f40898f9e224c3ac87391dc6419c3578d330111023607384ab076502260cd84ab051605ba043c83f084d02166f6800e80ef1f3c446883b061e2622013c53d0a82009c540851f00e601dc042808914aa1a446fa884d10ae0d347e4808704ae2a1a044c0850a7a0ebc043cea70b6902162a08027151a01dc039853d0a82009c5408a6f0a3e021421f8ded14f2017426f857103ea0ebc0638a0d14660c9c043887310922104428811f0aae1a6c543408786fa2a2c82a8d2b150d021601385410d0e01dc039853d150229bc3768ebf12be3fdc43688af14f22a2c300928f1b7e2a1c6f09373069101de013854114de14f42d08a8080e7009c2a08a6f0a7a2a042d08077004e15040398a870d1e1b7429e811d13ea2a04537851f010a283419580871dd60bfa043c53d0a8207aa042c0270a8214f45408a6f0a3e021452a8df5109646f475f4085804e150429e8a6f13ea04740398a8700ee021451983af02a5021654086c100f322bc75f4077804e15040398a870d1e1b744fa853d150229bc53c84df0b3a273451986ed246a07cc72a8a8c80e714f42a08027150229bc0378a790b3a0ed408e89f504aa16d4506869306560ab4039883b10a64d0c6d08d1502c6495c9ac8d5080e729bc37688af025101be1da8ea6804f14f40378a7f0a3e299c808888b237a223494786e711ee23cc1f6917300824a5c676873d14e212ac2cd828b01ce37b4087843f102a3ff4261845d004d01be28f86e300de1c0444591bd00e63afc1da851f149229b42c9869b20aa06145354073813a147c3718701111646f475f8a68804f1b6c29e8a4d14f60ed402381f304aa1ebc502802713d901be28f815b0e0d01b61418723245d01ae8fc874b02c901860488d8280bb0d2c5464055805e0b32028c5970d3e03b2022c0050b1a14f492f8dce8087159492c40418d0e398a01fc20f001100ee3de8ab080730f5c302863c80373a4c1129118801f003c1828ba10036497400783090043086c004401f875a086200dc2c5001f003c63e809d1905003e641800f072a2d52009c3070df2001418882bd058a078c104400f8026320c016800f0d262622009c00f00260c1c640802d04a231f467886a31b660a6a007c24d001d004e5d0802d058a0c24351925d043635e414d400f86560c9c80f8aea801b163c0034009800a002400681f92199003600990d5000a0fb47cd800f1cc200ec004800d21a213d40f0811921a5004e002827d0011003e00480450012042c7cd90cd001a434400790d308be004c86a84f507f6006c1718c0c8037433400690d1001e434c00990d507f63e6c02484f50f22154422f82f30f32084c609401385be0022007c077001300248328137219e002483281971ff2003c00985150a1e435c86a86c502c21d2c7878d7d00f1004e867800d21a20dcc2568ff900260f7c86d80178c761a8a009cf9b0202065c3fc9215080e041c70790d72096432c04380a0801f3fe4867800d21a23e6c730803b002e003c0099388801f3984867800920ca003c1fc90d50296436200bcff9219e145428790d700364352009c7f90ffa48543b48d4324a5002600f90cd002e00246c380170026023478790cf00423c1c0074021801a) (ReplayFast.packedGroup 6 0x29ba022c005141a01e40138c650716011203cca5514c60e5c022c1f714aa1a6477582ad0f3500fe75f8a6e803306c416a81fb0171002e34388528003000400587030dc60002005c7bd111a00fc000801913ae00041ca800a807f4a3c6f3400b911a4a3c04180811bc2000400c888d0f86275c49886930002011c0f9807d01020982000c001001600a61bd8afe8017020c04089db0052002c4d8803f10e63782005c001001627640148044801700a44ed80010d0621d443987d9001600fc4b589b10e3e4b02014c7350e5a1a144ed802912460004041807d010201e44ec8f57126a0cac6f082ad04c501e6002868513b600a44918001010601f4341886f10ea21cc43388590f92204c4598079126a1a7c4ca858301de46ec1cb93a3096626c40f98df30622166c890895480f301f4040832b04c9002e014892300fe020419483190572002a01fc0010e8e01fc04188410ab63dbc4e4402980f200a4000859103961d1c041807d01320cb44d8899513b600fc2bf868b101e11d423b84b3072e26344ec81af1eae0f2c92d887080f324d44ed803f10f20e6201fc083010238ba014c00123ee026418189b112aa276c377807f010602046f08e6b10e60cd4420896b0ab637dc4e4400b8f7a2552000c907256e2bfc28f8745015a002c00080b5000a0c2416283050a82007447e802d007e233447188e911ee00a42d08011066a4a7c15d403f807e24da03bc7bd004501ae19f821080d32a3402e8de080c307346338d7f2059017e5b3801916c500d620a8ed08063017c5a0402f9156214c4a640299a42207c42685790a4216844ad85cd065e0da200ec2a119f60d8a006c01d0a3e1bfc006802f006200a47bb8f2f072a406c111868d00d100a628f800d0052011c2c681ff040e140c91588db107900a6018801d204200340178031006a072c0028029038a01840a180070a3e1d1c39281fb016e08a44be406185de3e1407d804d8562001a01ac74702b100c600681050a3e00140178a85076a4afc27384e5008e240c427402f803a35840178005005229dc0828019001a007439280310dce137c9968703272201dc0c08a3080631f3c446885713761c9400c851f0622028405b8afb03f60cac5b2402f8c021a2400c82bd170100368ca802f1ca6180434486ff084239240f9800d006100be8ca873f072a4622014c2e50dfe10840178029029e1a2c2c280318f9e222c8de88930eb21bfc210851f252e1abc2cd84b3244900be28f9269232900a628f802f0052162428f86ff084214c426280311ca61a6c1d8905500d500c601886e300461a2430080b123a100c637f84210a62131428f8d6c8053147c014402fa32a00a69568004803b01e428f801d0e4625ba00ec01d005200bc0188525006a00c43738703111a215c9d1860111261d6437f831b0ade089c047869f026900d663c857715e100be014801d00f2147c01786e7006a27cc7fd838b0f3100d62bb8a770aee1b9c381888d251e14ac393868311da0232017c01d015d00a600e851f005200c401a8af515f215d401787b0806b00c42c18577189600bc647403181fa31a2014c029003a147c29580310aee29642bb8727006a00bc4e0804b9386023201ac5770b06292a018c9eb013615d44f289ef005f074c776888909ce0bb2014c01d14ee15dc4f9401d800a147c01486e7003a4aa4956838b076a3f7c7fd8c5a803b00a4373852500f21c74018803500962aec01787cf003a399444989170a1621843018e1e805f15bc79e8f5701150076305856f0df639942cd8279016600bc00e82c90cdd012e29286e7006a0fb4393804b009a269457689a3011901361f6905513522bbc47e808c8097180c37387cf1cca224c2858fac806b0fb43918727190e2ba44d589ad15e2117482a8089191500c601491950f9e224c3ac888d251e215c373852507da15443918ffb2746012c15b402987da147c934802918da00c457d858118dd00c639384f315ce266c4cb808c8053147c93480790e3a018401a8029003a00c4275804d069e182c4a3896d0d3a3cf4045c0970525013638e856f098a1a6c82a81e902ca3d5c685403580c201e42b7851f017638ac26284510d36415404581e902ca0134685803512a207f498440bb8a3e49a405d80b3816619a41a740b395d202cc305834e80c301e428f92690ade0ec40038ae90c5a189c03080b3017724542c1898681672b4439f829280c30ec4275820b02aa0544732859b00c101e603c851f24d200b203cce371cc901b603680a90e7e32a2036c6db0e0e22340368af700f20cac80c868d0fed01e65b08b6880db0b2c2d0859f08962b6c649404984060b42008c0110d2212f42d086ed245d004602480b3002201b403c4049858a0122059c3290afa168437680bf00920044194904f0afa168437680b3058a07344058932816700448278a87018602ca024c0c10092413c54580b30176030e6f880048183012400883290afa168437680c1190a030c66140c1865215f42d086ed017f1b743478932817701240088a830dba1a3c08a8a7480db0ca4827857d107603049b28cb08093012489788af103e1f442be832904b622d4428806d10764d9400880050c7602cc8278161061616842df86a301761a1c7fb81cf1bd616d46e583eb1baa0f5c75188090fda0e6c6e483af01a502ee6438caf1be2)) (q (ReplayFast.packedGroup 6 0x7e002801f065a00940038010804b00f401287470b2214ca01ec32d007a1c7422b80bc807b16446e78277254100ce27187470b0a00147e781d10a7a00cc2fa81c5012900ce01980c500790106827800d189e12f4020404587da001201fc1fb1eb500c61da92a9203215d4009402f8b12004a011cba715562b6c58c401f8a862bfa009c013060a004c1628a19009229d2009c011013a008c00980110f9e222c8de86e30e7a0cd400887cf11261d640178399003e02340028303007d004e011802f0022004c01880c717f61cfc596403180221f3c4498759005e004c3a381cb02b20e645b7402f872a0042011c0110026008c3a381cb02b232ba011c02317ee004c0638ca500221b8c381889311161d648de8011002632bc34386ab04821abc94b8c55054e12cc2cd812c804700443de807c8027008c162803100460014009830915fe1d142a08543005a29d434786dd0dd600ba018c02300620c145da82c5009232b2011c023002100c60118011000a19b412540238046004c018907f131100c60188023013a012c00290550089012e01881e71c960bbc00240318046012c018905a8097012c00989888097008c00987230dc646fc3498b4680471ef41ca804b00462fdc03ecef3176901de054905b05de04d2025c07d002600141f6807713822c040258cae80ef0e540028ce10dfe004c83f8989008a4154585831a808b41fc84e808c803f2edc39f8b1a8027022c0098045003e0cac5b5807719621c7c3e7888b237a023c003869f0ef232947919296811f007c195801301162dac0fd820100ee32c43e7888b237a224c3ac888d251e207c3928045195e08345da80050dc62704670872704821cf4357929705520abc1978339095601846ee815f045e3af46f086bd0e1600345de84f71ee631d2045c045246a023c03b8cb7008a08345dc86ef057e07cc9d188590115023e022807d841a008a03bd2b7008b007c194804517fa0c1401082c505662e2a022c01f0652004c03b8bf6803f004c580801f00ee2c1a00fc30500420b14556820f1605004e0098045072a080c03e8329003e2c1a03ec01f17f901160228a9b06522cb2022c32706562af2009c013008a2c12024c20f00410116022801306562dba022c013057e0e540248309196d004e009835d0026024415f872500fa2a2c3de8045177101f615f807c8027024415f8725012e023c0098b391535004e1958b71002600841078b1a812f025c19582c516e1025e1628b0681230e54048873f153502461958a02811f2db41958b02811b2dbc0ee8b6c811721bc4588f9d1c89022618f809104790206503868d150901fe7a180f280fb0c24024405181ce12ac02840318e7e315a000c001006101e6000808c80d3000408740678002211a030c0010f010176000880480a30004995403f807e0144305866924f2085435340518cd200fc3058657001200348b4840d083618c474886850e0e224c3ac82250d6100fe3349170803312c400c40278b3e169c5d5402186120b140104019a33212ac8c9401180ba00fc1c386ef00322a1c0088a550d2a001401c80a50b9e22bc77580270c022a32013c8570dba32440ed865509ae0e2c4c98a62803300fc01c8051141a009c00c8a8a80bb1ef450f4027802229540288a0d0d32001401f80270272298c03f8a8c804f00140288a0d055a00fc0088a550d3224240f981ff004e298c36f857f00f22a32013c653004e20f477d4051800a00fc04080388023001401f803900222a1c82a8a8b00a2283410183110eba287a028c00500222a1c82a8a8b007e00e400cc39910f64a3c1be8a8c802300fc01c80610d1e1b7400c89f5007e00e434f801103e60c4450f86ef070e326453c858902ce2a32008c03f007200644fa80511502004453740518d3e00fc01c801913ea0ca4002814323f603c460d8a8c8033006453186df007e00e402e8a790e3a01440338d7f00d20222028c03f00722a1c0288061941a0534546405180a22a3202ec03f0032298c2b9807c807f0afc0308a87151a18041028a0d007e29547fa8a450116298c0d8802714de017495486ed07160e944c890410645022e01f8a5500c22a3454382bf1e9a0e5c42a8e33237a08bc18f92eb20ba46a201fc061150e2a341028a0d0e3e1a7c24f88b30ef200fc5404069823a0064016406180c20c0c17b81a080c3001450f86ef151a022c03082bf12120114545828d141a0e6443d8879251e46f439e832f1bba08bc0348df7161627d460e8a62808b011461a408b80c20afc546800520aa2a2c3de8603143e30c4022c86310c24a3c4599080803324240458083150e001400c804481170014043c0270639020e1a6800480333f247b082cf003101f60308a8d0dbe021c52a807f01062a1c1cb835508c63bac53c8591014e01f2041c2030105021e01c8087150e35fc044ca0d064e0a6a043c25100a2283203ec061151a29540418a870c023fd45228fc914c60e5c2bf83551e9a12cc775885d104a072c3a3807d14dd020e01c88ef14c601fc002808191f20a34545875d0606287a03fc57f0dbe00e45068349055a0c9c6c083510d021d647e6407d9f56430a03cca0d00720d2419391cc80bb29bc5468a5514f201740f78086808b28340fb8a550d32011404c859103961d1c531857f072e0ab43cd861d096621747d588252186) (q (ReplayFast.packedGroup 6 0x141416985070a3e03a4399806b00da376c199400d800e002c002800126e619a4006800f00de01b42da80732359003e00380830017001c1ca800700161ef4000800f0dc61c0c446881f000a011c00681ff00f6007c01180c705d200941c588dd0e2201540094025808e031c82a8f9903fe003433486ff057e031c95a854901d201fc8c58f4b1fc644cc8ce846702ea0ab454a4023803e1c9400387bd00f6002c000800f0dfe1b8c002804703fe003482a86690e06223440f802d0db63fb401189470e6a0b9c09d80391416013c50e4023871623747858549002616d48d6871118d5007e003800b000200140069055005a03aa007c0050f9e222c8de86e30002003c003800b0f7a011c39f873d252e0cbc01290e100aa19a48028ddd109e376c1f08070801f002c00080070f9e1cfc4498759001e28ac3558065164d003e3e7888b237a224c3ac873f0002002c3de80071de62c740028ebf0d5641545a2400b8f7a0004016800b001e00cc62e87cf027e222c17a91bd0e7e2ccc0528b1e801f002c3de8007072a1f140ee8b211de62cd2005c007072a002c3de8001000e031c007807b00461f1400f8b76804701ec06381dd003e1cfc5ba401f8e3e0014023804b18e20ec400991c700aa04ba007c7cf11261d6400787c5169e1aac5bb400f8f9e224c3ac81dd0e7e2dd43558b4c80171ef4000802d0db6003c3e7888d1126218401980c7004624bc4298063186a0ba2001c1ed1fd900060038047006600048fd862b0c5e189400f800b0b0a1c743718031000a012c01b90271efe3e640ff87cf111646f437f800d007608a418182cf0f2a19bc37e80030ace166c94b4003800605b40ba8f051e9619e41ac85eb007a06f2001c0031fc605c47c5867906b217ac712803d839210da01dcf3502ea3eea000c0130dc6001c00f8033006200140258037204e3dfc3e7800106561cfc7f682bf007900060098007003e00cc0188005009600dc813804703fe00041208a0a80031b8c0f9800507da1d1c3e7888b237a224c3ac87b3111a4a3c41d85bf055e0aa4505873d252e1abc2d4897d03360b3c000822b00b601a402888150f7e130c223804123a619f430488a080031f3c44591bd0dc6282c94b873d033616a444987590d5e2234947883b00022054261803b008204ec1924041888e471435e867c80771b8c02b8f7e806f1d1c34d858f1e4e0ec425a84c501463f2c1554031808e07cc00287470f9e224c3d980310d361de47938037045a01da018c7230e4e011c0ff804b000a00ec7b9853d001a411c48f8031122500ee149873f15d100ce1ca8006803f001c1ca8007003e011c3e788930eb2409c01982ad0d6a12cc6ec859b27220cbc6d38053254100ce50587cf111646f43718241127a1cf200fc2170009002e003800b008e47ec315862f0e8e409c2c287cf111646f44498759000a007c4858aa30f2a056435792970cf212cc2cd826f086d007e39f89f280174864003c005006600ec005801f010e001c7418045008209ea022c09d010e2d2c72e898880830034005803b010e007c003874d0082166c9e881a901f633cc80386e10f3e1c046ee888b065e1d7a020c00b003e00ec04380070e9a01046f680fb06820572020c00b0076021c0038e8308a900ce01d800b003e027437f8f8519c2001404387bd000e01341a080fb006607447c3879f1bba0cbc7c9805f06562be201dc01f0016027400283ed00762bb47bc8c87134601e201dc09d00762c4439f8a9e807702742c08a07065602044c4400b80160274542400b80761c7c00587cf111646f437186870e7a0cbc670874702b21ddc4be81c5000e0b3c044403b803e002c0028041013a28b44c283ed0f9e222c8de809d014a00ec04e832908c2263c03c40418f9e222c8de888d0d3e47ec00980410752004a020c09d0db62be45f786871b09002e02287cf111646f400585f90025002e04e87cf111646f44498759111a4a3c37186db0b464a5c12086870d5e1cf407c80410b36169415784b300160cbc343824d00b210fc6f0867d045e0c340ef8ddd12c6390202cc69f0b120d9c25b8565013e00fc23640458f9e222c8de88930eb2223494786e3003e02744e5868716124a5c12086af0e7a166c0cd82af055212ac034832f00c220540af8045000a4db41f6807909861c9c6ee822f1bc2474c21f870b0026019c4ea8084808b1f3c44591bd252e0904154809d13961b8c39e819b11261d64357805108b20abc034881509560b6419d8461008a130a00fc09d150a016400f80750f9e222c8de88930eb2027412086870d5e4a5c15384b30b3604b40038201008228ac11f8bbc80830274020407580b2007c04e807519721ef43e7888b237a02745e18ec7193d01d618587cf111646f444987590dc6007c04e82410d0e1abc94b873d054e12cc779859b025a1ef49b686ab173d016604e87cf111646f403e805900ea0ab45b98ebf16c501d6045830b0f9e222c8de86e31cfe0274762824103e232e403a85c11311022e04e82410f7a2f0a02cc09d00fa39fc04587bd00b20cd41208bc280b31f3c44591bd00b2492c28f859b05463762045c747039602740ac82ad16f501f604e807d0116031c598408b813a01f4063873f180d01f63a381cb013a0564542404b840e011a01ec2eb15f50096009859f16c1007e00f874b2541) (ReplayFast.packedGroup 5 0x83090f7a000416280010016000c00280070046007c5358cd31aee1aa4065841905f9000e000800d0012001c53580050006008c3a28aff06ca147c2a081b3005a4b52006c009000e008c53e400980020014001866b2279001e002800115fe001c011800f001a00440048d7705f90046001913e801f002c6864007802e001a006c00319a644fa003c0030046001c6bb913e801310648b84007801618ec10e80090006008c8b8916f000e007c218842b001a171c8b2400d800644fc83e83530035002e000800b199a002414b8221054a2df400d400b8002000c3a28363053244fa003ca6b0bae2eaa001c00100460cbc3a2836506c603dc3de80030066001c0058027001a0a648b7400d8002008c1628745065e0d943de800306c603dc01980070016009c354916e801700040118745065e0d941b180f7000600cc00387bd1d6a0b1400e80cd00920092003c001000e0b1400193c50e8a001457f87bd1d6a0074197836306ca03dc00681610052002c16986d70d96004412c81790cda10c4212842b05ae18e40f98275056a34fc1428013019a066c007401380020b1400193c5087e1d143de8eb500260bf45d6401380021d141408121178d003e00082c500064f143a287bd1d6a00741978389019a0064010802b05ba036c805805d0ed6343a006c0010e8a0cbc1b1836501ee008c32882b505ae00043a2832f06c600fc003800304ea4bc494a802f05a60b0c4d9800100461d14197836506c60b142f780f709a6093400193c50f7a3ad48a6916505fa45641348f36800700043a2832f06c60d94011800f0d9a33f400187050019000e0008745065e0d8c00a800f000a2bfc2a080230006004c39b83650ca203dc15a827505ad000e000800515fe1d1419783650046003c32882c50f7a3da41b180f705a60b5c36582c325e2096400182b5084a03d4668400f801e00dc005400f80021d14197836306ca03dc0118035012600c40e1800f05a61b5c1618042801f008c01a8031001e00de0008023006a00c43a287bd065e0d8c14c82c5004245bc012820f004d00d60008745065e0d940e182c50f7a3da41b180f701a100ce3208031819e16ea014c00b0e6d00962d38a6a804700a4000401f95fe0002009c5510b3100462b38012801f15a4009400d8ada004a005c58b0025001e38e80128007358c01a400180221ef40038395000e002c041800700160014043800d0dc60004007806f0156409c0018f7e801f0034003800b008e1bfc0078055208e401c37e82bf04d9003e003800b000a011c1da8001009607fc03d82bf107a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36117 : (runProg 6 (evenMask 217) (s36117,get4 s36117 0) p36117).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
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
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 46] [57] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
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
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [33, 54] [57] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [43, 51] [57] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h52 h55 h56 h63 h64 h74 h76 h84 h90 h94 h96 h103 h107 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36117 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3656,(R Z7228 u28 28),(R u1 Z4 1)⟩,⟨(R u90 Z907 90),(R (R (R Z4775 u12 12) u76 76) u107 107),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1836,Z5567,Z1836,Z1836⟩,⟨(R u57 Z2512 57),Z6724,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3830,(R Z7466 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z4887 u12 12) u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1954,(R Z5770 u117 117),Z1954,Z1954⟩,⟨(R (R Z2743 u55 55) u61 61),Z6836,(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4034 u12 12) u76 76) u117 117),(R Z7645 u28 28),(R u1 Z389 1)⟩,⟨Z1393,Z5030,Z1393,Z1393⟩,⟨(R Z2183 u122 122),Z6060,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6939,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4500 u117 117),Z7804,(R Z702 u94 94)⟩,⟨(R u65 Z1700 65),(R Z5308 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2367 62),Z6460,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3390,(R Z7073 u74 74),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3710,Z7269,(R u65 Z23 65)⟩,⟨(R u20 Z971 20),(R (R Z4814 u12 12) u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1856,(R Z5668 u117 117),Z1856,Z1856⟩,⟨Z2589,(R Z6744 u74 74),Z2589,Z2589⟩⟩,⟨⟨Z293,Z3875,(R Z7520 u52 52),Z293⟩,⟨(R u71 Z1172 71),Z4932,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1974,(R Z5805 u107 107),Z1974,Z1974⟩,⟨(R (R Z2821 u117 117) u120 120),Z6864,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z493,(R Z4108 u117 117),Z7707,Z493⟩,⟨(R Z1496 u94 94),(R Z5218 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2243,Z6208,Z2243,Z2243⟩,⟨(R u62 Z3189 62),Z6983,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u71 Z739 71),Z4563,Z7843,(R u71 Z739 71)⟩,⟨Z1738,Z5466,Z1738,Z1738⟩,⟨(R u63 Z2407 63),Z6521,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3447,(R Z7103 u74 74),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,Z7300,(R u1 Z40 1)⟩,⟨Z1060,(R (R Z4844 u12 12) u76 76),Z1060,Z1060⟩,⟨Z1873,Z5710,Z1873,Z1873⟩,⟨Z2640,(R Z6769 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z3974 u12 12) u76 76),(R Z7578 u28 28),(R u71 Z319 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4973,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u56 Z2049 56),(R Z5848 u117 117),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u57 Z2947 57),(R Z6888 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z621,Z4328,(R Z7741 u28 28),Z621⟩,⟨(R u96 Z1582 96),Z5256,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2282,(R Z6292 u55 55),Z2282,Z2282⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),Z7018,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z4625,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1758,Z5492,Z1758,Z1758⟩,⟨Z2456,Z6592,Z2456,Z2456⟩,⟨Z3527,(R Z7145 u74 74),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3784,(R (R Z7397 u52 52) u55 55),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1099,(R (R (R Z4864 u12 12) u76 76) u117 117),Z1099,Z1099⟩,⟨Z1926,Z5736,Z1926,Z1926⟩,⟨Z2663,(R Z6808 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4010 u12 12) u76 76),Z7605,(R u7 Z341 7)⟩,⟨(R Z1363 u28 28),Z5007,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2099 57),(R Z5992 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3018,Z6909,Z3018,Z3018⟩⟩,⟨⟨Z652,Z4396,(R Z7760 u28 28),Z652⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5278 u107 107),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2336,(R Z6400 u55 55),Z2336,Z2336⟩,⟨Z3351,(R (R Z7051 u52 52) u74 74),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4737 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1794,Z5544,Z1794,Z1794⟩,⟨Z2489,(R Z6688 u55 55),Z2489,Z2489⟩,⟨Z3610,(R Z7167 u74 74),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3665,Z7243,(R u1 Z9 1)⟩,⟨(R Z913 u84 84),(R (R Z4779 u12 12) u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1844 u52 52),Z5575,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u57 Z2525 57),(R Z6732 u74 74),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3854,Z7489,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1959,Z5777,Z1959,Z1959⟩,⟨(R u62 Z2777 62),(R Z6841 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4044 u12 12) u76 76),Z7654,(R u1 Z404 1)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z5036,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z6100 u55 55),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z3105,Z6955,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z707 7),Z4524,Z7812,(R u7 Z707 7)⟩,⟨Z1706,(R Z5422 u107 107),Z1706,Z1706⟩,⟨(R u126 Z2382 126),Z6476,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3417,(R Z7079 u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3718,Z7275,(R u65 Z28 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z4818 u12 12) u76 76),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1860,(R Z5675 u107 107),Z1860,Z1860⟩,⟨Z2598,Z6749,Z2598,Z2598⟩⟩,⟨⟨Z297,Z3879,(R (R Z7529 u28 28) u52 52),Z297⟩,⟨(R u56 (R u20 Z1189 20) 56),Z4955,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u7 Z1984 7),(R Z5819 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2876 u103 103) u120 120) u127 127),(R Z6872 u52 52),(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R (R Z2876 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z514 u12 12),Z4200,Z7713,(R Z514 u12 12)⟩,⟨(R u62 Z1510 62),Z5225,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2248,Z6236,Z2248,Z2248⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6993 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),Z4569,(R Z7847 u55 55),(R u71 Z746 71)⟩,⟨Z1743,Z5471,Z1743,Z1743⟩,⟨(R u63 Z2415 63),(R Z6536 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3471,(R Z7111 u74 74),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,Z7320,(R u1 Z44 1)⟩,⟨(R Z1074 u117 117),(R (R (R Z4850 u12 12) u76 76) u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1885,Z5715,Z1885,Z1885⟩,⟨Z2646,Z6782,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z3984 u12 12) u76 76),(R Z7586 u52 52),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),Z4991,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2071,Z5918,Z2071,Z2071⟩,⟨(R u121 Z2956 121),(R Z6892 u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z629,Z4340,(R Z7745 u28 28),Z629⟩,⟨Z1591,Z5261,Z1591,Z1591⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6312 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3317,Z7031,Z3317,Z3317⟩⟩,⟨⟨Z799,Z4643,Z799,Z799⟩,⟨Z1762,Z5501,Z1762,Z1762⟩,⟨Z2472,(R Z6625 u55 55),Z2472,Z2472⟩,⟨Z3534,(R Z7152 u74 74),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3792,Z7416,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,(R (R (R Z4870 u12 12) u76 76) u107 107),Z1103,Z1103⟩,⟨Z1933,(R Z5753 u107 107),Z1933,Z1933⟩,⟨Z2695,Z6814,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4015 u12 12) u76 76) u107 107),Z7613,(R u71 Z361 71)⟩,⟨Z1375,Z5013,Z1375,Z1375⟩,⟨(R u121 Z2126 121),Z6008,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3022 57),Z6918,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z657,(R Z4408 u117 117),(R (R Z7764 u28 28) u52 52),Z657⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5285,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2345,(R Z6412 u28 28),Z2345,Z2345⟩,⟨Z3359,(R Z7057 u74 74),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1816 u103 103) u107 107),Z5549,(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨Z2497,(R Z6704 u52 52),Z2497,Z2497⟩,⟨Z3632,Z7180,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,(R Z7253 u28 28),(R u1 Z15 1)⟩,⟨Z943,(R (R Z4801 u12 12) u76 76),Z943,Z943⟩,⟨Z1848,Z5655,Z1848,Z1848⟩,⟨(R u121 Z2547 121),(R Z6736 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z267,Z3861,Z7497,Z267⟩,⟨(R u7 Z1146 7),Z4923,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1963,(R Z5791 u107 107),Z1963,Z1963⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z6846 u28 28) u52 52),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4076,(R Z7690 u28 28),(R u65 Z428 65)⟩,⟨Z1458,(R Z5043 u117 117),Z1458,Z1458⟩,⟨Z2202,(R Z6128 u74 74),Z2202,Z2202⟩,⟨Z3116,Z6964,Z3116,Z3116⟩⟩,⟨⟨(R u7 Z716 7),Z4532,(R Z7825 u52 52),(R u7 Z716 7)⟩,⟨Z1723,Z5426,Z1723,Z1723⟩,⟨(R u126 Z2390 126),(R Z6489 u55 55),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3425,(R Z7088 u74 74),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3726,(R Z7285 u52 52),(R u65 Z32 65)⟩,⟨Z1024,(R (R (R Z4822 u12 12) u76 76) u117 117),Z1024,Z1024⟩,⟨Z1864,(R Z5683 u117 117),Z1864,Z1864⟩,⟨(R Z2607 u122 122),(R Z6754 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u7 Z305 7),Z3883,Z7557,(R u7 Z305 7)⟩,⟨(R u96 Z1210 96),Z4960,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u7 Z1995 7),Z5826,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64),(R Z6879 u52 52),(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4239 u117 117),(R Z7725 u52 52),(R Z540 u76 76)⟩,⟨Z1564,Z5229,Z1564,Z1564⟩,⟨Z2256,Z6248,Z2256,Z2256⟩,⟨(R u126 Z3201 126),(R Z6997 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z754,Z4583,Z754,Z754⟩,⟨Z1750,(R (R Z5477 u107 107) u117 117),Z1750,Z1750⟩,⟨Z2423,(R Z6560 u28 28),Z2423,Z2423⟩,⟨Z3505,(R Z7125 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R Z7333 u28 28),(R u65 Z65 65)⟩,⟨Z1078,(R (R Z4854 u12 12) u76 76),Z1078,Z1078⟩,⟨Z1902,(R (R Z5721 u107 107) u117 117),Z1902,Z1902⟩,⟨Z2652,(R Z6791 u52 52),Z2652,Z2652⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z3993 u12 12) u76 76),(R Z7591 u28 28),(R (R u71 Z333 71) u103 103)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z4995,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R (R Z2079 u103 103) u120 120),Z5961,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u121 Z2960 121),(R Z6896 u74 74),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z638,Z4352,(R Z7749 u28 28),Z638⟩,⟨(R u96 Z1639 96),Z5266,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2295,Z6337,Z2295,Z2295⟩,⟨Z3322,(R Z7039 u74 74),Z3322,Z3322⟩⟩,⟨⟨Z811,(R Z4658 u117 117),Z811,Z811⟩,⟨Z1767,(R Z5533 u107 107),Z1767,Z1767⟩,⟨(R Z2479 u64 64),Z6644,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3591,(R (R Z7156 u52 52) u74 74),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3806,(R Z7442 u52 52),(R Z189 u76 76)⟩,⟨Z1109,(R (R Z4876 u12 12) u76 76),Z1109,Z1109⟩,⟨Z1942,(R Z5759 u107 107),Z1942,Z1942⟩,⟨(R (R Z2714 u84 84) u120 120),Z6818,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4020 u12 12) u76 76),(R Z7625 u52 52),(R u71 Z365 71)⟩,⟨Z1379,(R Z5017 u117 117),Z1379,Z1379⟩,⟨Z2141,(R Z6024 u52 52),Z2141,Z2141⟩,⟨(R u57 Z3032 57),(R Z6922 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z666,Z4470,(R (R (R Z7768 u28 28) u52 52) u55 55),Z666⟩,⟨(R u1 Z1669 1),Z5290,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u62 Z2351 62),Z6428,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3376,(R Z7062 u74 74),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4746 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,(R (R Z5555 u107 107) u117 117),Z1820,Z1820⟩,⟨Z2501,(R Z6713 u74 74),Z2501,Z2501⟩,⟨Z3641,Z7195,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3692,Z7265,(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R (R Z4805 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1852,(R Z5663 u107 107),Z1852,Z1852⟩,⟨(R Z2582 u52 52),(R Z6740 u74 74),(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨Z287,Z3866,(R Z7510 u52 52),Z287⟩,⟨(R u71 Z1165 71),(R Z4928 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1969,(R Z5797 u107 107),Z1969,Z1969⟩,⟨(R u62 Z2792 62),Z6856,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4090,(R (R Z7696 u28 28) u55 55),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1472 u61 61),Z5212,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2209,Z6184,Z2209,Z2209⟩,⟨(R Z3120 u122 122),Z6976,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4554 u107 107),(R Z7831 u55 55),(R u7 Z723 7)⟩,⟨Z1732,Z5454,Z1732,Z1732⟩,⟨Z2396,Z6508,Z2396,Z2396⟩,⟨Z3441,(R Z7096 u74 74),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,Z7294,(R u1 Z36 1)⟩,⟨Z1046,(R (R (R Z4840 u12 12) u76 76) u107 107),Z1046,Z1046⟩,⟨Z1868,(R Z5694 u117 117),Z1868,Z1868⟩,⟨(R Z2612 u122 122),Z6760,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z3895 u12 12) u76 76),(R (R Z7566 u52 52) u55 55),(R u7 Z312 7)⟩,⟨(R u57 Z1248 57),Z4969,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2041,(R Z5839 u117 117),Z2041,Z2041⟩,⟨(R u57 Z2939 57),(R Z6884 u74 74),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z545 u107 107),Z4316,(R Z7736 u28 28),(R Z545 u107 107)⟩,⟨(R u63 Z1572 63),Z5248,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2267 u12 12),Z6268,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u63 Z3230 63),Z7003,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z4602 u107 107),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1754,Z5486,Z1754,Z1754⟩,⟨(R (R Z2451 u103 103) u127 127),Z6576,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3519,(R (R Z7133 u28 28) u74 74),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z88,Z3778,(R Z7358 u28 28),Z88⟩,⟨Z1084,(R (R Z4860 u12 12) u76 76),Z1084,Z1084⟩,⟨(R Z1922 u117 117),Z5730,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2659,Z6802,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4002 u12 12) u76 76),(R (R Z7595 u28 28) u52 52),(R u7 Z337 7)⟩,⟨Z1341,(R Z5003 u107 107),Z1341,Z1341⟩,⟨(R u57 Z2086 57),Z5976,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z6900 u55 55) u74 74),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z647,Z4376,(R (R Z7753 u28 28) u55 55),Z647⟩,⟨(R u96 Z1649 96),Z5272,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2318 u61 61),Z6360,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3335,(R Z7047 u74 74),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z825 1),Z4687,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1787,Z5537,Z1787,Z1787⟩,⟨Z2485,Z6656,Z2485,Z2485⟩,⟨Z3596,(R (R Z7161 u52 52) u74 74),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3826,(R Z7450 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨Z1121,(R (R Z4881 u12 12) u76 76),Z1121,Z1121⟩,⟨Z1950,(R Z5764 u117 117),Z1950,Z1950⟩,⟨Z2729,(R Z6827 u52 52),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4026 u12 12) u76 76),(R Z7633 u28 28),(R u71 Z369 71)⟩,⟨Z1389,(R Z5023 u107 107),Z1389,Z1389⟩,⟨Z2159,Z6044,Z2159,Z2159⟩,⟨(R u121 Z3048 121),Z6932,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z680,Z4482,Z7798,Z680⟩,⟨(R u65 Z1692 65),Z5296,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2360 62),(R Z6445 u55 55),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3384,(R (R Z7066 u52 52) u74 74),Z3384,Z3384⟩⟩,⟨⟨(R u20 Z880 20),(R (R Z4770 u12 12) u76 76),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1827,Z5561,Z1827,Z1827⟩,⟨Z2505,Z6718,Z2505,Z2505⟩,⟨Z3647,(R Z7217 u28 28),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3658,Z7232,(R u1 Z5 1)⟩,⟨(R u90 Z908 90),(R (R Z4776 u12 12) u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1839 u52 52),(R Z5568 u117 117),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z2518 57),Z6727,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3833,Z7479,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u94 94),(R (R Z4889 u12 12) u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1955,Z5772,Z1955,Z1955⟩,⟨(R Z2744 u61 61),(R Z6837 u52 52),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4036 u12 12) u76 76) u117 117),(R Z7646 u28 28),(R u1 Z392 1)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z5031,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R (R Z2185 u74 74) u122 122),Z6068,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6942,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4506,Z7808,(R (R Z703 u74 74) u94 94)⟩,⟨(R u65 Z1701 65),Z5419,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2368 62),Z6464,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3412,(R Z7075 u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3712,(R Z7270 u52 52),(R u65 Z25 65)⟩,⟨(R u20 Z973 20),(R (R Z4815 u12 12) u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1857,Z5670,Z1857,Z1857⟩,⟨Z2590,(R Z6745 u74 74),Z2590,Z2590⟩⟩,⟨⟨Z294,Z3876,(R Z7523 u28 28),Z294⟩,⟨(R u71 Z1174 71),(R Z4933 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1975,(R (R Z5812 u107 107) u117 117),Z1975,Z1975⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),Z6865,(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z506,Z4115,Z7708,Z506⟩,⟨(R Z1497 u94 94),Z5220,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2244,Z6212,Z2244,Z2244⟩,⟨(R u62 Z3191 62),Z6985,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z740 71),Z4565,(R Z7844 u52 52),(R u71 Z740 71)⟩,⟨Z1739,Z5467,Z1739,Z1739⟩,⟨(R u63 Z2409 63),Z6524,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3449,(R Z7104 u74 74),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3750,Z7303,(R u1 Z41 1)⟩,⟨Z1070,(R (R (R Z4845 u12 12) u76 76) u117 117),Z1070,Z1070⟩,⟨Z1874,Z5711,Z1874,Z1874⟩,⟨Z2642,(R Z6777 u52 52),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z3976 u12 12) u76 76),Z7581,(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4974,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2052,(R Z5853 u117 117),Z2052,Z2052⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6889 u74 74),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z623,Z4332,(R Z7742 u28 28),Z623⟩,⟨(R u96 Z1584 96),Z5258,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2285,Z6296,Z2285,Z2285⟩,⟨(R u126 Z3302 126),Z7019,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u96 Z787 96),Z4627,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1759,(R Z5495 u117 117),Z1759,Z1759⟩,⟨Z2459,(R Z6596 u52 52),Z2459,Z2459⟩,⟨Z3528,(R Z7147 u74 74),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3786,(R Z7409 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1100,(R (R Z4866 u12 12) u76 76),Z1100,Z1100⟩,⟨Z1927,(R Z5739 u117 117),Z1927,Z1927⟩,⟨Z2664,Z6810,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4011 u12 12) u76 76),Z7607,(R u7 Z342 7)⟩,⟨Z1369,(R Z5008 u117 117),Z1369,Z1369⟩,⟨(R u121 Z2115 121),Z5996,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6910,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z653,Z4397,(R (R Z7761 u28 28) u52 52),Z653⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z5279 u107 107),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2339,Z6404,Z2339,Z2339⟩,⟨Z3352,(R Z7054 u74 74),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4739 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1813 u103 103) u107 107),Z5545,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨Z2491,(R Z6693 u52 52),Z2491,Z2491⟩,⟨Z3611,(R (R Z7168 u52 52) u74 74),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3666,(R Z7249 u28 28),(R u1 Z12 1)⟩,⟨(R u20 Z919 20),(R (R (R Z4780 u12 12) u76 76) u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1845,(R Z5577 u117 117),Z1845,Z1845⟩,⟨(R u121 Z2535 121),(R Z6733 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3858,(R Z7491 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z4896 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1960,(R Z5779 u117 117),Z1960,Z1960⟩,⟨(R u62 Z2780 62),(R Z6843 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u1 Z405 1),Z4056,(R Z7659 u55 55),(R u1 Z405 1)⟩,⟨Z1447,Z5037,Z1447,Z1447⟩,⟨Z2194,(R Z6108 u74 74),Z2194,Z2194⟩,⟨Z3107,(R Z6957 u52 52),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z710 7),Z4526,(R Z7813 u52 52),(R u7 Z710 7)⟩,⟨Z1712,Z5423,Z1712,Z1712⟩,⟨(R u126 Z2384 126),Z6480,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3420,(R (R Z7080 u52 52) u74 74),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,(R Z7276 u52 52),(R u65 Z29 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R Z4819 u12 12) u76 76),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z1861,(R (R Z5676 u107 107) u117 117),Z1861,Z1861⟩,⟨Z2599,Z6750,Z2599,Z2599⟩⟩,⟨⟨Z298,Z3880,(R (R Z7530 u28 28) u55 55),Z298⟩,⟨(R u20 Z1194 20),Z4956,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u7 Z1986 7),Z5821,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6874,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R Z515 u12 12),Z4208,Z7714,(R Z515 u12 12)⟩,⟨(R u62 Z1520 62),(R Z5226 u107 107),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2250,Z6240,Z2250,Z2250⟩,⟨(R u126 Z3195 126),(R Z6994 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4573 u117 117),(R (R Z7848 u52 52) u55 55),(R u71 Z748 71)⟩,⟨Z1744,(R Z5474 u107 107),Z1744,Z1744⟩,⟨(R u63 Z2417 63),(R Z6552 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3472,(R Z7121 u74 74),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R Z7322 u28 28),(R u1 Z45 1)⟩,⟨(R Z1075 u117 117),(R (R Z4851 u12 12) u76 76),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1888,(R Z5717 u107 107),Z1888,Z1888⟩,⟨Z2647,(R Z6783 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z3990 u12 12) u76 76),(R Z7588 u28 28),(R u71 Z327 71)⟩,⟨(R u121 Z1279 121),Z4992,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2074,Z5956,Z2074,Z2074⟩,⟨(R u121 Z2957 121),(R Z6893 u74 74),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z631,Z4342,(R (R Z7746 u28 28) u52 52),Z631⟩,⟨(R Z1605 u127 127),Z5262,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6316,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3318,(R Z7032 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u96 Z800 96),Z4649,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1763,Z5521,Z1763,Z1763⟩,⟨(R Z2475 u64 64),(R Z6628 u55 55),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3575,(R Z7153 u74 74),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3801,(R Z7421 u52 52),Z141⟩,⟨Z1105,(R (R (R Z4871 u12 12) u76 76) u107 107),Z1105,Z1105⟩,⟨Z1935,(R Z5754 u107 107),Z1935,Z1935⟩,⟨Z2700,Z6815,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4016 u12 12) u76 76) u107 107),Z7614,(R u71 Z362 71)⟩,⟨Z1376,Z5014,Z1376,Z1376⟩,⟨(R u121 Z2128 121),Z6012,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6919,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z663,Z4415,(R (R Z7765 u28 28) u55 55),Z663⟩,⟨Z1659,Z5286,Z1659,Z1659⟩,⟨Z2346,Z6416,Z2346,Z2346⟩,⟨Z3372,(R (R Z7058 u28 28) u74 74),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4743 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5551 u107 107),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2498,(R Z6705 u55 55),Z2498,Z2498⟩,⟨Z3633,Z7183,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3677,(R Z7254 u28 28),(R u1 Z16 1)⟩,⟨Z958,(R (R Z4802 u12 12) u76 76),Z958,Z958⟩,⟨Z1849,Z5656,Z1849,Z1849⟩,⟨(R u121 Z2548 121),(R Z6737 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z268,Z3862,(R Z7499 u52 52),Z268⟩,⟨(R u71 Z1158 71),Z4925,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1965,(R (R Z5792 u107 107) u117 117),Z1965,Z1965⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z6847 u28 28) u55 55),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4080,(R Z7692 u28 28),(R u65 Z430 65)⟩,⟨Z1461,Z5045,Z1461,Z1461⟩,⟨Z2204,(R Z6136 u74 74),Z2204,Z2204⟩,⟨Z3117,(R Z6969 u52 52),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z719 7),(R Z4540 u117 117),(R Z7826 u55 55),(R u7 Z719 7)⟩,⟨Z1724,(R Z5427 u117 117),Z1724,Z1724⟩,⟨(R u126 Z2391 126),(R Z6492 u55 55),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,(R Z7090 u74 74),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3727,(R Z7288 u52 52),(R u65 Z33 65)⟩,⟨Z1025,(R (R Z4824 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1865,Z5685,Z1865,Z1865⟩,⟨(R Z2608 u122 122),Z6756,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u7 Z306 7),Z3884,(R Z7559 u52 52),(R u7 Z306 7)⟩,⟨(R u96 Z1222 96),(R Z4962 u117 117),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2030,(R Z5828 u117 117),Z2030,Z2030⟩,⟨(R (R u56 (R Z2902 u55 55) 56) u64 64),(R Z6880 u55 55),(R (R u56 (R Z2902 u55 55) 56) u64 64),(R (R u56 (R Z2902 u55 55) 56) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4240 u117 117),(R Z7728 u52 52),(R (R Z541 u76 76) u107 107)⟩,⟨Z1565,Z5230,Z1565,Z1565⟩,⟨Z2259,Z6252,Z2259,Z2259⟩,⟨(R u126 Z3202 126),(R Z6998 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z758,(R Z4590 u107 107),Z758,Z758⟩,⟨Z1751,(R Z5479 u107 107),Z1751,Z1751⟩,⟨Z2431,(R (R Z6565 u28 28) u55 55),Z2431,Z2431⟩,⟨Z3512,(R (R Z7126 u52 52) u74 74),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,Z7346,(R u65 Z67 65)⟩,⟨Z1079,(R (R (R Z4855 u12 12) u76 76) u117 117),Z1079,Z1079⟩,⟨(R Z1919 u103 103),Z5725,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2655,Z6793,Z2655,Z2655⟩⟩,⟨⟨Z334,(R (R Z3994 u12 12) u76 76),(R Z7592 u28 28),Z334⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z4998 u117 117),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R (R Z2080 u103 103) u120 120),Z5964,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u121 Z2961 121),(R Z6897 u74 74),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z641,(R Z4356 u117 117),(R Z7750 u28 28),Z641⟩,⟨(R u96 Z1640 96),Z5269,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2306,(R Z6348 u55 55),Z2306,Z2306⟩,⟨Z3323,(R Z7042 u74 74),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z814 1),(R Z4660 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1770,Z5534,Z1770,Z1770⟩,⟨(R Z2480 u64 64),(R Z6648 u52 52),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3593,(R Z7158 u74 74),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3808,(R Z7445 u28 28),(R Z190 u84 84)⟩,⟨Z1114,(R (R Z4877 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1943,Z5761,Z1943,Z1943⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6819 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4021 u12 12) u76 76),(R Z7628 u52 52),(R u71 Z366 71)⟩,⟨Z1384,Z5019,Z1384,Z1384⟩,⟨Z2147,(R Z6028 u55 55),Z2147,Z2147⟩,⟨(R u57 Z3033 57),Z6923,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z667,Z4472,Z7773,Z667⟩,⟨(R u1 Z1672 1),Z5292,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2354 62),Z6432,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3378,(R Z7063 u74 74),Z3378,Z3378⟩⟩,⟨⟨Z864,(R (R (R Z4747 u12 12) u76 76) u117 117),Z864,Z864⟩,⟨Z1822,(R Z5557 u107 107),Z1822,Z1822⟩,⟨Z2502,Z6714,Z2502,Z2502⟩,⟨Z3642,Z7197,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,Z7266,(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R (R Z4807 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1853,Z5664,Z1853,Z1853⟩,⟨(R Z2584 u52 52),(R Z6741 u74 74),(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨Z288,Z3868,Z7513,Z288⟩,⟨(R u71 Z1167 71),Z4929,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1971,(R (R Z5798 u107 107) u117 117),Z1971,Z1971⟩,⟨(R u126 Z2815 126),Z6858,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4092,Z7698,(R Z462 u12 12)⟩,⟨Z1485,Z5214,Z1485,Z1485⟩,⟨Z2210,Z6188,Z2210,Z2210⟩,⟨(R Z3123 u122 122),Z6978,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4555 u107 107),(R (R Z7832 u52 52) u55 55),(R u7 Z725 7)⟩,⟨Z1733,Z5456,Z1733,Z1733⟩,⟨Z2401,Z6512,Z2401,Z2401⟩,⟨Z3443,(R (R Z7097 u28 28) u74 74),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,Z7295,(R u1 Z37 1)⟩,⟨Z1049,(R (R Z4841 u12 12) u76 76),Z1049,Z1049⟩,⟨Z1869,Z5696,Z1869,Z1869⟩,⟨Z2613,Z6761,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z315 7),Z3915,Z7567,(R u7 Z315 7)⟩,⟨(R u57 Z1250 57),(R Z4970 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u56 Z2042 56),Z5841,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z2940 57),(R Z6885 u74 74),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z599,Z4321,(R Z7738 u28 28),Z599⟩,⟨(R Z1574 u32 32),Z5250,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2268 u12 12),Z6272,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),Z7009,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4608 u107 107) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1755,Z5488,Z1755,Z1755⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),Z6580,(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3521,(R (R (R Z7135 u28 28) u52 52) u74 74),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3780,(R Z7359 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1087,(R (R Z4861 u12 12) u76 76),Z1087,Z1087⟩,⟨(R (R Z1923 u103 103) u117 117),Z5732,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨Z2660,(R Z6804 u52 52),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4004 u12 12) u76 76),(R (R Z7596 u28 28) u55 55),(R u7 Z338 7)⟩,⟨Z1355,Z5004,Z1355,Z1355⟩,⟨(R u57 Z2089 57),Z5980,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6901,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z649,Z4384,(R Z7754 u28 28),Z649⟩,⟨(R u96 Z1650 96),(R Z5273 u117 117),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2320 u61 61),(R Z6364 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3337,(R Z7048 u74 74),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z827 1),(R Z4715 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1788,(R Z5538 u117 117),Z1788,Z1788⟩,⟨Z2486,Z6664,Z2486,Z2486⟩,⟨Z3603,(R Z7163 u74 74),Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z194,Z3827,(R (R Z7451 u28 28) u52 52),Z194⟩,⟨(R Z1123 u94 94),(R (R Z4883 u12 12) u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1951,Z5766,Z1951,Z1951⟩,⟨Z2738,Z6832,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4030 u12 12) u76 76),Z7636,(R u71 Z370 71)⟩,⟨Z1390,(R (R Z5025 u107 107) u117 117),Z1390,Z1390⟩,⟨Z2161,Z6048,Z2161,Z2161⟩,⟨(R u121 Z3059 121),Z6933,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z693,Z4484,Z7799,Z693⟩,⟨(R u65 Z1694 65),(R Z5299 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2362 62),(R Z6448 u55 55),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3385,(R Z7068 u74 74),Z3385,Z3385⟩⟩,⟨⟨(R u90 Z895 90),(R (R Z4772 u12 12) u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1829,(R Z5562 u117 117),Z1829,Z1829⟩,⟨Z2506,Z6719,Z2506,Z2506⟩,⟨Z3649,Z7219,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,Z7240,(R u1 Z6 1)⟩,⟨Z909,(R (R Z4777 u12 12) u76 76),Z909,Z909⟩,⟨(R Z1842 u52 52),Z5570,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z2521 57),(R Z6729 u52 52),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3835,Z7483,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,(R (R (R Z4890 u12 12) u76 76) u117 117),Z1129,Z1129⟩,⟨Z1956,Z5774,Z1956,Z1956⟩,⟨Z2772,(R Z6839 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4042 u12 12) u76 76),(R Z7647 u28 28),(R u1 Z398 1)⟩,⟨(R u90 Z1424 90),(R Z5032 u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2186 u74 74) u122 122),Z6080,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6944 u52 52),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z4518 u107 107),Z7809,(R (R Z704 u74 74) u94 94)⟩,⟨(R u65 Z1703 65),Z5420,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2377 126),Z6468,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3413,(R Z7077 u74 74),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3713,Z7273,(R u65 Z26 65)⟩,⟨(R u20 Z976 20),(R (R Z4816 u12 12) u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1858,(R Z5672 u107 107),Z1858,Z1858⟩,⟨Z2593,(R (R Z6746 u52 52) u74 74),Z2593,Z2593⟩⟩,⟨⟨Z295,Z3877,(R Z7524 u28 28),Z295⟩,⟨(R u71 Z1175 71),Z4935,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1976,Z5817,Z1976,Z1976⟩,⟨(R (R (R Z2874 u103 103) u117 117) u120 120),Z6866,(R (R (R Z2874 u103 103) u117 117) u120 120),(R (R (R Z2874 u103 103) u117 117) u120 120)⟩⟩,⟨⟨Z509,Z4196,Z7709,Z509⟩,⟨(R Z1498 u94 94),Z5223,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2245,Z6224,Z2245,Z2245⟩,⟨(R u62 Z3192 62),Z6988,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z742 71),Z4567,(R Z7845 u55 55),(R u71 Z742 71)⟩,⟨Z1740,Z5468,Z1740,Z1740⟩,⟨(R u63 Z2411 63),(R Z6528 u52 52),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3469,(R (R Z7105 u52 52) u74 74),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3752,Z7308,(R u1 Z42 1)⟩,⟨(R Z1072 u117 117),(R (R Z4847 u12 12) u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1876,Z5712,Z1876,Z1876⟩,⟨Z2644,Z6779,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z3981 u12 12) u76 76),Z7583,(R u71 Z321 71)⟩,⟨(R u121 Z1274 121),(R Z4975 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2067,(R Z5858 u117 117),Z2067,Z2067⟩,⟨(R u121 Z2954 121),(R Z6890 u74 74),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z625,(R Z4334 u107 107),(R Z7743 u28 28),Z625⟩,⟨(R u96 Z1585 96),(R Z5259 u107 107),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2289 u107 107),Z6304,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R u126 (R u96 Z3303 96) 126),(R Z7020 u52 52),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R u96 Z794 96),Z4628,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1760,Z5497,Z1760,Z1760⟩,⟨Z2461,(R Z6600 u55 55),Z2461,Z2461⟩,⟨Z3530,(R Z7148 u74 74),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3787,(R Z7413 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1101,(R (R (R Z4868 u12 12) u76 76) u107 107),Z1101,Z1101⟩,⟨Z1928,Z5741,Z1928,Z1928⟩,⟨Z2665,Z6811,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4012 u12 12) u76 76),Z7608,(R u7 Z343 7)⟩,⟨Z1372,Z5010,Z1372,Z1372⟩,⟨(R u121 Z2117 121),Z6001,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),Z6912,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z654,Z4399,(R (R Z7762 u28 28) u55 55),Z654⟩,⟨(R u96 (R Z1655 u94 94) 96),(R (R Z5281 u107 107) u117 117),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2342,Z6408,Z2342,Z2342⟩,⟨Z3353,(R Z7055 u74 74),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4740 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1814 u103 103),Z5546,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2493,(R Z6696 u52 52),Z2493,Z2493⟩,⟨Z3613,(R (R Z7170 u52 52) u74 74),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3670,(R Z7250 u28 28),(R u1 Z13 1)⟩,⟨(R u20 Z922 20),(R (R Z4782 u12 12) u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1846,Z5653,Z1846,Z1846⟩,⟨(R u121 Z2541 121),(R Z6734 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z247,Z3859,Z7494,Z247⟩,⟨(R u7 Z1141 7),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1961,(R Z5784 u117 117),Z1961,Z1961⟩,⟨(R u62 Z2781 62),(R Z6844 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4064,(R Z7680 u52 52),(R u65 Z424 65)⟩,⟨Z1449,(R Z5038 u117 117),Z1449,Z1449⟩,⟨Z2196,(R Z6112 u74 74),Z2196,Z2196⟩,⟨Z3114,Z6959,Z3114,Z3114⟩⟩,⟨⟨(R u7 Z713 7),Z4528,(R (R Z7817 u52 52) u55 55),(R u7 Z713 7)⟩,⟨Z1714,Z5424,Z1714,Z1714⟩,⟨(R u126 Z2386 126),Z6484,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,(R Z7082 u74 74),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,Z7278,(R u65 Z30 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R Z4820 u12 12) u76 76),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1862,(R Z5678 u107 107),Z1862,Z1862⟩,⟨Z2602,Z6751,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z302 7),Z3881,Z7547,(R u7 Z302 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z4958,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u7 Z1990 7),Z5823,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u56 Z2894 56),(R Z6876 u52 52),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R Z518 u12 12),Z4210,(R Z7716 u52 52),(R Z518 u12 12)⟩,⟨(R (R Z1521 u26 26) u32 32),Z5227,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨Z2253,Z6244,Z2253,Z2253⟩,⟨(R u126 Z3197 126),(R Z6995 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4575 u117 117),(R Z7849 u52 52),(R u71 Z749 71)⟩,⟨Z1746,(R Z5475 u107 107),Z1746,Z1746⟩,⟨(R u63 Z2418 63),(R Z6553 u28 28),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3501,(R Z7123 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,Z7325,(R u65 Z62 65)⟩,⟨Z1076,(R (R Z4852 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1893,(R Z5718 u107 107),Z1893,Z1893⟩,⟨Z2648,Z6786,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z3991 u12 12) u76 76),(R Z7589 u28 28),(R u71 Z328 71)⟩,⟨(R u121 Z1280 121),(R Z4993 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5957 u74 74),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u121 Z2958 121),(R Z6894 u74 74),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z632,Z4344,(R (R Z7747 u28 28) u55 55),Z632⟩,⟨(R u96 Z1637 96),Z5263,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6324,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3319,(R Z7037 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R u96 Z804 96),Z4650,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1764,(R Z5523 u107 107),Z1764,Z1764⟩,⟨(R Z2477 u64 64),Z6632,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3579,(R Z7154 u74 74),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3803,Z7436,(R Z163 u12 12)⟩,⟨Z1106,(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),Z1106,Z1106⟩,⟨Z1936,(R Z5755 u107 107),Z1936,Z1936⟩,⟨Z2706,(R Z6816 u52 52),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4017 u12 12) u76 76),(R Z7616 u52 52),(R u71 Z363 71)⟩,⟨Z1377,Z5015,Z1377,Z1377⟩,⟨(R Z2131 u107 107),Z6016,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6920,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z664,Z4416,(R (R Z7766 u28 28) u52 52),Z664⟩,⟨(R u1 Z1663 1),Z5287,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2347,Z6420,Z2347,Z2347⟩,⟨Z3373,(R Z7059 u74 74),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4744 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,(R Z5552 u107 107),Z1818,Z1818⟩,⟨Z2499,(R Z6708 u55 55),Z2499,Z2499⟩,⟨Z3635,(R Z7192 u28 28),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,(R (R Z7255 u28 28) u52 52),(R u1 Z17 1)⟩,⟨Z961,(R (R Z4803 u12 12) u76 76),Z961,Z961⟩,⟨Z1850,(R Z5659 u117 117),Z1850,Z1850⟩,⟨Z2560,(R (R Z6738 u28 28) u74 74),Z2560,Z2560⟩⟩,⟨⟨Z269,Z3863,Z7501,Z269⟩,⟨(R u71 Z1161 71),Z4926,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1966,(R Z5794 u107 107),Z1966,Z1966⟩,⟨(R u62 Z2789 62),Z6852,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4084,(R Z7693 u28 28),(R u65 Z431 65)⟩,⟨(R Z1469 u61 61),Z5208,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2207,(R Z6157 u74 74),Z2207,Z2207⟩,⟨(R Z3118 u122 122),Z6971,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z720 7),Z4547,(R Z7828 u52 52),(R u7 Z720 7)⟩,⟨Z1726,Z5443,Z1726,Z1726⟩,⟨(R u126 Z2393 126),Z6500,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3428,(R Z7091 u74 74),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,(R (R Z7292 u52 52) u55 55),(R u65 Z34 65)⟩,⟨Z1032,(R (R Z4838 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1866,(R Z5689 u117 117),Z1866,Z1866⟩,⟨(R Z2610 u122 122),Z6757,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u7 Z308 7),Z3885,(R Z7562 u52 52),(R u7 Z308 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z4964,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2031,Z5830,Z2031,Z2031⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z6881 u52 52),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4247,(R Z7730 u52 52),(R (R Z543 u76 76) u107 107)⟩,⟨(R u63 Z1566 63),(R Z5231 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2264 u12 12),(R Z6256 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3207 126),(R (R Z6999 u28 28) u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z762,(R Z4594 u107 107),Z762,Z762⟩,⟨Z1752,Z5482,Z1752,Z1752⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R Z6568 u28 28) u55 55),(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z3515,(R (R Z7130 u28 28) u74 74),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3775,(R Z7355 u28 28),(R u65 Z68 65)⟩,⟨Z1081,(R (R Z4857 u12 12) u76 76),Z1081,Z1081⟩,⟨(R (R Z1920 u103 103) u117 117),Z5726,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨Z2657,Z6794,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z3995 u12 12) u76 76),(R Z7593 u28 28),(R u7 Z335 7)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5000,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R (R Z2081 u103 103) u120 120),Z5968,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u121 Z2962 121),(R Z6898 u74 74),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z644,Z4363,(R Z7751 u28 28),Z644⟩,⟨(R u96 Z1641 96),Z5270,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2310,Z6352,Z2310,Z2310⟩,⟨Z3326,(R Z7045 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z817 1),Z4666,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1773,Z5535,Z1773,Z1773⟩,⟨Z2481,(R Z6649 u55 55),Z2481,Z2481⟩,⟨Z3594,(R Z7159 u74 74),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3809,(R Z7446 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨Z1115,(R (R Z4878 u12 12) u76 76),Z1115,Z1115⟩,⟨Z1948,Z5762,Z1948,Z1948⟩,⟨(R (R Z2717 u84 84) u120 120),Z6822,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4022 u12 12) u76 76),(R Z7630 u52 52),(R u71 Z367 71)⟩,⟨Z1386,(R Z5021 u107 107),Z1386,Z1386⟩,⟨Z2151,(R Z6032 u74 74),Z2151,Z2151⟩,⟨(R u57 Z3034 57),Z6925,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z669,Z4473,Z7777,Z669⟩,⟨(R u1 Z1675 1),Z5293,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 Z2356 62),Z6440,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3380,(R Z7064 u74 74),Z3380,Z3380⟩⟩,⟨⟨(R u20 Z868 20),(R (R Z4749 u12 12) u76 76),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1823,Z5559,Z1823,Z1823⟩,⟨Z2503,Z6716,Z2503,Z2503⟩,⟨Z3644,Z7198,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,Z7267,(R u65 Z21 65)⟩,⟨(R Z968 u84 84),(R (R (R Z4809 u12 12) u76 76) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1854,Z5665,Z1854,Z1854⟩,⟨(R Z2586 u52 52),(R Z6742 u74 74),(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨Z289,Z3873,Z7515,Z289⟩,⟨(R u71 Z1169 71),Z4930,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1972,(R Z5800 u107 107),Z1972,Z1972⟩,⟨(R u126 Z2816 126),Z6859,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4094,(R Z7703 u52 52),(R (R Z464 u12 12) u26 26)⟩,⟨Z1487,Z5215,Z1487,Z1487⟩,⟨Z2212,Z6192,Z2212,Z2212⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6980 u52 52),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4556 u107 107),(R Z7838 u52 52),(R u71 Z733 71)⟩,⟨Z1734,Z5457,Z1734,Z1734⟩,⟨Z2402,Z6516,Z2402,Z2402⟩,⟨Z3445,(R Z7100 u74 74),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,(R Z7297 u28 28),(R u1 Z38 1)⟩,⟨Z1051,(R (R Z4842 u12 12) u76 76),Z1051,Z1051⟩,⟨Z1870,(R Z5703 u117 117),Z1870,Z1870⟩,⟨(R (R Z2634 u52 52) u55 55),(R Z6762 u52 52),(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩⟩,⟨⟨(R u7 Z317 7),(R Z3939 u107 107),(R Z7568 u28 28),(R u7 Z317 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4971,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u56 Z2044 56),(R Z5843 u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z2945 57),(R Z6886 u74 74),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z609,Z4323,(R (R Z7739 u28 28) u52 52),Z609⟩,⟨(R u96 Z1580 96),Z5251,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2279,Z6281,Z2279,Z2279⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z7012,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z782 u32 32),(R Z4614 u107 107),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1756,Z5489,Z1756,Z1756⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6584,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3522,(R Z7141 u74 74),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3782,Z7370,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R (R Z4862 u12 12) u76 76),Z1088,Z1088⟩,⟨Z1924,Z5733,Z1924,Z1924⟩,⟨Z2661,Z6806,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4006 u12 12) u76 76),(R Z7603 u52 52),(R u7 Z339 7)⟩,⟨Z1358,Z5005,Z1358,Z1358⟩,⟨(R u57 Z2093 57),Z5984,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6902,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z650,Z4390,(R Z7756 u28 28),Z650⟩,⟨(R u96 Z1651 96),Z5275,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2332,Z6368,Z2332,Z2332⟩,⟨Z3339,(R Z7049 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4734 u12 12) u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1790,(R Z5542 u107 107),Z1790,Z1790⟩,⟨Z2487,(R Z6672 u55 55),Z2487,Z2487⟩,⟨Z3608,(R Z7164 u74 74),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3828,(R (R Z7452 u28 28) u55 55),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1124 u94 94),(R (R Z4884 u12 12) u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1952,Z5768,Z1952,Z1952⟩,⟨(R (R Z2740 u55 55) u61 61),Z6833,(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩⟩,⟨⟨Z386,(R (R Z4031 u12 12) u76 76),Z7639,Z386⟩,⟨Z1391,(R Z5027 u107 107),Z1391,Z1391⟩,⟨Z2164,Z6052,Z2164,Z2164⟩,⟨(R (R Z3069 u107 107) u127 127),Z6934,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4486,Z7800,(R (R Z699 u74 74) u94 94)⟩,⟨(R u65 Z1695 65),Z5301,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2364 62),Z6452,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3386,(R Z7069 u74 74),Z3386,Z3386⟩⟩,⟨⟨Z897,(R (R Z4773 u12 12) u76 76),Z897,Z897⟩,⟨Z1831,Z5564,Z1831,Z1831⟩,⟨Z2507,Z6720,Z2507,Z2507⟩,⟨Z3651,Z7220,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3663,Z7241,(R u1 Z7 1)⟩,⟨(R u90 Z910 90),(R (R Z4778 u12 12) u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1843 u52 52),(R Z5573 u117 117),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u57 Z2522 57),(R Z6731 u74 74),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3839,(R Z7484 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z4892 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1957,(R Z5775 u117 117),Z1957,Z1957⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6840 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4043 u12 12) u76 76),(R (R Z7651 u28 28) u55 55),(R u1 Z401 1)⟩,⟨(R u96 Z1427 96),Z5034,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2187 u74 74) u122 122),Z6092,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6950,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z705,(R Z4520 u107 107),(R Z7810 u52 52),Z705⟩,⟨(R u65 Z1704 65),Z5421,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2380 126),Z6472,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3415,(R Z7078 u74 74),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3716,Z7274,(R u65 Z27 65)⟩,⟨(R u20 Z982 20),(R (R (R Z4817 u12 12) u76 76) u107 107),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1859,(R Z5673 u107 107),Z1859,Z1859⟩,⟨Z2596,(R (R Z6747 u55 55) u74 74),Z2596,Z2596⟩⟩,⟨⟨Z296,Z3878,(R Z7526 u28 28),Z296⟩,⟨Z1182,Z4952,Z1182,Z1182⟩,⟨(R u7 Z1981 7),Z5818,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R Z6867 u52 52),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z512,Z4197,Z7712,Z512⟩,⟨(R u62 Z1509 62),Z5224,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2247,(R Z6232 u55 55),Z2247,Z2247⟩,⟨(R u62 Z3193 62),(R Z6990 u52 52),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z745 71),Z4568,(R Z7846 u52 52),(R u71 Z745 71)⟩,⟨Z1741,(R Z5469 u117 117),Z1741,Z1741⟩,⟨(R u63 Z2413 63),(R Z6532 u55 55),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3470,(R Z7107 u74 74),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3754,Z7309,(R u1 Z43 1)⟩,⟨(R Z1073 u117 117),(R (R Z4849 u12 12) u76 76),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1879,(R Z5713 u117 117),Z1879,Z1879⟩,⟨Z2645,Z6780,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z3982 u12 12) u76 76),Z7584,(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),Z4977,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2069,Z5874,Z2069,Z2069⟩,⟨(R u121 Z2955 121),(R (R Z6891 u28 28) u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z628,(R Z4336 u107 107),(R Z7744 u28 28),Z628⟩,⟨Z1590,Z5260,Z1590,Z1590⟩,⟨(R (R Z2290 u76 76) u107 107),Z6308,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z7029 u52 52),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R u96 Z798 96),(R Z4636 u117 117),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1761,(R Z5499 u117 117),Z1761,Z1761⟩,⟨Z2463,Z6608,Z2463,Z2463⟩,⟨Z3531,(R Z7149 u74 74),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3789,Z7415,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1102,(R (R (R Z4869 u12 12) u76 76) u107 107),Z1102,Z1102⟩,⟨Z1931,(R Z5748 u117 117),Z1931,Z1931⟩,⟨Z2694,Z6813,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4014 u12 12) u76 76) u107 107),Z7609,(R u7 Z344 7)⟩,⟨Z1373,(R Z5012 u107 107),Z1373,Z1373⟩,⟨(R u121 Z2119 121),Z6004,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3021 57),Z6913,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z655,Z4400,(R Z7763 u28 28),Z655⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z5283 u107 107),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2344,(R Z6409 u28 28),Z2344,Z2344⟩,⟨Z3355,(R Z7056 u74 74),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4741 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1815 u107 107),(R Z5547 u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2495,(R Z6700 u55 55),Z2495,Z2495⟩,⟨Z3620,Z7173,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3671,(R Z7252 u28 28),(R u1 Z14 1)⟩,⟨(R u20 Z926 20),(R (R Z4799 u12 12) u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1847,(R Z5654 u107 107),Z1847,Z1847⟩,⟨(R u121 Z2542 121),(R Z6735 u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z261,Z3860,Z7496,Z261⟩,⟨(R u7 Z1143 7),Z4922,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1962,(R Z5790 u107 107),Z1962,Z1962⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6845 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4068,(R Z7689 u28 28),(R u65 Z427 65)⟩,⟨Z1450,Z5040,Z1450,Z1450⟩,⟨Z2198,(R Z6120 u74 74),Z2198,Z2198⟩,⟨Z3115,(R Z6961 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z714 7),Z4529,Z7823,(R u7 Z714 7)⟩,⟨Z1720,Z5425,Z1720,Z1720⟩,⟨(R u126 Z2388 126),(R Z6488 u52 52),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3424,(R Z7084 u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3725,Z7283,(R u65 Z31 65)⟩,⟨Z1023,(R (R Z4821 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1863,Z5680,Z1863,Z1863⟩,⟨Z2605,Z6753,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z304 7),Z3882,(R Z7550 u52 52),(R u7 Z304 7)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z4959,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u7 Z1992 7),(R Z5824 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64),Z6878,(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64)⟩⟩,⟨⟨Z519,Z4226,Z7723,Z519⟩,⟨Z1553,Z5228,Z1553,Z1553⟩,⟨Z2254,Z6245,Z2254,Z2254⟩,⟨(R u126 Z3198 126),(R Z6996 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4576 u117 117),(R (R Z7851 u52 52) u55 55),(R u71 Z751 71)⟩,⟨Z1749,(R Z5476 u107 107),Z1749,Z1749⟩,⟨(R u63 Z2420 63),(R Z6556 u28 28),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3503,(R Z7124 u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,Z7332,(R u65 Z64 65)⟩,⟨Z1077,(R (R Z4853 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1897,(R Z5719 u107 107),Z1897,Z1897⟩,⟨Z2649,Z6789,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z3992 u12 12) u76 76),(R Z7590 u28 28),(R u71 Z330 71)⟩,⟨(R u90 Z1316 90),Z4994,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2078 u103 103),(R Z5960 u74 74),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2959 121),(R Z6895 u74 74),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z635,Z4348,(R Z7748 u28 28),Z635⟩,⟨(R u96 Z1638 96),(R Z5264 u117 117),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2294 u76 76),Z6328,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3321,(R Z7038 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R Z806 u76 76),Z4654,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1765,Z5532,Z1765,Z1765⟩,⟨(R Z2478 u64 64),Z6636,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3589,(R Z7155 u74 74),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3805,Z7437,(R (R Z188 u76 76) u84 84)⟩,⟨Z1108,(R (R (R Z4874 u12 12) u76 76) u107 107),Z1108,Z1108⟩,⟨Z1937,(R (R Z5757 u107 107) u117 117),Z1937,Z1937⟩,⟨(R Z2713 u120 120),(R Z6817 u55 55),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4018 u12 12) u76 76),Z7623,(R u71 Z364 71)⟩,⟨Z1378,Z5016,Z1378,Z1378⟩,⟨Z2136,Z6020,Z2136,Z2136⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6921,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z665,Z4469,(R (R Z7767 u28 28) u55 55),Z665⟩,⟨(R u1 Z1666 1),(R Z5288 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2348,Z6424,Z2348,Z2348⟩,⟨Z3375,(R Z7061 u74 74),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4745 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,(R Z5553 u107 107),Z1819,Z1819⟩,⟨Z2500,(R (R Z6712 u52 52) u55 55),Z2500,Z2500⟩,⟨Z3637,Z7194,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R (R Z7256 u28 28) u55 55),(R u1 Z18 1)⟩,⟨(R Z964 u84 84),(R (R (R Z4804 u12 12) u76 76) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1851,Z5661,Z1851,Z1851⟩,⟨(R Z2581 u52 52),(R Z6739 u74 74),(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z270,Z3864,Z7508,Z270⟩,⟨(R u71 Z1163 71),Z4927,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1968,(R Z5796 u107 107),Z1968,Z1968⟩,⟨(R u62 Z2790 62),(R Z6854 u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4088 u107 107),(R (R Z7695 u28 28) u52 52),(R Z436 u74 74)⟩,⟨(R Z1470 u61 61),Z5211,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2208,(R (R Z6168 u55 55) u74 74),Z2208,Z2208⟩,⟨(R Z3119 u122 122),(R Z6972 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4553 u107 107),(R Z7830 u52 52),(R u7 Z722 7)⟩,⟨Z1729,(R Z5450 u117 117),Z1729,Z1729⟩,⟨(R u126 Z2394 126),Z6504,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3430,(R Z7092 u74 74),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z35,Z3732,Z7293,Z35⟩,⟨Z1044,(R (R Z4839 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1867,Z5691,Z1867,Z1867⟩,⟨(R Z2611 u122 122),Z6759,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z309 7),Z3886,(R Z7564 u52 52),(R u7 Z309 7)⟩,⟨Z1235,Z4968,Z1235,Z1235⟩,⟨(R u56 Z2036 56),(R Z5833 u117 117),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z2936 57),(R (R Z6883 u52 52) u55 55),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4315,(R Z7734 u28 28),(R (R Z544 u76 76) u107 107)⟩,⟨(R u63 Z1568 63),Z5233,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2266 u12 12),Z6260,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z7000 u28 28) u55 55),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z773,(R Z4595 u107 107),Z773,Z773⟩,⟨Z1753,(R Z5484 u117 117),Z1753,Z1753⟩,⟨(R (R Z2449 u103 103) u107 107),Z6572,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3517,(R (R Z7132 u28 28) u74 74),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3776,(R Z7357 u28 28),(R u65 Z71 65)⟩,⟨Z1082,(R (R (R Z4859 u12 12) u76 76) u107 107),Z1082,Z1082⟩,⟨(R (R Z1921 u103 103) u117 117),(R Z5728 u117 117),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨Z2658,Z6795,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z3996 u12 12) u76 76),(R Z7594 u28 28),(R u7 Z336 7)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5002,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2083,Z5972,Z2083,Z2083⟩,⟨(R u121 Z2963 121),(R (R Z6899 u52 52) u74 74),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z646,Z4364,(R (R Z7752 u28 28) u52 52),Z646⟩,⟨(R u96 Z1642 96),Z5271,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R Z2316 u61 61),Z6356,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3328,(R Z7046 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z823 1),(R Z4679 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1779,Z5536,Z1779,Z1779⟩,⟨Z2482,(R Z6652 u55 55),Z2482,Z2482⟩,⟨Z3595,(R Z7160 u74 74),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3823,(R Z7448 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z1118,(R (R (R Z4879 u12 12) u76 76) u117 117),Z1118,Z1118⟩,⟨Z1949,Z5763,Z1949,Z1949⟩,⟨(R (R Z2718 u84 84) u120 120),Z6825,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4023 u12 12) u76 76),(R (R Z7632 u52 52) u55 55),(R u71 Z368 71)⟩,⟨Z1388,(R Z5022 u107 107),Z1388,Z1388⟩,⟨Z2157,Z6040,Z2157,Z2157⟩,⟨(R u121 Z3046 121),Z6928,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z670,(R Z4478 u107 107),Z7787,Z670⟩,⟨(R u65 Z1689 65),(R Z5294 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2358 62),(R Z6444 u52 52),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3382,(R Z7065 u74 74),Z3382,Z3382⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4769 u12 12) u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1825,Z5560,Z1825,Z1825⟩,⟨Z2504,Z6717,Z2504,Z2504⟩,⟨Z3645,Z7210,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,Z7268,(R u65 Z22 65)⟩,⟨Z969,(R (R Z4811 u12 12) u76 76),Z969,Z969⟩,⟨Z1855,Z5666,Z1855,Z1855⟩,⟨Z2587,(R Z6743 u74 74),Z2587,Z2587⟩⟩,⟨⟨Z292,Z3874,Z7518,Z292⟩,⟨(R u71 Z1171 71),Z4931,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1973,(R (R Z5803 u107 107) u117 117),Z1973,Z1973⟩,⟨(R u126 Z2818 126),(R Z6861 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4100,Z7705,(R (R Z466 u12 12) u26 26)⟩,⟨(R Z1495 u94 94),Z5217,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2242,Z6200,Z2242,Z2242⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6982 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z736 71),Z4562,(R (R Z7842 u52 52) u55 55),(R u71 Z736 71)⟩,⟨Z1735,Z5458,Z1735,Z1735⟩,⟨(R u63 Z2404 63),Z6520,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3446,(R Z7102 u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3738,Z7298,(R u1 Z39 1)⟩,⟨Z1054,(R (R Z4843 u12 12) u76 76),Z1054,Z1054⟩,⟨Z1871,Z5709,Z1871,Z1871⟩,⟨(R (R Z2635 u52 52) u55 55),Z6767,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩⟩,⟨⟨(R u71 Z318 71),Z3967,Z7572,(R u71 Z318 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z4972,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u56 Z2047 56),Z5845,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z2946 57),(R Z6887 u74 74),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z620,Z4324,(R (R Z7740 u28 28) u55 55),Z620⟩,⟨(R u96 Z1581 96),(R Z5254 u117 117),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2280,Z6284,Z2280,Z2280⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7017,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z4624,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1757,(R Z5490 u117 117),Z1757,Z1757⟩,⟨Z2454,Z6588,Z2454,Z2454⟩,⟨Z3524,(R (R Z7143 u52 52) u74 74),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3783,Z7379,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1098,(R (R Z4863 u12 12) u76 76),Z1098,Z1098⟩,⟨Z1925,(R Z5734 u117 117),Z1925,Z1925⟩,⟨Z2662,Z6807,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4008 u12 12) u76 76),(R Z7604 u55 55),(R u7 Z340 7)⟩,⟨Z1361,Z5006,Z1361,Z1361⟩,⟨(R u57 Z2095 57),Z5988,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6907 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z651,Z4392,(R Z7759 u28 28),Z651⟩,⟨(R u96 Z1652 96),(R Z5277 u107 107),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2334,Z6380,Z2334,Z2334⟩,⟨Z3341,(R Z7050 u74 74),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4736 u12 12) u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1791,Z5543,Z1791,Z1791⟩,⟨Z2488,Z6680,Z2488,Z2488⟩,⟨Z3609,(R (R Z7165 u52 52) u74 74),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3829,Z7454,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1126 u94 94),(R (R (R Z4885 u12 12) u76 76) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1953,Z5769,Z1953,Z1953⟩,⟨(R (R Z2741 u55 55) u61 61),Z6835,(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩⟩,⟨⟨Z387,(R (R Z4032 u12 12) u76 76),(R Z7641 u52 52),Z387⟩,⟨Z1392,Z5029,Z1392,Z1392⟩,⟨Z2173,Z6056,Z2173,Z2173⟩,⟨Z3071,Z6937,Z3071,Z3071⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z4498 u117 117),(R Z7801 u52 52),(R (R Z701 u74 74) u94 94)⟩,⟨(R u65 Z1698 65),(R Z5303 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2365 62),(R Z6456 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3388,(R Z7070 u74 74),Z3388,Z3388⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z4774 u12 12) u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1833,Z5566,Z1833,Z1833⟩,⟨(R u57 Z2509 57),(R Z6721 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3653,Z7222,Z3653,Z3653⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36117 ok36117)
