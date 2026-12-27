import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s23602 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15301640250) (lf 57349) (lf 57349)) (node (lf 129753983303844) (lf 12752191496) (lf 129753983303844) (lf 129753983303844)) (lf 12691792317210304249880) (lf 3227927)) (node (node (lf 95118293049477) (lf 9150593979034708475980) (lf 95118293049477) (lf 95118293049477)) (node (lf 14161633475) (lf 7453250294686092181516) (lf 14161633475) (lf 14161633475)) (lf 1013431976714698912) (lf 3424615)) (node (node (lf 12282224791) (lf 1130496975293464602) (lf 12282224791) (lf 12282224791)) (node (lf 1663051) (lf 127553415872534) (lf 1663051) (lf 1663051)) (lf 61030076604459) (lf 15033171979)) (node (node (lf 14966579351) (lf 1130534363252768862) (lf 14966579351) (lf 14966579351)) (node (lf 8781650092566125297862) (lf 936839987864404006) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2023607) (lf 109961632350236))) (node (node (node (lf 1204359) (lf 126457528238156) (lf 1204359) (lf 1204359)) (node (lf 12282388627) (lf 909834881834975240) (lf 12282388627) (lf 12282388627)) (lf 9224371956933029675162) (lf 3162411)) (node (node (lf 1695889) (lf 1117019159479009382) (lf 1695889) (lf 1695889)) (node (lf 125907840311491) (lf 855766402504769556) (lf 125907840311491) (lf 125907840311491)) (lf 13134604257418382426180) (lf 3424633)) (node (node (lf 50031738740763) (lf 138001461313572) (lf 50031738740763) (lf 50031738740763)) (node (lf 44535388921869) (lf 7305658338692754096160) (lf 44535388921869) (lf 44535388921869)) (lf 130307430383788) (lf 1117018061242564708)) (node (node (lf 11476967587) (lf 882786895388639240) (lf 11476967587) (lf 11476967587)) (node (lf 6107603027) (lf 936859785516154954) (lf 6107603027) (lf 6107603027)) (lf 893021) (lf 9150503880653881835548))) (node (node (node (lf 4630683653) (lf 15033253984) (lf 4630683653) (lf 4630683653)) (node (lf 105015777091735) (lf 15569977352) (lf 105015777091735) (lf 105015777091735)) (lf 14832853205) (lf 3342663)) (node (node (lf 1812111379) (lf 138003608223752) (lf 1812111379) (lf 1812111379)) (node (lf 8412670172896167501956) (lf 7674584206371291693076) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 65427854647335) (lf 3441023)) (node (node (lf 33537050976269) (lf 138001461362730) (lf 33537050976269) (lf 33537050976269)) (node (lf 114912724033677) (lf 7305658340891777351716) (lf 114912724033677) (lf 114912724033677)) (lf 958563) (lf 12214255640)) (node (node (lf 125905692565637) (lf 127553415331848) (lf 125905692565637) (lf 125905692565637)) (node (lf 102762974726246480931749908) (lf 891820484265033796) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 17249009888) (lf 15033794656))) (node (node (node (lf 4899151881) (lf 9150593976835685220424) (lf 4899151881) (lf 4899151881)) (node (lf 12819284142) (lf 855768600991186956) (lf 12819284142) (lf 12819284142)) (lf 1008928926708908190) (lf 3277145)) (node (node (lf 10182981044251920580612) (lf 1130491477466808342) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 48933166964805) (lf 1044949472692011028) (lf 48933166964805) (lf 48933166964805)) (lf 9076870068535266394310) (lf 136348502523928)) (node (node (lf 990879889489035404) (lf 138003609010270) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5302214727) (lf 909828290939273254) (lf 5302214727) (lf 5302214727)) (lf 1728691) (lf 1035944469373550616)) (node (node (lf 2617548809) (lf 104464610787336) (lf 2617548809) (lf 2617548809)) (node (lf 135254830104774) (lf 1071967769371279434) (lf 135254830104774) (lf 135254830104774)) (lf 3178765) (lf 116560447045686)))) (node (node (node (node (lf 548871) (lf 126450951569466) (lf 548871) (lf 548871)) (node (lf 11745452199) (lf 114361557975048) (lf 11745452199) (lf 11745452199)) (lf 1794139) (lf 3522841)) (node (node (lf 6346382602072256233604) (lf 981901274113589332) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 55531042021443) (lf 936849886958714892) (lf 55531042021443) (lf 55531042021443)) (lf 1153045214430625952) (lf 3441003)) (node (node (lf 48929945346069) (lf 1130514567479771162) (lf 48929945346069) (lf 48929945346069)) (node (lf 99740291179273090748661770) (lf 828753601236353050) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13355929156955920744490) (lf 15435874315)) (node (node (lf 1297089471455674392) (lf 720652908340805640) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 6510223433) (lf 909820589123387434) (lf 6510223433) (lf 6510223433)) (lf 1693419988264583256) (lf 123155772080156))) (node (node (node (lf 1597579) (lf 123159530176596) (lf 1597579) (lf 1597579)) (node (lf 12416491669) (lf 127556502716424) (lf 12416491669) (lf 12416491669)) (lf 1810525) (lf 3424567)) (node (node (lf 1302663) (lf 137999044263944) (lf 1302663) (lf 1302663)) (node (lf 125908377215173) (lf 6272586620770541846548) (lf 125908377215173) (lf 125908377215173)) (lf 128108474425509) (lf 3187075)) (node (node (lf 711654513434574986) (lf 1130496976098770982) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 100344827939109294114947084) (lf 936849888300892192) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 909415) (lf 94568469200920)) (node (node (lf 12013854883) (lf 81369766199304) (lf 12013854883) (lf 12013854883)) (node (lf 14295916739) (lf 130857454469230) (lf 14295916739) (lf 14295916739)) (lf 2105595) (lf 8486484144393913319452))) (node (node (node (lf 13221601413) (lf 136354743648356) (lf 13221601413) (lf 13221601413)) (node (lf 135802102669463) (lf 6124985642184786214924) (lf 135802102669463) (lf 135802102669463)) (lf 15101305037) (lf 3375437)) (node (node (lf 12013707411) (lf 1130494775330652172) (lf 12013707411) (lf 12013707411)) (node (lf 98531217785703672605851654) (lf 8191102047635353419796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 128108608643271) (lf 85770966892568)) (node (node (lf 88521223397525) (lf 138004279935018) (lf 88521223397525) (lf 88521223397525)) (node (lf 130305886822541) (lf 936853187104210980) (lf 130305886822541) (lf 130305886822541)) (lf 811091) (lf 14227767320)) (node (node (lf 3691307043) (lf 882790193923571720) (lf 3691307043) (lf 3691307043)) (node (lf 120960574963908) (lf 936856480538820676) (lf 120960574963908) (lf 120960574963908)) (lf 3260675) (lf 16644407416))) (node (node (node (lf 221195) (lf 8043735291414593568844) (lf 221195) (lf 221195)) (node (lf 1597507) (lf 7674539165976971395084) (lf 1597507) (lf 1597507)) (lf 53332689952801) (lf 3490139)) (node (node (lf 14295408787) (lf 138001058545686) (lf 14295408787) (lf 14295408787)) (node (lf 48933166964745) (lf 720658409657204758) (lf 48933166964745) (lf 48933166964745)) (lf 9076870068535266164902) (lf 116559775957003)) (node (node (lf 6375612447) (lf 1130512371275055172) (lf 6375612447) (lf 6375612447)) (node (lf 7449731143) (lf 127555698212902) (lf 7449731143) (lf 7449731143)) (lf 958549) (lf 1026943867054456856)) (node (node (lf 1342130965958639626) (lf 90165859352584) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 135254830006422) (lf 127558247759960) (lf 135254830006422) (lf 135254830006422)) (lf 3326221) (lf 126456051843126)))) (node (node (node (node (lf 548883) (lf 125357748158536) (lf 548883) (lf 548883)) (node (lf 16040452263) (lf 107764890763272) (lf 16040452263) (lf 16040452263)) (lf 12765570287955624935450) (lf 3277083)) (node (node (lf 253963) (lf 1008922871877861460) (lf 253963) (lf 253963)) (node (lf 55531042086981) (lf 882782498684698636) (lf 55531042086981) (lf 55531042086981)) (lf 7181492323) (lf 3375473)) (node (node (lf 18143619751945) (lf 1130496975696117792) (lf 18143619751945) (lf 18143619751945)) (node (lf 120410282221763) (lf 765696604954247194) (lf 120410282221763) (lf 120410282221763)) (lf 7315742821) (lf 16643981323)) (node (node (lf 1008894837821505680) (lf 909804095508938760) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 123709085556881) (lf 891820490707484740) (lf 123709085556881) (lf 123709085556881)) (lf 136905775456441) (lf 136349911810076))) (node (node (node (lf 7158066364012550996100) (lf 136353669906516) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11946721428) (lf 108857557303304) (lf 11946721428) (lf 11946721428)) (lf 6241869853) (lf 3195205)) (node (node (lf 1695903) (lf 138000118136840) (lf 1695903) (lf 1695903)) (node (lf 117111747289221) (lf 7674539170375017906196) (lf 117111747289221) (lf 117111747289221)) (lf 128108474179749) (lf 3416479)) (node (node (lf 981871590588432522) (lf 1130511269750145062) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 130306155323595) (lf 127556100816928) (lf 130306155323595) (lf 130306155323595)) (lf 16040902830) (lf 981870486713761816)) (node (node (lf 8338730055520019054755) (lf 738672804676943880) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1728659) (lf 936857586895552582) (lf 1728659) (lf 1728659)) (lf 2105565) (lf 1116978477548781596))) (node (node (node (lf 1105927) (lf 7822338331533634011208) (lf 1105927) (lf 1105927)) (node (lf 9076653869361651925158) (lf 666609716570521612) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14832738461) (lf 3244369)) (node (node (lf 14161207443) (lf 1130514566540247052) (lf 14161207443) (lf 14161207443)) (node (lf 13490512067) (lf 127556100718612) (lf 13490512067) (lf 13490512067)) (lf 131407277777063) (lf 112159246352408)) (node (node (lf 88521223348365) (lf 138002669437008) (lf 88521223348365) (lf 88521223348365)) (node (lf 8707854109071898132620) (lf 936838888352776228) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2023651) (lf 868376)) (node (node (lf 127005875298467) (lf 747685501624123400) (lf 127005875298467) (lf 127005875298467)) (node (lf 120960574849172) (lf 1071984267817238596) (lf 120960574849172) (lf 120960574849172)) (lf 3482023) (lf 1117004869317623884))) (node (node (node (lf 1269899) (lf 9150539935839179931724) (lf 1269899) (lf 1269899)) (node (lf 6644359235) (lf 7674566187574735667212) (lf 6644359235) (lf 6644359235)) (lf 12986944727638820388896) (lf 3514795)) (node (node (lf 14295408773) (lf 1130514567211335702) (lf 14295408773) (lf 14295408773)) (node (lf 48933703852041) (lf 7305658333195195957270) (lf 48933703852041) (lf 48933703852041)) (lf 136904835915977) (lf 13422878792)) (node (node (lf 10805829787) (lf 1130525565549002822) (lf 10805829787) (lf 10805829787)) (node (lf 14966989007) (lf 127556100866086) (lf 14966989007) (lf 14966989007)) (lf 974951) (lf 11544002588)) (node (node (lf 95669055742090) (lf 882796790993436680) (lf 95669055742090) (lf 95669055742090)) (lf 53332287332377) (lf 3260687) (lf 8265060179407863906358)))) (node (node (node (node (lf 1138821) (lf 116561923440716) (lf 1138821) (lf 1138821)) (node (lf 1499315) (lf 122058542137352) (lf 1499315) (lf 1499315)) (lf 122610245066907) (lf 3244321)) (node (node (lf 1187979) (lf 9150612001129799385178) (lf 1187979) (lf 1187979)) (node (lf 112713432342723) (lf 909804096448970764) (lf 112713432342723) (lf 112713432342723)) (lf 15504007363) (lf 3482023)) (node (node (lf 10330573015638421454868) (lf 1130514567882424352) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 981896882577490058) (lf 909811793030365210) (lf 981896882577490058) (lf 981896882577490058)) (lf 7315693645) (lf 1117009264881107028)) (node (node (lf 123156108116112) (lf 693635708220506120) (lf 123156108116112) (lf 123156108116112)) (node (lf 1008921229322190992) (lf 127556503666756) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 140754200477880) (lf 9150485866255372320796))) (node (node (node (lf 4630585349) (lf 14630600794) (lf 4630585349) (lf 4630585349)) (node (lf 1396180759362289686) (lf 127556905418760) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 6241820749) (lf 3211591)) (node (node (lf 14026940557) (lf 138001997414408) (lf 14026940557) (lf 14026940557)) (node (lf 7822338331541218279556) (lf 7305631310497920057364) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1062975421309026468) (lf 3539325)) (node (node (lf 15944730714125) (lf 137999850078246) (lf 15944730714125) (lf 15944730714125)) (node (lf 112713566560397) (lf 127554086961184) (lf 112713566560397) (lf 112713566560397)) (lf 131407076245678) (lf 1409048)) (node (node (lf 125905692565667) (lf 882787994900283400) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933972254741) (lf 15570813016) (lf 48933972254741) (lf 48933972254741)) (lf 25636552814) (lf 13423181896))) (node (node (node (lf 581639) (lf 8265096218100487585864) (lf 581639) (lf 581639)) (node (lf 16711622839) (lf 675616915825278988) (lf 16711622839) (lf 16711622839)) (lf 6376087583) (lf 3490133)) (node (node (lf 1220629) (lf 1130494775867523092) (lf 1220629) (lf 1220629)) (node (lf 15503843527) (lf 8191237155624174780436) (lf 15503843527) (lf 15503843527)) (lf 127008828350631) (lf 123154631229464)) (node (node (lf 720662262378037388) (lf 138001998397510) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5436465227) (lf 828755801064947750) (lf 5436465227) (lf 5436465227)) (lf 2056403) (lf 1008916274136809496)) (node (node (lf 1035927981061849222) (lf 891800691847462920) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16577716423) (lf 1044949476047454278) (lf 16577716423) (lf 16577716423)) (lf 3211529) (lf 1117018063457157220))) (node (node (node (lf 1206980094170578948) (lf 9150566957436944203852) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 15235326147) (lf 7231871351402665394188) (lf 15235326147) (lf 15235326147)) (lf 141302345490593) (lf 3424613)) (node (node (lf 10256524826167014998022) (lf 1130534358420930582) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 128107132035269) (lf 127556100734998) (lf 128107132035269) (lf 128107132035269)) (lf 128108541542600) (lf 14227767307)) (node (node (lf 10671579287) (lf 1130525565817438282) (lf 10671579287) (lf 10671579287)) (node (lf 16040714443) (lf 891803991590617126) (lf 16040714443) (lf 16040714443)) (lf 2040055) (lf 1116987276057837596)) (node (node (lf 130303739125925) (lf 127554489204744) (lf 130303739125925) (lf 130303739125925)) (lf 66526963769417) (lf 3227925) (lf 13690830906))))) (node (node (node (node (node (lf 90117) (lf 868410) (lf 90117) (lf 90117)) (node (lf 129753983303820) (lf 107764488110088) (lf 129753983303820) (lf 129753983303820)) (lf 12691900403601361141784) (lf 3277079)) (node (node (lf 112710479093893) (lf 8486529206778466173004) (lf 112710479093893) (lf 112710479093893)) (node (lf 15235375299) (lf 765688908372852748) (lf 15235375299) (lf 15235375299)) (lf 1153045214564941984) (lf 3457383)) (node (node (lf 819742003734659206) (lf 138001058578458) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 58829979623499) (lf 7231844337501482516506) (lf 58829979623499) (lf 58829979623499)) (lf 13355938164705535475786) (lf 15301927012)) (node (node (lf 14966841503) (lf 138004683096174) (lf 14966841503) (lf 14966841503)) (node (lf 1712209) (lf 999890383050309670) (lf 1712209) (lf 1712209)) (lf 2039929) (lf 112160655638556))) (node (node (node (lf 1597575) (lf 13691076684) (lf 1597575) (lf 1597575)) (node (lf 12416606373) (lf 936856480001851400) (lf 12416606373) (lf 12416606373)) (lf 9224371956933029609626) (lf 3195179)) (node (node (lf 1302667) (lf 137998104625160) (lf 1302667) (lf 1302667)) (node (lf 125908377182403) (lf 7305586274501646270484) (lf 125908377182403) (lf 125908377182403)) (lf 13134604257418382426148) (lf 3449251)) (node (node (lf 85232590831888008332066826) (lf 1130514568150859812) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 42336231399437) (lf 1044926383752790048) (lf 42336231399437) (lf 42336231399437)) (lf 1957999) (lf 1117019160485757030)) (node (node (lf 12013838499) (lf 891794094777597960) (lf 12013838499) (lf 12013838499)) (node (lf 5704933395) (lf 114361558040656) (lf 5704933395) (lf 5704933395)) (lf 892989) (lf 8043735265026314502172))) (node (node (node (lf 4630814725) (lf 136354475212896) (lf 4630814725) (lf 4630814725)) (node (lf 135802505339063) (lf 130849266401288) (lf 135802505339063) (lf 135802505339063)) (lf 14832853197) (lf 3162443)) (node (node (lf 1812127763) (lf 16846225416) (lf 1812127763) (lf 1812127763)) (node (lf 1630279) (lf 8191093040436098662420) (lf 1630279) (lf 1630279)) (lf 13208400242012121219142) (lf 3473791)) (node (node (lf 51129237020685) (lf 1130512369530224682) (lf 51129237020685) (lf 51129237020685)) (node (lf 121510062301325) (lf 747687704002871332) (lf 121510062301325) (lf 121510062301325)) (lf 974947) (lf 1008906378532012056)) (node (node (lf 15369281669) (lf 720660604922314760) (lf 15369281669) (lf 15369281669)) (node (lf 102762974726248130400518164) (lf 8191246189211708604484) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3219847) (lf 15302230116))) (node (node (node (lf 9740205143286557491204) (lf 9150611991234194735176) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12819284126) (lf 7231817308207136849932) (lf 12819284126) (lf 12819284126)) (lf 1843297) (lf 3342681)) (node (node (lf 10182981046451145187332) (lf 1130493676490096662) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 40136939708425) (lf 127553281654804) (lf 40136939708425) (lf 40136939708425)) (lf 9076870068535266394278) (lf 136348770959384)) (node (node (lf 1302559) (lf 16846225598) (lf 1302559) (lf 1302559)) (node (lf 6375989323) (lf 936849888703545382) (lf 6375989323) (lf 6375989323)) (lf 1126035161941164210) (lf 1117009263874179096)) (node (node (lf 319497) (lf 882795691481792520) (lf 319497) (lf 319497)) (node (lf 122059885166742) (lf 1071984268219891786) (lf 122059885166742) (lf 122059885166742)) (lf 3195149) (lf 119858981978166)))) (node (node (node (node (lf 155659) (lf 136347495776314) (lf 155659) (lf 155659)) (node (lf 12819226795) (lf 12348751880) (lf 12819226795) (lf 12819226795)) (lf 52233044189259) (lf 3162395)) (node (node (lf 7526974222789667537028) (lf 9150566961834990714964) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 46734412161093) (lf 909831587729326092) (lf 46734412161093) (lf 46734412161093)) (lf 1859683) (lf 3457387)) (node (node (lf 18143619768329) (lf 1130534358689366042) (lf 18143619768329) (lf 18143619768329)) (node (lf 99740291233317385855918090) (lf 7305658335394219212826) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 13355938164155175485482) (lf 868363)) (node (node (lf 123705863954589) (lf 765688905285599240) (lf 123705863954589) (lf 123705863954589)) (node (lf 12396644407632502292552) (lf 114361961480272) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 206716307144792) (lf 125354795368476))) (node (node (node (lf 1335443) (lf 125358553464916) (lf 1335443) (lf 1335443)) (node (lf 12349489316) (lf 1071964470836232200) (lf 12349489316) (lf 12349489316)) (lf 6510321755) (lf 3522875)) (node (node (lf 1433735) (lf 137999446966280) (lf 1433735) (lf 1433735)) (node (lf 117111478853765) (lf 7231817312605183361044) (lf 117111478853765) (lf 117111478853765)) (lf 125909316706469) (lf 3219847)) (node (node (lf 8043492070650799079562) (lf 101166210785318) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 100344827939109294114897932) (lf 101165807894560) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 909391) (lf 10469212184)) (node (node (lf 15235080355) (lf 999880487445102600) (lf 15235080355) (lf 15235080355)) (node (lf 14295916691) (lf 891820491110137924) (lf 14295916691) (lf 14295916691)) (lf 2056429) (lf 981870487788011548))) (node (node (node (lf 11074183301) (lf 15435907174) (lf 11074183301) (lf 11074183301)) (node (lf 105015642841239) (lf 828743704692031500) (lf 105015642841239) (lf 105015642841239)) (lf 15101304989) (lf 3457357)) (node (node (lf 14161191059) (lf 1130496974353940492) (lf 14161191059) (lf 14161191059)) (node (lf 12027736542807803314182) (lf 7453250299084138692628) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 128108608643239) (lf 11543863320)) (node (node (lf 88521223397517) (lf 16845881528) (lf 88521223397517) (lf 88521223397517)) (node (lf 8707854109071898132676) (lf 127556100849700) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 811059) (lf 14630469656)) (node (node (lf 6912663591) (lf 891797393312530440) (lf 6912663591) (lf 6912663591)) (node (lf 120960574963860) (lf 1044949475913236548) (lf 120960574963860) (lf 120960574963860)) (lf 3285391) (lf 954873083708735560))) (node (node (node (lf 352267) (lf 8412670172889455689804) (lf 352267) (lf 352267)) (node (lf 4765294659) (lf 693631314334793740) (lf 4765294659) (lf 4765294659)) (lf 53332287299617) (lf 3277151)) (node (node (lf 10537312389) (lf 138001461198870) (lf 10537312389) (lf 10537312389)) (node (lf 48933703852101) (lf 1044923084546768918) (lf 48933703852101) (lf 48933703852101)) (lf 9076870067985174806694) (lf 11543863402)) (node (node (lf 2080595991) (lf 1130514570432561222) (lf 2080595991) (lf 2080595991)) (node (lf 7449862223) (lf 1071957877524906022) (lf 7449862223) (lf 7449862223)) (lf 991351) (lf 1035951066443415576)) (node (node (lf 10994736881380117200906) (lf 127554354970632) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1108007568218308758) (lf 3162383) (lf 12214681654)))) (node (node (node (node (lf 548899) (lf 126457259802696) (lf 548899) (lf 548899)) (node (lf 16040583343) (lf 108864402407432) (lf 16040583343) (lf 16040583343)) (lf 12765561280206010400794) (lf 3522845)) (node (node (lf 647179) (lf 9150593983432754987092) (lf 647179) (lf 647179)) (node (lf 55531042021381) (lf 7453376395475658784780) (lf 55531042021381) (lf 55531042021381)) (lf 15504023779) (lf 3408241)) (node (node (lf 48930482233365) (lf 138001058627616) (lf 48930482233365) (lf 48930482233365)) (node (lf 8043708269824413548682) (lf 7305793443383040573466) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7315742797) (lf 16644137080)) (node (node (lf 123156108132508) (lf 936825693675814920) (lf 123156108132508) (lf 123156108132508)) (node (lf 1008921229322191048) (lf 909834889216999492) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 141303956185273) (lf 7822320292945868685340))) (node (node (node (lf 872488965) (lf 123159932829786) (lf 872488965) (lf 872488965)) (node (lf 12349374612) (lf 999907975236206600) (lf 12349374612) (lf 12349374612)) (lf 6510321749) (lf 3227973)) (node (node (lf 1695919) (lf 16845832200) (lf 1695919) (lf 1695919)) (node (lf 125907840311429) (lf 693635712381304852) (lf 125907840311429) (lf 125907840311429)) (lf 1062977070778040516) (lf 3441021)) (node (node (lf 1286173) (lf 1130512369261789222) (lf 1286173) (lf 1286173)) (node (lf 114912724082829) (lf 882793493800976416) (lf 114912724082829) (lf 114912724082829)) (lf 131407076245678) (lf 1008892084880637976)) (node (node (lf 1351717) (lf 747680004065902600) (lf 1351717) (lf 1351717)) (node (lf 14698569923) (lf 108864402554950) (lf 14698569923) (lf 14698569923)) (lf 1941725) (lf 1409082))) (node (node (node (lf 73735) (lf 8265060189303468556360) (lf 73735) (lf 73735)) (node (lf 9076653869361651925142) (lf 5682272791614206427148) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8265136760400524181660) (lf 3342673)) (node (node (lf 12013756563) (lf 1130485979774369812) (lf 12013756563) (lf 12013756563)) (node (lf 13893181639) (lf 7305793440084505690132) (lf 13893181639) (lf 13893181639)) (lf 135805324288199) (lf 116557292929048)) (node (node (lf 121506840682645) (lf 138003608961118) (lf 121506840682645) (lf 121506840682645)) (node (lf 8707854107422429315212) (lf 127554355396644) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023635) (lf 16643981336)) (node (node (lf 127005875364007) (lf 101165807435784) (lf 127005875364007) (lf 127005875364007)) (node (lf 14967005383) (lf 1044946177512521798) (lf 14967005383) (lf 14967005383)) (lf 3514795) (lf 1117009267364134996))) (node (node (node (lf 1400971) (lf 8265123241897275113548) (lf 1400971) (lf 1400971)) (node (lf 13356277955) (lf 720652912099065868) (lf 13356277955) (lf 13356277955)) (lf 123710025212113) (lf 3539297)) (node (node (lf 954848892909928580) (lf 1130517865746268182) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 114912455614661) (lf 104465953898518) (lf 114912455614661) (lf 114912455614661)) (lf 136904835899593) (lf 13422362635)) (node (node (lf 10805829783) (lf 138004280164422) (lf 10805829783) (lf 10805829783)) (node (lf 16040730831) (lf 7305793449980110340134) (lf 16040730831) (lf 16040730831)) (lf 974903) (lf 900814493943660572)) (node (node (lf 94569476931722) (lf 891803990382395400) (lf 94569476931722) (lf 94569476931722)) (lf 66526426865737) (lf 3326223) (lf 8265096208204882935862)))) (node (node (node (node (lf 1204357) (lf 119860458373196) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 15570812936) (lf 1466531) (lf 1466531)) (lf 122610245001371) (lf 3277089)) (node (node (lf 1187975) (lf 1035947768177016922) (lf 1187975) (lf 1187975)) (node (lf 117111478853827) (lf 8781559983183671934988) (lf 117111478853827) (lf 117111478853827)) (lf 15504007331) (lf 3252619)) (node (node (lf 10330573015638421438472) (lf 137999447425056) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 981897982089117834) (lf 6125057710773940551712) (lf 981897982089117834) (lf 981897982089117834)) (lf 15906676941) (lf 1117012563684425818)) (node (node (lf 1335331) (lf 720657306387382280) (lf 1335331) (lf 1335331)) (node (lf 1008921229322158224) (lf 936857586492899398) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 136905708339384) (lf 8043699236229295472668))) (node (node (node (lf 1409392645) (lf 136354072559706) (lf 1409392645) (lf 1409392645)) (node (lf 101717107957927) (lf 114355115524104) (lf 101717107957927) (lf 101717107957927)) (lf 6241820701) (lf 3227975)) (node (node (lf 14027071633) (lf 138002265882632) (lf 14027071633) (lf 14027071633)) (node (lf 8412634141899923931268) (lf 7674566191972782178324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1062977070777794724) (lf 3359103)) (node (node (lf 18143888187405) (lf 1130525563401519142) (lf 18143888187405) (lf 18143888187405)) (node (lf 130305886871693) (lf 1044957170078826528) (lf 130305886871693) (lf 130305886871693)) (lf 909393) (lf 109962706092056)) (node (node (lf 15369281699) (lf 891795194289242120) (lf 15369281699) (lf 15369281699)) (node (lf 102762974726248130400632900) (lf 127558248546398) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 25636552798) (lf 13691617356))) (node (node (node (lf 1237127) (lf 8486457146985404858440) (lf 1237127) (lf 1237127)) (node (lf 16644513974) (lf 6051225687487578062860) (lf 16644513974) (lf 16644513974)) (lf 12913153249393756454942) (lf 3178841)) (node (node (lf 46731190542357) (lf 138001461182484) (lf 46731190542357) (lf 46731190542357)) (node (lf 8486430125394151096454) (lf 7674737328758622568468) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 135805726941383) (lf 125353654517784)) (node (node (lf 990879889489084564) (lf 138002266832970) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5436465223) (lf 104465954029606) (lf 5436465223) (lf 5436465223)) (lf 2056371) (lf 1117002666804314136)) (node (node (lf 1035927981531652230) (lf 87966836064264) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966907031) (lf 999907975236354118) (lf 14966907031) (lf 14966907031)) (lf 3227913) (lf 126455380787302))) (node (node (node (lf 9887797112474035109892) (lf 8412724216084984234060) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 13624729795) (lf 7453232280287582666764) (lf 13624729795) (lf 13624729795)) (lf 123709890896033) (lf 3457381)) (node (node (lf 10256632915856673923078) (lf 1130491477735243802) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 114362699792580) (lf 882787996242837526) (lf 114362699792580) (lf 114362699792580)) (lf 1117020816129425608) (lf 14630469639)) (node (node (lf 12819095707) (lf 1130534361910591562) (lf 12819095707) (lf 12819095707)) (node (lf 14966972615) (lf 8191246172719034187814) (lf 14966972615) (lf 14966972615)) (lf 16712130743) (lf 100066027552796)) (node (node (lf 130303739125901) (lf 1071947978161569800) (lf 130303739125901) (lf 130303739125901)) (lf 53332287234073) (lf 3326229) (lf 14227767354))))) (node (node (node (node (node (lf 155653) (lf 16643981370) (lf 155653) (lf 155653)) (node (lf 1062944631225090188) (lf 108863999754248) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 12691900407449987383320) (lf 3326231)) (node (node (lf 112711552835717) (lf 1026932872340865100) (lf 112711552835717) (lf 112711552835717)) (node (lf 8338874188302428700867) (lf 882806691430170636) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9445746397716005126304) (lf 3359083)) (node (node (lf 18143619768341) (lf 138001461231642) (lf 18143619768341) (lf 18143619768341)) (node (lf 58829979639883) (lf 7674566195271317061658) (lf 58829979639883) (lf 58829979639883)) (lf 13355938164705535475754) (lf 15301640203)) (node (node (lf 53328528777241) (lf 666609712007053320) (lf 53328528777241) (lf 53328528777241)) (node (lf 5436448841) (lf 127554489614374) (lf 5436448841) (lf 5436448841)) (lf 1693419988264583256) (lf 116558702215196))) (node (node (node (lf 1204363) (lf 136353133035596) (lf 1204363) (lf 1204363)) (node (lf 12416606357) (lf 107758045659144) (lf 12416606357) (lf 12416606357)) (lf 9224362949183415074970) (lf 3244331)) (node (node (lf 1433739) (lf 137998641561608) (lf 1433739) (lf 1433739)) (node (lf 117111747322053) (lf 675621313871790100) (lf 117111747322053) (lf 117111747322053)) (lf 13134604257418382180388) (lf 3473785)) (node (node (lf 120407194837147) (lf 1130525563267301412) (lf 120407194837147) (lf 120407194837147)) (node (lf 59928820162629) (lf 7453250305681208459296) (lf 59928820162629) (lf 59928820162629)) (lf 7449960551) (lf 1117019160754192486)) (node (node (lf 15235063971) (lf 909808493555515400) (lf 15235063971) (lf 15235063971)) (node (lf 1745107) (lf 127557308973136) (lf 1745107) (lf 1745107)) (lf 761917) (lf 9150539909450900865052))) (node (node (node (lf 10000375941) (lf 126459138850916) (lf 10000375941) (lf 10000375941)) (node (lf 101717107859607) (lf 130857453862920) (lf 101717107859607) (lf 101717107859607)) (lf 14832853149) (lf 3195211)) (node (node (lf 10134659219) (lf 138004682096648) (lf 10134659219) (lf 10134659219)) (node (lf 56630151028807) (lf 828753600833699860) (lf 56630151028807) (lf 56630151028807)) (lf 13208400242012121219110) (lf 3506559)) (node (node (lf 85837127663781805736280084) (lf 1130514568553513002) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 130306155323533) (lf 1044926384021225508) (lf 130306155323533) (lf 130306155323533)) (lf 974931) (lf 475160)) (node (node (lf 1026915284114751620) (lf 765696601867108360) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117112149942421) (lf 1044943978355015748) (lf 117112149942421) (lf 117112149942421)) (lf 3227907) (lf 15436447846))) (node (node (node (lf 1138699) (lf 1035937872572366920) (lf 1138699) (lf 1138699)) (node (lf 12819218590) (lf 7305604284502109274124) (lf 12819218590) (lf 12819218590)) (lf 53332690018385) (lf 3359067)) (node (node (lf 10537312403) (lf 1130494776001740822) (lf 10537312403) (lf 10537312403)) (node (lf 48933703852103) (lf 828750302432985110) (lf 48933703852103) (lf 48933703852103)) (lf 8781695141208057757862) (lf 10469212171)) (node (node (lf 2214846491) (lf 130854635348078) (lf 2214846491) (lf 2214846491)) (node (lf 7449731147) (lf 101166210547750) (lf 7449731147) (lf 7449731147)) (lf 991349) (lf 1008926169741606936)) (node (node (lf 303113) (lf 891802890870751240) (lf 303113) (lf 303113)) (node (lf 135254830104726) (lf 127557308186704) (lf 135254830104726) (lf 135254830104726)) (lf 3244301) (lf 123157516910646)))) (node (node (node (node (lf 548875) (lf 116561655005256) (lf 548875) (lf 548875)) (node (lf 16040452267) (lf 15570763784) (lf 16040452267) (lf 16040452267)) (lf 52232909840411) (lf 3195163)) (node (node (lf 7527046280383705464964) (lf 8412724220483030745172) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 55530505183301) (lf 7305793435686459179020) (lf 55530505183301) (lf 55530505183301)) (lf 6913040483) (lf 3506539)) (node (node (lf 48930482233367) (lf 1130493677161185312) (lf 48930482233367) (lf 48930482233367)) (node (lf 99740291233317385788735498) (lf 7231889373497756303386) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1941613) (lf 1138794)) (node (node (lf 123705863938193) (lf 882782497342062600) (lf 123705863938193) (lf 123705863938193)) (node (lf 123709085573325) (lf 12752191576) (lf 123709085573325) (lf 123709085573325)) (lf 141303956300009) (lf 126454307012636))) (node (node (node (lf 1597587) (lf 126458065109076) (lf 1597587) (lf 1597587)) (node (lf 12349489300) (lf 909835981346619400) (lf 12349489300) (lf 12349489300)) (lf 6241869909) (lf 3350935)) (node (node (lf 1695879) (lf 137999715434504) (lf 1695879) (lf 1695879)) (node (lf 125907571875973) (lf 7305604288900155785236) (lf 125907571875973) (lf 125907571875973)) (lf 130307766132933) (lf 3375485)) (node (node (lf 981871590655615114) (lf 138001058676774) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 114912724082885) (lf 127555698163744) (lf 114912724082885) (lf 114912724082885)) (lf 7449960551) (lf 900805692213133336)) (node (node (lf 12013887651) (lf 127553281097736) (lf 12013887651) (lf 12013887651)) (node (lf 1794259) (lf 936856487383924804) (lf 1794259) (lf 1794259)) (lf 2056413) (lf 9150566931048665137180))) (node (node (node (lf 13221666949) (lf 136354877866086) (lf 13221666949) (lf 13221666949)) (node (lf 105015642742935) (lf 855765302456254476) (lf 105015642742935) (lf 105015642742935)) (lf 14832804045) (lf 3178833)) (node (node (lf 10403111059) (lf 138001461116940) (lf 10403111059) (lf 10403111059)) (node (lf 12027736546106405347334) (lf 104465953882132) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 135805726957799) (lf 100059182202891)) (node (node (lf 86322065875085) (lf 138001998348358) (lf 86322065875085) (lf 86322065875085)) (node (lf 8117504253868195217548) (lf 7674737337554715590692) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 679987) (lf 15301640216)) (node (node (lf 10847144912192639614982) (lf 909811792090447880) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117112082825364) (lf 999906875724726340) (lf 117112082825364) (lf 117112082825364)) (lf 3350935) (lf 1026932876770050124))) (node (node (node (lf 614411) (lf 8486457149184428113996) (lf 614411) (lf 614411)) (node (lf 5033730115) (lf 7231844329804901122060) (lf 5033730115) (lf 5033730115)) (lf 12986944728738600517712) (lf 3318163)) (node (node (lf 117108525670533) (lf 1130511268676403222) (lf 117108525670533) (lf 117108525670533)) (node (lf 44535120437257) (lf 738672808166719510) (lf 44535120437257) (lf 44535120437257)) (lf 136904835916005) (lf 136350985707640)) (node (node (lf 6375596059) (lf 1130517868967493702) (lf 6375596059) (lf 6375596059)) (node (lf 14027448523) (lf 936853187238428710) (lf 14027448523) (lf 14027448523)) (lf 8121147495) (lf 123152416636952)) (node (node (lf 96218878664867) (lf 101166210138120) (lf 96218878664867) (lf 96218878664867)) (lf 53332287332425) (lf 3211535) (lf 136351656640566)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13422641224) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071961176664260774) (lf 114361960628232) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 122610379350219) (lf 3178785)) (node (node (lf 647199) (lf 9150611997831264501844) (lf 647199) (lf 647199)) (node (lf 97926090784102505085681668) (lf 891789697939456012) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15369789635) (lf 3441009)) (node (node (lf 48929945329673) (lf 138001461280800) (lf 48929945329673) (lf 48929945329673)) (node (lf 927853687049044106) (lf 7453367395972985421850) (lf 927853687049044106) (lf 927853687049044106)) (lf 893029) (lf 1117004867103031372)) (node (node (lf 1008894837821505680) (lf 76971719622664) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8265082710607389065360) (lf 936856486981271620) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 140754200477928) (lf 8043681221830785957916))) (node (node (node (lf 1409359877) (lf 125358956118106) (lf 1409359877) (lf 1409359877)) (node (lf 1499191) (lf 127556636950536) (lf 1499191) (lf 1499191)) (lf 6510321741) (lf 3342661)) (node (node (lf 7600842271574581133446) (lf 16845881352) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 125908377182341) (lf 855771900062990356) (lf 125908377182341) (lf 125908377182341)) (lf 1062977070778040484) (lf 3473789)) (node (node (lf 18143888236565) (lf 1130514568285077542) (lf 18143888236565) (lf 18143888236565)) (node (lf 121509793849541) (lf 891800693055733792) (lf 121509793849541) (lf 121509793849541)) (lf 16040706222) (lf 1116978477548142616)) (node (node (lf 1315106069256880132) (lf 101165136265224) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14698569875) (lf 114361960693840) (lf 14698569875) (lf 14698569875)) (lf 140754267504860) (lf 11543593018))) (node (node (node (lf 188423) (lf 8486421118188385828936) (lf 188423) (lf 188423)) (node (lf 9076626847213796245654) (lf 7231799293808627335180) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1826911) (lf 3391829)) (node (node (lf 14161240211) (lf 1130488178797658132) (lf 14161240211) (lf 14161240211)) (node (lf 15503794375) (lf 7674728321559367811092) (lf 15503794375) (lf 15503794375)) (lf 128108608413863) (lf 116557561364504)) (node (node (lf 121506840682637) (lf 138004682702958) (lf 121506840682637) (lf 121506840682637)) (node (lf 8707854109071898083468) (lf 1071946878650351652) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023603) (lf 954873077803057176)) (node (node (lf 819750800901554310) (lf 104464342319112) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14967005335) (lf 936857580050448454) (lf 14967005335) (lf 14967005335)) (lf 3383707) (lf 119858311020634))) (node (node (node (lf 1663115) (lf 8486484170782192386124) (lf 1663115) (lf 1663115)) (node (lf 13624713411) (lf 7453223273088327909388) (lf 13624713411) (lf 13624713411)) (lf 141302345490641) (lf 3375461)) (node (node (lf 1237015) (lf 137998776336406) (lf 1237015) (lf 1237015)) (node (lf 128106595147973) (lf 101165136805910) (lf 128106595147973) (lf 128106595147973)) (lf 1117020816129425608) (lf 13422911560)) (node (node (lf 12819112095) (lf 1130534361642156102) (lf 12819112095) (lf 12819112095)) (node (lf 13893198023) (lf 882796792335859750) (lf 13893198023) (lf 13893198023)) (lf 7986798647) (lf 918828892453175324)) (node (node (lf 95668988559498) (lf 936839987327189000) (lf 95668988559498) (lf 95668988559498)) (lf 48933972287513) (lf 3178773) (lf 1116992771199942710)))) (node (node (node (node (lf 1335429) (lf 123158993305676) (lf 1335429) (lf 1335429)) (node (lf 1466515) (lf 130854635290632) (lf 1466515) (lf 1466515)) (lf 120410684874907) (lf 3309861)) (node (node (lf 1302673) (lf 1117012562409242714) (lf 1302673) (lf 1302673)) (node (lf 125907571876035) (lf 1071933684510818316) (lf 125907571876035) (lf 125907571876035)) (lf 1035953273856082082) (lf 3375481)) (node (node (lf 1269787) (lf 1130494776941264932) (lf 1269787) (lf 1269787)) (node (lf 1679437) (lf 1044925284241145888) (lf 1679437) (lf 1679437)) (lf 15906676909) (lf 1035951068658057312)) (node (node (lf 2886000675) (lf 738671705165299720) (lf 2886000675) (lf 2886000675)) (node (lf 1008921229187940496) (lf 108863999901766) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 140754200363192) (lf 8265060165114212745244))) (node (node (node (lf 2483134469) (lf 125359358771296) (lf 2483134469) (lf 2483134469)) (node (lf 101717107957911) (lf 127557308121096) (lf 101717107957911) (lf 101717107957911)) (lf 6241755165) (lf 3260743)) (node (node (lf 1204243) (lf 138002668584968) (lf 1204243) (lf 1204243)) (node (lf 8412670170696942895236) (lf 720657310145576980) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1892455) (lf 3383707)) (node (node (lf 33537319477261) (lf 1130534359494672422) (lf 33537319477261) (lf 33537319477261)) (node (lf 121510062301381) (lf 1071984265401319456) (lf 121510062301381) (lf 121510062301381)) (lf 202317522370640) (lf 116559775957016)) (node (node (lf 11611185285) (lf 936831191234035720) (lf 11611185285) (lf 11611185285)) (node (lf 102762974726248130400632852) (lf 130857454518382) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 25636487262) (lf 14228488276))) (node (node (node (lf 1368199) (lf 9150539933640156676168) (lf 1368199) (lf 1368199)) (node (lf 1414163272303001626) (lf 6125012663782550487052) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 15101321435) (lf 3211609)) (node (node (lf 10182728842672787832836) (lf 1130517865612050452) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1646665) (lf 891794095985967124) (lf 1646665) (lf 1646665)) (lf 131407143297191) (lf 126452897726488)) (node (node (lf 990879889489084556) (lf 138002669486160) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 6376005711) (lf 882806693175001126) (lf 6376005711) (lf 6376005711)) (lf 1859795) (lf 981901273039798296)) (node (node (lf 8486322024707295297670) (lf 127554086502408) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16577716375) (lf 127556637098054) (lf 16577716375) (lf 16577716375)) (lf 3260681) (lf 109963377180726))) (node (node (node (lf 1207006482449645572) (lf 8486511192379956658252) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 14161600707) (lf 747674509863337996) (lf 14161600707) (lf 14161600707)) (lf 141302345375905) (lf 3506533)) (node (node (lf 10256632915856606773254) (lf 1130493676758532122) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 127556839325892) (lf 8191246163922941165590) (lf 127556839325892) (lf 127556839325892)) (lf 136355080093896) (lf 14630469643)) (node (node (lf 14966579355) (lf 1130525566220091472) (lf 14966579355) (lf 14966579355)) (node (lf 16040714439) (lf 1044943976341749798) (lf 16040714439) (lf 16040714439)) (lf 2023655) (lf 10469457948)) (node (node (lf 130303739076749) (lf 101166478606344) (lf 130303739076749) (lf 130303739076749)) (lf 66526963769369) (lf 3162391) (lf 14630469690))))) (node (node (node (node (node (lf 548869) (lf 1117002666804314170) (lf 548869) (lf 548869)) (node (lf 129753983254668) (lf 111063023042568) (lf 129753983254668) (lf 129753983254668)) (lf 103972048137830297449857048) (lf 3424537)) (node (node (lf 112711552966797) (lf 9150611993433217990732) (lf 112711552966797) (lf 112711552966797)) (node (lf 1613893) (lf 909828289194442764) (lf 1613893) (lf 1613893)) (lf 1153045214564843680) (lf 3391851)) (node (node (lf 13745439023113) (lf 1130512368456482842) (lf 13745439023113) (lf 13745439023113)) (node (lf 99739700883462732043010058) (lf 720660608680460314) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 13355938164705535279146) (lf 15436144742)) (node (node (lf 10625756950164884652056) (lf 693631310173929480) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 6510223437) (lf 1071984265803972646) (lf 6510223437) (lf 6510223437)) (lf 206716307161204) (lf 119857237147676))) (node (node (node (lf 1335435) (lf 119860995244116) (lf 1335435) (lf 1335435)) (node (lf 12013838485) (lf 999906875724562440) (lf 12013838485) (lf 12013838485)) (lf 9224371956382669815962) (lf 3260715)) (node (node (lf 1695883) (lf 137998775795720) (lf 1695883) (lf 1695883)) (node (lf 125907840344261) (lf 1044917586854330388) (lf 125907840344261) (lf 125907840344261)) (lf 128108474425541) (lf 3506553)) (node (node (lf 120407060603027) (lf 1130534359360454692) (lf 120407060603027) (lf 120407060603027)) (node (lf 44535388872717) (lf 104465953980448) (lf 44535388872717) (lf 44535388872717)) (lf 909419) (lf 136348770959466)) (node (node (lf 11476983971) (lf 936830091722391560) (lf 11476983971) (lf 11476983971)) (node (lf 14698586323) (lf 15570763864) (lf 14698586323) (lf 14698586323)) (lf 1711431637323710524) (lf 8265123215508996046876))) (node (node (node (lf 11074117765) (lf 15301689444) (lf 11074117765) (lf 11074117765)) (node (lf 135802102669479) (lf 6051198665889813790732) (lf 135802102669479) (lf 135802102669479)) (lf 15101305045) (lf 3260747)) (node (node (lf 10403094675) (lf 1130493675819008012) (lf 10403094675) (lf 10403094675)) (node (lf 12027628456416746422278) (lf 7674593213570546450452) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 131407277777123) (lf 9059893259)) (node (node (lf 85837127663781805736230924) (lf 1130525563669954602) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 121509793800333) (lf 104465954013220) (lf 121509793800333) (lf 121509793800333)) (lf 974899) (lf 13422362648)) (node (node (lf 1368103) (lf 104463939616776) (lf 1368103) (lf 1368103)) (node (lf 121510330671253) (lf 909834882774548548) (lf 121510330671253) (lf 121510330671253)) (lf 3252619) (lf 1409130))) (node (node (node (lf 106507) (lf 1117002666804592712) (lf 106507) (lf 106507)) (node (lf 105015575691422) (lf 7453178237092054122508) (lf 105015575691422) (lf 105015575691422)) (lf 53332690018337) (lf 3473755)) (node (node (lf 117108525670547) (lf 1130496975025029142) (lf 117108525670547) (lf 117108525670547)) (node (lf 44535120453641) (lf 855771900197208086) (lf 44535120453641) (lf 44535120453641)) (lf 9076843046387410583718) (lf 1409035)) (node (node (lf 2214846487) (lf 138004682752110) (lf 2214846487) (lf 2214846487)) (node (lf 6375989319) (lf 999900283486847014) (lf 6375989319) (lf 6375989319)) (lf 958565) (lf 119853881704472)) (node (node (lf 1400875) (lf 936838887815544840) (lf 1400875) (lf 1400875)) (node (lf 135254024700054) (lf 1044957173300052048) (lf 135254024700054) (lf 135254024700054)) (lf 3260685) (lf 125356540198966)))) (node (node (node (node (lf 286739) (lf 123158724870216) (lf 286739) (lf 286739)) (node (lf 12819226791) (lf 130854232637448) (lf 12819226791) (lf 12819226791)) (lf 12765570287955625001034) (lf 3244315)) (node (node (lf 7527046286980775231620) (lf 8486511196778003169364) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 55531042054213) (lf 7453367388276404027404) (lf 55531042054213) (lf 55531042054213)) (lf 7181475939) (lf 3285391)) (node (node (lf 48929945346057) (lf 1130494776672829472) (lf 48929945346057) (lf 48929945346057)) (node (lf 113813212455107) (lf 7453250302382673575962) (lf 113813212455107) (lf 113813212455107)) (lf 893035) (lf 16644104312)) (node (node (lf 88521290514576) (lf 891789696731021320) (lf 88521290514576) (lf 88521290514576)) (node (lf 123709085556937) (lf 15570813112) (lf 123709085556937) (lf 123709085556937)) (lf 141303956299961) (lf 10469851164))) (node (node (node (lf 1597603) (lf 14227947604) (lf 1597603) (lf 1597603)) (node (lf 101167016476820) (lf 936857579513495560) (lf 101167016476820) (lf 101167016476820)) (lf 6241869901) (lf 3547567)) (node (node (lf 1433759) (lf 137999849668616) (lf 1433759) (lf 1433759)) (node (lf 125908377247941) (lf 7453178241490100633620) (lf 125908377247941) (lf 125908377247941)) (lf 130307766132901) (lf 3391869)) (node (node (lf 981870491076804746) (lf 138001461329958) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 121510062301387) (lf 104464342777888) (lf 121510062301387) (lf 121510062301387)) (lf 16040902862) (lf 954848888546885656)) (node (node (lf 15235113123) (lf 720658405899026440) (lf 15235113123) (lf 15235113123)) (node (lf 1728707) (lf 107764890927172) (lf 1728707) (lf 1728707)) (lf 2105581) (lf 1035913683316555804))) (node (node (node (lf 13221798021) (lf 16643981418) (lf 13221798021) (lf 13221798021)) (node (lf 135802505322647) (lf 7305577262904345001996) (lf 135802505322647) (lf 135802505322647)) (lf 14832803997) (lf 3211601)) (node (node (lf 12013723795) (lf 1130512367516958732) (lf 12013723795) (lf 12013723795)) (node (lf 12027736546106338197510) (lf 104463537471508) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 131407277777095) (lf 196619)) (node (node (lf 121506572230797) (lf 138002266783818) (lf 121506572230797) (lf 121506572230797)) (node (lf 8707800064226900869260) (lf 891802892078989348) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2056439) (lf 15435874328)) (node (node (lf 100617059360931) (lf 738678302235164680) (lf 100617059360931) (lf 100617059360931)) (node (lf 990909030104334484) (lf 127556502880324) (lf 990909030104334484) (lf 990909030104334484)) (lf 3449251) (lf 112161729626188))) (node (node (node (lf 1155211) (lf 954875278302806092) (lf 1155211) (lf 1155211)) (node (lf 5033746499) (lf 7453205258689818394636) (lf 5033746499) (lf 5033746499)) (lf 12986944728738600517664) (lf 3408225)) (node (node (lf 14295474325) (lf 1130512368188047382) (lf 14295474325) (lf 14295474325)) (node (lf 48933166948361) (lf 828753600967917590) (lf 48933166948361) (lf 48933166948361)) (lf 128108608659657) (lf 475147)) (node (node (lf 6375596055) (lf 138001997561926) (lf 6375596055) (lf 6375596055)) (node (lf 14027448519) (lf 104464745431078) (lf 14027448519) (lf 14027448519)) (lf 8121147447) (lf 1117015860944044056)) (node (node (lf 783720904639398026) (lf 104464745021448) (lf 783720904639398026) (lf 783720904639398026)) (lf 66526963769429) (lf 3244303) (lf 7822338321638029361206)))) (node (node (node (node (lf 1106053) (lf 136352864600136) (lf 1106053) (lf 1106053)) (node (lf 3959873587) (lf 12751405064) (lf 3959873587) (lf 3959873587)) (lf 122610245066955) (lf 3211553)) (node (node (lf 1216014782356865030) (lf 1035944469642133588) (lf 1216014782356865030) (lf 1216014782356865030)) (node (lf 97926681115941660810297348) (lf 7674755338759085572108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15369789603) (lf 3457393)) (node (node (lf 48930482233353) (lf 1130512368859136032) (lf 48930482233353) (lf 48930482233353)) (node (lf 981897982156300426) (lf 891797394520850458) (lf 981897982156300426) (lf 981897982156300426)) (lf 893005) (lf 1008922873824018516)) (node (node (lf 123156108132496) (lf 675621309442588680) (lf 123156108132496) (lf 123156108132496)) (node (lf 941365585509941392) (lf 107764488273988) (lf 941365585509941392) (lf 941365585509941392)) (lf 1153058410315186360) (lf 8265042150715703230492))) (node (node (node (lf 2483101701) (lf 126458467762266) (lf 2483101701) (lf 2483101701)) (node (lf 1396180759362289702) (lf 111056580591624) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 6510321693) (lf 3162439)) (node (node (lf 10805715085) (lf 138001863180296) (lf 10805715085) (lf 10805715085)) (node (lf 8412670172896167502018) (lf 7231844334202947633172) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1044961022799544484) (lf 3506557)) (node (node (lf 18143888236557) (lf 1130517866820010022) (lf 18143888236557) (lf 18143888236557)) (node (lf 130305886871749) (lf 1044949473497317408) (lf 130305886871749) (lf 130305886871749)) (lf 131407076245678) (lf 100067101294616)) (node (node (lf 11611185315) (lf 104463671148552) (lf 11611185315) (lf 11611185315)) (node (lf 1744981) (lf 127557309022288) (lf 1744981) (lf 1744981)) (lf 210014640652382) (lf 136350985551930))) (node (node (node (lf 319495) (lf 9150503904843137646664) (lf 319495) (lf 319495)) (node (lf 9076653868811560468630) (lf 7453160222693544607756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510338139) (lf 3424597)) (node (node (lf 7748434236364146507923) (lf 1130491477332590612) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15503777987) (lf 882786896731209748) (lf 15503777987) (lf 15503777987)) (lf 131407143526599) (lf 123154362794008)) (node (node (lf 121506572181645) (lf 138001864179780) (lf 121506572181645) (lf 121506572181645)) (node (lf 1695823) (lf 1071984265669754916) (lf 1695823) (lf 1695823)) (lf 2056419) (lf 981894675969933336)) (node (node (lf 1035923583015338118) (lf 882793492458504200) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14161600663) (lf 8191291226307494019142) (lf 14161600663) (lf 14161600663)) (lf 3178761) (lf 125355869159524))) (node (node (node (lf 1155085) (lf 981896876067078220) (lf 1155085) (lf 1155085)) (node (lf 14161584323) (lf 828753600296828940) (lf 14161584323) (lf 14161584323)) (lf 123710025113761) (lf 3391845)) (node (node (lf 84022336846697872777953286) (lf 1130525562327777302) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 128107132035271) (lf 104463671689238) (lf 128107132035271) (lf 128107132035271)) (lf 136355080093924) (lf 13690830859)) (node (node (lf 14966595743) (lf 138002265997386) (lf 14966595743) (lf 14966595743)) (node (lf 14966972619) (lf 7674737338654227218470) (lf 14966972619) (lf 14966972619)) (lf 16712130791) (lf 981879287236476956)) (node (node (lf 95119232770189) (lf 91265370996744) (lf 95119232770189) (lf 95119232770189)) (lf 66526426865689) (lf 3195157) (lf 13422362682)))) (node (node (node (node (lf 1597573) (lf 125358016593996) (lf 1597573) (lf 1597573)) (node (lf 12282388643) (lf 891820483057057800) (lf 12282388643) (lf 12282388643)) (lf 9224371956933029675210) (lf 3227943)) (node (node (lf 1433745) (lf 1117018059967381604) (lf 1433745) (lf 1433745)) (node (lf 117111747289283) (lf 5903633724897170210836) (lf 117111747289283) (lf 117111747289283)) (lf 1876069) (lf 3408249)) (node (node (lf 50031738724379) (lf 138001058660388) (lf 50031738724379) (lf 50031738724379)) (node (lf 44535388921925) (lf 828753601639006240) (lf 44535388921925) (lf 44535388921925)) (lf 15906480301) (lf 1117015861950873696)) (node (node (lf 11208532131) (lf 104463536914440) (lf 11208532131) (lf 11208532131)) (node (lf 1728595) (lf 127556637884486) (lf 1728595) (lf 1728595)) (lf 2056411) (lf 918820093004709916))) (node (node (node (lf 4630618117) (lf 126458870415456) (lf 4630618117) (lf 4630618117)) (node (lf 105015777091751) (lf 1071971067906097160) (lf 105015777091751) (lf 105015777091751)) (lf 15101305051) (lf 3293511)) (node (node (lf 1543675923) (lf 16845045768) (lf 1543675923) (lf 1543675923)) (node (lf 8412670172895966150788) (lf 1044923084412551188) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 61029808136231) (lf 3408255)) (node (node (lf 51129505521677) (lf 138001058709546) (lf 51129505521677) (lf 51129505521677)) (node (lf 130306155323589) (lf 828753601907441700) (lf 130306155323589) (lf 130306155323589)) (lf 974965) (lf 136350985551896)) (node (node (lf 15369347237) (lf 82469277843464) (lf 15369347237) (lf 15369347237)) (node (lf 102762974708232082422267924) (lf 7674737355146901635140) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 17249018081) (lf 14631141466))) (node (node (node (lf 1630343) (lf 9150566955237920948296) (lf 1630343) (lf 1630343)) (node (lf 4094124061) (lf 6272586616372495335436) (lf 4094124061) (lf 4094124061)) (lf 15101321375) (lf 3227993)) (node (node (lf 83418980732527781374738436) (lf 1130488178931875862) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 44535120453701) (lf 8191246162823429537812) (lf 44535120453701) (lf 44535120453701)) (lf 135805189808295) (lf 9329000472)) (node (node (lf 990878240020267148) (lf 16845881432) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7449747535) (lf 891813892429758502) (lf 7449747535) (lf 7449747535)) (lf 1859763) (lf 1008922871206674456)) (node (node (lf 319525) (lf 101166075904008) (lf 319525) (lf 319525)) (node (lf 16577519767) (lf 1071965570348023878) (lf 16577519767) (lf 16577519767)) (lf 3326217) (lf 112162400469046))) (node (node (node (lf 95118293082253) (lf 1008918473831350348) (lf 95118293082253) (lf 95118293082253)) (node (lf 15235342531) (lf 7231889365801174908940) (lf 15235342531) (lf 15235342531)) (lf 1153045214564942032) (lf 3359079)) (node (node (lf 12282159251) (lf 1130494776270176282) (lf 12282159251) (lf 12282159251)) (node (lf 127557309112518) (lf 936831191771381782) (lf 127557309112518) (lf 127557309112518)) (lf 136355080077512) (lf 14630871130)) (node (node (lf 12819095703) (lf 138004280361054) (lf 12819095703) (lf 12819095703)) (node (lf 16040845519) (lf 1044946175365038118) (lf 16040845519) (lf 16040845519)) (lf 16577781943) (lf 1116978477548388380)) (node (node (lf 95119165653132) (lf 909820588183601160) (lf 95119165653132) (lf 95119165653132)) (lf 66526426767385) (lf 3211543) (lf 15033172026))))))
set_option maxRecDepth 524288 in
private def p23602 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x98c48981e300ae002466888b100d6025c2f685c30c4632d40ce806b0b3e155c2a781e90a0222ec65e8c43097e13ac3ed4cb5833a01ac65181e90a0222ec49f8cb499a301cc10581f1194607dc6664ccf8b3e0c5c467831d006601ea666c1df03c622b2665c1e31161332630c85db8d36176a663c1e3115133160f188aa997b167c45d8c431171244e64180091226098c2cf88e5197a059c0b7890f1276303429d893692270194034806b11fe24a40bd8912997b00244728cbd04c632fc1308cc3846a32da660c05501f132fe2cf836506d224d46218932996f015465b4cbd817a030c64b88fe995f02c413348cf8b3e01d46218317119e0ccc4b648fb82ce05ac47d496b926a12fc4b545e38d56178a601c5bb0d77169c60186ba99572fcc33a47db8a4e1f6a64fc165026e025c03d8c8d8bd61aa42f048098a4e202249fc36d127d17ce1b2836912d5173632080970b9a17ca2e3c5c718ff17bc04b4c7b8d3618ea4a8c05700b224ca49fc06f0b3e323249ec55b0a9e0954130492384de0b3a489cc6b041623a601581f48eef01c463f46eb988625c2004c009194632141318777127e098c0048777041e01ac375826104ca08d41268163030605ec48946eb84c600243bb8ca3041e05d41338235049a23a402e892302d6030c02a806b0dd624f405a8357196d24f605d853b12a11bae03a86eb0a02253a491c55b1206327c0a4822c923f01d41b680b48eef328c642820f00ba167c11f8c9d04ce075405180b102c6060c0bd802f0336067c18d891f00aa1ddc63d8055195e248a3bbc5ad02ba167c4658901122225144a38137081a1dda48fc17f0146321465588e68013083c02e8009033e247c10782631972058c0c1817f02f605d41308235127932ee65d8096995b1a6c300493d80de24f4658891391d222cc02a8913120632b408580c3197717c461b80f69973083c1324cb7812e17bc2e3860101f932d629d88bc996705ac0b688f6996301a4035890098f301bc0a88c7899531aa42fe40098012083c02e855b1952075264dc055193531f604b8c7d0bad32b6474895300aa0dac04b4955841e017448fc23f03a900262d5820f00de24f410082630b3e0074015802f192e247c04e80b102c6060c046808906360c74099800902fe2552004c02b192e066c0358cad00aa0024657c1e5117631ee0358365124b14040f48c7b0c45002647e89250012248a48fc20f04ce08fc48f81e5116532b62d5820f127a08046558267047e09344744cab8056325c017859f0162060c0bf831b11be23c447b8501081a1f524aac95511cd32a611f822a994f027413249559202251c4a280690013030c1b5840d001124f60d381f484c7098c4628954924f12f416748c5847e0982131c263124e24f40f088c498cb08d4130426384c60174107819f18ca0752652c14b193d1836355860c994716ac101820700e6082c323c1a103e9184635486368b970d6c02c816d012e17bc2e3863b058d0026091860d0c22170c2e585ed0c8e025c0048306994318540c34c9f8b3e04b6038812c993b05d41324c9b8186326604b85ef0b8e180407c4c9782f631aa64ac0c50205324e2fe86a90bad324630b8c8f8d5617da642c073190932361998316985b01d46164c8b98860faa644c6b10d0d321e120810298ff167c63f4c85841607c2641c24104c132060388c7f819a04c263ec6a90bd531ee2e185ed012d31e6022808898ef167c1b3836318eb25d4621897a98e702a4055826698e3027404f826698df067c0ea469780ba083c0cf81d68ba3174434b4c6d8b5a156415483c898d7167c634c07102612fd62b58bf498cf15642a782db06f60f92632c23f12a9098e49e81e31189098613180af04c1318e058826498c30a9462fc44d079131760d481ab0ac5174e27885948b130ef432c85890ba61a9a2eac69d0baa1aec2b585ba98b708641164c598af609642cc4c578a8a16ea62ac1a30061314e2b985ba98a30e9422780ef0795199632a86b10cdd195e35186568b9f1af433242398b9e18a411c4c4f8ac63136015802d0939312e10481ee989316fc2ca439d8b6e14f435d86bd0d210e4e1c980a10739311e25985b30791311600d802d0571305613d8c14988701d41ba827b0635310626485628b3b16fc2ce4c3f813a02842304c3d85ca28d261dc05f0afa0b6a000c007000a00041ad82e5058e03e461cc63d186f1a3c3014c3585b6134e26484d30ac530ce0bb84609863029c0568030985f169c33c86a30d65068e0d181a50ac50f8e2be83e300be0dd416d48c180ea2304616c377063530ae2bc859498530dfc05a4c2788920d42612c5510aba0f92611c5770b35308606280f2983f11241aa4199813602a40ca4193833202740c94c1d8a3e16d260dc47718330dc41cd4c17871618dc354864c982b01d41ba831287d30fa42a983e2982711f423d85b4982311d423985b4981f0f941f1857d181d302603a82751811303e1b7805f05e609cc16d4c0d82ee11dc605c37108c13026196836d0625301e0e181bb0061301622885b498071af43564c01841a07c25ffc5650b0e128c5fec69f0cef1ac433b4bfb8a3e11242da4bf98ac203ac1164bf78aca15ac275852317eb161c2dc869d17e71af435d4bf181aa04aa5f7c3a9075600c25f6c1a7041207722c2c5650b092fae1c283891101) (q (ReplayFast.packedGroup 6 0x173249ac2c9123312f429845cb8b96246410880b3014a10340b680690b3e24d46218317065a0c6c134852f097a24cc2e3c05306ce171c498c0530c760b2417181e3126124a60f18928926b084449345cb9232084405980a5081a167c4938c43063609a42e581e3126d172e2e5893383c624ca493c1e31269246629a840d0a9e15641be837912320faa492cc8712a524861bc85349233256c1098c87129d245e039820d03ea00bc2cf8379063523e610685348b9701a417385ca91df25844ae88cd081a23ba009c95b0a02004c18648f79886332a467c975122e17cc1af8137119d23b6481894091bf167c63a48d38b3e25644b08c43081a256a375c31d062d03e608380f88c6f014c08580f8861b1404186452b846a07520eec26312cd05fe462895282c702c405785350a5618dc0bf89031962058c029800912e624544828967128225840b986eb11d6025c06185ed03ba1aac280840d0c4619141868013802607a2375c3650b3e24641b5836902ee1baa0eec16311be025c2f7869b0c76330c0ee452b82fe02c40578535001218dc0bf89031962058c029890512ce14ac04b81e50bde2484476869b130623ac30082350216234a2f9c5f312ea0d844bd48f18bd6025a477c93f12b523b6490894b048a260a46fc59f06c60d9c4ad8c4312b11bae375897882ff237c0bf892291c712fc66f48df924e02bc05188e511be239c0fa81a103c2238a46fc927016202bc47c892711ca260447b8ca512fe18dc46f806902c6014c476892511e123b631b88df00d2058c05880a300a6167c621831b11de09a413a84bf11da0b8c2e682c89303249c0c1818111d525fe05780a3033606740fa88e69233167c1b28369123125ce0bb81831229252607783ce924f248c0f180f5016202bc49e85351225248e0f1892e8c6f05ec0f1892f02fa1ddc05880af1206249c4a189230c6d250e2cf854f0ab201ac0368c8b128918de65a817102f618dc08589148be317c404b463782c6014c04b8637196a058c02985ef0d36180407d492782fa05ec4b044dd89ba14e231bc63702fa08d40f1893b1206251c08e87db016202bc05480a30b3e07544bf802f19b20c6c4c0850112f118de0f1817b125e02c4057863712470dac29a8c768c6f32d449186370c7618f4354869b0d1e17842f786031919248e491894283bb02c405780a90146167c4ad8c43063625640178269124e07724a1c23502f602c405780a90146167c0ea802f1999248e4818235023a1f6c05780a900a625cc28081db129212f426a89231285260e05780a918dd25ce11a80af0152014c0ed84bd124625cc4ba84d5130525ce26e8cd912e5337e17182c899b302c405784d10a71334e1b58c76923324646218916999f014c08580fa996b1ddc0bd88ea994b167c1b1836711e2310c4774c8d82f605c448a810b02c6014c64688db017e03e2646c17b02fa25840b180b10146014c2cf8cb5018e233409780670266025c1b1835d06ce333c4ad4955995a183a323c0730c8d18ce34d86328c8318b4320490d991a025a481c07319b123f60cf895491eb246c47a48e180a601e403188d58bb61792469c0c301ed1f6e3ed88d50f8e234c3bb80710ab6153c2d58171194a328c12b8cd90405235e2b28cd291a723543bb87db0ab6153c469825304aa05ec65c48d391aa1d443bb81e511a6238448681070452235a469c1110216234c11488e291ab235445445e98ca618b42f448d599be23543ed8905120608fc47f81e111f9337e48188a90fb61d4408388df048a33760f188fe99b706cc1184cd9834e08240fa4cd78b0e169c34f86b10d5d246e48d88e1022e229a48dc10f021a22aa47ac8f51236042c45f48fd845223f247cc53511f116262b283a107ee10b42c44cd38ad6161a3edc7db04c2252c668822911b6334c3a847db8ab608c4130870d0ea21f6c4824cd585ee0e5a3edc59f018e1f6c0978cd10292245408588b499a7041c45a46a18d461a82668c9050eee23aa32ac6b10ca9333618d895a9997256c1b28966998f01c40f981f1005602bc6354cc582e232923bbc1790eed32d6038859f018e05340974c79842e097248ec0b718f1244610987b586e614d22fbc5f70d56176222cc7b50012116448847b588b21ed4488c92d03c622ca3dac2130f6a099c126853109ba23642ac854f07d523661bf85348f6b084c22c854f0ab202c40bf81830a7232d449e445988b2244c48888d90f6a08fc45781e5045224723dac4591226084c3da826691b3084c6438c9d0a9e156446c805d047e099c0ed8183196b13741f548d98b5a056c472890f11fe236408281350e51321e0bf824104cd244648988fb842623060bd82649177084c29a47db818e325a312c05b02fe321a22cc459042618943dac0b10a69189622c821304c911662e1809102c6015c642859f0fb61f543da81e3199a048422c88b1118622a40ce8c6b03d200ac00d802d017a031c31281c51182229434d84b11176171445b826d008200523edc5c302c6098c6428cb51222331447d80710fb602cc13248fb91f6237c0b288e0998b170c65a81630eee331c0b28cc49223058c488816502ce24043bb88e6996b170c1318c851906327405280b319961f6e28081e302c6167c45388bb02d60c6c454802d18d5188635486208b87098c48981e30b860d941b48cbc8b87) (ReplayFast.packedGroup 6 0x109a454c0091979229e02e8bec914b002445f48a3801222f2404c00911711f6e00488b68f5f00244574795801222b23b9c009114d1bae00488a48d0f00244514645822e061a31dc1730c4f016c64a462386820e5a30fc3451825182e05b818e8c03016c0b981028bfb147c10045ef8a3e0d2a2f6c461075a10922f5c0bb072d14ae354860a89bb0024459405780aa015c47244d1833e071218dc2d507cd0c5e00488c284cf01cc6004263841a14e20e6c0091155058e00488a88263002445a40f986e202d207bc90d00f9025e4588009812e00240b18cb88013002403a81630b3e099c098802d063602cc07b4009812e058c65c80090fb6025c07b820b0426098c4948501124d03de0b18265012f00240b180530b3e241466880710eee04c401680bd018e03dc4ad831b01660d5c1bc836d06ee07340ee896100d605bc07c809681ef002466889050b3e01c40b18131018e236c08380bd004200ac3ed806d03c624bc48189410a020774108831701ee05bc343896081ef014c07b8096862f0d5c1b084dd12b103de02985ef0d36180429580f681f3014c2f7869b0c0214ec07c88f284cf002466e40f981f22372126c6110bad073600481630b3e24144a0812180e223a4098401380a601b42e689348013004c09081cd04c600240f18cbe839b048400983571175048600984d119a607342cf8ccb03ba25846218369062d004e00981210bf907c662184ea8243004c10981cd02c6099c0f187b5046a01a449b824d11e6030c0b58cb680270734090806900a6167c30180970bda1aac311864509a2187c0f881dd12b2310c00941f18c3e13440e6860300d2014c04b85ed0d5619142f586a90bc204842cf895d03ba189c4ad8075127e0db40f888cc8c3f23b449144d1839a248c108895d06e614e426889628c07059448a8602839b167c0e6835706b60d7c1ac88df11c622ec30f8c4312b5187e1ad89328bfb00240f1861e839b23bc2fe81630ee6084c13386eb039a08fc31d46eb8dd622ea3b9c5fd124607341be89588dd70df449945fd91de17f445d85fd039a248a2fec8ef0dd602cc0b1837f0bfa180c4928cb28bfb0dfc37580b30586058c2a785590f5e0de4059806900a617f2375c1630166099449145fd8bfa025a31dc37d1299189e137830c8c0705b44b045fd923217bc34d863b126a256a2f9c56517e90c5e2cf835702c61184090811d0b5a17cc4b68075062e24fc6048c0d071e05744b488cf12de0bbc3ca43058c7207ae355864482ff01d418b412182fe07ac090820f11b20022090c1eb024224842cf89591886137466586ea83d704840bf81eb0a460c142fe83db127a078c48945fd8a9e15641f38c8312990c160f585230242167c4ac88f70dd507ae49081dd117605fc490859f02c6118449d812108c601a4497895912ba257c48a8c4307b623e4606891b02ca256c47589410dd60c14061819d0c6e17f430186a90d1e18543138187023e07aa375c12102fe01a4029895907b623ac4af80c302d6043c64c412182fe24840348053127604840e681dd00120da44af891505d2059408b80970bd617bc354869b0bae18ec0318007058d048649d892102fe01a4029859f0ee607741b486eb0c761a6c2f7809702ca04844048c0d03c6243a404c54f0586155c2758937097e202248ac59f129d1dce4908957124224ec4a9836102fe167c0b18461023a16b42d58535014a084c106895d12b624fc6068317119a080c0ae8915071e04dc3b949539242254c4abc2e91176257a4a9c93b124201a40298953012e17bc34d863b058e09a41378939124d254e0bf859f02ca14d4109894f92ba303448a493b924224ec0e688ee9277248447785350426248a492c24d04cd1bae1b482c300a62494134826f127225ac37582cc9273167c498c075063524961b48053058e0b3c17484bf127124860b180b302fe0dc4490826512b924860bf837f11df14ec0ee48e386be073446f48d385da0e2a26ec21109b9231e66481888dd70ba44bb468786fe07322e5c6870d62171e35f85b6839b084429a417f839a25840f1817f127507362e58921039a01d4669816d00d2014c2cf80970bd617bc354869b0bc2193431d800911a6231c4ae88ef06da07c637588c8839b172c49081cd03ba01d42cf80b3063609d41348c4319a605b40348053012e17bc34d863b03e224cc2e384bf0c3d07c62e581dd00a6234c49788e312ad07360f885cb03ba167c4908c4319a605b40348053012e17ac2f786a90d3619340e689328c3f244c49641cd8c3e18ec03a859f118e0734604836d063609a42948930839b058c029893712ba067425f8267046a0732463c05305ce01d42cf8457058e0e2c134831d063107c62cf89211886058c2a7855903e2240c4a0820f0f5f099c12683ea83e324a40f8820b124507c649485cb03ba24842cf807503ea00bc18c831d034207c42a78c430aae13ac669816d00d2014c04b85eb0d52178446488c7010e149c2948809023e1eba464c03300f9231e46481e1118d2486206892112b6083c4934921881a058c132895a8b97172c492894f124124962e5894f0f6a172c492894f8422078c49d4925924a14d249ac35900a609bc49a494b80a624d617382c8924b172c4be837d12e2258449a8925196524d617385cb12f209bc1ac8053126a25e41ac806900a6))) (q (ReplayFast.packedGroup 6 0x14045b546958cf21a52697c4b50abe08aa211c07500e211142114d2d814e02641cd4d2b8ac208b2694c38f0911349e5f985b89a4b11441a84c798b4e18ac63c4cd78ad6335a689c06f00e614746894d2380de01c422780ef02bd0c6e2be831a99af159466b4d2187420ef268dc07500e2110468d4d1f804a00640794d1d8606142268dc3a70849346626385629a2f1acc2e8853c9a2b1acc33d84a09a2706fc102498393061412688c6bb0b7108e611c86c09a1f0e6c1a84d0d80ea01c4685c3ad08492356019806311aa1a2a5f8c0250146040a534c13b026a29a235acbf10b910eee35a83ba94e704e45394d098412069c0eb4d0780920232682c37b0d5106be0d681af0ac5340e0cf81d69a0309dc1d282bf09de0ae249ec273127933fe18a8931088632f267ec24b020533ee0bd812899f315c42dc4cf782ea02d267ac449066e16d2679c36f072d333628a8ccc97fb2ff42c34cf1875e0f6413f856299df0b440184ce580b63392676c04f122533ae32b868899d325b41634ce7880a18b42ef4ce580be0fa2671c033064201ea670c40d060d236602088d899bf01cc10580b499330ee420045f785de0ee403185f701bd034e0698c6880ab015464c4cdd809e00c266cc49919a715fc2b14ca786ea329a362c6690d8a199c34185270a06150c2db4cd197e616da666c48d0945332e2628cc38cc619d265fc447079132f61d684209973031c0944cb78a4e16e265ac3c90aba12ca659c3a718c132c61d383c8994f09ec16d4ca589420b0633c8688856f0adc00f82c0994302e40464c9580920ce413a82b8991b157c25c46b58cb21ad22f5c36d0bd5322e2df85b488df115c215846e990f11041d383ca92fb14444be4c838caa19dc25085490775141e287850698ef06fc1184c75855e0f3a637c58104a5319e1548c4b874a0f32623c447187b0e941e5422f843208ba61ac69f0b1530a615784b898371724336c6a111ad141e29385068c9319b43244c0d8552311a600c49700612fd622b84108d4f1964353858497e3195c1de4bed84160992194c3870a2e0ca2549c497092a00c24c1c66d0d5926061d3841e882710b4209418d831a062c05a497f81de08c24bec06d00d6123c28444138742104a4bdc06f016e02d24bcc049011525de0bf893104ea307a4bac5e30c7103e60bb80bb01f125ce09d807892e30c8c01f807c92df112c0b042c980720b8c164896d849a018a4b5ca9b097e2a4a4b4c179019a04a24b3c51f06a5258e20c88aa890f028404f85348903121c2d88480922b01e448a818692c3034c094495f82f2040a4aec3ad087e117420f495b818e05c44acc1490251255e01f832700f925560ba819689b7135c26d856292a712742b1494f84fe09f42b1494d8d720ae24a5c36f05b5250e1d283c892830864115493d85ea0b6a49dc35d0c8524de23b8196926b12c427f493380660bb4193892f80c6235403d49298302040a493c0af031d249622685b4920b060c482492381e603241154921874a318248dc46b0715246613582c6922b178c30b49138d720af2487c4390b4d24361bf88ce849f093c1258562920b084c61448f7995a3302479c32700f523c622683ca91df11ac0c348ed99523302475c2230ac523a61b7839491cb027c65348e383fa16d20abc0b902ae0d0c04548e1805e0aea46fc1a3038923766608ca90be9236e3218ca091b30ee406f48cf842614da466ccc112aa048a464c37d118709cc16d48bf8116187c0ca48bd82ea063a45cc5150ce122de25882bc8b9f173c20748b581720d0404646bd84e60af235cc27904ee158a35bc04703fa0d2404646b182da190a357c0bb072903f606180fc8c17054430546ab8b02094207bc06701ed1aa602f8c3480270d8400943e387c60f92351c45512850c36036830c8d37019c470469980be319a31bc1670c6d1a3e1ad894a8d17019c464468585e230f2031c05300c501f6033807c83d301ac0f4412380d2048a165c05905950b2602c82c880f3019c03c430980da0c22163c059058d0b3e02c82ce859b016416640fd80aa03f207dc05501f50c1e0368306861701b4185407b80ce01ea1dfc569077d0f0e2b483c2878315a41e043bd8ad20ef22c3c5650b0d162e2b2858a877715a41dd44a58ace1292250c5670941128e2b384a28d031a8c34046298d4618a2303c6a30c0d19e635186788ce31ac435745c58d36171232fc69b0cbd17e634d85f88c871aa4478462f8d52190a315c62f0c55184e31786128c1318bc30446698ce219a232cc6710cb11a0e34c868a8cff1a64341464b8d32192a33dc6990cf519b635e86848cc71af433f462d8c5a198a329c62d0ca518d631686348c3b19b430e466b8d1e19aa330c68f0cc1186e347861a8c631aac31845a78d72169a35ac6b70b4d1abe35785a68d5b1ab42d346b38d6a169a2e4c6b30b4d00562e480148b8b171400a48b38aee174a458c5790b3122be0398c4a915b02ec60d431380ea0c4a047c06f011d0236037808c83ab01740ea431580ea0c5218cc0750631076602e81d883af01740eb41db80ba076a0fac07303e907be03981ee83e701cc0f944218b3e1082211c59f084510962cf8424883f167c20f42db80be0b6a081c05b0205022e037808a811301bc04448ab80e22fc2095c071025504a60388128825f01c409744278b3e) (q (ReplayFast.packedGroup 6 0xe5c5e38167063a0d141b08a3f152126ae17482e70e3b01740f18b8089d300f4260804313e6017c4d589a309d20bc438e8b9a89d3017c4ce800905ba2f5417684e9178126ae021805f135600f402e8b79173a07844f249a7815a026c4d349ab80860bbc4d5805f00ba078c5b94a3f806603da4d5c09b05ba02b41cb84c1007a010c4d5847313e60cfc51f4aa383c62d0251fc0090b6926ae4f9800905ba02b404d805f17b60bbc1788bc317ae28fc4d549f380ba27cc17382e903c62e0c23a8b8093e7017c02e81e316f611d44d149e584522d3a021c03d00be010c4f98aa3134608a40ef89e4954727cc551822913d201740ef89f6954727cc02e82e513ea08a44f3c1df13cd17562ea88d689d32ab427485b5095a2a8a274c023002e13a2556c023002e0f1c552c449057127ce02f8a0514160b9450440438982339402f805d08ea11dc0218a0513da282c6b688b10dc215ac46b83f30d3a1b4c5f98d750b6e12fc36e404385ba02b404d8043072d278e51a82e11451010e260803d19ca2a94114831d08ee11d42398a4f05ba017c02d805113c628c44df89db13d228940b380430b6a26641a28a37132a0d8407b49e38452278c02f89e500ba077c4f949e380ba0b844f881df13c52a9619f84c119ca293c6084aa39aea35e427a4a4f815602a41328130947f008c00b833d078e0ae24d5c5b5134f0cfc1cb49a1885a34824ccc0ad01360cc41cb471d845207845a645858046005c15e851b057113a615e82b90a3628fa260c9a109d2269c38e82e705d2161416e805d0982359c5c0471d934e2684274805d133227dc26085859aea1c72260cd710e3e130425f858519a21a724d3c9a109d235c438f82dd015a026c38b83f3134e26ac51282df073628ea4d5c4e91ae21c7c38b83f3050e162c34f869d0caa2fcc62b83be934f13a46b8871f0e2e0fcc4d082dd015a026c17389a7158202b404d805d116e2b824d3c2e305ce0b74056809b07362f224d2c2291b19268601e805f13420e0c4d189991349268601e8723134126662748d711331268602f805d17362ddc4d08a2e934b28c45ce89a1845207844d049a380be01745bc8d7716ed26865a782f1169926765ec82f117b900f601e805f134626746c58ada933b017c01e89a315be0b743918add05de2b4c02f89a300b62a8c56e810f08ee2ae40118017188e117415c89a506822ab40ac899d149d00f601e82e915c600f427489a100c21b5a4d0c2dd007a0b8c17482e71341269605680a901360084095862312dd268602e8c4713422b2456c88b703c22b0a4d0cc4700ba11744d08ac71b1e2b524d0c6eb00b6008c00b847508ee2b5c5528abd1afa0ae408583411afe29440ac8ab3133b04dc364403d935626746b885790b7e26a42ca82e505c2269c01e89a0933b26ac27489a905ca0b844d389ad134200f44ccc6d707fe1c7a01ec6eb05ba0144011801708ba311c6cc8475181222dc6be82b9133626944ce831d068235fc0368361130a00f44cc4d9988ee26a417289a68e470b746b344e988c613a41c482dd015a026c02f8723073628ba6cbc48f0a22128a391c4e905ba02b404d839b0e45327e24984b4807b00f464f4d958aba15441f34a3f8042005c60280f28e470e246b880ad015601744fa8a3b07f2365439184bf0a6e28fa6c6c4ff09fa124c25c4d85891a1282570c39b16a22e02274cae105d213a46c6838905ba02b404d805d07362e041148b5183c22d42570cd711b0a0e2416e80ad0136017c5704d9587f20fb438c8d758afa35d2570c39b17a92b061cd8be489d30e2416e80ad01362b041cd8ae089cb13a42a884e495830e2416e80ad0136017c560839b15b5364e2268c3c95830e2416e8d7105c6359c56a8ac109fd3646054809b032d2b0602e8ac709622b026c7c8b7158307845604d8d87120b74056809b1b1a017c1c482dd015a026c174839b173536361cd8ba2916f008c00b88b69b170bc402f8adc9b13042c55248eb895623aa63ac3a5089a31d26c3c56b0b6d36161fc83fb0dc1360e20d84609b03147c0438354860f09bc1834c9b82d6326a6bfc0a90042301409549c39312266c4c28137133126266bf89890272270a6bfc13b026a261a4bac97500f535f60118017095a0af26bdc51d0b690b2613582c89683017c02e89f303ca2d026bcc5791ae935de02f805d05ca0bc44f94d6f815a02a402f805b1ade11826bac05f00b60e941f34d738c620a526b8cce5015a02a402f805b08c215e46b7c3ad07cd35b64e9805b136b282c08689b49ad714740df8c8d045535a624984e69acf02b404d839a9acb177431e82e7058e001c0314d63888a05826b0c26b05c20b1a6afcc3105b535761be82da9ab702c405081968a73028404f85389ab30ce46abc2750625106620c8c689aab31740ea40fd82d603f26a9c0b7029602226a8c3af0506158a6a7c41b182935360a68cb89a9705744b780c718d135262b18d4786f20a0c18a4d458d3e19dc2504d43874a35062c085629a7f0ea415d464b851e172e24784a0890b112c242440f8a1e115c20785490a8a172c281440f88ae143c362840e86571acc325832a9a7b16041f04ca58a2a149c2478ca50a0534ee10e80e90461103e2158457081d34e629284910a0534de28f8087040534d614e82ad006134ce4f68b5d05c62d7a698cb5916c2) (ReplayFast.packedGroup 6 0x1fec12f87848e3b10b438e471f8a1e145c28a88848e3b10ec21c879a8e2f1cbc39683f30e6906660cc8a73160d1b8622383ca8dbb1d74218872e8d0b0b9c46e44198a52149c4324043808628f43428a408087010c4ce40d581aa106236bc3a708411b4e0be8cb88da3126c01846c9899e3572363c1a7115d18e606a841d18d1188e0b9860a8b9b0ddc6c14585843235422a5c0c5047a040a298c57d09c114be29780b30a61130629485b90d8218a434082370a961312056c48d199a14a4665409b85d60c9c01f835b04d6358431c8c7b0c62194414a83f1071500f6034805902da17346b040238a321282010c56d091a35142c34017815a026c02d82dd007a0084011801705d20b9c57f839b0046008401e82dd00b6005c17482e315f60b9c57f862314b203642608ae9027604444b786c889830b7400b82e900b60b9c57f82e315f6269c3b98c12802f016c06c82dd137e0b9417089bd1372269c00b8ce500b61dcc6084479896211d610c8230859f11341e742c593f2077c4f540a9883604aa028c16700a9008e010802305ce0ba438e802300420b8c174805d0156014401184c101520b7400489a71821066609d813514d502ae0f18b7481530084174805d03c62e0a028c2dd015a026c1cd803d0046008417382e305d2036416e89ab1792014402d805f07d202b405482ce80a301745c088b716a1008e010803d01b2014417282e10156288c0cc801785ba02b4054805f00b6008c00b83e9058a0ae4167cc8708c10666010805105c20b940558a23135600f406c82dd00ba27d462388b713cd02ae01e8051021200840cc80aa858b364c6b8871707da0fcc38f419980be016c1f48477059d02ae08482e1017e036416e805f00b60fa452782cf08ea311c22e819913ae059c66085ff0c0a32b42f186410c320b1405541998046005c31189a7033235fc15c42cf8dae35c41fc86e0833303644c481590d9102ae17082dd015a02ac02e89f103321b7425f853714550666056809b097a0b3c1cb800704de0c740cc8a2106662632162c05b00be0fa417082dd015201740118017058a1b746ba857d0da60f9c1f683f30aba061c37084e7026604d42768963057a2722028c03d017e008406c82dd0b0a11e44ed816700a20d6c162836114761b746608a371aea17fc4dd86d30bc6289414580410da20664199899480a3161401e847913b6014411a8c73142d01463638167017e014465d447985ba00843918a3b05be28946c88aa5007a036423c4585804200f4054809b020a276c2c28a2505be28ec4e581968b0b00f408289db0152026c0cb82dd154a00f406c810513b611e623c8c3d0b0911e645284790b69188e056809b0c451c661968396829f05bc66040218e3200844d1814e9377008c00b832d1812321c15c49a385ba26ec0f189a29377269c4dd47198042053c02f87190e471c8c4e5c47719c926ee056809b0736017c4048c1291bb2f141768bd88e331c6417882ef177d1c665e082ed17a911ce609839a8043053c010805f00ba078c5904021829e017c02e805b08e6008438c816703c62bc238cc14f00be017438c814f007a044401a82dd00be017402d82ed0712061c30c85f91546078c5788b7316fa22dc05f83b701bd1c660f18b76804300f4099814f0e3202a401081288e3304d402f805d03c62c2a239c8dd02ce016c02f816915fa053c01e81111012036416e8723182211cc38c8ab902c21b2246ec2dd015a026c1cd814f007a237430c811100be017402d81e315e202fc47b48dd88c6053c01e8111030e1c6602f803d029e1c6409d82dd11ba269c54682ef1529237602f88091822339238cc135026602a404d8021002e022c1a083330e322574095471980be2c4c1778b16829f017c01e814f1461066609d807a829f017c16e80a90136008c00b814f076e0fb41dc8a1f05721c6446e81990892064246ec05f00b626ec08480a900422b4c36b89cb07d2117409541998b0a017c404819888f311e4672471985ba053c1db8023002e017c1dc8a1f0572161402d89bb021202fc228871911ba03640b048dd80be20242da84c10152026c02f8a3308f2065a38cc2dd0046005c15c805f00b626ec64a8341010e28b4517806d06b201540b3816b13b2354c4e5414f80be016c4dd810901b202a4010871911ba263c56489cb0256053c61e86d29593017c02d89bb0212036438c88dd131e202404d80171592022c0448ad315aa147c0ccc05f00b60fa42da847903312b5602f8343068e28bc1758a1e95a7017c02d89bb0212276409a86c89593017c02d89bb02120364369844f1879237602f805b137602fc56989cb02d623745644ad381520084634471980be016c64383e908ba35c438bc71707f21c62564c03b0272037a552c023002e111c5524ac78aba0f3a561c44d074a0f3a560c4af09fd2ae6056809b068a0e5a556c4930965130e29484c2952314a467c46a78ad61a9a51fc5610aaa0faa501ca03140a0bbc5c84a0385d20b84501403d898200f24f9c2e7174527961788b9a9357010c52082e5147926665e282ef17b913a617182e9179d010e174804289831154672404385ce2f9201ec2dd007a130402184e905ce0b8c1748999155a2f342398bc89333010c27484c113e626ac17482e300120b74056809b00b601442da89a7179a2bec23b89991666)))) (q (q (ReplayFast.packedGroup 6 0x27466948f3807e23ca6f0c1a103e5377e0bd8c689b1309d401849bf8632125413a84b8935326fc55e8d8913512ba605f8cc0937f37744df811115d13776082810713b5376e10581f483d314040f44dd98056325c098428185020c4a6ebcdcd19a336fc6684dd5845213726e9c37b05b537460f18b849b9f08643554dcd843235026e5c311069525de22283b5024e25dc5fe842492ef11144bb8421062a049c6184d9d9b3a2b3a6e3cc071b72371a6e4c57f1b6a158a6e3c0e50459371605f80509b8709cc6af4dad84e636e24efcdad13be078c59f4dc184aa03442b14dbf8b02279a6dec4b50abe125424b82311b7703940184db9843608740184cf9854633e26dac21f1b6922d602488b49b6f02c416d4db5844200c26d9c37107292dc650d81e316e1363e10881d690b3363c3aa83fd10b1363e1fb83ef0eb133e60778dae8d4f363c5c043ed8d4e0fb467c88929b63049c2124daf9a7608c410d80308fd31fac29687e89b5b07940ef89ec9b5716041d882210ac536a65068da783c62da26d2c44f17de00c407383ca9b4708cc118821904b536860df82069a4b021c6924d9f8b0215841284d9d95ee041c50b4d9b8c521b026ccc44b1915364606480cb0ac5363e0bb815a9b0f11444b34c278b62056a4bbc445083d242e06783e680ff063405a807f12151f2e1da84208cdb19b46c3439d8a4e0e7239ec56b16250c3e6138977061e30b239dc73d07e60fdc39d473d8f960ffc39e45b5866216d26c5c28f0ce5360e1f3892907c114260f383010a11360624785029aff2e140f18a409afb15fc271439185220e424fcc67713f12dbe50b81e316dd174e2bb85bf0ba535e635d8a9087230a3c42b438d87220e3405a4d77889e0f2a6bac57d0ac61b4624c86d09ae32dcc0184d6d805e07126b3c04f11bd35761d784991681352e1d78cd89a4f17a41c546918c5e1782344c6890a09173e2e786748cd7349c348445b8be219ac22d4d4584b234e62788c229a4319e466647d78a1e1f5a282c48f0a0919ce61785ca8c1318243394525892215d42928add83961312519c37914652a8e1e08aa30b951f363e68adc9a1f0f941f3837b08c133e61fd885c99a702c41ca4cd1875e301a665c0bb032e32ee0588398850b0ebc1688284990715e412c859a98e70ddc0bf4c57875e158a4b1c36d02fd102e205896298370c04143834a9803096462d4bff81d6070c1184bdb97b601240af45c78ce2171a5fec37706292fd6352867f098914c6249853097bb15f45ee4be985aa0bfa298c2d50a612f7616a84e697b7056c0af80b701192f5e00e802f05712f362498cd290a3214421a88588d4f1a9c1f64bc787de0fcc1fb87588d4f0fc41fa8860877f1a9c1df47638c76303a3adc433085a20ca1f6c76f0eb60fb43b14bc580de01d404c80a71a1d2f0e5f28b3908d22fa25d1cb6503c6282a5cdc4910a4a14124a4c44f074a25225c8c49703612e0e0cb815c9703056c0af80b7032d037e06f8c91030d2df613a8314881f0c0c20747cf8a1e1f3a5bdc4ed0b3516de24b84931abd102e46b8c1b0d3a2fcc20585b68a87149c28185430b712de613a83188f9f145c3e74b77874a27aa3ebc5150fad2dd6022808896e715fc24d856296a315742a981d109d52d3e02682ba92c7258c69c4b4d908610dc3c84b418afa158a590cb21103a10f43c44b21886a10dc3c14b17809e012c1e74b138a222ff42e545b78a5a15c42db43bb87420eea585c291190519f62bc85628cb3196433e4b0788721aca57fc6630d392bf6246856d17fd2bee25d84b505663002578c57f04a92b8e1d68d3c877715a41dd4ae18afa0b541f04adf8ada161a3e6c5110f992b763eb85190f9d1f3628987cc95b7206421e878495b302e404546598cb20f0a56ac36d0629008628c802095a709ec1ba8314916f22dc1f44ac986da0e6a4c4c57d09d51bc64c4878a8d131a2433c85ca802f005c3784ab9805600b40fa80b312612a3605780b115192ab61d78030954b15f41f04aa38cb219f2546c1f5005e24c2539c9f50cdb19b43604a598aba15441f04a4f82f203340954a3781760e6a4b1c56b12c61a22519cd51126128b62768aac945732244fcc6930a7927d62b885290b6d27c666681df098927ae2bc83e0912f14a444b49e78762158a4ecc5111079275e06d8588939702bc0cb450b892214b428549bd871e11fa4ddcbf3152126e60e084b8898315cc26049ab891e26662b58bfe931306143a644c1839613024afc171032917ce29385f2922f145444f490b8896352a070c04101c100f61b3803c898715c4261468587061a12274c4e91331103e293840e8c97144432546c58a1e1b12484c03b12e51a8e2158bf48d3703d4351430d86ca0c3211dc0330d3506a60d4823a8b9b05f42e6490782fa02a2480c4511b0123fe066895e8a9f01a42cf806d1212310c483806b1202240c47f89171216155c2a78988934f167c096817b026103560be80d4934716fc4584157808a055a4cec33b03f62654046801d003e07bc0598314932b027c05081ef005e0c524c4c4bf09d61c22236c38708d9258e350858691bb067c0ea48b79a7a18ea457c3a7197d03861dc80e0910b031400d802d057a364c15d423b84760762432c19f03b1003600682c68e5f175c03142cb84d60b2a131c37904c51cb60c184608e47) (q (ReplayFast.packedGroup 6 0x3ab605b8e99808a022a646c1bf0b663a6464682309d5736e458dc1310ac5274601781f2939f273c0f281df13a1273e4e781e316353aa6015801b03893a9e1c3853c970f2e1c5ab81e114890b3e6dc823080470a4401142b185620b3a752c1bd1d4703ac11846b5843208ac63781bd01fe00c22a2c54508761ad2750c2d51ad13a7e21d80db0d691d861b6833302fd0fbe1f78760983f0e3c60f4e9d82fa31a2518c3f905da28c2524c495129e09cc2d584b88d8b147c1cb441186061b1420849d380ba29224dac9b513a53a6e1d28e5c9d330a8c15a83c71b5d3a5e10e80e518ed2e6e2878b9a9d2b147425c48cd81862332749c2870602361a707c231050e383a748c1bd01e208c2717c5b10b5e0d2c1a980b90111349628f8d249be7157c2a8825099ef084c67b4a4d818e38ba525c3331942007c56a4a49833e3372523c36d1be523f647e8a48930b088c66e48fd930a07945238a4b11fa29326f9c2f90e312f1e62e81d68a67133c299475f84e61d7a524cbc71491137e26c84df0ac52d4610f8b5116e5034611080d11be53a3e08b80629d1b0b7c48c4e8b84da0c2268cc35b0ca231ec6b04cdd8d7233725e4c36905992f1e0f189849477106c6214859899a34623afc2f50d910fe61fc8a2505ce2f221fcc2df05c628ea1f6c3ed10b22f1c1ff83f90ebd2cae1158c5b009603ca572c3d307b231724e9cb2b13a6043c5724a9f821e045408b8a9e9d1316041f24e8782d630dc6604e8580220b1a357c47b0d5d39260eb8256882b0b9c16f8a28866b0cd420a8e489c1b0e945a04471870e11c2528c51b1c1906660cc8a509c1b11341578e0c9d070aa44a14e818b622e0a73fc51f180939f6593810b15e5099605280a304c939ee63d8e26978b146c5e282a71c1939e609b8186884f0eb42134afb8a362bea73bcca712960d4273ac51b09652b1e22682af158e30a23c2c829086e1e12652c35506a20a1c1808ca49373147415a89b89ce7184432d424d849a389a738c35b182f305c7134e6f868225e24bace27064225d2736c48d1a2919ce28886728ec3223c1fe876087df0fbc1fb876a9cd715fc12b4d118ae6097c6884add996e32ac6cb45758aea2b72734c0c7120d242e4858d829ccf01346d14e658da6107a470c01d11c1023e022808e9cc7086c1154e618a3a06fc64f4e5f8a3a12d272ec44d055e0f226dfcdbf0061396e1d68280968b110c20f42c5858a078c0f28b449cb316ac1008dea8be3014c2f840df817e059c06f4e57808e32822e7c42d0742123c14880230606173a720cc47088e2f4e02683c896ff0dfc45d4b038a3612ea35dc44f079d083610681f48a83143c58186830a06150c2a086ba96071b0c359853f0b712af623f80bb09052ade2b4843b0ce12ace5bf8bd3097e2f8a536cab3027204d45364ab394c604ec5814a5194a22acc09b8abc95572aac09b8ab695eb00dc03149b5936a045c0858af495db0cb472049b19362045c57649b193d204344d84e5580520aea729c03300f139460618cc09c9f030c0914e4d835e07d2725c3770836355a724c3771aad391e4d3816299f704cc67d4e458066018a721c09d01620e5a720c36d16f938f600d8e3c9c7f01ac0348a5e9c7b00b415d4e3b8b7e1222605c1811815069e0d3820903a92e0671681db01a202bc081491b970205cc0ad44b785ca246a212ce31084a108425b8e3984ea2ff271bc21103b538d62df8c2a9c6715e42cd43c38876036c1e14e318aba1084212828317f933361bb83128d2b0e14146853d0d2a008a33fc67f0d8519ee1d883e68a0b2a446558ccc8947123c33d86830a0a128a515ca2b0a0536260278d88847315cc11c8c5281f303e41b783e09c5f05340954e2d98ba07626fec035018204d40918dfd00c52ba60b78ae89c570d9c6b04e2986b63582713c36104de0b1a712c2ef064624ba711c46702d21912710c0cd120d17de01a85f68daf110436b4aed82162bb270fc5790e1d387621a867088db10d42364e1b85c62f2a617cc2f0045041e083810513b9141628281b303ce080270cc5710a522a444f8c48d0d7e1b0433b868113e1385e2b6858713761a724dec449137902b62b880ac9acb0d6c6b24df9820a385a6f1c4451bc5361e0438d869b0314446c045058a2214122e5c5110b9530a628d8c289be310fc6f847cb888a1f2a658c51d1bf123de2208cb0917f042447b434f817222fa1a6c34f0b660d3270bc16715d133a617686378072018a002c10b1aca0b9c61b8637002200146744e15885e1722709c04d188a03ca708c04d0571383e0d984a4970701c40378b829c1b01bc03a83529c1701c403a84249c1313a45204e0781fe38161f38dd307c9380e07f82549b7f36d46df4e018486158a6ffc495054612ca1ddc42d077537f630685d890a7060c132485190a210cc21c88529bf715fc2734cf9856a33e20bacbed02ea05ec0ae4df9892e06e425a4df7813e272a62bc17118d12e162c08c5696a72d4c52081e11709371e0e18dc69beb086466c4df38492158a6f8c45d197937be15183a9079d279e2be89e6912705d4472819691032204449843510e12206219843911012e0e04c80a31705362603a8d889bdb167c6da8d409bd711640984de98f7a10cc3e04de7886611c26f2c433086a20626f1c0e5024e057a3e5c1270f9535061d68d4099a7) (ReplayFast.packedGroup 6 0x372600b8eaa9ae3005c6b8491f802e247a66ec01719b9261600b89849b13005c6c44cf7802e33da6e3c0171b912a4e00b8a9281f3005c07c4dbd802e36f2668c01719a136ee00b8dec9b73005c6e34db5802e375a6d2c0171b4936be00b8db899f3005c67c438d802e0e326bec0171b5d35be00b8db480ff005c03f4afb802e2bea69ac0171a69337e00b8cde92f7005c4bd418d802e0632482c0171209301e00b8c06816b005c05a4031802e00c25f7c01717dd218e1fb8862986b147c04382048947145425146478c8e080a160c3030581218e5858c3490bb02e41cb439190ba0e444314d2f888238c262bcc5702c134ae14f8c5e99cb005c0758dba996b07446be4c93837e147469749f793ee08c2617c0ef12fe158435d4b2381de25fc2b083ca936726cc1184b1d84520b124d9c5610dc126c64e78117021a26c40ef89b283c32c744ee81e116452fd612b856107cd2f661ad82c694e7102409149f78ac20f3a4c4c0870e1f147c1034707992628c2381c519091a30ba02fc169030d01760778d2b0d75016e2468bf4802f005c02f805b19ca365422a8d6f00ba387a291c1e513ed005e00b805f00b633946ca845500ba1c3c71a85bf116613cc38389f10e05017602e8a730e0d017602f805d0a462622342c25f0ef1105620a8a3d1c362f6220ac685082a28d264fc4f3055216542d785b11969303622783d0864b0c9429e45538aa2154c6064be786421a2a160c5cb0582360255dc90303fd29c65388139026e2aea538c8fd026a29c259dcb3b08d62f9a533c2bd0572146c64f441780ce01b45334281882e0ddc14045418a4e1502784c58107ce36542ac8561193517a61ac8321071617a403e4f0780d6019c0368a809b7f111c1e84c9b970a36fa2dac06919350cbe19785b4852f0ee40208296876b167c2b183b3876a0ecc0184ee38aba3b8a782c43f0b7e0eb42bc845d157b2af41f24f03891205dc23f4347868e25e2780c3790629220e1da80d68d6301a4358485590aa21b414788828a070274058839a864b0c9418f85029deb3bd46124b379e022cdc2328bc29e03119c5e14e019b6a3802635cc6b02b13bfe6b18b8a9dfb05640b084451bbd358e62d82609a830a646a04c39987228c2635cd6302f10c1e0358c7e860b0c1c1828e26927305f41bb8c6b005a24e23ecc5550abe138a3e8c7d90a321f422ddc57108ae16ea339c5670ce539561398dd28033006472a4efb89263a523c9c3f707fe1e4a550c99f021e2a824cbc10d132d3be668481fe9def03fc06b4ef59ba6365255ec48302e62af2777ceef0c313bce60a828107cd3bc6034840d06c6116a777ccad14613bb61d28cbe957b2af40c784829dd7132449e4c0f874a303c65f4ee381ae1b4255fcabf020e2baa1f1c3ad07c51e163c2843b08661e2276ec23d07cd1da63b485110ed9276671884b8883f276442043e387c6107a75bc4b905ea12d265ecee310810f8e1d683e3197939e60b28e789d5f110476e4b0b8a322c2a5eac0bb17a937f60b28dfc9d5b00e475b4ccf82ce333a2f8c06b0be124de0bb893692ef00ac4bb430786c20c1a746c35b1d1939be651845895d3042457449bd8b7e26f24c0c441130139460a88eac9c8305247574e3f80ce38fa640c3a51c8105e60bc8c809bbb02e47374cd184323342205c565081516162c08584917f02fc45f4c9b86ce326a6e0c2211b81150e287854292ef006c4bb4dcb821237726a0c4431b9534a62cf8d4098ab11246944329886a0ca2344c5110d1116de24a85b696e7087c5b94bc185e623a25dfc04b18a928c60b58e508697112424485af069528be024827506720aea38cc36d0e31288e0bd8cde943f106c61643f9943e0fe417482e505c2288a50fca31143e0bbc1758a2e943f2efc1788a1e946328c45e04ee98b7e11fa773c0ed01ce1b42772c20f03b5336e66d84a49dc71d440c2878e88e310d42384ee18a9622c2336c629046d148e291866c9d4f145c75349f583a206c24f8c5710a5227c44fa4b0b88722c2a74fc5691d3d3b7e16a857d074a0f8276ec8f715da26022bac48d0ae92f561b98cf68ec71d8c65f4a3194622f5276dcabd072e11fa450c5270a52228273ece7d14013b6624d81f493f3145429389f90b9519ae335853c9daf0e9c22e8df112ba09d41f1c96907c5104621784108ec711fc3b184829683124c5a04ed587ce03146c1467f8a522a4433f84c4978f094c12a820f178d3b4e58f8aef021627b2768c259128126ee2aa85988ceb26ec33a4ecf891a008a2a5c3a5187a0f2402682bb005a09e413983e107ce060431281030a9604c46a14dd78432375a766cc5d1b1d300e21c8c029d9708a412a400586b60012764c167030d3b1e08988ee9d8b044c46c4dfd822237f26c5c5111b1534f61538b0299df3a2469e80ff19dd1ede12f87b69b5b017c6d64ec3803a00ac0794927813e249a760c02b005e2f5c57d82bc9d7f03ac07286d09d7b01344894cab9956172a75dc4010cb6197c3088619058e02540c34e7386ce119c1638e730801038e1dc80e29d730db41894eb785de388c6648e8e9923044c4778c9111b13ad606085f699c30d8c6704df58096011c0af4aa385222a8a556c0cb155935c610c8df51ae139967328d0a9d672a4c0df8e949d6306fc6d7412b818e04aa56cc04515b13abe06381710255))) (q (ReplayFast.packedGroup 6 0x1e9e57f8586886b10d4217843d0f4d32ce43e8cb30f07311c776895d1be2117476b8aed1d5d0ace159881b08621e0a60dc6771912172c60d8d808f3b10c4217879c920333643688dc68343262469b89011a4a06846c487cb1571281e40e8291105121fe22e895d075a281a437c86f087210cc43f4dbf80e632360378202894319dc32a84a10a920f025a2c3ad16892a96039806f0409283e4908ed71dd918fe2478b130c7e365a503cad315490ace21e842f0f0d0a862208e82843b157c10e821b09720a84159803093fb027c0fa4501940e283c28089fc960706fc6898d6b04560a741568dae95f706dc16749b3991a344c0df8db918ee37bc15a8dae8fe339d46038afa8fd336fc37081b713651f7e28d8d8d160515be69a8e94804315bc3a8856f1eca0fdc4178f6507fa0ffc2b78815108224843f884471dda208c4258e83050e0084423456f8ade1d042b78f6507ee1f847b283fd07fe15bc3ef87dd1e821f923efcf6b1eca0ff41ff856f0fba1f943f38eed12421fc4143829b0fbe1fa475082c10fc53dae7b283f707fe15bc3ee87e1129215ac14382a916261f9a7b4c29105813d9e0df82a91b7115be2b785870d3a2fcc65b4f658b06096c1308b8c9ec706143e04f61892638327a0c4471d0522461518dae90df21bc21a8890989b31340794f278aaa242a791c55512160b446d74f1985c62832614cd130a3a12d42af8c289aab249c4bd463f83660a1c284461d8c3a18fa614cbff1b792b1e6148a511e522b1a3cdcd550f35387e13081309b7334ec6dc8e950abe3a426ffcd130a3a37fc65884bb056a387a378c6f1107903e605980f899a3156466842b18ac20ac2770c4931e4d37b62a88f1899f3009c6f64afb9cea2bea35dccf91a461aea02ecd2300b93ad66918f40996b126c65a4e878a2a3612591c44f1645154e2798552926f02ec49b4977805a25da73ac4951ce9105e0348416954715e477045458a322a8a29fc53f0a892cae10c8b2a9ccb030c7434a2b8a1e28aa07cc0a701f1389601f8e2499a3157466840e38082038a6f6c01d1bd9386e08a8eb4927705a449d46958a321a5225bc35b096d17de08a85f6991b344c6464db99a26386a491cdb91e95142661a85091b0d107e65e85110de2107a3ffc04d12451d263a483f707e61d1a3a4c74907fe2032395c72b04be1d123c4c78904be1ffa67ccd2319f11fe63fc825f0f05200e401825f0f1d32e67328315016232e47914f5f91ae3b9c3524f5d8afa0b547adc3a51b053d662b186b9078a38427abc6e1197d3d561d28c47190203a46ba4c2f9a4630bc3f9897e9e9b167c68683ad1ae936b66d68d749e8700b416b8f4c8563086c78b82b11b5d1e7e7a187ab085e1e7a7a1c431087a21da370c2ab05363c5c5f786e087a30f247a183d09ea70b542be83a51daa312a7a1c3a91e2d3ce66cd8cb69003200412f878a9d5f052424046bb81de30bc35d81c31e851fc622387f09d4311744ae8eaf1e720c52570c3ad08ba2b826aac42b0f3914c62988ea104221ed263cc25f18f12bce579810f14011f662b085551aaa1f62446c25b192521ee41e8433105521ae435888d10f53d465698aed05f90176077805d1e9f08b43f9c2ab053636ba3f8c57d05aa0e9476a8c3c8fdf1fbc3f884390fe51fbe21a84330fdd3d361d78d82921715844854f4b845608cc0758dae9e9333941184f4799ca36bc1164adb95b610ec21c87829d67086c7594ea18afa3a827a2c81f087a1e2a7a1c1bb17dd3d0622780ef1bde2c8c1e583ab180d3cfe7328c869e7b147c4924f3b8546086c78b4da58546369279cca87090139d61508e749e6f34241004f359b2203ca5c2c03115262e12799c3b11c0d3c7e1518f1e95c70abc73a488f97de0f2243ec95d15a62b8a436c86d10fa10e44474da18a3a3682794c4951e513c7e24982b51e3d387e78b8e1e9e6310c421e88749e5f39bc0984e078b02381a796c581074a3c82795cc07092a36d2794c4971e2d3c9e24a8ef4989b31346c8486d886610d44364f25989a36aa70ec5191c391ece3b8825f0f653c8e36b83771cc9223621c888c9ccb0e9c2208e649d7f3a4475f4f218ac616b41e54f1f97de371a105c20b1db13c7602682308933157424c83cb1e2f03c478b4f1b99ca058278cc55d09b20faa5e9cbd307952b8e22e8ae29e2f03a40184f1583a237ea441c127110521ae21a843310d53c4e1d78d749e23031c0794f0f97de34aa753c5271d4d037e08280de9e1b06f40184763874a111c3b18c469e17021c228815c98f3047c2188c789e1317046024ee78a4e128a771c527196e128c3614d1584c213fc12d8b8e95ef2bdc50b810b165d2e860d781f2972b159c68a4b93809e2fba544c3a51ae927de1e789f707560ea40de81b70061131e2638d42950f0284058818e950b2a245438321063e2a12543cb93064e2a1a544ca8917420c8c5ca4c5798ae057a760cca109113afe0db8bee9a7f113c0778b23181a1b840278d3e923723fc48d4eb39d8608c200bc0171e110ed600b83b48767005c1d94eb1802e3b8a64dc01719352efe00b8bbe9c03005c7004eab802e3b9a5eac01717a9288e00b8a229c3f005c7584c8d802e3232167c017059d386e00b8eb29bdb005c76046b5802e1ad2556c01715591b4600b86d09aeb005c6ba4dd7802e3afa677c01719dd) (q (ReplayFast.packedGroup 6 0x172c1438943166f16cc2d68b21840206bc3ffc7ff040d1cf638f87231dda0a1c39e88028e471c7c39588630e452b6e14883c08e3f2b6c38f8b2119ad2b6e38f8adb0042335c65982b295b71c7c56d8cd690b70a3442d44a181b21282211c44508451e6e21a879a95f7007457d4b0384323c9a57fc02d1e65087e24d821e8f3b10ac3ce4ac7837e30a2524c1bf1b71290e0df8dfe87530ea469545538aa6327a0b6c16d1de1126624d849893fb3ad469f49f588aa2cda2a2c4390a8926fe2b58cb6864b149c192471f831a1c7a4dcc291094922ae07f8bc68d773a84244461d8166318a277c3a50546381c15a82a315fd0fbe79f8c8711ee09d465c421f843e27d21dfc57f190a1b1c0f98267174206b45a8838187ae39aa0cdc9b91b4906367b68d130f5a3d2474a8c290d76008410c894117fe26240c684ef0afe253415c8559149206d20c6c5831eda1eb4010819b131208644a08d131e923a5474b8c290d76147427e8d3505ea0be429788d70d3a2fcc69489bf036a3cdc0c68a9107dd06362c081b103da06341ea885304ad06362408381031906d62c0856307ce0904098419b9eda008410c89410f5a2ffc6898f491d2a30a435d8989033613bc2bf894d057204c4524823f17ed066e3d68f6d1a263d2401082191a52160c3d68f6d1a263d2474b8e95185213f469a852f03360bd416e80211312086411880d9050e1aec28e849f137e22ac1cf83bf112e2d545f08bdf148600dc0da861d1c4d22ae45282191ede25023ffc9fd04011eb67b687ad1d2a125c2af8583092615442ab8db90a3a3cdc11887ff11563dcc12b80c501e601146d047ad8b063db46d1804d0a3a2b1c2ab855f0aa2124c7b084970f5a03140108f3711563dcc12b4ac78b063db46d18d131cbe3dc42778b03158e22441e28021179a04c44728e991cdd2c0e6d187ff1d66384c2bf8b0302623dce6ed85fc9ee33db472f85831b46013468984fd0f5a0bd43ff8eb301e6031400b45318a622fa27a4c55f092a125c7a44f6f8ac6091c2914f6d8be61f1a646c4fd058901ce0398b830b66323265dc09d1975324e35c8952989b2a4c1da48ab9d86368445589fd93fa3a62581c51b092635b425c4a4f813e3a62455c20103fe14740228c4c913f01cc03781fe913322ac52783e4910f221c44c8303113d254e0d1895290f32c0c27e8c928f5b06fc7b384fd1bfd1e8643c87ad085e1e8243cc43d086221e27b5c4ef1cc13ac668d88f7154e321a731c55f1d611ffe12d87fe83b307644328e628e070a443814e919d2208ac0db8b009ecb0e3c75c4f5d81e22a22046cc57011a2f6a7a7cd3b1eb93c663c8825f1009245e28789169a4334842e44b9986660bea438cb9f1e322e621c8c87107212aae1d28f4f079929b65368aab11f93d866898a9295b3394456c84889eb708947ac4f4d80622ab406283e49e970a8c78b4f13808a03ca787c0f11e1e3c5a447c0e901e200c435c888e98370e0c60d408d80920232736c5671cd92be63a98f4b0f212b9e5738117021a26da573c9d5021e2b9a553c29b1e2d042e0858af8935b2be40828b30820f2a9c08389ac959f04445674beb932634b2447c0f1111d2eae5d58beb1e252eae5d58a1105d22eba448c2b511212fae17782e114252b2656483528847108c1d98420811b315c046809d18d119f61d7867c912f149c44b4895803e00bc03a83b502fd19b62b985b90cda1b02438c87117d622526f7cdef111610c43d243e388ba0f8a5f5c28b051e221a438c28d051e21c2430cbeb10c12bce5798b8c9e9706144214f478a2e14544434bb38b7e1662173cbb5142e0b9c5d94873886e21ca7a0c55f0ac23cec5a14f13942e0b8c5d94731822e2cb236ec6dd087610b43984eff85360b4417e490b8aaa0bdc4854add929e0f9a3dbcf4b036e06f47a3477f8ae62b72342c6850f6e1dfa280c5011a611fd625884fa8f631ec43fa4ed7844e253a757c2271ec138260748f5a8eaf1d5c22b875898f305940b381630eee1dca620c2251d792f967a68dde979f13fc18b4b878a5e2e1a5e5c57d18823b524f1c04f13c52afe1398c3a954f2afc088810b154d13a62748e08973b0bbc4e14a298452312a3e9c9e71e2600c239fcb9d0e7e0bbc1758a3c8e7f28a41788bca8e771cec3e983f50e7d2e4e01682bc96870f242d984b893cb279415b801911c203bc5918b93079527ce1b7839a90c3215c1c3886093cb113c22882b6820f041c4e0480b93ca27ca3d8c89f0f62202c5a1889c973b2f3c52082ed17c92e5e02782ba9687159c63c4b019b5e2e5a505c4ff1b51280e5b2810f15dd1966501865893e72e744f98a0a93d32ce4520810b1601148e29181df03c627a2291c523168535b60268f349a5b013415e450183c614024f1cd6d0579264e016801f01e5263e1c98d2d0fe126364c6899305be263a274c4e913c53a861b8848294132e9450682ed17312816293866a93cb279450482e51409279617489e49ceb08c42b083cc9ad728345d282e7173d2e5e78b822c8cb335ac5cb464b8876036c14786590c9537be21d842d0f5932be0598cae9bcf01bc03a834c9b17159c6c54dc7845608b40258c209ad7282c1718b9c8fff35ac0df87ff046518261c4818500c2036c6f38609023536061c98efe9a4b111c71a83a5187a15e44a182f51da92bfe5498d6f1a85) (ReplayFast.packedGroup 6 0x27b405c8a77006602ec58f809d0c86116c5af88d5063a04f47a882f916ba38ac5b38079015304cc09b8b09018e02a209ec0b914ee27b4028838d11aa2d942ee861b01762c7c495831d07060e4c28b84630c8a04f409f8d1688b701445b5827b08b60bdc6d4464396c209345af8b610bb2178c0288b6b13da02e453b8da70ebe25c45ae445b8d9236a21c6c9ed01762c7c1b5c11716c901465b2805116ba27b402980b914ee00cc03380bb163e0bbc74785d7071a2d9c1b581690c850e3605c8a7701762c7c0288b5d13da00cc1778e8f0bb2178c1c68b09026e01e21c6c5d90bc6175c0288b5d13da014c05c8a770066019c05d8b1f071a190c5ad816715de033422d832316c21a1e20d817888b733ec03d438d813a027c04c836906ca2d7c5b08d4f08360e3461f405193da014c05c8a770066019c05d8b1f125a01445af836916ca0ba474785d70c862d6c0b4816502ce2d9c5848aef13be033404c89290b02092c4d78cdc80a30bcc0508273187627b405c8a7700ce02ec58f892d16ca045c22d83db15de01441b28b61065a302422e839280a309cc04c805113be02f44d48bfe88b727b405d8b1f16ca045c02980b914ee019c04e8b6708ce0dac0b488db08b604cc09b840911322c2233ecb1f13da3b4c0888627158910ce2b385150d5910ae2478087194a0e0c5f043b58a5e2ea2093c127076a10ac34e8bf3110226fc437442b91ae22021dac1271bd210ac2cf851f1e121e121d9c51f1e1108d61d98db10061070611a8020824f37a42158785024e27dc43d81c1024e147c21485a10ae61c8c42041c18f0a049c2148d0d03821f8421987e48383021c6f1859f0af63b4410c8259036e33743db83111b0d049e343886b0a3a049c3f781c1145a130443641c18d0e21ac454859f08521e1468683b50f1234d40e082790cf91e264bb8784876b049c3f785730f0a0ed43ca87ca876b1a1c43588a90b3e10a43c28d7b1a1a34d44288393076a07060e082b8876b157c13981bf0769049e343886b08521e146868219024d0ed628e84b50b26202a0e0c0810382318a093c57b11520ed4093881d0f123132454c9a1196213cc5eb481d8372070462643b58af620740dc8df51c620ed240ec57b0a3a167c3c489d9129a13cc65883b308491e260408c628d0f1a1c2148d0d0f0a3b4440e81b30f1120762bd8ed1180208640258bf68f2b11546f285a10b4a20745a588288d0f1fbc2b986870d7e19dc6f2886f140e172a343ccb710dd0df627184e706fa23e2301c25909b90d5660387ac841b15dc2ca40f78aae03dc0df8e5e81ef16b42cf89f7063a14746f989030f2a06e425881f71bb608344b383550602310c1c188a912a21f6c723868703ba0da401f860301ed1e566f987951206077c3d74df3837e17f263ccc79039927de0438da088af113c07789f686070c0c2a0439d8a1e15cc22b839c88df06142374dcb8a1e0e72550c3e107d20ec430042e785ce372c5504ce188363332348c26d06463384348807a95bf15742af80d680b715b402d8ade9b970bc41748bb09b8f1f6c17088a496f715dc5bd4d9b8896167c4ae845d065e11fa629c573046e366c629446f87e211ba6ddc1bf03191b7e2b98f39046d1b6e36f89f90db536e66dd810297eb16045fa4da5818a367635c8bbe9aa30f9c1f483ad187d30363c68185107d044e0898117133d2ef62938bbc8757013c0248206811b113c6438d77181a0eac04641f1946607c21a8c06f00ea0d424eec10d021e2772690c3d30d51300e28a8d20969715a46014b07852227e257bc1b31b452a7e2b48b0693970b542be8ed4935f0f541ee81a293530f641e981a283fb395c0fe8c1086cf006471e88e11309053e654861106ce3a140a7499b9ab614e44e58536932f26a454f89971b96044c4d74997953e265c4cd4ae795ce2bda4d8c9b10a452cd65a581e514352cce1a284889543284c1728a1485c72ccc59a82e313b507fe6ce8aa1022a04244db41a7834e07fa69fc5bf17f52e4e00d8b92862735441894d2b9ab628da4b0c09d12c132e62d78593097532ce63b81bf0abe3a523c0c781101f06144074c4f8442313a655cb5f06ce2d9a455cc5b009606ec4558db4960b13dc18b420397da080a558c1bf128129c61bb846094d329c45828a7114d22ac2631c51d040d30a66b780311936269c5ef48ab8aba155c24a85811ade22ac01849a18a3a125c0dc84b88ccb068c3ad446f88de19944d048738b0221ca5cdc1e7173519fe2b8867e97bf08845ef4c1b8af616fc2cb49838922260a5ffc04f00612ece2b38e1c96ef15ec5d98d1b0432029c051857b11620e94230859b0b5216c42b18b771dd6250a5fbcdd7036e0ed25f0c9f91d2628aa564cac9072521ce1108e0290b7354418c47038ace10e438146758cea3a1a42ac8f105760f323ceccab196d1e6e24f88550522216a3adc1af040110d621a879b0f3a21ca215c75b08552106417843310812f7e1d88ef696ab160410c822b036e316c4c98dc70d6a1a5c12a480184ca132c6f947f9851e0a3440c47898a0a21b239ec2f9174d10ae413842b10511c8e2938cb7140a306c35f471f91fe0f922c5c0e91eb90ff60c683fd103e0ff40c68f45108e144c4008cd687fb0ff43fc871e87fb1cf439180210e3e086411883a50b021ecc395878910060ff42c5869f0cee))))) (q (q (q (ReplayFast.packedGroup 6 0x36cc5b389811a661d5a0abc137035a2d8416e8b5d04da0edc01b894302ae29dc01f8323052a18d4125c5df03df39144f641ad80a206260068188826f0144006813703130db41cc4137826e27b416e8051001a2f045af8b65076e2d840c48b6706e20e620c4c26f006e39cc0508b1f027b394453b413780a20e4a07cc26d052902de4f680a185d201f61268e4480a30edc0068051163e2d9403e82a5065a27b45b080a113e62d7a050c037001a0ba41378e7318322d9a03ec3a518bd01464908d2a806f003401b8b1f13da280c0b98197001a00dc58f89ed140605cc5b28115158a031431d8959161202842c0807d14ee00cc0288b63125a11dc23e8b671be2063c0998c13016e25041138dcf04ca3cac6768b5d0d2200f45b08b5f065e09ec75c40b788f611f423b8eed074a0cfc07c8eda814300dc58f89ed14062d9408a8ac5018a05cc4ac8037163e27b4501805116c6028423b8b6708c62d9408a8ac50c76014c4968b091be205b45b085851ec9028601b8b1f13da0034501809b82e6065a028c05100fb00dc58f807d158a188c50189ec811f0c8460b407d827a27b203cc92d04ee09e46e6405180a22d7453b8037163e27b4019807902662d9450182f1022a2b1431d808f00fa36a2047c92d0b0a09cc5b0897516bd01f601b8b1f00f201445ae89ed16ca04545628a030c76160402680c505e204cc53b8033125a01f417a8b5f12ea2d8403a8d6f011e0eb429d8a3316d5023e03a892d0fc901f603e80ef1a5901f625889de80f300344f68037163e280c0b9818e80a301e44f68a7700fa18cc4f68a7700fa0c9c01f805100ea2d8413685e9052a0fc45b2407d864e1794345405193da00dc58f892d18f6277c09e8ac500963a345af8a030c76160404d83d703463b5c7a6403786d627b2006c09d001a01f4050808f14ee27b401b8b6700fa2c7c0288b63026e2d6405b81f713bd04de0b4846906ba17c430d8188816f003404f80b68143086433e408f806e2d9c03e8b1f00a22d8c234835d0c8602841c5864f0bc6023c03d803313d9023e0d68ac500fa2c7c047809d026604dc3ca40a180a22d8c19380a116b906b60288b63006e2d9c03e8b1f08d20d74321803b0276092c5ae80a11a4e01ea050c08f00a22d8c050831d0642355c5b040b7835a07ba03ec0b70bca027404f80a112f629dc4f68033011e01445b1895717ce01f45ae8b61063a355a05bc0b7158a027404f80a112f629dc4f686430bb6391409ec11516c902de006822713bd023e09e835f1612023c53b8139158a02dc02589de816f003409e835f1612023c53b8139158a00dc36b81330abe15544968f34811f00dc006856106be108422185b3161204f409980b7163e04d4562808f044e086c3ff435f801a04f40998960827b01445b1803716ce1a3c09e8a77006e14e45b3424b864e349c479413d801a027409e8b5b019e33f209ec05116c600dc5b380b7163e11a44f6864301422bbc7698ec90c3218542ed814f0c6e36a45af853b16ba24f42678b6a815304ec054409b87b6280a01bcb6516b600344f68037022e280c08a8b1f049618ec562403796b600344f6803715de092c638403780a22d8c01b8b1f08d6059c04d8cad0c32062204dc037163e319466740378c86028404e809f12f629dc72285d7195200dc5778a3111822c2201bc00d0496033c494401388d6045c4638e8e801b01445b1800d013629dc09e8b5d006e004c5ad4037925a0d7c1ad835916d62d7c5b083d307b20ce46a44013813629dc09e8b5d00922d944f680b7163e01445b1846b001a190c49680131d1e177c29d865316d62da41c5890d063a340442c4013827a2d7404d8a77016e2c7c4f6800d00a22d8c04c892d006a00dc5628b3f00262dac2998b5f000a2bbc1ee83d51b4914ce09e8b5d0ebe36a209ecb6513da026c53b80b7163e045c29986c8813727b45b2800d00a22d8c3f78b5d0f96280c04d813c8f971f2c4f6864311a91fbe3e589ed0c861fbc46a480b86b22d823f7c099001a27b45b2892d1406045456280c507ba0f5435c87e5977e277a3e5c00d00a22d8c18e8321064e2d8471c8b5c815302a4562479582562c223c4cb091c962d82364c9ed16be190c01c80630bae01445b186111d1900360288b6316ce0034347c46516c900365b3800d14ee14e629c86c916c114e64f6805116c60d7432185390716193c2f1868a8a7301445b180a1063a0c9c3c4401380a214ec5b1400d8a662d7c5b3805116c6003400984cd8a762daa009cb6716c202dc58f816913da01445b185390025003605b8b1f02d201640288b6306ba190c050800d071614ec18e8b6916d613345ac83070f2a31ec34744cd9a8e3c0413184cd11291e56050826b0f132df45ae468f80a22d8c29d8b6b13da1a3c29cc4bd0a71003605b8b1f00b201445b1835d0c8619443268c7b001a24ea3c2c137161114ce0288b630a762dac2998b688d9327b4019805116c6190c2f446ad80a627b2321c05108b72d8c1c6cb6505db0bc44f6407985da27b2028c0b914ee27b4019805116d60e3403c845b00c514ce050809f0a6501e60288b6b13da01e422dcb65027f0bbc1748b5d16d21d7c5af407980a22dac05d8b1f00f205a45b38b7f16b504f61ed8b5e80f317642f180bb163e02e453b807912122b1203ccb650bb2178c2eb8611071a) (q (ReplayFast.packedGroup 6 0x4f2009c149163e0014577803f02660004231803700260c7403d85e70c36061c0b480508027052458f8071007e04cc0008463006e0034009807b0bc2179c317861b030e02540b48b6716b60dec6a78a23120a2d846988e8a80270c8c04d8b60800b000401f8133006e004c31e85e7000a01ec5af831d06462d8460a840901362c240b588cc813704cc6a7814916ce2c7c75689ec802704cc0008463006e30dc30d8a311d922c240a48b1e800b09ac170803f08c600dc7148e2b058e2d8c5b3809508ee245458f4001806e03b416e8001000a2d74009809b0266039c18e833314ee00fc09ec92f13d9039e00081890025026e0098001001a026c1998e98813727b4076800100260db416e8a77006e00341cc831d11a9004e0098b6480a30f6c5b3401396d227b45b0800101da0b7401b82f716be004c5b080ed00020bdc5af8361000a2d744f6803900a601b416e805102a2053458f8b091d1e059463e4051808a01446108b61000a2d7400080ed05ba00dc0068aef1b520bdc5b28b5f13da00e404d807d1c4e29dc31e86411d3230dc2ef831d14623a3c1828b09163e10240b88a4c813700145ae803901da0b7401b81331c4a29dc0a8814d163e2c243838e8e802701f453b400581da000417c8b68800301444968b6316ca004c5ae804d01362d9c000846b163e05dc00280c5184218ec0a481530b0208644a089af0d72362461885ec800b2bbc5b18b65000211ac58f809b16ce03b416e803702e62d7c4f680051aca102461b8a311612106c5b0830500fa0c7409e400181362d9c0098b5d16c603b401b892d01ce0ae4577800106b607d215cc0c50c761b642c0821912820f546ce400181ce05cc5af800102d6256c584417380262d740c880ec80032d945b180ed05ba00dc00080110bae018c4f640118c2232a416380111981039e5b18b1f01362d9c0098b5d009a2d9407682dd13da05cc15c80e714ed0ae601b800d00de2dd474c831d06722d841ac838b0ca2193c2ed81eb1d1e2bd40038b3f061207dc698890516b505ce4f68b63163e026c5b3801316ba2d9407682dd006e04cc13b8a77029a2c240b288ef02e63bbc5774277806e00cc72285d90bba178c30d807b19c639e418e878882e704cc4f6809b16ce2d945b18037029a2c240b288ef0c360f6c6b28b5e8137004c5ae8b6516c603b413b813313da026c15c8b1e813700340b9809b15dd0ae601b8e230c3635940fa417396c62d940098b5d02e603b213bcb6316ca004c5ae804d01da01446108aef02e727b416e803702e607d65af819185ea2da20b9c16f0002053c39740e780a200dc78887850e65004e5b28b63006e004c5b3846506ba039c58f89ed19d23ab42ef81330ca6093446940e7801a039c5b1817315de00dc5188c370bba33a44f64173801a05cc0c84013801a004c58f817716c606464f681f50321004e14380ed00262bbc1ed82fa802727b40b38b6316ca03b416e8039002509be61c8e8c849b003418e83271d3229da0fac037026605440fa40e781ce2c220fac93314ed065627f8b6881db2d9402883ed03ea160c5b280ed16ba00dc0068c1916c60bac4f68ce90bae17743088ca90cc23a342028b5f08d60f6c58f8aef02ee28c40ca8149161107d62c188b10b5e16c44f68b6716ca03b45ae8037001a24b401c82ef02ae2c7c0fa846516c62b24281804502a20d3a0fac03716ca03b45ae82ef0eb1055e2338ce71d1d03b60768b5f006e00345b289ed05d2093418e81f5186e09bc5b1835b04ee2c7c15c8c7b0c8219442ef838b1c8a119453b8b6702a2055a15cc31d01da2d7c0268051006e003471382c716c2001c64a806314ee176407385e3161201ec518813304f33084577427786b60ba425b865118f6176c16380071d1d09be01b8341065a29dc0508b60849b03b45af82e900a200dc0068e1104ea2d840508e2714ee18f47288979029a186c58f81331612388c0b28b6711de36cc5b141f58bba00dc1748d651c8a2d8c1a08a76835b10642978b6a81db0134028892d0d7a09cc15c831d01da2c240d68197005603240628aef03ea124c4f341f584e600dc65382db1ba623245b080b306ae2d9c518840d0bfe07ac18581f51a61065e68f804d032e1af20d6c051009a09cc15c86bd08a22f14028804d0d7a09cc49140ed80a203b20cbc2731b5e301c11540ed809a1af403880c704e6248c02680f281cf05244af4051806e01445b18b6501ce0bb43ac805116c627b45b280ed15de0bb401b800d08d6119458f8b6702ee065c5848a31186e17747228a7702a2064207cc5dd0cc21002076cb6500a22d8c1768b6500a22d8c07380f916be0f6c5b3846501d9001601b8d65000a30dc58f8a311c822c220cbc1490da503e65b2805116c6003407c846b08ca2c7c5b38177032d03e65b2805116c60b9407380ed806e1d62073cb6905ba2d940288b63076e00dc49080f916be06b407680e712920a6c4f68d65186e1984200846b08ca2c7c5b38e5102ee052453b8b09014228c45b08aef00ea0c646978db8835b01445b480f916be0b745b28b63076e00dc00689ed1aca1984200846b08ca2c7c5b3815782ee064207cc92105ba2d8c1db8037001a0bd44f68b5d11ee252401c8ce9182a3a642ec8b61150a18c407c413799d20c7c1368d730bb1014601b800d00a204dc0d6815711d2) (ReplayFast.packedGroup 6 0x291c6d440b788c62d940008ac5006a00dc5ae82ef077203e403140a9867a0e5422382b6814327b401b845b0475026e0c68404812b0004562803b006e3914497831d19c201460288b0880f3003419c897900ea09d43db8d0680b30b74006838d0e322d8a028c5d90bc6000456281391ca500ce0008ac5026a2d9401989ec8073000456280c102ca183c0918409001a247c01c8b6b00a2310c5af405182ca01a402c836918fd00e61098b5a8067000456281651d8e2d8c0038e231c362d9c5ae83db18122d7c20482e91bf9001e0b28001158a030457789ed117e386c3078b5d02461024604400593da33a42ec8c8f01c100060008005000e2d7401c8aef018a00cc5b1824d1dda27b403c8f1314ed00ce019800716ba2d944f682ef007e014458f403380662d7c1b7800716ba2d940008463006e17743308095013627b4177840516d2001401c8aef000200cc5af83d7134624b435482270f5a065204dc03316be001c002800104fa32fc4c9409580662d7c03ec2f716d100e60198b5f125a00e401680c9019601f45b18da9011f0dbc17b86a880fb27b401c80c71612001c5ae80370e0e33a201cc00716ba2d9401c82ef13d900e601c8b0900fa27b458f800716ba2d94002800108c600dc006803f0bba186c73c8a7700de01145ba8e9901e60ea41588e9080fb00e45848037146230dc2ee89ed00a3001c5ae8005000200dc006892d19d239145b18a7708fa2dd45fd8e988073256c0288b6702de2d940038b5d006e2c7c4f68039007e055c2eb8ca9038203ea028c0050da500fe01c8e8e8067000401980071dd900ce002803314ee011413c80f500a20034002803314ee2dd428f82c3000e2d740008037125a0fa422e845f149a3044584826f16c500ce16180050002118c01b803316c600fc57783e908ba117c23b812b163e023c584403f80a200040198b63071e001c5b28b5d05c200dc01f89ed16c20d8416484bd035901460288b61001a001474c8a77000e2d745b282e1006e01f44f64051801a001474c8a7700662d8c161800108c600dc01f8aef00a232ac23b8b1f011e39a4584408f9dde39e201fc03316c62d940038b5d05c20014000803713da39142eb86111c562d9c23b81811c422c7c054803e80a300340028e9914ee2d940038b5d05c200dc48c8641049500ce5b2800716ba0b84002800108c60d6c1268d190715001e0028001006e013400383c7087e01445af803316c2302419a8b67090239046108b090b6a2bba03dcb5f16ca0ba44f640518002001c22483c704e60644708403393da00140068007068e29dc5b280370141001e5b28005006e001c5af803316c6377453b8051016e2d82028c03315da2d8a019c00716be2d940028037001a0b9401986510bb601ec5b0805103de29da028c3391d3100ce0038b5f0066023c5b282e506b60e0c02680050002118c01b89ed00a20e2c53b831d1c8a384415f85dd05fe198425883fd0809023e002899280f72d941728e7a80672d7c5b282e506b600140008463001a00cc13a83a916c225e40478a7680670f141db8b5f16ca0b941ad83830002118c01b84010cb6197c30886511c4e2d8403d845d006501ee45b84808067333418e838a800f27b401980050002001c5b182f31346065c1e2807b1cba065203dc2f306de00341cb4007800e29dc1398005000201e418e832116c230545b482f507c501e601b8b6505e22352003cb65000a00dc0068b751d32377419c831d16c62d841ac89ed05e20144328864f0bb607ac57a8063167e001c0fb83091b521d7c2804033806e02f406280c715de2c240b5803314ee3304302865313da01460028ddd16c6003474c8b650002118c17880508067031457780c7161209cc01b803305ba27b43838e448067031457780c7161205ac06580c9017a2d9401b892d198230dc2ee89ed1c8a0bc45b18b6906de1aa2002c03316ba001453b8151163e05345848165000204cc231803713da00e40c386190bb6018c02fc2ef16c900ce0028a7702a22c7c0a68b0902ca04cc000800d00660d0403d89ed16be118c01b81870c32186c2ed805f167e2bd41748b6480bf22d41a0892d03ee07f45ac8cab0be100ce0028a7702a22c7c0a68b0902ca01a4099800108c600dc5b1803316be01641ad88da806727b40028a7702a22c7c0a68b0902ca000423180370266061c30c85db08960034496803315ea2cfc35b8c8b1b520bd449a4051863a0ce4405838a806701445b14005800204cc231800516ba27b403c8b1f00662d8c02880371c8a09dc2ee8b670c36017a019c079163e27b40028b5d00022d940998037001a00cc03d8b5f05d208ea03dc2f319e500ce019892d063a0cfc03d8c110bce2d9c30d8e2280f327b4019800516ba04cc000803702922c2404a8aef0c7637c404d8b6300f2116c497831d06420c645b0409b80a6118c23b8c0916ce05b45b04095806e05ac04a847716ce28c42ff860d1c9e10242068c0916c10256061816b006e23b45b189ed006e175c722805185e22d92002c00516c9004e1b78cd4800b04cc0028aef002627b401fcb09007e0004231803705de24bc4998e251c8a0c745b18b610bba0db430d8e79163e11dc31d85811cb637c460a83e0802704cc0a48b1f00262d7c1708051063a0c9c1918b6316c227b47568b670836258a028c03f006e))) (q (ReplayFast.packedGroup 6 0x15b43d384c480e7253c1f0406f8892322a031c063043225040de860318b601bc0db8c9b155a01cc6a58d750d6a03fc439820f10a637b2039cab10af613e42cd40639a72018c719406f80e6347a031cab109f22ac462c85b1128206f430181b718b63c945958b83155a33bc22a882d13e220aa02fc1d90001016650d810b1661015602486bc801f14c40074053858a3b3401c400f80a6001400740538a5e00e652281e516ad00de0c6803591422e1a019c9f516762f0a002cc2b0af216a40028033076219ec06280cf0ac608c425582fc8067001471a8579185616bc2d4803305fa0ab415382ff06e20e6404c8d511a6a2a4c1ea81a3096900ce00282fd053a30ac2d78e3314b20fa425a825917e2301a002cc2b0b5e0b5400285b11c6638d412c8261006a2e0c01982ad16e221946de403584b209840c98035197a2cc201ac25904c214bc5de40339c6609642d885af1c6a32e4259822912363092006c7e30a4a20e2002c005038600140df8c2b0b5e38cc2bc85a905a20f4c00288eb0966157c4d483db05aa16c464f8e35045209640068d0f1c1600c456f88830b9a38bc13087cf032614bc22a81270f662cc465e852712ca171c2b98571181a1cda006c0a302fa2b7c018400587a60b541698c2b0b6216bc2bc8c9f1c6a12ec0028eb71a7a0ab42af800d0066118405781d7058900ce2128f110461003601982f518563a042d4827319ca38cc114800c80670bd46158e810b6216a41ec83d307b609cc353817d0b9a343c11a81a3001b2b941624005892e3ada000c00d006600040c88b5c80032d9400682dd00022b144f68035006600145b08037077204dc03e8b62801b27b40068b5d00be00345ae8001158a00dc5b28c4b017900360068b6300662da43af84cc801f0634450400d806600341b78397125a0034019836f001e2c7c19f847280672d7c0028b6100022b1401b89ed006a01ec4b68e2680230ba403180110bad003e356800f00662d8c234800516c20d8c0b4806d00022b1401b88db026604d4584800516c2003c1b1816900da0004562803712d200e45774051868a1b146504039817e0152019c00516c200e45ae800f06c605a4036803316c900e601c89ed16ca014c0028b61001e0d8c0b4806d006e119c46d403f806a00ee7478cc90c8900e60008ac5026604ec6ee8a76801f00145b08001158a2d9c5b2800f06c20d945af8b6b007227b401a8e8f0bae32a41ed8df915dd00e65b2813f13d9003e0078b5a806727b402982ef18fa00fa007cb6516ce00145b08001158a00340c1803306e2337c5ac800f16ba01041dc826d13da014c177803f0bae17642ed862f0c620a541918a7700de24145b58307061a05940b38409161205e4577400f93da2d9c5b2800516c201b40008ac5006e003c1748b5f07b63714577400f80022b1401a8b6700662d9474785d90bc6003c4b98a76801f176464785d70c4200045628035030600341b88cdf16b200145b0803700de3774482813316d607a400780dc80672d9c0068b63006629dc0378905099900ce0008ac502760282003c4091261001600280b716cd0016000803314ee001c19c8b5d158a00ec58480c106662d8c0008ac516ca00dc0024007800e007c5fe400780a22d74140837700022b1401d8b09018200cc53b8b65006e0034496808b026623642fa852b000e2c7c0aa817f12ee38c4204812302d62bbc5ad824f0c01001e0008ac516ca00ec58480c1006e23642fc816519222d8c01c8181000d0146019807914ed00ee05b8b67083605f401d8133025900ee01d8b6316ca00cc53b80b716ce0ddc20d8d5916ba0004562803700a22bbc05f88d90bea18447148a3b16bd014605b868716cd00ee0198a77001a0db4199803b0266014201dc00d006629dc199836d00760146045801f062900ee0198a7700762d9c199836d16ca052c58f831508ce0004562803704d209d413d8b5d16be0ee41708eba8077106c3b0403396ca000456280770076014458f813b016e02845b380331612106c6048b5d0772016457780df08c6173202cce2112de1732019c051163e02dc5b38001158a04ec0508b65018205940038181007217e4762803316ba185c604860d14e501465b2803713da01645af82e91c8a01444f6803716ca01645af82e91c8a177433085d90c62175c308830101362d9c0008ac5083602546048b5d077209ac6b082cb08060a5c1b4805a812b0c0404d8b67083627b45b2805916be0ba41bb8001158a2d8c05081330282050c7108c3301922bba02cc30101362d9c4f68b6500b228ec584405984f6000456281391c36025402c8b5c819b28ec1f240c9806e118c0648b670836241c0168c2c81930d6c0a7864d0cb60e2c202851719ad02de180809b96ca2d840008ac513da00d401b80b716c60bc423280630bae177433080c9013632645ae40c98c222d841ba837916be2dac2948bc881372d9405b8b6308ca27b4178835d006e0004562803500c6177c329838b063a175c6548ae915de177433080531aae321c3588b09019a032415b8bd71b12026a064c9ed16ca2d8c1788001158a00dc01a80630bae18441ae819116be2f6416682710cfd02de5b289ed001a0db405b839900022b1401a8037001a0c74199832d14ee2d74177892f026604ec09c8b1f12be2c2205ec3b90ea902de4f6800d016e) (q (ReplayFast.packedGroup 6 0x16041d281a319260c6c07f8cdd1a36013c14d8c311dbe04046a1828708c2311c114811707060be439e84770db61cc450641178b022fa4265826504a101ce2c083a51dda250c62588f70b5a012c0d1811712a60b44039814f18160bea08bc3a506363b7c66c80ff020230c423040398072003c03f8155043216041d281170136324a08bc1ef0072003c03f8155043216041d2809b1a86324c2458eed022e064c0d984fb03722cb208bc3a50b02086403f800f0072055404d8c931451026e27d83168073003c0de811703c200e44398229001d00e601c818301363cf20f0c0390306147c10c8dbf1511060e08b83a5043200e466c800f00fe055415d8183079e08a450541b995f21bc420f899883070e9410c803919b2003c2c085b3030603a46df8bbe830700e410c83a519b201fc15d8c4a822f0e9410c803919b2003c03f8183089a2e5c1d2858100fe003c01c821919b2350c2658183089a113c22081b9088e045c265822d048a064c6f68c3f1b66105408387468373068c025822903362c020c1c2190072350c265800f074a060c1e7858b0452066e1328b8e830700e400783a500fe2c5c10c8cd90576147c60e809b1b7e162a04dc155188e170201cc03902aa01fc2ab858109ba026c11f8130813713fc27340398b5a0e9416b83c90b5636fc1d2800f0b5a2c5c03f82bb0aae086474881b71e5e08a40438c28801f314401c809b124208641d283fd03060f245e98287128206e40cd889f001d06e62c085ab0ffe08040f6813110a609041f2419b82aa248403f82190b02350c245852f114213dc0cd887d03262be459e419b9e8e216c3d08be31e322e5444341838072026c4908581074a2cda04dc07f043216041d28c3d0496312c7968d770b6616b41558221154a2a241364039843208c403f8155043216041d2809b0b56147c6a18183033631740dc84f5093a1ae477683931b1e105420c80388373026c10c85ab113e162a0cdc2c500fe055427f41838432026c2d5851f0b6601fc2c083a5129e2d3c1e44117929e317426f849c8137060c5528f170136086408b8d430306126c77a41838432045c04d8581029d045e03f8155179d003e1d28d4312023aac007409b954a01fc0aa82190b020e9407f8101030601340c38d430d72240415d8031035e06ac61a82050c16377451789410136189479f81171ba6120401988431772066c135872b0eca1dac3b4840b0ed9066e3a38797101e078208bc31d00861d1c0f08b53022e28f451c8a3508d639c20c1c183062e07bc77681550b020e9459085c11e79061e26e86250261060e0aa8d8c80ff086463b821900fe350c28e81bf154a3ca203fc5ad1d06155c07b859f0b52147410c83a51e5a0f241518131030e13740da8241047e0b64744872d030636fc6518ad900fe066c0f681b91721061e1d284dd0262155c137415584320e94126818705460aa40aa85a90aae22c4064813104df06d4120869882ab061c28e824d04320e946a18b4109562a940aa418784de086461e85810c0609647688b77030d09be12682190b020e942d985b10b5a0f1c6a186b904da22cc1d5885484db12744a9875a849b250c2d88c5884970a6c625422181fe0ec418d800f17be269c792800f0442006c0158025005a092c6144221801e00b400d8025005612ac614400f849a03fc2c0867b05ea09b471a83b106360884137800f160a313a136c24d01fe16041d8831b044209b4137c22904dd09b607f858107620f9422a826d1da2175457c426f89ba2f1a136c24d01fe160433d82f507620c6c0078193039a313a135c3fb07fe210a126c02d049a03a4696421d93d2277410e424f8762088443984dd09bd09361d88221005a00940158f17188a2bfc5e680f71bd5092e253800e847715f47a14235853200b422883111732315a10ec9c1022e2baa0b6c20f046a38f4470821c8047008c2a4816c841f0e946c183e7019e083a10ec21d1b85083e1d8802d0036083c6254235874a312c1f38e5507c9022e04485fd0115088e2588cec843b006c00f8db70205084e5368b9d0331083e79084a710a9083630080cf13cd07f61dc80e3080e18b42fd41f7837e08aa0fac7391ec61dc20f7cd2308ad07ae2bc822504b23af41d28bcb09f107a626a886481bb03740a58a8683b3159c45c41c3888e1b841e841c18a3219dc21c82910942336a0d6c3a718c20fba0d3c1b7040d065e0df8ed0832b2314098406384b2018a0c8cd2301de1fa4046405d985e01744a480ef0446383a0c4c8ab092636d20c3c3a50346223a06ec17101b905fe28d821c82e7036c237416f90ca069a0b6c43915b505a624d8f1482cf009c57d4165922e1ec20abc50f0649055615484ee829f0ebc56e414387f618220a0c2191e4504fe10c890a827b250c1f6413b844e3d0209cc50f140904de1fa864a826b0b7439d412b987a16c461541238a2218fa085c48d0a2a14a435f86c10d8619dc34085d11d0e130c16f853c81f7144c68e40f98a3e2624789820681db0adc1c888a117a1039e2768e6081c3098450040df9a76360a06ec14b1aa900162798004819313b410640c18aea330c6c240bf817e1e4c38b40bf8e6a1e641fa87a4817b1c942968726816f125425c40a183c6280204dc2af054a13ea04ac7f1057901f629384510a3e10aa03dc3891b95014605c805080f3) (ReplayFast.packedGroup 6 0x4420b806700da01ac5408a8b11ca288a01dc03f00160044033806d00d62a04059841701620482008c065007e002c0088d3700d6019c71f88cb0075004601f808117da0044005806900ce2982040c03f1519019601f800b0af20194058817d02ee060420b8f0b1de5019601f800b14e215e4036806711a2105c63480d301aa00ac2b1846100ce01b40358a8101660dfc1bd8ed90e1225ac0eb8a7a807f00fc0058091088a01940af841713120c44040409180ca167c6f1851f1cfe04941018091083a0c443db858f1312068c786409180da019c545403f888a002c034806700d600fc52f817514c100fe005806d00ce01ac092803f15022fb4545408184521eda005c701010e002c37b403f95a6173420e89ea807705e460a8579147e0fac18980b10c71002e05e870a800704cc048806900da01ac23185bf0006002c73f8d99007607ec0408b0f029a052c5658b25020e2e2416e803f13fd020600585bf1cfe112c084845d0b7e002c22588e301020194049818b0c16052c211802f059d024e22585bf090500ee2df800b1cfe112c0498e3f1e0e2b4c01d8f07021316fc639896308fd024e049806d00ce002c6cc81f914ea077c4818a7a8127002c6cc81f900d2019c0498a5b1206077c52e40938b7e002c73f8ad3002200ee20e841b13d500465468ab918d1002e2a78dd90016376c098400b8a9e1ddc036806b11ce251434d8939128d000e2df806d00ce01ac001854f198e232c4a28cc5127e24e424240038b7e04cc6cc8003002200ec084800b06760d141a480830126354c1a5400b8266019c00588fc821337840f9821b0461002e7838cf5001500ee6cc80030de614844fe803b089616fc0648109194e043c08381610bd60fe2087c15f14960fe2084c1330212041c04941098a5e01b403388fd151e2a6454d83b9112d041e22585bf029638ec35d885c807700ec15b40118006112c2df85d3002204245ed810f020e22d40a58488820f01b4033806b150226446848106821f16fc725827515aa11fa084c5d30022064438482dd000630046cc844b08c604cc033806b021e057c47e88ff022e042454186c704c62b4c53e8a9d097e2a52084c06700d6047c53f8a550d8e042453c81cb0d99047e1dc86e8822f01b40338a8f1532295c08481fc8017002c033806b13162a0c2fb8a7e821f04cc005806900d6043c0a58093133a2aa45888b0d0bee2712087c44b1c76328472b8ea30aaa04fc6244093801601a4036810e8023174c0018d99089616fc099800b00d201b41c78c55137a0044049814b0676043e58c89cd155e17dc58a409382be0d3451d8235143d0046297806d00ce0cdc1a48a970a762a6a001cd990b7e00440498003021e315419b8149082d024e00880ef01d63664036806700d600ec15b82bd066e0d244e88a80807712b471a4011812600ec008814d0de6045c08f80610d9d047e036806700d626344c8898b06da26541cb411780da019c0358ad315022644363810783c629ea008c06900ce01ac0088a5f130e1b1c0f18a5c802300ec22580eb0b7e004201dc0931b3216fc2258463026601b4033810f020e05242448331153200ec54782ef1321043e22581511665041e034806714d6298c4c382ef0f71024e22585bf00060e3c62a89bd1e060bec0a4860b06f6105c6cd82d11261000e2df8c5908960b7407580e508c604cc00880030292120c01d841b1d3900467288ec08007000c049809100d2019c0ae841714d6261c31d8a5315a6043c0088a648077000c048806d00ce2a64537803b1321040e06487c281af269c2a740bd80da019c03583290c92141a03fc025005a3a4475440739dda311c6288033001e0e9403f80bd090218ec03940bd80fe003c01c8e9b0066311c7218627181d01fe01c800f1d363bb401987831c3e0a8c28e8c81188e31441d28455182201fc6e983d9092619946c88dbf006101fe010826105ce201c42b885f0f32219c08f841080e72a1c1f48abf07c900e6019800f1a2900d679e80331af62a8a019c00f074a314401a81b71d6200cc01280a30206053c04c80a3031e0094081825b136a00843714033806a06dc03f829b001e3c5c5558c3d0b6200cc459825a806700d40db807f05363c5c1548039074a1fcc4a985791d620aac0188f5700e6314427b857905fe0f641ef80d7025a05c408380330ede385c3b5403580fe0aac14d889f1afa227c03f829b1e2e3144490800f074a009c05e80351d320274313811704b6053e2bc8d251a1d045e62881ac806b003c7a78d3b18a201fc154803912420e940d6821b07fa0a1c5bc811705ea00d42bc85950b5e2c8201ac16f0069045e0b783fd1b0615442bc81b1109a079c27b852f114205945598689110d01ce03f800f074a0bcc5818073045634ec6c1857904b501ce03f82f316060be40078073045a04ac12d4073836e3ac403f82a9050e248400783a513963b54553802100e501fe007894318963d4c2d985b100fe089c6df811704b6292474884f71dfd045e11488b0817b03c40a0822a80ff250c2d989491242312c0078f53074a3bb447b8201040e229c74c809d0c4e277c12d85791a1d01ce2bc80bd0e2a1c8438d82c10e4d00e670f800f874a160410c800f007201cc2ab8f210262045c2c0869700fe3b2a08bc31b00ff03fc0c34073801e086403f803900e6)))) (q (q (ReplayFast.packedGroup 6 0x37ec0e984e1004a029c29a4025803612ac00a84b11bf608fc09884ab1b69006e10c801b0afe2bc41298265045607442bf84dd0432274c01281891725009610c8f1f00fd006e10c8c6f0432006c115401d85d22e9a00dc2190d2e160412a40158056007400a82730b020864023801b004a099466e8f1d0061009600a82730432160400e802b004a0b6c00d804704ae094c02884d904b23834032898517721c4c1ff83f30da9019613982db1cce299a00dc5810432006c012c0b30c3a0b64724401b84e6011c6d5801b004a086416d84931726003c0408d3a808f160410c84dd032a095c30e806c805700ac07f83d7030e3732015c015003a03fc0158eeb04e60b6c24982190aba155c26f8581008e124c2ab855d001e359c16240479906155c10c8d2d19da368a015c55704e6160410c80a7008e30c200ec01504e6086400e849b0356069416d861d0d560964646401d8056160410c801d07ae061c2b1401d804e09cc10c8065003a3144543892703260b6c64e81311ea900760158027003a09cc5eb82bd180e3b4403480f902cd01a613980270056007415e8c0717ae146c02b8da31d6624740a98e7705b2087c642805080cb01944da8997045200741398581043223d42b183c5057a063412c8f59005603e43e44065804e00741398581043201a416d81d104aa095c03680651c0101a60158027003a09cc2c082190c3a04c412b825304b2274c3a98d43031a0af2032c02b004e0074139858104320b6c0e88a8904aa0af412c875319a2063202bc02b003a02545eb404799ba013423a4015808e00bc10c8029003e0054098827f19350056023827f003e00a40178219002a010626e8c9a802b000c134802d005200bc10c8243047e09044a780570fb61dcc3d78c9711ca18746ed8163012e39640b580c3033a08a42e186eb19ee01040e68015020a3992023c04700ca228c3ed82eb1149019603280470e7e01a412085810432022468283e481130194023873f00d2099412c83b1011213fc6038da281130194023873f04b208a427f84fd1df601ae0c687c880d3011c03282590e7e014416c84fc80a30b6c098806a808f01942c0821906de252c034806d008e01ac02880a503a639ac1eb80ff16e6136c0188215072e2e840de80850e1d01ae10c84d309aa0e02028c06906de0e6c7768065129601a41b7806d008e014412c806a80a30dbc12c82190d8a36fc05a81011cd6074426c87d3037a024c0228da2808f01a41b7826500ca252c0368219008e0144044817b0116023c040802b093634a46ef408f8d8a080a045c36f00d20224511826500a201944a58259043e00c40638da281130194034804704ca252c044808b0452339410f8bed02ea11442258cd281172f7c77e815f08f6224a044c05100ca01a40238265117a02241148bdf0062059c045408980d20dbc1328065008e024c45e8051047e252c03685810432022c2c58f3509920b12028c06500d2011c1b78265048208fc12c82190036014404488bd011e26c404840938d8a081a048c753058a0d5427f408f80ca01a410c836f008e09040288089117a08a40de808b8482084c4cb8728811303ac7518df502b21144357405180360074132817b1bbe04a422283ad1e3624dc7444047843201440bd80890036011c7518128811301440bd8d4d06de099406e823f129601b412c821919e62b0c1a183331b4606cc5f2802b076236ac040808f179a122c043812d12ba0fb40dc8dd113b502063e98493038901461b78265047e252c0368219010201440448045045233943e9820b0115022610c825906de01b411f808100a209945ef8031008e368a028c36f129601b412c801d196a33cc0288343134a022430f8892810309944a58bd509ae133c0408cf30fa60d0c58e808982ce056c0444081808e0b12036c1311e5e09043b9806d02c605ac45d85c280db331447d8c790b8501a605c8f2f12960864034806d01fe2394735406d80d202ec05c809d1296019412c821900da08a44728e6b07ae31ac625808f0252084c05f8d7e80db01a44a5821911ca39ac1eb808f058901a605c894b00ca096410c84d509b208fc6d58e0d1a5201a455d806b826a2ee2034c23f017602e404e8259045231a40ac8213017e2ee2032c06900d616044a584dd00ca0994127821903a2136426f80311c1a2fe4595406b8b02252c26e806504ca093c10c8af107ae358c5df822a80cb0864637806504a101a650484dd00d201ac27c82db014e0624768406b9412137410c84d309aa0f5c5784069941213742c0821909fa13fc2498bcd09aa07dc6e08d9f04ca248c1aa87c880cf08f4067860080cb0f5c26f403f9cbe15bc27e403b9ece1bb463383a501d20a840788a93055232fc490814118da2d0c6a18c0705a20a1417d8cbb06da189c23083e8806b145406040118ad2243a005c50f0ce1000e036806b00061a7c64480108007235c373803b0e0201a4036803f0d1a19a400584130e2216fc00180d7006a1be2005c00b0df900fe036806b002100d622380348077002c034806d0dfa1a8c33386830e161c44036806b12fa142c38280e70e11002e005803f086e01b4377870b04be1502005c70b001600ea01fc0030dc900ee388800301ae1bdc69f87008017000c38880bd1e0a1c02001c7110006002c37340118a0e1c2a005c03b0016) (q (ReplayFast.packedGroup 6 0x8202dc0150042205a02bc04f085a1efa029c4310ce1013e3de8027106236ec026c82b009a2064013883111ae1a942e8869f191215ac027882e80a30134013883111ae1a7c33b83fd0366365c417404f9626123c0ab404d804e20c446b86a50f7a147c6dd882b1dce20ba013c7bd004e20b401580470ba6018a023c015005501162c98a40804f3864415802b004e20c40cb87bc804f1ef470c8026808714a4246851500f2077c57e402b806e00ac4164037808601144158047105220bc3f08573006e20341c4848f00f6149c4fc839d145611543fc882706022d12023c045105620bc3f08573006e203424785270d2a206422487bd0a2a147c3914045806e2034022882907121f842b98139105d01162768e34806f00dc021c021106100de015882d09e2174c41485770fc20b543fd8261042e00dc22a823918a603d40e38d9517b900de5dc8aa11776119c598402b89821f82013cdbb1055009610b8c52803b0a8c05b40178aca19c2001c0030b89005600e8259002e13fc00e8259002a00940c68816804b00540df87b8803b005437a80250432009c115819f09ba316c07280eb003a005c64d8f2b099613ea013c581004a007400b8c5b004e2ac4007894109f606f426584dd1e69009e62d8025002a086437a80271282012c0cf869709ba0202013c0150dea316c012821918de03fc26e822b00963cac268402584321604128826510e6007400b822b09ba3cac27f401d802e08642bd8025045a2ac44a0804b036e007412a8251018a099426e80311aba13e200ec0251282137400b81b7043208b40258ab1003a16bc6df84f90996326a00ec57b0b31005e00a87b9002e005401381b3037e204428a802a802f005400e8817004e0c5c00a857b04b2306c60085970f72012c0728e81036e2ab46b880170769007601b8015003a1e6201bc0150266205c00ec25918360072015c9ab1029009e0138219004a08c400a802b008600dc79b8ef903ae147c5274043805608640128231001e3b0a015c015004e0094768821912fe2b1c408802b19f200dc0e38f370a3e106429780ed17a2016c3cd403788322e1a015c027062e0054015855d0aa21064029402b804a0864751889f062e326a013c31704320094118889f004e3a8c6eb8c9b0afe07441be821e804f009476880150e8e009c00781930f020fb459c4027802a00947688219102e0ff418b889f0afe3d5428f82190462081c02280f3019617f416282091c99009600a87b8803b005412c874703261e04596401788320056013801d04b2005c00a84e900562b0400e8017004a009c00a83f918220fa41208baa8057368c1148d8d0b5e16cc27f818d1af61f22013c017002a371c4044025802e007412c80250b5a04f44524025803a096400b8015004a08a4274802b032600dc01384ff196607d201bcc4b07d900ae00b8015003a00941fc8259072613a427f84af1e11009e00b801505c5009600b801507f2007412c8017002a13a41c987df09fd007600b80150cb1005e00b8015043200942bf801d0926009c12c8241048a35a409884b1179a1ae40c6802b1eb20f146b689f70e2633941df821e8057007401280150afe005c013824508f235a2013c4930afe086426e8bcd18b6086435c83c51ada250449184b103350076012857f002e005410c801d004e00ac26e822f009a031475e83c50ac62004480402b80560072013c0270057096427f4027809e15fc10c84dd0d72088c263807f16a200ac018401d804a00dc00a81690afe005c10c8bcf003a09146fd84e5090e010c1b987b50152029402b8499008e33b401340478aba086400d403784b2308a012c219006e08c410c802509f20c5c00b8047049233b4007804f09f20c5c028404798b600de01284f9002e005401b8245003900de01284f9002e00dc1208da8806f0864355802509f22c72012c017004a011c032824500d208a401b4069804a005c032824500d212ac1624069804a019410c8231002e011c122831701a2086412481bb130a1c4c6bf8f2d0e91019600a8025003b2e7c00e8a0c808f005412c8c1b1ad6263c0628c00804b13f42588ed08037359c11840178036096400b84fd002e009400d8259002a08642bf80471b46019473581d1099601a202bc6b900ad01a6026821909fe227c0988d911709019612c857f047e13fc30e8493117613aa02bcf171d79011e02380150036009400b8065043225fc2bf825900ae1ae475e818d0e2633945a88267043d015e10c855908b2015c735406584b201940358bea80cb01342bf821901d20f1402b825704ca116448040578afe086436384cb1cb2158a00bc0250036096400a8219002e15fc0b483170d72009c118804d14ce25fc78b80990146063c10e86ca804f1ae47308da31d7a2d3c78b851f1549005e012801b002e08fc1624017802a2fd4023801b0432091c00b81d7004e00bc0d58057078a2c6a00bc047009a005405281cf002d011e23a80258b02006c12c8219004a1fd402384ab00ca011c034826519a101a601280470956086412b8d03014a04c46da4065862e158a023c219004a006c12c809b19da013c0238051874a237a023c2190136003c6764025809e006c12c8219004a011c5e78912808f009400d8015001e013c12c81c509fe05a2015c04f004e00640e2851f1b7d009625580150962) (ReplayFast.packedGroup 6 0xdc037801f11ae1a7c33b8c8904320a6402e851f005e0e3c6a0800300ae1e3a017c0170042235c34f867719120864031892100860a6402e803700de007c0938052803f0a640168451010e01b46c3807f0506007c0178219008101be49082190a3e08c44c98087040d0176288848f1b2e06cc11885091325010e010803700c6248410c801711ae1a7c64486770a3e127c0218511091e172c6cb8287036614241188eb3040e021401880c50bfa240c6ed81311cd63c9202bc56b0ea2275c41740438b06005c01088d70d3e018c01b80431242200c02985a10f1e2adc41740538d3e200c0ec40438432147c0438ea5008601e46f181a70061010e0438f2f076500de00b88d70d3e19dc28f8aa50366365c3864017802e118c031805d093e1f5c029803719ad005e031805d093e1f5c3e08cd7002e2484021805715c21f12029c05d0f82235c3dd8bb30d3d005e00b802100a6235c34f8219009e07043dd4053893e348c03740178f820174031801712420ff40d9808f0122235c34f86770aca129414388f700a6000a048c49f0f99023e03180171242023c28c8774811f159402e88d70d421a7c33b801700c624841fe81b3094a023c3dd40178ee2017446b869f093e1f5c00b843b009d023e1438e15115e000a02ec05d00861f1202ec05d0f7a1ce41fb87b30042235c34f821903821eec228856b0caa19dc2d2808f04623a8c06c80e50b120ef4001839f0b3e382c6b8408f8366365c3e3405d8ad6018c2d185870d3e19dc02e87b2811b14644dc408b87d20bdc24040898516016a03fc22918ad01de017816680df03bc4a48b231aee02344f287f31d7d01a600a825a80b327242068a20808b0fe417d805a806f248409340358b023b742b1402b80b612cc5048871092a124c4a540278886000e015800300b61d2c01a883307f600dc01380c916f601840224035804e00dc2df80c9005720dc01a84c10fc5009e001805b106a00dc0158027051e00d43f185730f3a20e201ac015000700dc001803500fe20da01ac0691c3220d2001c7bf000600d4034883500fa20e201ac03700d220d401a883310360e1c0018c51004e0a444fc8838806b00dc00187bf18a2009c3f18069106a174c02c8837103614a4148803480d3001401b4059810e147c4de838f061d014606c8af6806f20ec3df8dbb106a014441c883b11ae1a7c33b8d970366000c0318c2f006d014641d856b0f7e235c34f8c890cee000c0918838806f20ec3a5804f10c6206a015cc51000500761c2805a801b0a3c02d40038f7e00ac019801d012a016401585d300a2003418e808b0f0e049c28a80370df620cc001874a80b301443f184c1106d0146006851f012a09646df8051001e2d52028c09504b234e4015401d803a20d2006c01d106a0254045805100b210d40068ed10366159c6018836801b0144006405980a202542df8c59001b022c15984330cc6003441b4051812a00ac2e98435103600ac04a85670116146433886930ba620cc75388388007159c2d386130b92195c3148607030a0fc406d814507863a7c08d81190a7e051c14982890a9a0e8c34585e5195a000c07e81c9046d00ae04480150056096c034402b803a20d4015805b0116014436e875d1b161d9a028c02b00b61e1c0288137107100ae01587be808f3bb40f58c4680571d2c015801d008e016471a819280b30c5c00a821d185616c4719858f02560e944a188851c12152c0788627053e36b46db4047802a0264051826517e2063c02c402b8dfe007401585af0b66147c551402b802a007401581b7008e387c1148227116216c42c6888e808f00740158047037a06dc5f783cb079a16c42d6806f0b220d9a037c9bb0459011e0de81b717de3c3c478402b805608cc11580f104362c041d4822b04361ffc119402b9a7600542c88593074a360c70f8f3d008e00ac73a404781e208946ba8665129e357a015cd3b11c209cc1d58030803b1efc0df851d1a2600ac5218f671366292400e801511223d2c1e28e910402096c70f8591035d00ae3df81bf0112022c01580471ed634f42798def11162134450889d0ad2143c4c181e70bf9011e3df81bf1a2600ac0bf822b002a011c073825a808f1efc015804700b601bc00a84fd111901be3df80f70a3a01bc3c3883302861d2a015c08f0126016c00a8091005615a404586710d7e1efc04a80e700ee2a4443a40778ad20e14145832b00ee368204ac0891075024e04787bf0112022c7b58091000a222c42685691af10246287851710ed023e38e8869087a1e8a044c089011e1454048408f8116335c048808f0126147c0218f5f1135024e0218f310f51023e0458cd70122235c34f8677011e0ff40d98d970f3d023e010808b19ae10a404888d70d3e023c28f80931ebe022c3d58ab71111024e00a838f0a3e0d442bf82190386126463082a503a215640f885ee812336ec41a408f804236ec41a80150116145466b8127124210d2045c7fd04be1e1a044c5f30fa900ee01d801480ff351400a407b85d6016a03cc0870a3e0e3c18781a080db111428f808706220a641a9406b80661f22034c75300b6005403080e080b700543ee857300d6016c3dc80e7102220540348ee280d7204c26080150fb901a63dc851d1022005403488150efe1f72034c01503be1fdc40a87dd00cb085c36f4063802a))) (q (q (ReplayFast.packedGroup 6 0x34c5d840298036098200ec0cf142d006e00582590001005600585790b7e024c04880bd157900060058001002a001471984f11da206cc00e801b0e9e14143a6401d8016000400a8e3309e2007441f800b0002005476881b3000a007400fc5051079006e007804f07e2002c0008015171a38cc2788ed10d2e2e8a00bca1d0a762852000c2610036028400b88dd0001006e130801b003e2e3200dc00b003638cc278805f00471d3c010c1cb0e81007e059809f003a0e6c50080cb1715006e00e8df7015e098400d401d9346002a00bca0103ca2d1a008c229040d002e0078053003a002c02e804f0ad200a429380410046025c03786b31a22014400a86830086147c25180171ed606fc04d8b9b0bf9002e027806f00a600a400e85690046025c0058011153e1afc31586830a4e32dc2a180730b7a151c1808455003e097200ec02b00ba010c027807f003a00540298527005e3dac00b8b071ed20e1c010806c805f014c29382191d4a005421c809b0a5e1244017801710f214740df8e9718ee3d2479b8e95006e00fc06c81dd006a2e441cf809103ce0f0467580fa805f0a4433a402b80a6010c4fb807d002d00760378029009e014410b802f00ba010c01584c1013615cc33685b90d7e19dc335801d1ed6005c0ef808c805f15cc05480430a3e27dc00b806300a500ae29380528053143c0294019914a155c27885771012016c4518131118a2444275400f801e0064021400f801e006401c401b964e280473e81110c4e2b32007c019001e096c00d80190052311c63a80951b0100a600c801b001e00c428d82af0052096c0154029805212a4113803114a200640258229037e06ec26e8081005d00c607780190052006c01880190036003c7768393012a00ca018c4b10452035c1c98095174900a601480308067096c0c9809d165100c600c80a5001e096c1308af28053003c00c825b045600a40078bf11e7500a64a1800f074a16cc1e3802900622d0c05b849717e23c5a018c029018a0f1c2d9800f009600c42598bf1152500c62d68eaf0036006427e40298032006c77083c70b6612e422784470452064c070401b80d600660148579001e0e94628801901e2006c0188d250066064c70f88df1c5a07d44e740318036003c2bc80191c120e940188273009a230a018c01b0052250c2d884f91855006e0078579003238241d289cb04760b6400d89430b6216b44588c2b044a1aa200dc00f0af2006470482d9074a272c07480f100520f1c13081311b5a01c403a80a317e20f940348c49008e268a00ccc51005215e40078c47187a04ac6258d93032616cc2148099050e021c10780191c7a238401d82d7006202fc02483930756006c3d9878f0ce61e2a043cc3d0b5a312c09580290af2003c1d2803305ea359c06f403b9b26312c09580290af2003c0b640298af2003c2a9803b005204ac625820f127a0ad415184b1014e35f2014c03b0aa615e400783a501e203a47048e1f0b6e158c10d813b0052357a026c0b10c4e381201dce9b0aa615e45bd80c909da124c2d785a902563d6c259401b8332270c0658a68801f003c00d85530029006e01d800f8b02003c1d2801b01e202d400b800f18a20e942c0801b01e202d404783a5001e160410c801b002a03c407480b9016a2484043807f009a0b5436881b51281013604d856718a2008c2e48679009a250c1438d848173375446f40b58c06237c76840358b02158c01a82731add006e2c0800f074a086461e8c4b0b5a006a054c44b00da114405c805d081e014a026c09b01ce026c04b804d01521c0c05a40a98152112402e40a98b5a16c42d980a9124a0172054c041009a013c054806c816b02d4223804e816b146418e80970852031c736806b0169013604b849f01320134013809b0e060172073c0b908a2112c227805d00da16ec35f804f0cee3b3a070c9b50149035e2ce80a501ae28345d3873108ee11f400a876281af2e9450680cb174d01e616e807880b70b9402d40d385d2016a068c2ef00b50186030805a819f0fd402d40cb85e2016a063c40908a5030e204812c8183102463440bf881204ba001c421000502f622e80028173111400140998882000a049c43f000502461d68002810b33c46904073885e0c0a034cd0b08c1018e287872280af156c3ec402380c6024c0118a0f000610c403980568047008c049887f0131008e031802307de0262011c0631242016c04d8023002e042c548406380c610ec020402381263a6c048851b00d20a9c1c7802280d313f4042852f00d22ea205ac28d00b502a60b980a4802f005c424403b802e00ea035c01700d5029600b8752813b005c57c409b802e213204cc0170f41025e00b8f18812b005c4304093802e2d32048c0171bdd023e00b8684810f005c3e84085802e228203fc0170e2501e600b840480df005c402406d802e210a031c0171061017600b882480af005c3bc4053802e213a028c0170fd9010e00b87c88083005c3c84037802e0a1c1488849037e3dac4d08f49007d00be49084fd15c5005e00b8dbb1ed9008e60f845d1be20374240401791ae1a745f980170ad632dc423401f823a109c0014017803e127c2c18039002d007e02788d70d3a2fcc00f856b004632dc411402391ae1a7c32a86770b06008c028808c80432b84001401f8042010c0318921002e) (ReplayFast.packedGroup 5 0x26dc5c0802313dd0066006801b04c2001c00980f51462271c01b808b12b6006201bc00d0036098400380390026117c05e80d5018603041f3813301ca0bd44cf80e3142100d600d84c10e85004e0148a16800b0014006c0070036004c00787410ae613043a780350e9a00343ce8750802700a4009800e803b007460e4033803a39fa017c049003b016c003400b8016044c55a811513a9002e50b8acf165d001e0148b71003600a459a88dd0422001c0148bbd0ea1001e014801d001e036c00d80d916e2071c003802f0ef61df4032878e800f001c00d800b10ca08c2017c01b003a03644d688ff184e010a001c0910005007600d8261166a00c4568400380721c7c0014019943226dc574899e802b149c3f5400f801e013a009c0610039004601c8aa08003019c000400b83520002003c00f001600440198035000e0adc00980291421004e00a80110066004c065802a802b002c0088033002600d400382b7008a13540558a248017004401980350032001e0098011006600d40078007114a228c005807b0fb6015479740078002003c0098011007e00bc00d8193150e249c11d801508923c0c026897b008e1ecc019850d000e0d34143803a805f00040078011006600d40178b930036180401f8e7f006e310413081ff0e7100be00d8001002200cc009804505ae0b6426484d51bce00fc01b820d04c20144602802f0082020c19d8daf1b920214048805916dd0106000845102be0d34112808519fd00be0098045006e05c406e834d0c720332009c00f0176004401988ad006e00bc0098040805f0044019805706de28dc017801b1c3e0132017c001002200cc02b8035007e00bc3de800d00ba278c00d82610e72033c5d7405d802200cc26a8739019e148a02bc011006622b401b804180362a8201dc7390f7a033c1dd400b80160002008c00100ba00dc020803b0b5e064c02b81510021015e00d8037008200ec6fb805d00ee07540c98e8100be356c2d7853500ae138c75282311cc6052c323405d801e017202fc03b032616c402f405d809e00dc020803b00d2006c02e873907e22ee2034c037008200ec3e040638076120a02fc63b12350176638895480b301ec0658059144d016e01f800080a7006c3004051803609845d68261176a034450a4019809e0034044881e801700640054005800a002a026cd3f0015012e774800a809322cc00540479916002a021cc2b001501062ca800a807f164c005403b8b7e002a01cc579001500de2bb800a806b13b4005403389e2002a018c229000100be081800a805700a45da800b0052006c0008a1503ca078c5db8b4916da164c43281e91166)) (q (ReplayFast.packedGroup 4 0xcc3e24015800a003400d884507e2001c410829116160e1c337802b08e211b417b82f91976044422a83e90c4e2b5a009c74f00170004260800b03c60794056400b800a006c3f34001801a00a400084630036004c0178017038e076c71b8df7143a002c4ea80150e8a119c0124017801a00bc005874f0042002e009800107e2003a000c00d000a006c01780390002002c0148131170227bc0ef801f107d002e00d8261001a00bc000801900162b9c0ff8037032600c44c487c480170034000800b199600bc4cd801680170034009802f00020064011800b132e00c400d802d1362043477289d4804700340178001015e02c465d8537002d006601a876a802f00a400b4001801a001c00d80130032008c000802d11fe00a4005845f09020be417b89c71422286401e8a12805b003400d802f132e00c44d88ee5136d002e00d80290015000600c8023000200a44db4001801a001400d8e1f007200bc02980010c7600b41d889530461002e313800a804703d40118029006f003400d802f03fe00c44f081df13de38dc2948a1c804703d400d826115ce07fc006803113c204c400d802f0f8a077c02689ef1ca205ba00cc00d002601e432e865b191e32a400c4021801a006c017802113de32bc467852913f500660068039003600bc13081310032) (ReplayFast.packedGroup 2 0x6802f0016003c3a78013000e002c00080090006208402687c480070014422801b002a000c00884550b9e212a00ac005108a112c049878d0742036c2a2884a80230034025806305ee0042001c0bd0005004e007800b107e004c00580010012005400b878d02e6009c00e87c4802f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23602 : (runProg 6 (evenMask 217) (s23602,get4 s23602 0) p23602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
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
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h24 h28 h31 h52 h56 h63 h64 h68 h76 h84 h90 h93 h94 h96 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u24 (R u20 Z1189 20) 24) 56)
  have u22 := (R u56 (R u24 (R u20 Z1195 20) 24) 56)
  have u32 := (R u56 (R u24 (R u20 Z1200 20) 24) 56)
  have u8 := (R u56 (R u24 (R u20 Z1201 20) 24) 56)
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s23602 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5515 u32 32) u93 93) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R (R Z6839 u28 28) u31 31) u68 68),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,(R Z2264 u43 43),Z3425⟩,⟨⟨Z290,Z5736,Z290,Z290⟩,⟨(R u65 Z1703 65),Z6976,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2502 u108 108),Z3787⟩,⟨⟨(R u107 Z538 107),Z6248,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1871,(R (R Z7288 u52 52) u108 108),Z1871,Z1871⟩,Z2735,(R (R Z4443 u32 32) u96 96)⟩,⟨⟨(R u71 Z749 71),Z6708,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2024,(R Z7623 u108 108),Z2024,Z2024⟩,(R u121 (R u107 Z3060 107) 121),(R (R Z4979 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5603 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 Z1277 121),(R Z6857 u68 68),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2344,Z3517⟩,⟨⟨(R u71 Z322 71),(R Z5864 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1744,(R Z7044 u31 31),Z1744,Z1744⟩,(R Z2581 u52 52),Z3860⟩,⟨⟨Z615,(R Z6368 u31 31),Z615,Z615⟩,⟨Z1928,Z7416,Z1928,Z1928⟩,(R (R Z2821 u117 117) u120 120),Z4688⟩,⟨⟨(R u65 Z843 65),(R Z6740 u68 68),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2089 57),(R Z7754 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 Z3191 62),Z5010⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5634 u32 32) u96 96) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1373,(R (R (R Z6879 u52 52) u68 68) u108 108),Z1373,Z1373⟩,(R u126 Z2380 126),Z3651⟩,⟨⟨(R u1 Z392 1),(R Z6020 u68 68),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1764,Z7090,Z1764,Z1764⟩,Z2633,Z3883⟩,⟨⟨Z669,(R Z6460 u31 31),Z669,Z669⟩,⟨Z1963,Z7494,Z1963,Z1963⟩,(R u57 Z2935 57),(R (R (R Z4800 u32 32) u76 76) u96 96)⟩,⟨⟨Z909,(R (R Z6762 u52 52) u68 68),Z909,Z909⟩,⟨Z2161,(R Z7799 u108 108),Z2161,Z2161⟩,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z5240 u22 22) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z5691,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z6923 u31 31),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,(R Z2451 u127 127),Z3729⟩,⟨⟨(R Z464 u26 26),Z6176,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1820,(R Z7165 u52 52),Z1820,Z1820⟩,Z2660,(R Z4042 u76 76)⟩,⟨⟨(R Z704 u94 94),(R Z6592 u31 31),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u7 Z1990 7),(R Z7591 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2963 121),(R Z4863 u76 76)⟩,⟨⟨(R u20 Z973 20),(R (R Z6797 u31 31) u68 68),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z7839 u108 108),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3372,(R (R Z5433 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5577 u93 93) u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z1167 71),(R (R Z6843 u28 28) u68 68),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2295,Z3439⟩,⟨⟨Z294,(R Z5764 u117 117),Z294,Z294⟩,⟨Z1720,(R Z6996 u28 28),Z1720,Z1720⟩,(R Z2506 u108 108),Z3805⟩,⟨⟨Z550,Z6272,Z550,Z550⟩,⟨Z1894,(R Z7322 u28 28),Z1894,Z1894⟩,(R Z2744 u61 61),(R (R Z4451 u32 32) u96 96)⟩,⟨⟨(R (R Z783 u8 8) u32 32),(R Z6716 u68 68),(R (R Z783 u8 8) u32 32),(R (R Z783 u8 8) u32 32)⟩,⟨(R u56 Z2047 56),(R Z7674 u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4984 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5610 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1328 90),(R (R Z6861 u52 52) u68 68),(R u90 Z1328 90),(R u90 Z1328 90)⟩,Z2348,Z3575⟩,⟨⟨(R u71 Z327 71),(R Z5968 u68 68),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1752,Z7056,Z1752,Z1752⟩,Z2590,Z3866⟩,⟨⟨(R Z646 u93 93),Z6404,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1948,(R Z7448 u28 28),Z1948,Z1948⟩,(R u63 (R u56 Z2830 56) 63),(R (R Z4734 u22 22) u76 76)⟩,⟨⟨(R u65 Z851 65),(R (R Z6744 u68 68) u108 108),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2117 121),(R (R Z7768 u28 28) u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3195 126),Z5031⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5641 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1377,Z6888,Z1377,Z1377⟩,(R u126 Z2388 126),Z3671⟩,⟨⟨(R u65 Z421 65),Z6052,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1788,Z7104,Z1788,Z1788⟩,Z2642,(R Z3974 u76 76)⟩,⟨⟨Z679,(R Z6488 u52 52),Z679,Z679⟩,⟨Z1969,(R Z7534 u31 31),Z1969,Z1969⟩,(R u57 Z2945 57),(R (R (R Z4828 u32 32) u76 76) u96 96)⟩,⟨⟨(R u20 Z919 20),(R Z6771 u68 68),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z7808 u108 108),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3323,(R (R (R Z5245 u22 22) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5709,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1659,Z6927,Z1659,Z1659⟩,Z2463,Z3739⟩,⟨⟨(R u90 Z476 90),(R Z6196 u28 28),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1827,(R Z7198 u108 108),Z1827,Z1827⟩,Z2664,(R Z4215 u22 22)⟩,⟨⟨(R u7 Z714 7),Z6604,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1996 7),(R (R Z7595 u28 28) u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4883 u76 76)⟩,⟨⟨(R (R Z1046 u22 22) u23 23),(R (R Z6802 u68 68) u108 108),(R (R Z1046 u22 22) u23 23),(R (R Z1046 u22 22) u23 23)⟩,⟨(R (R u107 Z2240 107) u108 108),(R (R Z7849 u52 52) u108 108),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3380,(R (R Z5438 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5592 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1174 71),(R (R Z6848 u31 31) u68 68),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2319 u61 61),Z3446⟩,⟨⟨(R u7 Z308 7),(R Z5770 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1729,(R Z7012 u108 108),Z1729,Z1729⟩,(R u57 Z2518 57),Z3826⟩,⟨⟨Z557,Z6304,Z557,Z557⟩,⟨Z1902,(R Z7339 u108 108),Z1902,Z1902⟩,(R u62 Z2777 62),(R (R Z4463 u32 32) u96 96)⟩,⟨⟨(R Z806 u76 76),(R Z6725 u68 68),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z2071,(R Z7741 u28 28),Z2071,Z2071⟩,Z3106,(R (R Z4989 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5615 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z6865 u68 68) u108 108),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,(R u62 Z2358 62),Z3633⟩,⟨⟨(R u71 Z331 71),(R Z5984 u68 68),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1756,Z7063,Z1756,Z1756⟩,Z2602,Z3875⟩,⟨⟨(R Z651 u93 93),Z6420,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1953,(R (R Z7459 u31 31) u52 52),Z1953,Z1953⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z4743 u76 76)⟩,⟨⟨Z859,(R Z6750 u68 68),Z859,Z859⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7777 u31 31),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u126 Z3202 126),(R Z5052 u117 117)⟩⟩,⟨⟨⟨Z88,Z5653,Z88,Z88⟩,⟨Z1389,(R Z6897 u108 108),Z1389,Z1389⟩,(R u126 Z2394 126),Z3691⟩,⟨⟨(R u65 Z428 65),Z6080,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u107 Z1793 107),(R (R Z7143 u31 31) u52 52),(R u107 Z1793 107),(R u107 Z1793 107)⟩,Z2646,(R Z4006 u76 76)⟩,⟨⟨Z689,(R Z6552 u28 28),Z689,Z689⟩,⟨Z1974,(R Z7557 u108 108),Z1974,Z1974⟩,(R u121 Z2955 121),(R (R (R (R Z4834 u32 32) u76 76) u96 96) u117 117)⟩,⟨⟨Z958,(R Z6780 u68 68),Z958,Z958⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z7817 u52 52),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,Z3335,(R Z5266 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5715,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u1 Z1675 1),Z6941,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R Z2480 u64 64),Z3763⟩,⟨⟨(R u90 Z486 90),Z6212,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1836,Z7220,Z1836,Z1836⟩,Z2700,(R (R Z4422 u32 32) u96 96)⟩,⟨⟨(R u71 Z733 71),Z6644,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u71 Z2012 71),(R (R Z7603 u31 31) u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u63 (R u57 Z3029 57) 63),(R (R (R Z4924 u22 22) u32 32) u96 96)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z6810 u68 68),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,Z2255,Z3386,Z5457⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5598 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z6853 u31 31) u68 68),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2334,Z3471⟩,⟨⟨(R u71 Z318 71),Z5826,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1739,(R Z7023 u108 108),Z1739,Z1739⟩,(R u121 Z2547 121),Z3830⟩,⟨⟨(R Z569 u28 28),Z6328,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1922 u117 117),(R Z7384 u108 108),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u62 Z2789 62),Z4582⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z6732 u68 68),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z2080 u120 120),(R (R Z7746 u28 28) u52 52),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R (R Z3120 u108 108) u122 122),Z5000⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5628 u32 32) u96 96) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z6872 u52 52) u68 68),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,(R u62 Z2365 62),Z3644⟩,⟨⟨(R u71 Z364 71),(R Z6004 u68 68),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1760,Z7075,Z1760,Z1760⟩,(R Z2611 u122 122),Z3879⟩,⟨⟨Z657,(R Z6436 u108 108),Z657,Z657⟩,⟨Z1957,(R (R Z7484 u52 52) u108 108),Z1957,Z1957⟩,(R (R Z2877 u117 117) u127 127),(R (R (R (R Z4771 u22 22) u32 32) u76 76) u96 96)⟩,⟨⟨Z897,(R Z6756 u68 68),Z897,Z897⟩,⟨Z2151,(R (R (R Z7792 u31 31) u52 52) u108 108),Z2151,Z2151⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R (R Z5235 u22 22) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5665,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u90 Z1424 90),(R Z6913 u108 108),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u63 Z2417 63),Z3713⟩,⟨⟨Z440,Z6120,Z440,Z440⟩,⟨(R u107 Z1808 107),Z7149,(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2655,(R Z4024 u76 76)⟩,⟨⟨(R Z699 u94 94),(R Z6576 u31 31),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u7 Z1981 7),(R Z7568 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2959 121),(R Z4842 u76 76)⟩,⟨⟨(R Z967 u84 84),(R Z6786 u68 68),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u107 Z2232 107),(R Z7825 u52 52),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3352,(R Z5301 u22 22)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u22 22),Z5730,(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨(R u65 Z1695 65),Z6963,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2490,Z3778⟩,⟨⟨(R Z515 u43 43),Z6232,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1856,(R (R Z7263 u31 31) u52 52),Z1856,Z1856⟩,(R (R Z2715 u84 84) u120 120),(R (R Z4431 u32 32) u96 96)⟩,⟨⟨(R u71 Z742 71),Z6664,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z2019 71),(R Z7614 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 (R u107 Z3047 107) 121),(R Z4935 u22 22)⟩,⟨⟨Z1109,(R (R Z6816 u52 52) u68 68),Z1109,Z1109⟩,Z2259,Z3415,(R (R (R Z5510 u32 32) u93 93) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R (R Z5517 u32 32) u93 93) u96 96) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z6840 u28 28) u68 68),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,(R Z2266 u43 43),Z3427⟩,⟨⟨Z291,Z5738,Z291,Z291⟩,⟨(R u65 Z1704 65),(R Z6978 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2503 u108 108),Z3789⟩,⟨⟨(R Z540 u76 76),(R Z6256 u28 28),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1879,Z7299,Z1879,Z1879⟩,(R Z2740 u61 61),(R (R Z4446 u32 32) u96 96)⟩,⟨⟨(R u71 Z751 71),(R Z6712 u52 52),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2030,(R Z7627 u108 108),Z2030,Z2030⟩,Z3071,(R (R Z4980 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5604 u32 32) u96 96) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z1316 90),(R Z6858 u68 68),(R u90 Z1316 90),(R u90 Z1316 90)⟩,Z2345,Z3519⟩,⟨⟨(R u71 Z324 71),(R Z5956 u68 68),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1746,Z7046,Z1746,Z1746⟩,(R Z2582 u52 52),Z3861⟩,⟨⟨Z621,Z6380,Z621,Z621⟩,⟨Z1931,(R Z7421 u52 52),Z1931,Z1931⟩,Z2825,Z4702⟩,⟨⟨(R u65 Z845 65),(R Z6741 u68 68),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2093 57),(R (R Z7759 u28 28) u108 108),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u62 Z3192 62),Z5013⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5636 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1374,(R (R Z6880 u68 68) u108 108),Z1374,Z1374⟩,(R u126 Z2382 126),Z3661⟩,⟨⟨(R u1 Z398 1),(R (R Z6024 u52 52) u68 68),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1765,Z7092,Z1765,Z1765⟩,(R Z2634 u52 52),Z3884⟩,⟨⟨Z670,Z6468,Z670,Z670⟩,⟨Z1965,(R Z7497 u108 108),Z1965,Z1965⟩,(R u57 Z2939 57),(R Z4806 u76 76)⟩,⟨⟨(R u90 Z910 90),(R Z6764 u68 68),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2162,Z7800,Z2162,Z2162⟩,Z3320,(R (R (R Z5241 u22 22) u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5696,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),Z6924,(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,Z2454,Z3732⟩,⟨⟨(R Z466 u26 26),Z6180,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1822,(R (R Z7168 u52 52) u108 108),Z1822,Z1822⟩,Z2661,(R Z4044 u76 76)⟩,⟨⟨Z705,(R (R Z6596 u31 31) u52 52),Z705,Z705⟩,⟨(R u7 Z1992 7),(R Z7592 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u121 Z2964 121) u122 122),(R Z4866 u76 76)⟩,⟨⟨(R u24 (R u20 Z976 20) 24),(R Z6798 u68 68),(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z7842 u52 52),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3373,(R (R Z5435 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5582 u93 93) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z1169 71),(R (R (R Z6844 u28 28) u68 68) u108 108),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2297,Z3441⟩,⟨⟨Z295,Z5766,Z295,Z295⟩,⟨Z1723,(R Z7003 u31 31),Z1723,Z1723⟩,Z2507,Z3806⟩,⟨⟨Z551,Z6292,Z551,Z551⟩,⟨Z1895,Z7325,Z1895,Z1895⟩,(R Z2745 u61 61),(R (R (R Z4455 u32 32) u96 96) u117 117)⟩,⟨⟨Z788,(R Z6719 u68 68),Z788,Z788⟩,⟨(R Z2052 u8 8),(R (R Z7736 u28 28) u31 31),(R Z2052 u8 8),(R Z2052 u8 8)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z4985 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5611 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z6862 u68 68),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R u62 Z2351 62),Z3596⟩,⟨⟨(R u71 Z328 71),(R Z5972 u68 68),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1753,Z7060,Z1753,Z1753⟩,Z2596,Z3868⟩,⟨⟨Z647,(R Z6409 u28 28),Z647,Z647⟩,⟨Z1950,(R (R Z7449 u28 28) u108 108),Z1950,Z1950⟩,(R u63 (R u56 Z2833 56) 63),(R (R (R Z4738 u32 32) u76 76) u96 96)⟩,⟨⟨(R u65 Z853 65),(R Z6745 u68 68),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2119 121),(R Z7769 u31 31),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3197 126),(R Z5032 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5643 u32 32) u96 96) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1379,(R Z6891 u28 28),Z1379,Z1379⟩,(R u126 Z2390 126),Z3675⟩,⟨⟨(R u65 Z422 65),Z6056,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1789 u43 43),Z7112,(R Z1789 u43 43),(R Z1789 u43 43)⟩,Z2643,(R (R Z3984 u22 22) u76 76)⟩,⟨⟨Z680,(R (R Z6536 u28 28) u31 31),Z680,Z680⟩,⟨Z1971,(R (R Z7537 u31 31) u52 52),Z1971,Z1971⟩,(R u57 Z2946 57),(R (R (R Z4830 u32 32) u76 76) u96 96)⟩,⟨⟨(R u20 Z926 20),(R Z6772 u68 68),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z7810 u52 52),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,Z3324,(R Z5248 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5711,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u1 Z1663 1),(R Z6928 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2472,Z3754⟩,⟨⟨(R u90 Z483 90),(R Z6200 u31 31),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1829,(R Z7200 u52 52),Z1829,Z1829⟩,Z2665,(R (R Z4240 u22 22) u117 117)⟩,⟨⟨(R u7 Z716 7),Z6632,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1997 7),(R Z7596 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u63 (R u57 Z3019 57) 63),(R Z4884 u76 76)⟩,⟨⟨(R Z1049 u23 23),(R (R Z6804 u52 52) u68 68),(R Z1049 u23 23),(R Z1049 u23 23)⟩,(R u107 Z2241 107),Z3382,(R (R (R Z5439 u32 32) u96 96) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5593 u32 32) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1175 71),(R (R Z6849 u31 31) u68 68),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2320 u61 61),Z3458⟩,⟨⟨(R u7 Z310 7),Z5772,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1732,Z7016,Z1732,Z1732⟩,(R u121 Z2535 121),Z3827⟩,⟨⟨Z559,(R Z6312 u28 28),Z559,Z559⟩,⟨Z1919,Z7370,Z1919,Z1919⟩,(R u62 Z2780 62),(R (R Z4464 u32 32) u96 96)⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z6726 u68 68),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R Z2077 u120 120),(R Z7742 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3115,Z4992⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5625 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z6866 u68 68),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,(R u62 Z2360 62),Z3635⟩,⟨⟨(R u71 Z332 71),(R (R Z5992 u28 28) u68 68),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1757,(R Z7064 u108 108),Z1757,Z1757⟩,(R Z2607 u122 122),Z3876⟩,⟨⟨Z652,Z6424,Z652,Z652⟩,⟨Z1954,(R Z7464 u108 108),Z1954,Z1954⟩,(R (R Z2874 u117 117) u120 120),(R Z4744 u76 76)⟩,⟨⟨Z864,(R Z6751 u68 68),Z864,Z864⟩,⟨(R u121 Z2126 121),(R (R Z7778 u31 31) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3207 126),(R (R (R (R Z5222 u22 22) u32 32) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5656,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1390,Z6901,Z1390,Z1390⟩,Z2396,Z3696⟩,⟨⟨(R u65 Z430 65),Z6104,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u107 Z1796 107),Z7145,(R u107 Z1796 107),(R u107 Z1796 107)⟩,Z2647,(R Z4010 u76 76)⟩,⟨⟨Z691,(R Z6560 u28 28),Z691,Z691⟩,⟨Z1975,(R (R Z7562 u52 52) u108 108),Z1975,Z1975⟩,(R u121 Z2956 121),(R (R (R Z4836 u32 32) u76 76) u96 96)⟩,⟨⟨Z961,(R (R Z6783 u28 28) u68 68),Z961,Z961⟩,⟨(R u107 Z2226 107),(R Z7821 u52 52),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3337,(R Z5275 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5725,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z1689 65),(R Z6942 u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2482,Z3764⟩,⟨⟨(R Z488 u76 76),Z6216,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1845,(R (R Z7248 u28 28) u31 31),Z1845,Z1845⟩,Z2706,(R (R Z4423 u32 32) u96 96)⟩,⟨⟨(R u71 Z736 71),(R Z6648 u52 52),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u71 Z2013 71),Z7605,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4925 u22 22)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z6811 u68 68),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,Z2256,Z3390,Z5466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5600 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z6854 u31 31) u52 52) u68 68),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2336,Z3472⟩,⟨⟨(R u71 Z319 71),(R Z5828 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1740,Z7026,Z1740,Z1740⟩,(R u121 Z2548 121),Z3854⟩,⟨⟨(R Z572 u28 28),(R Z6336 u108 108),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1923 u117 117),Z7398,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u126 Z2815 126),Z4644⟩,⟨⟨Z811,(R Z6733 u68 68),Z811,Z811⟩,⟨(R Z2081 u120 120),(R Z7749 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R (R Z3121 u108 108) u122 122),Z5004⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5630 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1369,(R (R Z6874 u68 68) u108 108),Z1369,Z1369⟩,(R u62 Z2367 62),Z3645⟩,⟨⟨(R u71 Z369 71),(R Z6008 u68 68),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1761,Z7077,Z1761,Z1761⟩,(R Z2612 u122 122),Z3880⟩,⟨⟨Z663,Z6440,Z663,Z663⟩,⟨Z1960,(R Z7486 u52 52),Z1960,Z1960⟩,(R u56 (R u24 Z2888 24) 56),(R (R Z4772 u22 22) u76 76)⟩,⟨⟨(R u90 Z899 90),(R Z6757 u68 68),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z2157,(R (R Z7794 u31 31) u52 52),Z2157,Z2157⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R (R Z5236 u22 22) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5667,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6918,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,(R Z2423 u43 43),Z3725⟩,⟨⟨Z453,(R Z6136 u31 31),Z453,Z453⟩,⟨Z1814,Z7153,Z1814,Z1814⟩,Z2656,(R Z4028 u76 76)⟩,⟨⟨(R Z701 u94 94),(R Z6580 u31 31),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u7 Z1984 7),(R (R Z7588 u28 28) u31 31),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2960 121),(R Z4847 u76 76)⟩,⟨⟨(R Z968 u84 84),(R (R Z6789 u68 68) u108 108),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u107 Z2233 107),(R Z7827 u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3353,(R (R Z5303 u22 22) u117 117)⟩⟩,⟨⟨⟨(R Z269 u8 8),Z5732,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u65 Z1698 65),Z6965,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2495,Z3780⟩,⟨⟨(R Z518 u43 43),Z6236,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z7268 u108 108),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,(R Z2716 u84 84),(R (R Z4437 u32 32) u96 96)⟩,⟨⟨(R u71 Z745 71),Z6672,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z2021 71),Z7615,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3048 121),(R (R Z4953 u32 32) u96 96)⟩,⟨⟨Z1112,(R Z6817 u68 68),Z1112,Z1112⟩,Z2260,Z3420,(R (R (R Z5511 u32 32) u93 93) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5519 u32 32) u93 93) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1127 u94 94),(R (R Z6841 u28 28) u68 68),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R Z2267 u43 43),Z3430⟩,⟨⟨Z292,(R Z5739 u117 117),Z292,Z292⟩,⟨Z1706,(R Z6993 u28 28),Z1706,Z1706⟩,Z2504,Z3801⟩,⟨⟨Z547,(R Z6260 u31 31),Z547,Z547⟩,⟨Z1885,Z7302,Z1885,Z1885⟩,(R Z2741 u61 61),(R (R Z4447 u32 32) u96 96)⟩,⟨⟨Z771,(R Z6713 u68 68),Z771,Z771⟩,⟨(R u56 Z2042 56),(R (R Z7628 u52 52) u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R (R Z3092 u52 52) u64 64),(R (R Z4981 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5606 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z1317 90),(R (R Z6859 u68 68) u108 108),(R u90 Z1317 90),(R u90 Z1317 90)⟩,Z2346,Z3521⟩,⟨⟨(R u71 Z325 71),(R Z5960 u68 68),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1749,(R Z7049 u108 108),Z1749,Z1749⟩,(R Z2586 u52 52),Z3862⟩,⟨⟨Z629,Z6392,Z629,Z629⟩,⟨Z1936,Z7428,Z1936,Z1936⟩,(R u56 Z2826 56),Z4704⟩,⟨⟨(R u65 Z847 65),(R Z6742 u68 68),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z7761 u28 28) u52 52),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u62 Z3193 62),Z5019⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5638 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1375,(R (R Z6883 u52 52) u68 68),Z1375,Z1375⟩,(R u126 Z2384 126),Z3663⟩,⟨⟨(R u65 Z415 65),(R Z6028 u68 68),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1771,(R Z7097 u28 28),Z1771,Z1771⟩,(R Z2635 u52 52),Z3885⟩,⟨⟨Z675,Z6472,Z675,Z675⟩,⟨Z1966,(R Z7499 u52 52),Z1966,Z1966⟩,(R u57 Z2940 57),(R (R (R (R Z4813 u32 32) u76 76) u93 93) u96 96)⟩,⟨⟨(R Z913 u84 84),(R Z6767 u68 68),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2171,(R Z7801 u52 52),Z2171,Z2171⟩,Z3321,(R (R (R Z5242 u22 22) u32 32) u96 96)⟩⟩,⟨⟨⟨Z194,(R Z5698 u117 117),Z194,Z194⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z6925,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,Z2459,Z3733⟩,⟨⟨(R u90 Z472 90),Z6184,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1823,(R Z7192 u28 28),Z1823,Z1823⟩,Z2662,(R (R Z4071 u32 32) u96 96)⟩,⟨⟨(R u7 Z707 7),(R Z6597 u31 31),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1993 7),(R (R Z7593 u28 28) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4876 u76 76)⟩,⟨⟨(R u24 (R u20 Z982 20) 24),(R Z6799 u68 68),(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨(R (R u107 Z2238 107) u108 108),(R (R Z7844 u52 52) u108 108),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3375,(R (R Z5436 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5588 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1171 71),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2310,Z3443⟩,⟨⟨Z296,Z5768,Z296,Z296⟩,⟨Z1724,Z7009,Z1724,Z1724⟩,(R u57 Z2509 57),Z3808⟩,⟨⟨Z553,Z6296,Z553,Z553⟩,⟨Z1897,Z7335,Z1897,Z1897⟩,Z2772,(R (R (R Z4456 u32 32) u96 96) u117 117)⟩,⟨⟨Z799,(R Z6723 u68 68),Z799,Z799⟩,⟨Z2058,(R (R (R Z7737 u28 28) u31 31) u108 108),Z2058,Z2058⟩,Z3102,(R (R Z4986 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5612 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z6863 u68 68),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,(R u62 Z2354 62),Z3613⟩,⟨⟨(R u71 Z329 71),(R Z5976 u68 68),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1754,Z7061,Z1754,Z1754⟩,Z2598,Z3873⟩,⟨⟨(R Z649 u93 93),(R Z6412 u28 28),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1951,(R (R Z7451 u28 28) u52 52),Z1951,Z1951⟩,(R u63 Z2836 63),(R Z4739 u76 76)⟩,⟨⟨(R u65 Z854 65),(R (R Z6746 u52 52) u68 68),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7771 u31 31),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 Z3198 126),Z5034⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5645 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1384,(R Z6892 u31 31),Z1384,Z1384⟩,(R u126 Z2391 126),Z3689⟩,⟨⟨(R u65 Z424 65),(R Z6068 u31 31),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1790 u43 43),(R (R Z7128 u28 28) u31 31),(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z2644,(R Z3991 u76 76)⟩,⟨⟨Z683,(R Z6544 u28 28),Z683,Z683⟩,⟨Z1972,Z7547,Z1972,Z1972⟩,(R u57 Z2947 57),(R (R (R Z4832 u32 32) u76 76) u96 96)⟩,⟨⟨(R Z943 u23 23),(R Z6773 u68 68),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z7812 u108 108),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3328,(R Z5262 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5712,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u1 Z1666 1),Z6938,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2475 u64 64),Z3756⟩,⟨⟨Z484,Z6204,Z484,Z484⟩,⟨Z1831,(R Z7211 u108 108),Z1831,Z1831⟩,Z2694,(R Z4248 u22 22)⟩,⟨⟨(R u7 Z720 7),Z6636,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u71 Z2007 71),(R Z7600 u31 31),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3020 57),(R (R Z4885 u76 76) u117 117)⟩,⟨⟨Z1050,(R (R Z6808 u28 28) u68 68),Z1050,Z1050⟩,Z2253,Z3384,(R (R Z5441 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5594 u32 32) u96 96) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1177 u88 88),(R (R Z6851 u31 31) u68 68),(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2323,Z3469⟩,⟨⟨(R u7 Z315 7),Z5777,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1734,(R Z7018 u108 108),Z1734,Z1734⟩,(R u121 Z2541 121),Z3828⟩,⟨⟨Z561,(R Z6316 u31 31),Z561,Z561⟩,⟨(R Z1920 u117 117),Z7371,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u62 (R u56 Z2783 56) 62),Z4548⟩,⟨⟨(R Z808 u96 96),(R (R Z6727 u68 68) u108 108),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z2078,(R Z7743 u28 28),Z2078,Z2078⟩,(R (R Z3118 u108 108) u122 122),Z4994⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5626 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1341,(R (R Z6867 u52 52) u68 68),Z1341,Z1341⟩,(R u62 Z2362 62),Z3641⟩,⟨⟨(R u71 Z333 71),(R (R Z5996 u31 31) u68 68),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1758,(R Z7073 u31 31),Z1758,Z1758⟩,(R Z2608 u122 122),Z3877⟩,⟨⟨Z653,Z6428,Z653,Z653⟩,⟨Z1955,(R Z7470 u108 108),Z1955,Z1955⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4749 u76 76)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z6754 u28 28) u68 68),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u121 Z2128 121),(R (R Z7787 u31 31) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R (R Z5231 u22 22) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5658,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1391,Z6909,Z1391,Z1391⟩,Z2401,Z3708⟩,⟨⟨(R u65 Z431 65),Z6108,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u107 Z1799 107),Z7147,(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z2649,(R Z4012 u76 76)⟩,⟨⟨Z693,(R Z6568 u28 28),Z693,Z693⟩,⟨Z1976,(R Z7563 u108 108),Z1976,Z1976⟩,(R u121 Z2957 121),(R Z4839 u76 76)⟩,⟨⟨(R Z964 u84 84),(R (R Z6784 u31 31) u68 68),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u107 Z2228 107),(R Z7823 u108 108),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3341,(R (R Z5288 u22 22) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5727,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z1692 65),Z6953,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2488,Z3775⟩,⟨⟨Z493,(R Z6220 u108 108),Z493,Z493⟩,⟨Z1847,(R (R Z7253 u28 28) u108 108),Z1847,Z1847⟩,(R Z2713 u120 120),(R (R Z4424 u32 32) u96 96)⟩,⟨⟨(R u71 Z739 71),Z6652,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u71 Z2016 71),(R Z7608 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3033 57),(R Z4926 u22 22)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z6813 u68 68),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,Z2257,Z3412,(R Z5504 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5601 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z6855 u31 31) u68 68),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2339,Z3495⟩,⟨⟨(R u71 Z320 71),(R Z5833 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1741,(R Z7033 u108 108),Z1741,Z1741⟩,(R Z2556 u117 117),Z3858⟩,⟨⟨Z599,Z6352,Z599,Z599⟩,⟨Z1924,(R Z7409 u52 52),Z1924,Z1924⟩,(R u126 Z2816 126),Z4654⟩,⟨⟨(R u1 Z823 1),(R Z6734 u68 68),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2082 u120 120),(R (R Z7750 u28 28) u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R (R Z3123 u108 108) u122 122),Z5005⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5632 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1370,(R (R Z6876 u52 52) u68 68),Z1370,Z1370⟩,(R u62 Z2368 62),Z3647⟩,⟨⟨Z387,(R Z6012 u68 68),Z387,Z387⟩,⟨Z1762,(R Z7078 u108 108),Z1762,Z1762⟩,Z2613,Z3881⟩,⟨⟨Z666,Z6448,Z666,Z666⟩,⟨Z1961,(R Z7488 u52 52),Z1961,Z1961⟩,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R Z4774 u22 22) u76 76)⟩,⟨⟨(R u90 Z907 90),(R Z6759 u68 68),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2159,(R (R Z7796 u31 31) u52 52),Z2159,Z2159⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R (R Z5237 u22 22) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5670,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1470 u31 31) u61 61),Z6919,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,(R u107 Z2428 107),Z3726⟩,⟨⟨(R Z461 u26 26),Z6152,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1818,(R Z7154 u108 108),Z1818,Z1818⟩,Z2658,(R Z4030 u76 76)⟩,⟨⟨(R Z702 u94 94),(R Z6584 u31 31),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u7 Z1986 7),(R Z7589 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2961 121),(R Z4860 u76 76)⟩,⟨⟨Z969,(R (R Z6791 u52 52) u68 68),Z969,Z969⟩,⟨(R u107 Z2234 107),(R (R Z7828 u52 52) u108 108),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3355,(R (R Z5431 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u22 22),Z5733,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R u65 Z1700 65),(R Z6967 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2500,Z3782⟩,⟨⟨(R Z519 u43 43),Z6240,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1868 u68 68) u108 108),Z7275,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,(R (R Z2717 u84 84) u120 120),(R (R Z4439 u32 32) u96 96)⟩,⟨⟨(R u71 Z746 71),Z6680,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z2022 71),(R Z7616 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 (R u107 Z3058 107) 121),(R (R (R Z4966 u32 32) u93 93) u96 96)⟩,⟨⟨Z1121,(R (R Z6819 u28 28) u68 68),Z1121,Z1121⟩,Z2261,Z3422,(R (R (R Z5513 u32 32) u93 93) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5530 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z6842 u28 28) u68 68),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,Z2268,Z3434⟩,⟨⟨Z293,Z5741,Z293,Z293⟩,⟨Z1712,(R Z6995 u28 28),Z1712,Z1712⟩,(R Z2505 u108 108),Z3803⟩,⟨⟨Z548,Z6268,Z548,Z548⟩,⟨Z1893,(R Z7303 u108 108),Z1893,Z1893⟩,(R Z2743 u61 61),(R (R Z4450 u32 32) u96 96)⟩,⟨⟨(R Z780 u8 8),(R Z6715 u68 68),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨(R u56 Z2044 56),(R Z7632 u52 52),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4983 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5609 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z1322 90),(R Z6860 u68 68),(R u90 Z1322 90),(R u90 Z1322 90)⟩,Z2347,Z3522⟩,⟨⟨(R u71 Z326 71),(R Z5964 u68 68),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1750,(R Z7051 u52 52),Z1750,Z1750⟩,Z2589,Z3863⟩,⟨⟨Z632,Z6400,Z632,Z632⟩,⟨Z1937,(R (R Z7444 u28 28) u31 31),Z1937,Z1937⟩,(R u63 (R u56 Z2827 56) 63),(R Z4716 u117 117)⟩,⟨⟨(R u65 Z849 65),(R Z6743 u68 68),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2115 121),(R (R (R Z7764 u28 28) u52 52) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),Z5029⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5639 u32 32) u96 96) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1376,Z6887,Z1376,Z1376⟩,(R u126 Z2386 126),Z3666⟩,⟨⟨(R u65 Z418 65),Z6048,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1787 u43 43),Z7102,(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2640,(R Z3895 u76 76)⟩,⟨⟨Z678,Z6484,Z678,Z678⟩,⟨Z1968,(R (R Z7522 u28 28) u31 31),Z1968,Z1968⟩,(R u57 Z2941 57),(R (R (R Z4826 u32 32) u76 76) u96 96)⟩,⟨⟨Z917,(R (R Z6770 u31 31) u68 68),Z917,Z917⟩,⟨Z2180,(R Z7804 u108 108),Z2180,Z2180⟩,Z3322,(R (R (R (R Z5243 u22 22) u32 32) u96 96) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5703 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6926,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,Z2461,Z3738⟩,⟨⟨Z473,Z6188,Z473,Z473⟩,⟨Z1825,(R Z7193 u31 31),Z1825,Z1825⟩,Z2663,(R (R (R Z4203 u22 22) u32 32) u96 96)⟩,⟨⟨(R u7 Z710 7),(R Z6600 u31 31),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1995 7),(R Z7594 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4879 u76 76) u117 117)⟩,⟨⟨Z1023,(R Z6801 u68 68),Z1023,Z1023⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z7846 u52 52),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3376,(R (R Z5437 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5591 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1172 71),(R (R Z6847 u28 28) u68 68),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2316 u61 61),Z3445⟩,⟨⟨Z298,Z5769,Z298,Z298⟩,⟨Z1726,Z7010,Z1726,Z1726⟩,(R u57 Z2512 57),Z3823⟩,⟨⟨Z555,Z6300,Z555,Z555⟩,⟨Z1898,Z7337,Z1898,Z1898⟩,(R u62 (R u56 Z2774 56) 62),(R (R Z4462 u32 32) u96 96)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z6724 u68 68),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z2067,(R (R (R Z7739 u28 28) u31 31) u52 52),Z2067,Z2067⟩,Z3104,(R (R (R Z4987 u32 32) u96 96) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5613 u32 32) u96 96) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z6864 u68 68),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,(R u62 Z2356 62),Z3620⟩,⟨⟨(R u71 Z330 71),(R Z5980 u68 68),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1755,Z7062,Z1755,Z1755⟩,Z2599,Z3874⟩,⟨⟨(R Z650 u93 93),(R Z6416 u31 31),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1952,(R (R Z7457 u31 31) u108 108),Z1952,Z1952⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4741 u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z6749 u68 68),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z7772 u31 31) u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u126 Z3201 126),(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5648 u32 32) u96 96) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1386,Z6894,Z1386,Z1386⟩,(R u126 Z2393 126),Z3690⟩,⟨⟨(R u65 Z427 65),Z6076,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1791 u43 43),(R (R Z7141 u31 31) u108 108),(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2645,(R (R (R Z3999 u32 32) u76 76) u96 96)⟩,⟨⟨Z687,(R Z6548 u28 28),Z687,Z687⟩,⟨Z1973,(R Z7548 u108 108),Z1973,Z1973⟩,(R u121 Z2954 121),(R (R (R Z4833 u32 32) u76 76) u96 96)⟩,⟨⟨Z954,(R Z6779 u68 68),Z954,Z954⟩,⟨(R Z2187 u122 122),(R (R Z7813 u52 52) u108 108),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3333,(R (R Z5264 u22 22) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5713 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u1 Z1672 1),Z6940,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2477 u64 64),Z3759⟩,⟨⟨(R u90 Z485 90),Z6208,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1833,(R Z7217 u28 28),Z1833,Z1833⟩,Z2695,(R (R (R Z4371 u32 32) u93 93) u96 96)⟩,⟨⟨(R u7 Z723 7),(R Z6640 u108 108),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u71 Z2010 71),(R (R Z7601 u31 31) u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3022 57),(R Z4887 u76 76)⟩,⟨⟨(R Z1072 u117 117),(R (R Z6809 u31 31) u68 68),(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2254,Z3385,Z5454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5596 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z6852 u31 31) u68 68) u108 108),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2332,Z3470⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),(R Z5779 u117 117),(R (R (R u7 Z317 7) u8 8) u23 23),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨Z1736,Z7022,Z1736,Z1736⟩,(R u121 Z2542 121),Z3829⟩,⟨⟨Z564,Z6324,Z564,Z564⟩,⟨(R Z1921 u117 117),(R Z7379 u108 108),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u62 (R u56 Z2786 56) 62),Z4562⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z6731 u68 68),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R Z2079 u120 120),(R (R Z7744 u28 28) u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R Z3119 u122 122),Z4995⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5627 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z6870 u68 68) u108 108),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,(R u62 Z2364 62),Z3642⟩,⟨⟨(R u71 Z362 71),(R Z6000 u68 68),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1759,Z7074,Z1759,Z1759⟩,(R Z2610 u122 122),Z3878⟩,⟨⟨Z654,Z6432,Z654,Z654⟩,⟨Z1956,(R Z7481 u52 52),Z1956,Z1956⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4769 u22 22) u76 76)⟩,⟨⟨(R u90 Z895 90),(R (R Z6755 u31 31) u68 68),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z2136,(R (R Z7789 u31 31) u52 52),Z2136,Z2136⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5233 u22 22) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5661,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1393,Z6911,Z1393,Z1393⟩,(R u63 Z2404 63),Z3710⟩,⟨⟨Z436,Z6112,Z436,Z436⟩,⟨(R u107 Z1805 107),(R Z7148 u108 108),(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2651,(R Z4022 u76 76)⟩,⟨⟨Z696,(R Z6572 u31 31),Z696,Z696⟩,⟨Z1977,(R Z7566 u52 52),Z1977,Z1977⟩,(R u121 Z2958 121),(R Z4841 u76 76)⟩,⟨⟨(R Z966 u84 84),(R Z6785 u68 68),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u107 Z2230 107),Z7824,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3351,(R (R Z5299 u22 22) u117 117)⟩⟩,⟨⟨⟨Z247,(R Z5728 u117 117),Z247,Z247⟩,⟨(R u65 Z1694 65),(R Z6961 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2489,Z3776⟩,⟨⟨Z514,Z6224,Z514,Z514⟩,⟨Z1850,(R (R Z7261 u31 31) u108 108),Z1850,Z1850⟩,(R (R Z2714 u84 84) u120 120),(R (R Z4427 u32 32) u96 96)⟩,⟨⟨(R u71 Z740 71),(R Z6660 u108 108),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u71 Z2018 71),Z7613,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3046 121),(R Z4929 u22 22)⟩,⟨⟨Z1108,(R (R Z6814 u68 68) u108 108),Z1108,Z1108⟩,Z2258,Z3413,(R (R (R Z5509 u32 32) u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5602 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1276 121),(R Z6856 u68 68),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2342,Z3501⟩,⟨⟨(R u71 Z321 71),(R Z5858 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1743,Z7038,Z1743,Z1743⟩,Z2560,Z3859⟩,⟨⟨Z609,(R Z6364 u28 28),Z609,Z609⟩,⟨Z1925,(R Z7413 u28 28),Z1925,Z1925⟩,(R u126 Z2818 126),Z4666⟩,⟨⟨(R u65 Z840 65),(R (R Z6739 u31 31) u68 68),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2083,(R (R Z7752 u28 28) u52 52),Z2083,Z2083⟩,(R u126 (R u121 Z3156 121) 126),(R Z5008 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5633 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1372,(R Z6877 u68 68),Z1372,Z1372⟩,(R u126 Z2377 126),Z3649⟩,⟨⟨(R u1 Z389 1),(R (R Z6016 u68 68) u108 108),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1763,(R Z7080 u52 52),Z1763,Z1763⟩,Z2632,Z3882⟩,⟨⟨Z667,(R Z6456 u28 28),Z667,Z667⟩,⟨Z1962,(R Z7491 u28 28),Z1962,Z1962⟩,(R u57 Z2933 57),(R (R Z4782 u22 22) u76 76)⟩,⟨⟨(R u90 Z908 90),(R (R Z6760 u68 68) u108 108),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2160,Z7798,Z2160,Z2160⟩,(R u126 Z3302 126),(R (R (R Z5239 u22 22) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5685,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u62 Z1510 62),Z6920,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u107 Z2434 107),Z3727⟩,⟨⟨Z462,Z6172,Z462,Z462⟩,⟨Z1819,Z7155,Z1819,Z1819⟩,Z2659,(R (R Z4036 u76 76) u117 117)⟩,⟨⟨(R Z703 u94 94),(R (R Z6588 u31 31) u108 108),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u7 Z1987 7),(R Z7590 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2962 121),(R Z4861 u76 76)⟩,⟨⟨(R u24 (R u20 Z971 20) 24),(R (R Z6796 u28 28) u68 68),(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨(R u107 Z2235 107),(R Z7829 u108 108),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3359,(R (R Z5432 u32 32) u96 96)⟩⟩,⟨⟨⟨Z287,(R Z5734 u117 117),Z287,Z287⟩,⟨(R u65 Z1701 65),Z6974,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2501 u108 108),Z3784⟩,⟨⟨(R u107 Z535 107),Z6244,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z7283 u108 108),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,(R (R Z2718 u84 84) u120 120),(R (R Z4440 u32 32) u96 96)⟩,⟨⟨(R u71 Z748 71),(R Z6704 u52 52),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z2023 71),(R Z7621 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3059 121),(R Z4977 u93 93)⟩,⟨⟨(R (R Z1123 u88 88) u94 94),(R Z6823 u68 68),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,Z2262,Z3424,(R (R (R Z5514 u32 32) u93 93) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23602 ok23602)
