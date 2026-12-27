import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s40066 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3195211) (lf 8191327260602071187536) (lf 286725)) (node (lf 95119098552483) (lf 9150395803058917769260) (lf 95119098552483) (lf 95119098552483)) (node (lf 117111747289283) (lf 138000118751274) (lf 117111747289283) (lf 117111747289283)) (node (lf 128658095751330) (lf 8560199052099731406856) (lf 128658095751330) (lf 128658095751330))) (node (node (lf 1269899) (lf 3187075) (lf 1269899) (lf 1269899)) (node (lf 32438747488291) (lf 8855401024664405458996) (lf 32438747488291) (lf 32438747488291)) (node (lf 114912724082885) (lf 1130522263792844822) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444022773874507946) (lf 792714901499150356) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 3422773267) (lf 102263910350906) (lf 3422773267) (lf 3422773267)) (node (lf 11215841098488869093392) (lf 918836585410691130) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134467) (lf 1130512369932877872) (lf 14430134467) (lf 14430134467)) (node (lf 2056419) (lf 8781695096670051434518) (lf 2056419) (lf 2056419))) (node (node (lf 711654513434574986) (lf 9150422815860589019164) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 450613) (lf 112157031956556) (lf 450613) (lf 450613)) (node (lf 794713) (lf 7453160220494521352200) (lf 794713) (lf 794713)) (node (lf 3178765) (lf 8191210143922015158310) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3359067) (lf 1597579) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 7822338316140471222316) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 963883583311200390) (lf 1130512367248523272) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108203214755541699262988326) (lf 6493920523659648335884) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 7526974222789667537028) (lf 10469212167) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1417261) (lf 7896044233139708969014) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1130531060154433562) (lf 1695823) (lf 1695823)) (node (lf 7449960527) (lf 882787994900365334) (lf 7449960527) (lf 7449960527))) (node (node (lf 117110136283283) (lf 16107044871) (lf 117110136283283) (lf 117110136283283)) (node (lf 1080961229026295952) (lf 8855491099955487916090) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9003002018649834406036) (lf 1130514570298343492) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147495) (lf 972874282441244704) (lf 8121147495) (lf 8121147495))) (node (node (lf 120956816408716) (lf 9150666010240467468316) (lf 120956816408716) (lf 120956816408716)) (node (lf 11584834534455804051482) (lf 8634085149367948017748) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 190221820510282) (lf 972852292208558088) (lf 190221820510282) (lf 190221820510282)) (node (lf 3440925) (lf 8560145027595900534826) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221568645) (lf 3539301) (lf 13221568645) (lf 13221568645)) (node (lf 3288670247) (lf 1080958476085919788) (lf 3288670247) (lf 3288670247)) (node (lf 7046995977) (lf 1130500272888872972) (lf 7046995977) (lf 7046995977)) (node (lf 7047258153) (lf 7969669056758351577100) (lf 7047258153) (lf 7047258153))) (node (node (lf 1302667) (lf 11543830572) (lf 1302667) (lf 1302667)) (node (lf 130304007577741) (lf 918834386387435574) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 1130496975964553252) (lf 14966972619) (lf 14966972619)) (node (lf 62129454063665) (lf 7969741119849947774998) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 963857191810515078) (lf 123154362843232) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12550824083) (lf 136353669906516) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 1130534361910591562) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543863466164312) (lf 999907975236206624) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14966579355) (lf 116559507521576) (lf 14966579355) (lf 14966579355)) (node (lf 4094009373) (lf 9150593984532266614870) (lf 4094009373) (lf 4094009373)) (node (lf 778319) (lf 7969741112153366380552) (lf 778319) (lf 778319)) (node (lf 3195179) (lf 8191237178713918963774) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2751537157) (lf 3408241) (lf 2751537157) (lf 2751537157)) (node (lf 92919941079177) (lf 116560312827956) (lf 92919941079177) (lf 92919941079177)) (node (lf 113813212455107) (lf 1130512368053829652) (lf 113813212455107) (lf 113813212455107)) (node (lf 1630363545429098538) (lf 7231979437793722482700) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3288473609) (lf 12214255627) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 1080963973644075062) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353741) (lf 1130525563401519142) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367650955440) (lf 7453367393773962166294) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5972860937) (lf 8633850931400998748188) (lf 5972860937) (lf 5972860937)) (node (lf 4228309015) (lf 15704342630) (lf 4228309015) (lf 4228309015)) (node (lf 5973401685) (lf 5682263782215928414216) (lf 5973401685) (lf 5973401685)) (node (lf 210014640652382) (lf 7969786163542802956324) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12013838499) (lf 963862686079828008) (lf 12013838499) (lf 12013838499)) (node (lf 5033746499) (lf 128649974825060) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457315872) (lf 7969849198544423469064) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277113) (lf 8191246189211708604484) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548899) (lf 3490125) (lf 8781695128555888640080) (lf 548899)) (node (lf 95119098552453) (lf 102266124582956) (lf 95119098552453) (lf 95119098552453)) (node (lf 112163408068740) (lf 138003608412254) (lf 112163408068740) (lf 112163408068740)) (node (lf 13134604255219359170596) (lf 8191327221019652587528) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 24740152582149) (lf 3416479) (lf 24740152582149) (lf 24740152582149)) (node (lf 90068884532267569981440010) (lf 8634085131775761973300) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510062301381) (lf 137999044313114) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175177933) (lf 936830091722489876) (lf 16175177933) (lf 16175177933))) (node (node (lf 14161191059) (lf 14227767303) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795094032) (lf 8855392020763685584954) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 46734814781461) (lf 1130525564072607792) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859763) (lf 891797393312579610) (lf 1859763) (lf 1859763))) (node (node (lf 1286173) (lf 123155772080156) (lf 1286173) (lf 1286173)) (node (lf 434217) (lf 1053954470105104460) (lf 434217) (lf 434217)) (node (lf 136903762043093) (lf 8559964864919107715080) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162383) (lf 7674737338654227218470) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100616656707747) (lf 7896161321232462676012) (lf 100616656707747) (lf 100616656707747)) (node (lf 4765294601) (lf 1130525561388253192) (lf 4765294601) (lf 4765294601)) (node (lf 7047274597) (lf 7453151215494289850380) (lf 7047274597) (lf 7047274597))) (node (node (lf 139271) (lf 819747500218302504) (lf 139271) (lf 139271)) (node (lf 33538124898341) (lf 112162400469046) (lf 33538124898341) (lf 33538124898341)) (node (lf 7449747535) (lf 138000118136864) (lf 7449747535) (lf 7449747535)) (node (lf 132507192090831) (lf 972859988789952534) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117110136283269) (lf 16643981323) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959857203) (lf 117661435084876) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 1130531062973005892) (lf 1761367) (lf 1761367)) (node (lf 974935) (lf 891817184522125344) (lf 974935) (lf 974935))) (node (node (lf 2214846491) (lf 98967321215016) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276699) (lf 1053958868151599188) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305045) (lf 6125057697579801018376) (lf 15101305045) (lf 15101305045)) (node (lf 3178789) (lf 7969849220534656024624) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074183301) (lf 3457383) (lf 11074183301) (lf 11074183301)) (node (lf 7046766631) (lf 1116987273641771052) (lf 7046766631) (lf 7046766631)) (node (lf 7047159817) (lf 1130514566540247052) (lf 7047159817) (lf 7047159817)) (node (lf 8121032745) (lf 7231817308207136849932) (lf 8121032745) (lf 8121032745))) (node (node (lf 1433735) (lf 819754097288069172) (lf 1433735) (lf 1433735)) (node (lf 1062946280693907596) (lf 954863183272247350) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040845519) (lf 1130512369127571492) (lf 16040845519) (lf 16040845519)) (node (lf 132507192107241) (lf 7453250300183650320406) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2214780949) (lf 136348770959460) (lf 2214780949) (lf 2214780949)) (node (lf 4094074917) (lf 128657222615126) (lf 4094074917) (lf 4094074917)) (node (lf 135804653068487) (lf 1130531064315183192) (lf 135804653068487) (lf 135804653068487)) (node (lf 1121531563521933528) (lf 1044949469739221024) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 999903581552459926) (lf 11275124776) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228341791) (lf 9150639020528540401750) (lf 4228341791) (lf 4228341791)) (node (lf 123160269340878) (lf 7674611221371986198536) (lf 123160269340878) (lf 123160269340878)) (node (lf 3375405) (lf 8560181067388035842110) (lf 3375405) (lf 3375405)))) (node (node (node (lf 92918464454789) (lf 3506545) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447402121) (lf 12080431156) (lf 128104447402121) (lf 128104447402121)) (node (lf 8634004080183119200394) (lf 1130534358286712852) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407546245323) (lf 8191327223218675843084) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 5436219409) (lf 954863185621057590) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 9150666024534118629430) (lf 12819243183) (lf 12819243183)) (node (lf 1080987069898670284) (lf 855777395541000234) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 974931) (lf 7674737329858134196246) (lf 974931) (lf 974931))) (node (node (lf 729121) (lf 6863008536317934354460) (lf 729121) (lf 729121)) (node (lf 65425170161703) (lf 136355146301546) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769431) (lf 7231790284410349322248) (lf 66526963769431) (lf 66526963769431)) (node (lf 3187075) (lf 8191246171619522560036) (lf 3187075) (lf 3187075))) (node (node (lf 15235080355) (lf 1053934678895788072) (lf 15235080355) (lf 15235080355)) (node (lf 15235326147) (lf 1117021358502264932) (lf 15235326147) (lf 15235326147)) (node (lf 123709890961617) (lf 7453367386077380771848) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277119) (lf 8560226106682844512324) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 8781695136252470034526) (lf 1204357)) (node (lf 774711505958748292) (lf 116559775957036) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1630279) (lf 1130488177992351752) (lf 1630279) (lf 1630279)) (node (lf 61029942616135) (lf 8781650052977196253192) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 81000834017446539126980612) (lf 3539325) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102816082649251) (lf 1116991671688265780) (lf 102816082649251) (lf 102816082649251)) (node (lf 130306155323533) (lf 1130500273828397082) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 7231979442191768993812) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 14362435670) (lf 12013756563) (lf 12013756563)) (node (lf 97318390276241) (lf 8855446063959214129210) (lf 97318390276241) (lf 97318390276241)) (node (lf 12544308434414017740820) (lf 1130512370872401982) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 958565) (lf 747687700647411744) (lf 958565) (lf 958565))) (node (node (lf 18143888187405) (lf 131951865233436) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 9150666036628746534988) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570708) (lf 738665108095631368) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3293455) (lf 8191327237512327004198) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483101701) (lf 3440993) (lf 2483101701) (lf 2483101701)) (node (lf 819747502366670982) (lf 9150539918246993887276) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 7047159879) (lf 1130484879725854732) (lf 7047159879) (lf 7047159879)) (node (lf 8121032807) (lf 8559955859918876213260) (lf 8121032807) (lf 8121032807))) (node (node (lf 647199) (lf 963862688294420520) (lf 647199) (lf 647199)) (node (lf 11068316684945203691532) (lf 12214632502) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 6375989319) (lf 138001997414432) (lf 6375989319) (lf 6375989319)) (node (lf 1080995317913600174) (lf 6125057705276382412822) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 954862087519248516) (lf 116557293076564) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12282405043) (lf 131955086458956) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 1130522267014070342) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 1044939574134423584) (lf 7986667575) (lf 7986667575))) (node (node (lf 2080595991) (lf 6863008542915004121128) (lf 2080595991) (lf 2080595991)) (node (lf 1126004372998013082) (lf 1080980466318491732) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832803997) (lf 7674584199774221926408) (lf 14832803997) (lf 14832803997)) (node (lf 3211559) (lf 7969930285327948841008) (lf 3211559) (lf 3211559)))) (node (node (node (lf 188423) (lf 3457387) (lf 188423) (lf 188423)) (node (lf 57727649128485) (lf 100067638165556) (lf 57727649128485) (lf 57727649128485)) (node (lf 12101532535098593280008) (lf 1130485979774369812) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 16108036264) (lf 747674506507845644) (lf 16108036264) (lf 16108036264))) (node (node (lf 1695919) (lf 12080734260) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 1008906378800791606) (lf 3288719403) (lf 3288719403)) (node (lf 7583965261) (lf 1130496976098770982) (lf 7583965261) (lf 7583965261)) (node (lf 132507191877809) (lf 7231979443291280621590) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 270359) (lf 1117021359777448042) (lf 270359) (lf 270359)) (node (lf 99517816152213) (lf 15033221216) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 1130534363923857512) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 25502318652) (lf 1044957166320730144) (lf 25502318652) (lf 25502318652))) (node (node (lf 1335331) (lf 7822338313941447966760) (lf 1335331) (lf 1335331)) (node (lf 105015844192430) (lf 1080987063388242016) (lf 105015844192430) (lf 105015844192430)) (node (lf 1008928926440472734) (lf 7231916385199915925512) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3211569) (lf 8191291221909447508030) (lf 3211569) (lf 3211569)))) (node (node (node (lf 92368171745412) (lf 3506547) (lf 92368171745412) (lf 92368171745412)) (node (lf 128104984289417) (lf 8265060178308352278580) (lf 128104984289417) (lf 128104984289417)) (node (lf 1679437) (lf 1130494776001740822) (lf 1679437) (lf 1679437)) (node (lf 131407411962059) (lf 7305586274501646270484) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879456905) (lf 100064618659894) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 123157785346106) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898653840) (lf 1130514568553513002) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 13651122103079349665842) (lf 7674755344256643710998) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1946378259) (lf 819740900933943324) (lf 1946378259) (lf 1946378259)) (node (lf 135802505322647) (lf 8634031101774372962380) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120901719) (lf 8191020976244990836744) (lf 8120901719) (lf 8120901719)) (node (lf 3252619) (lf 7453250308979743342630) (lf 3252619) (lf 3252619))) (node (node (lf 1351717) (lf 1080956277062680616) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 1117024657037197414) (lf 14161633475) (lf 14161633475)) (node (lf 123709958062288) (lf 8560172030501967134728) (lf 123709958062288) (lf 123709958062288)) (node (lf 3162439) (lf 8781695121958818873412) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 11543560236) (lf 1368103) (lf 1368103)) (node (lf 963883583311200390) (lf 1130496974085505032) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 65428391780391) (lf 666609712812425228) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 95118293049477) (lf 3441023) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633859947400709554314) (lf 9150639001836842729524) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707800064226900869260) (lf 1130514567479771162) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856929839) (lf 747680004065984534) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5704491029) (lf 1138788) (lf 5704491029) (lf 5704491029)) (node (lf 797232803100295312) (lf 1116994970223149114) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 121510599237829) (lf 1130525565012131902) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007253) (lf 972868784883023904) (lf 2007253) (lf 2007253))) (node (node (lf 121506572230805) (lf 954848889621086236) (lf 121506572230805) (lf 121506572230805)) (node (lf 34638576115755) (lf 8855401042256591503444) (lf 34638576115755) (lf 34638576115755)) (node (lf 6376022091) (lf 855758700152094728) (lf 6376022091) (lf 6376022091)) (node (lf 3195163) (lf 7969786166841337839658) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630814725) (lf 3391845) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663461) (lf 8634085127377715462188) (lf 26940786663461) (lf 26940786663461)) (node (lf 7047094341) (lf 137998104789004) (lf 7047094341) (lf 7047094341)) (node (lf 7584161893) (lf 6493929530858903093260) (lf 7584161893) (lf 7584161893))) (node (node (lf 1187975) (lf 92365822165003) (lf 1187975) (lf 1187975)) (node (lf 130304007577771) (lf 136351656640566) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448519) (lf 138003608223776) (lf 14027448519) (lf 14027448519)) (node (lf 1974385) (lf 8191093041535610290198) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546408279781031942) (lf 117656804704342) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550856883) (lf 14227898452) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748119) (lf 1130517869235929162) (lf 119311441748119) (lf 119311441748119)) (node (lf 136356019486902) (lf 936856480001851424) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 6375596055) (lf 102265856147496) (lf 6375596055) (lf 6375596055)) (node (lf 4094124077) (lf 9150666041026793046100) (lf 4094124077) (lf 4094124077)) (node (lf 794719) (lf 7231871349203642138632) (lf 794719) (lf 794719)) (node (lf 3326247) (lf 7305793463174249873470) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (node (lf 7046832169) (lf 8855256909476329340980) (lf 7046832169) (lf 7046832169)) (node (lf 7181279307) (lf 1130494775867523092) (lf 7181279307) (lf 7181279307)) (node (lf 61030076801099) (lf 936825693675978764) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 2214731789) (lf 837769590141796359) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 1053942375477182518) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298487312) (lf 1130512369261789222) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132506789224625) (lf 8191210135125922136086) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 729111) (lf 6862963500321660567580) (lf 729111) (lf 729111)) (node (lf 134152566636692) (lf 835684) (lf 134152566636692) (lf 134152566636692)) (node (lf 9076798002144061472918) (lf 7231754255613330292744) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 137455329968348) (lf 7010510435711887654948) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 3422904355) (lf 8265096200508301541416) (lf 3422904355) (lf 3422904355)) (node (lf 860289795624386718) (lf 1117015860944093280) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690018337) (lf 8560081958509419560968) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424565) (lf 8781623061066245931070) (lf 3424565) (lf 3424565)))) (node (node (node (lf 221195) (lf 3424633) (lf 221195) (lf 221195)) (node (lf 1044931881915957384) (lf 954862083760619572) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 44535388872717) (lf 1130511268676403222) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234498250) (lf 7231817312605183361044) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1204243) (lf 12482723851) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651750) (lf 131953878499386) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 712787) (lf 1130531061228175402) (lf 712787) (lf 712787)) (node (lf 2056439) (lf 8191327228716233981974) (lf 2056439) (lf 2056439))) (node (node (lf 85231410240267290920763402) (lf 7527109337371195686940) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1107989974220161174) (lf 9150548943038434689100) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120901717) (lf 6493929528659879837704) (lf 8120901717) (lf 8120901717)) (node (lf 3416479) (lf 8560081975002093977638) (lf 3416479) (lf 3416479))) (node (node (lf 55528894341157) (lf 9150666016837537234984) (lf 55528894341157) (lf 55528894341157)) (node (lf 5704884293) (lf 137999045009434) (lf 5704884293) (lf 5704884293)) (node (lf 7181475939) (lf 8191246156226359771144) (lf 7181475939) (lf 7181475939)) (node (lf 3342663) (lf 8191327255104513048646) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286727) (lf 3293515) (lf 8560262142076933308496) (lf 286727)) (node (lf 99517145063587) (lf 100067101294636) (lf 99517145063587) (lf 99517145063587)) (node (lf 117111747289221) (lf 138000521404464) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731139264581) (lf 7969930263337716285448) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1400971) (lf 3219847) (lf 1400971) (lf 1400971)) (node (lf 90067113590792198824411146) (lf 9150548929844295155764) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323595) (lf 1130525562327777302) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175177963) (lf 855765297221861396) (lf 16175177963) (lf 16175177963))) (node (node (lf 10134659219) (lf 1053944574500093959) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795126824) (lf 8633995063081749282874) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14430134419) (lf 1130514568956166192) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 738675003700281370) (lf 2056403) (lf 2056403))) (node (node (lf 837756402579759242) (lf 112160655638556) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8120623157) (lf 1053954470105088076) (lf 8120623157) (lf 8120623157)) (node (lf 8120967257) (lf 7674521149379438624776) (lf 8120967257) (lf 8120967257)) (node (lf 3195149) (lf 8560145025396877279270) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952419553286) (lf 8265060173910305767468) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436399685) (lf 1130514566271811592) (lf 5436399685) (lf 5436399685)) (node (lf 1908841) (lf 7010429357724455305228) (lf 1908841) (lf 1908841))) (node (node (lf 7527046280383705464964) (lf 10470088732) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 8264979114614571089974) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 1130534358689366042) (lf 5436465227) (lf 5436465227)) (node (lf 7449927759) (lf 891795194289324054) (lf 7449927759) (lf 7449927759))) (node (node (lf 99516339626117) (lf 16107233392) (lf 99516339626117) (lf 99516339626117)) (node (lf 1080961228892078224) (lf 9150639005135377612858) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9002984002601856041108) (lf 1130517868833275972) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147479) (lf 1044931877552914464) (lf 8121147479) (lf 8121147479))) (node (node (lf 990878240020267148) (lf 94569274638376) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11584834534455803985946) (lf 8855446078252865290324) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 190221820510234) (lf 999873890375434248) (lf 190221820510234) (lf 190221820510234)) (node (lf 3522845) (lf 8781505956480817807402) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3359079) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 1116987273641754668) (lf 26940786663433) (lf 26940786663433)) (node (lf 7047159889) (lf 1130507969470382092) (lf 7047159889) (lf 7047159889)) (node (lf 8121098345) (lf 6051225687487578062860) (lf 8121098345) (lf 8121098345))) (node (node (lf 1433739) (lf 94567328956460) (lf 1433739) (lf 1433739)) (node (lf 130303739076749) (lf 8633995060882726027318) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 1130500274499485732) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792662138960) (lf 8191102048734865047574) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 963870385950048390) (lf 1117015862219309152) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1482805) (lf 123159664394326) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 1130525566220091472) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775456473) (lf 1044943972181000224) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12819095703) (lf 117659019165736) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 1117010363385938006) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 8191102041038283653128) (lf 6376054815) (lf 6376054815)) (node (lf 3244331) (lf 8560172060188781084734) (lf 3244331) (lf 3244331)))) (node (node (node (lf 139273) (lf 3441009) (lf 139273) (lf 139273)) (node (lf 128104447402149) (lf 117659824472116) (lf 128104447402149) (lf 128104447402149)) (node (lf 129206375243971) (lf 1130514567077117972) (lf 129206375243971) (lf 129206375243971)) (node (lf 1630363545428901930) (lf 7453340366678639755276) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 5435957257) (lf 12214951990) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 1116992771199909942) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 1130531060959739942) (lf 123709085556881) (lf 123709085556881)) (node (lf 1085497268139327664) (lf 7674728322658879438870) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 729109) (lf 9150359765465805717532) (lf 729109) (lf 729109)) (node (lf 3691307031) (lf 16107044966) (lf 3691307031) (lf 3691307031)) (node (lf 66526426882133) (lf 666607513789169672) (lf 66526426882133) (lf 66526426882133)) (node (lf 210014640652350) (lf 7231979450987862016036) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 15235063971) (lf 1008898682219397160) (lf 15235063971) (lf 15235063971)) (node (lf 13356277955) (lf 131948912361572) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401054597152) (lf 8560145008904202862600) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3359035) (lf 8560181070686570725444) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 8560289168072744091736) (lf 77978150488493595035746308)) (node (lf 99517145063557) (lf 837764095536480300) (lf 99517145063557) (lf 99517145063557)) (node (lf 116561454579844) (lf 1130480481410842632) (lf 116561454579844) (lf 116561454579844)) (node (lf 107598678058756990325784612) (lf 8560262102494514708488) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 42334217805837) (lf 3441021) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082665643) (lf 8855446060660679245876) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323589) (lf 1130493676758532122) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177901) (lf 999880487445200916) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403111059) (lf 14228185172) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526761) (lf 9150539925943575281722) (lf 97318524526761) (lf 97318524526761)) (node (lf 12544308436063486623812) (lf 1130531061630828592) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1728691) (lf 936833390257373210) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236565) (lf 10469802012) (lf 18143888236565) (lf 18143888236565)) (node (lf 991285) (lf 1080976068271980620) (lf 991285) (lf 991285)) (node (lf 136904298930391) (lf 8781325793804024987656) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211535) (lf 8191246172719034187814) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 8265096202707324796972) (lf 100617059377319) (lf 100617059377319)) (node (lf 5973352519) (lf 1130531058946473992) (lf 5973352519) (lf 5973352519)) (node (lf 57731273498665) (lf 7674512144379207122956) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 253969) (lf 11275395112) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 116560447045686) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 138000520839200) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090799) (lf 999881586956828694) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 810733704834072708) (lf 16644137080) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3959873587) (lf 123158993305676) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 1130534361507938372) (lf 48934106488855) (lf 48934106488855)) (node (lf 974903) (lf 936853181466918944) (lf 974903) (lf 974903))) (node (node (lf 2214846487) (lf 7896017203845363302440) (lf 2214846487) (lf 2214846487)) (node (lf 105015911211163) (lf 1080980466318475348) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305037) (lf 6493992579054663139336) (lf 15101305037) (lf 15101305037)) (node (lf 3195173) (lf 7305793455477668479024) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3359083) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241161) (lf 8855491092258906521644) (lf 57727112241161) (lf 57727112241161)) (node (lf 12101532535098593296452) (lf 1130517865075179532) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 136905372803241) (lf 7305604284502109274124) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1695879) (lf 12080021511) (lf 1695879) (lf 1695879)) (node (lf 1062944631225090188) (lf 8855392018564662329398) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8781650092566125297862) (lf 1130514568150859812) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192107217) (lf 7969759134248457289750) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1543675913) (lf 128649974824967) (lf 1543675913) (lf 1543675913)) (node (lf 4094074901) (lf 131955757547606) (lf 4094074901) (lf 4094074901)) (node (lf 122609976533143) (lf 1130534362850115672) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905574121688) (lf 999917870841004064) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 53328528793629) (lf 128654135607336) (lf 53328528793629) (lf 53328528793629)) (node (lf 11732412989545260630046) (lf 9150666042126304673878) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1008928926440472734) (lf 7969759126551875895304) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3457325) (lf 8781541996272953114686) (lf 3457325) (lf 3457325)))) (node (node (node (lf 756683911430455428) (lf 3359091) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 97318121808009) (lf 128654940913716) (lf 97318121808009) (lf 97318121808009)) (node (lf 1053955576194228362) (lf 1130488178931875862) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 131407546245291) (lf 8560262104693537964044) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 9731940489) (lf 963870384875814966) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 112162668904506) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322190992) (lf 1130507971483648042) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974899) (lf 7969885235038023893014) (lf 974899) (lf 974899))) (node (node (lf 729097) (lf 100066027552796) (lf 729097) (lf 729097)) (node (lf 105015642841239) (lf 136355548954736) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288983) (lf 7305577260705321746440) (lf 6510288983) (lf 6510288983)) (node (lf 3195139) (lf 7969903257133114802212) (lf 3195139) (lf 3195139))) (node (node (lf 12013887651) (lf 1080956277062664232) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 1117024657037197412) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714764496) (lf 7674728314962298044424) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3309887) (lf 8191327254005001420868) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 1335429) (lf 1335429)) (node (lf 810740302977712260) (lf 117659287601196) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 6912925767) (lf 137997836353544) (lf 6912925767) (lf 6912925767)) (node (lf 61029942616103) (lf 8781695088973470040072) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 95118293082253) (lf 3359103) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167055019) (lf 1053941275965571124) (lf 129205167055019) (lf 129205167055019)) (node (lf 130305886822541) (lf 1130507970409906202) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856929895) (lf 7305793440084505690132) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7748434236364146507923) (lf 15033171975) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833321) (lf 102261427306554) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544308436063486509076) (lf 1130514569895690302) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 958549) (lf 999889283538255904) (lf 958549) (lf 958549))) (node (node (lf 10478020867438799962132) (lf 136349911810076) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 34638710399019) (lf 8265105231896812109908) (lf 34638710399019) (lf 34638710399019)) (node (lf 136354006221012) (lf 747672307484590088) (lf 136354006221012) (lf 136354006221012)) (node (lf 3227927) (lf 8560262118987189125158) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (node (lf 819750800968704134) (lf 9150548925446248644652) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 5973270537) (lf 1130485979237498892) (lf 5973270537) (lf 5973270537)) (node (lf 66527500754985) (lf 8781316788803793485836) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 647215) (lf 92368037249064) (lf 647215) (lf 647215)) (node (lf 11068316686594672459788) (lf 12214648886) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7449731143) (lf 138002265882656) (lf 7449731143) (lf 7449731143)) (node (lf 1080995317913600174) (lf 6272631657866327261206) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1237015) (lf 1080980467862077524) (lf 1237015) (lf 1237015)) (node (lf 12550840499) (lf 136353133035596) (lf 12550840499) (lf 12550840499)) (node (lf 103367511405016791359471638) (lf 1130525565549002822) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712130775) (lf 1071961172301299744) (lf 16712130775) (lf 16712130775))) (node (node (lf 4228112411) (lf 100066832859176) (lf 4228112411) (lf 4228112411)) (node (lf 1126002723126591642) (lf 1117009263874326612) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832738461) (lf 7969732104954111623176) (lf 14832738461) (lf 14832738461)) (node (lf 3227943) (lf 8560262124484747264048) (lf 3227943) (lf 3227943)))) (node (node (node (lf 319495) (lf 3162479) (lf 319495) (lf 319495)) (node (lf 2751766537) (lf 7896026217641687826484) (lf 2751766537) (lf 2751766537)) (node (lf 1663051) (lf 1130488178797658132) (lf 1663051) (lf 1663051)) (node (lf 16644907176) (lf 855760899175350284) (lf 16644907176) (lf 16644907176))) (node (node (lf 7600842271574581133446) (lf 954862086377865268) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 8634085132875273601078) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192781) (lf 1130500274633703462) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856721) (lf 7305766419586253045782) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5972959255) (lf 1117024658043895920) (lf 5972959255) (lf 5972959255)) (node (lf 134152566751396) (lf 128657893703776) (lf 134152566751396) (lf 134152566751396)) (node (lf 8191327264458147414166) (lf 5460866824533992112136) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056429) (lf 1071978764487606304) (lf 2056429) (lf 2056429))) (node (node (lf 2617548835) (lf 7896125290236420390952) (lf 2617548835) (lf 2617548835)) (node (lf 105015844192414) (lf 1117015860944076896) (lf 105015844192414) (lf 105015844192414)) (node (lf 122609909481630) (lf 7305703361494888349704) (lf 122609909481630) (lf 122609909481630)) (node (lf 3244337) (lf 8560226103384309628990) (lf 3244337) (lf 3244337)))) (node (node (node (lf 92368641532038) (lf 3252619) (lf 92368641532038) (lf 92368641532038)) (node (lf 792726454291169416) (lf 918833286875807796) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535388921925) (lf 1130496975025029142) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411962027) (lf 8191029990041315360788) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14026940553) (lf 1053942377423388726) (lf 14026940553) (lf 14026940553)) (node (lf 12819226791) (lf 12483067962) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 1130517867088445482) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 7969930271034297679894) (lf 2023669) (lf 2023669))) (node (node (lf 3959660571) (lf 8633895967397272535068) (lf 3959660571) (lf 3959660571)) (node (lf 135801968320663) (lf 8855392030659290234956) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288981) (lf 675614713043927048) (lf 6510288981) (lf 6510288981)) (node (lf 3260675) (lf 8560054953404329705510) (lf 3260675) (lf 3260675))) (node (node (lf 29140078370853) (lf 1116985074618515496) (lf 29140078370853) (lf 29140078370853)) (node (lf 15235375299) (lf 9150666053121420951658) (lf 15235375299) (lf 15235375299)) (node (lf 123709823844560) (lf 8781532959386884407304) (lf 123709823844560) (lf 123709823844560)) (node (lf 3211591) (lf 7969930297422576746566) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 128654404042796) (lf 56628540153895) (lf 56628540153895)) (node (lf 113263053914246) (lf 1130500272620437512) (lf 113263053914246) (lf 113263053914246)) (node (lf 61029808136231) (lf 6051198665889813790732) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552835717) (lf 3473791) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633913991695816810634) (lf 9150666023434607001652) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8707854109071898132620) (lf 1130517866014703642) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211047) (lf 765694402843901974) (lf 7584211047) (lf 7584211047))) (node (node (lf 5704687637) (lf 1106022) (lf 5704687637) (lf 5704687637)) (node (lf 1080961229026328744) (lf 1053944574500454458) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 121510599237781) (lf 1130531062570352702) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007221) (lf 1044926379994693664) (lf 2007221) (lf 2007221))) (node (node (lf 121506572181645) (lf 1053928081826037788) (lf 121506572181645) (lf 121506572181645)) (node (lf 34638576115739) (lf 9150548947436481200212) (lf 34638576115739) (lf 34638576115739)) (node (lf 6376022043) (lf 882780298318970888) (lf 6376022043) (lf 6376022043)) (node (lf 3244315) (lf 7231979454286396899370) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9463472261) (lf 3424613) (lf 9463472261) (lf 9463472261)) (node (lf 2751782949) (lf 8855446056262632734764) (lf 2751782949) (lf 2751782949)) (node (lf 5436383241) (lf 1130493675819008012) (lf 5436383241) (lf 5436383241)) (node (lf 62129454227497) (lf 7231799293808627335180) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1302673) (lf 1080956277062172679) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 7822338321638029361206) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 138004279394336) (lf 14966989007) (lf 14966989007)) (node (lf 62129856913489) (lf 6494001593950499291158) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782145171) (lf 1080981567373705302) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388643) (lf 14227914836) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881991) (lf 1130522267282505802) (lf 122610110881991) (lf 122610110881991)) (node (lf 2039929) (lf 1044942872669356064) (lf 2039929) (lf 2039929))) (node (node (lf 6375858207) (lf 837761896513224744) (lf 6375858207) (lf 6375858207)) (node (lf 4094124061) (lf 1008923970986836054) (lf 4094124061) (lf 4094124061)) (node (lf 6510338135) (lf 7305658325498614562824) (lf 6510338135) (lf 6510338135)) (node (lf 3424553) (lf 7453367415764194721854) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1368199) (lf 3309935) (lf 1368199) (lf 1368199)) (node (lf 7046766601) (lf 9150404814656219037748) (lf 7046766601) (lf 7046766601)) (node (lf 7181295691) (lf 1130496974890811412) (lf 7181295691) (lf 7181295691)) (node (lf 61030076604459) (lf 7969732107153134878732) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288473613) (lf 837769595577647158) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 1080963973644058678) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573325) (lf 1130514568285077542) (lf 123709085573325) (lf 123709085573325)) (node (lf 1085498367919587536) (lf 8560145016600784257046) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2214764553) (lf 94568469331996) (lf 2214764553) (lf 2214764553)) (node (lf 1499191) (lf 15704342628) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 7453115184498247565320) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986864191) (lf 7969759141945038684196) (lf 7986864191) (lf 7986864191))) (node (node (lf 6644129827) (lf 954855486690852904) (lf 6644129827) (lf 6644129827)) (node (lf 1597507) (lf 8855491120846208843872) (lf 1597507) (lf 1597507)) (node (lf 53332689952801) (lf 7231979435594699227144) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522869) (lf 8781695118660283990078) (lf 3522869) (lf 3522869)))) (node (node (node (lf 352267) (lf 3449251) (lf 352267) (lf 352267)) (node (lf 1044931881915941000) (lf 9150539922645040398388) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1495239061920104516) (lf 1130512368188047382) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 9224444023324234498218) (lf 7305604288900155785236) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1543675923) (lf 12483387450) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 136351925076026) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 1130534359763107882) (lf 14430150867) (lf 14430150867)) (node (lf 2023651) (lf 8560262110191096102934) (lf 2023651) (lf 2023651))) (node (node (lf 102815008792731) (lf 8264979100320919928860) (lf 102815008792731) (lf 102815008792731)) (node (lf 1107986125593821334) (lf 1008918473428697164) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 729173) (lf 7010438362724686807048) (lf 729173) (lf 729173)) (node (lf 3482023) (lf 7231979452087373643814) (lf 3482023) (lf 3482023))) (node (node (lf 55528357404677) (lf 98967589650476) (lf 55528357404677) (lf 55528357404677)) (node (lf 6778626117) (lf 16845283360) (lf 6778626117) (lf 6778626117)) (node (lf 7181492323) (lf 8560181037701221892104) (lf 7181492323) (lf 7181492323)) (node (lf 3408201) (lf 8560262136579375169606) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 286731) (lf 3440973) (lf 8781623070961850581072) (lf 286731)) (node (lf 99517413499043) (lf 8264961094718503436332) (lf 99517413499043) (lf 99517413499043)) (node (lf 116561924366530) (lf 138001997799494) (lf 116561924366530) (lf 116561924366530)) (node (lf 57731139018789) (lf 8191291192222633558024) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1663115) (lf 3375485) (lf 1663115) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 1008905279289163828) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 1130531059885998102) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726093) (lf 882786895388737556) (lf 15906726093) (lf 15906726093))) (node (node (lf 10403094675) (lf 1053944576715079738) (lf 10403094675) (lf 10403094675)) (node (lf 91882494582086001678942224) (lf 8265096210403906191418) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 963886882651390098) (lf 1130517867491098672) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2056371) (lf 855768595756744730) (lf 2056371) (lf 2056371))) (node (node (lf 837755303000948874) (lf 116558702215196) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 450601) (lf 1080976068271964236) (lf 450601) (lf 450601)) (node (lf 991321) (lf 7969669054559328321544) (lf 991321) (lf 991321)) (node (lf 3244301) (lf 7305793449980110340134) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3440987) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 918828888695078956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973270597) (lf 1130517864806744072) (lf 5973270597) (lf 5973270597)) (node (lf 62129454243941) (lf 7231790286609372577804) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7527046286980976582794) (lf 810740300963545128) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 33538393350187) (lf 837769593094619190) (lf 33538393350187) (lf 33538393350187)) (node (lf 5436465223) (lf 137999715434528) (lf 5436465223) (lf 5436465223)) (node (lf 7449927727) (lf 909809593067241494) (lf 7449927727) (lf 7449927727))) (node (node (lf 117108525670533) (lf 16643981319) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466419) (lf 9150666026733141884986) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 1130522266879852612) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147447) (lf 1071953475719790624) (lf 8121147447) (lf 8121147447))) (node (node (lf 120956816359564) (lf 774711501729923112) (lf 120956816359564) (lf 120956816359564)) (node (lf 11584825526706189451290) (lf 9150593983432754987092) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 190221820444698) (lf 1044909887320227848) (lf 190221820444698) (lf 190221820444698)) (node (lf 3178785) (lf 8560262121186212380714) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074117765) (lf 3408231) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128487) (lf 1053936877919060012) (lf 57727649128487) (lf 57727649128487)) (node (lf 5973352457) (lf 1130511268005314572) (lf 5973352457) (lf 5973352457)) (node (lf 66528037642281) (lf 6272586616372495335436) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1695883) (lf 1053936880133685292) (lf 1695883) (lf 1695883)) (node (lf 792728653582860428) (lf 9150503894947532996662) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 1130507971080994852) (lf 14966972615) (lf 14966972615)) (node (lf 1657386792662138928) (lf 8560036930209727168534) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 963870386419851398) (lf 9060532324) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3557187621) (lf 14362116182) (lf 3557187621) (lf 3557187621)) (node (lf 135804250415255) (lf 1130531063778312272) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905708437736) (lf 1071965570347876384) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14966579351) (lf 123156577386536) (lf 14966579351) (lf 14966579351)) (node (lf 4228341815) (lf 1117010363385954390) (lf 4228341815) (lf 4228341815)) (node (lf 123710025162959) (lf 8560036922513145774088) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260715) (lf 8781532989073698357310) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2751602697) (lf 3457393) (lf 2751602697) (lf 2751602697)) (node (lf 97318121824393) (lf 123157382692916) (lf 97318121824393) (lf 97318121824393)) (node (lf 129206509461699) (lf 1130517865612050452) (lf 129206509461699) (lf 129206509461699)) (node (lf 1630361895557480490) (lf 8781505939988143390732) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 3288604689) (lf 918834388602028086) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 8855491097756464660534) (lf 11879702699) (lf 11879702699)) (node (lf 132505178579089) (lf 1130534359494672422) (lf 132505178579089) (lf 132505178579089)) (node (lf 974965) (lf 7969876227838769135638) (lf 974965) (lf 974965))) (node (node (lf 270345) (lf 98966515908636) (lf 270345) (lf 270345)) (node (lf 34638307680295) (lf 16643981414) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973401685) (lf 6124985639985762959368) (lf 5973401685) (lf 5973401685)) (node (lf 210014640521278) (lf 7969849213937586257956) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 11476983971) (lf 1008898682353614888) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 136347495743588) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212121) (lf 8781505937789120135176) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522875) (lf 7969930296323065118788) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1106053) (lf 3375445) (lf 8781650096957661364312) (lf 1106053)) (node (lf 99517413499013) (lf 9150422824656682041388) (lf 99517413499013) (lf 99517413499013)) (node (lf 954875284410613892) (lf 1130484879457419272) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13134604253569890156580) (lf 8781623031379431981064) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 80999653353768227677749252) (lf 3473789) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204227498147) (lf 9150593965840568942644) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724033677) (lf 1130494776270176282) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906480301) (lf 7969759133148945661972) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013723795) (lf 14227767307) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849709) (lf 1008908577824047162) (lf 132503030849709) (lf 132503030849709)) (node (lf 12544308436063486623764) (lf 1130534360165761072) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9224480056518695862450) (lf 7231979445490303877146) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143888236557) (lf 10469818396) (lf 18143888236557) (lf 18143888236557)) (node (lf 991273) (lf 1117004865827815500) (lf 991273) (lf 991273)) (node (lf 136904298930389) (lf 693629111553441800) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244303) (lf 8560199068592405823526) (lf 3244303) (lf 3244303)))) (node (node (node (lf 872488965) (lf 3375457) (lf 872488965) (lf 872488965)) (node (lf 6715398561535624495238) (lf 954857685714108460) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047094343) (lf 1130534357481406472) (lf 7047094343) (lf 7047094343)) (node (lf 66528037642343) (lf 7969660049559096819724) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 385041) (lf 11275427880) (lf 385041) (lf 385041)) (node (lf 33538393350181) (lf 117659958689846) (lf 33538393350181) (lf 33538393350181)) (node (lf 6375989323) (lf 138001460477984) (lf 6375989323) (lf 6375989323)) (node (lf 131957436268750) (lf 1044917583901622294) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 954848892909928580) (lf 1117004867103031372) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3959840803) (lf 13691027532) (lf 3959840803) (lf 3959840803)) (node (lf 52232641372183) (lf 1130514570432561222) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 972881979022753824) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228128799) (lf 8264952085320225423400) (lf 4228128799) (lf 4228128799)) (node (lf 1126004372998078634) (lf 1117009263874310228) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101304989) (lf 7231862342004387381256) (lf 15101304989) (lf 15101304989)) (node (lf 3227941) (lf 7674728336952530599984) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221798021) (lf 3391851) (lf 13221798021) (lf 13221798021)) (node (lf 3288670245) (lf 9150638997438796218412) (lf 3288670245) (lf 3288670245)) (node (lf 12101532535097922191368) (lf 1130525561656688652) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 16644964585) (lf 7674539165976971395084) (lf 16644964585) (lf 16644964585))) (node (node (lf 1433759) (lf 12080701492) (lf 1433759) (lf 1433759)) (node (lf 1062946280693858444) (lf 9150539923744552026166) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1712209) (lf 1130525563267301412) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 7010555464011580047382) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 188437) (lf 136348770959462) (lf 188437) (lf 188437)) (node (lf 33538661720085) (lf 136353804124246) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804653068439) (lf 1130531064717836382) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056427) (lf 1044953867785797664) (lf 2056427) (lf 2056427))) (node (node (lf 6509830173) (lf 131952670539816) (lf 6509830173) (lf 6509830173)) (node (lf 105015911309487) (lf 123152148234336) (lf 105015911309487) (lf 105015911309487)) (node (lf 123160269340830) (lf 8560054936911655288840) (lf 123160269340830) (lf 123160269340830)) (node (lf 3522861) (lf 8560199081786545356862) (lf 3522861) (lf 3522861)))) (node (node (node (lf 79174032212100) (lf 3391859) (lf 79174032212100) (lf 79174032212100)) (node (lf 128104984289445) (lf 131953475846196) (lf 128104984289445) (lf 128104984289445)) (node (lf 1053954476615417994) (lf 137998775877654) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307900334251) (lf 675621310113693716) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 11879456909) (lf 1008906381149601846) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 116560715481146) (lf 11745452199) (lf 11745452199)) (node (lf 1080978823360118928) (lf 1130511270018580522) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 811091) (lf 8191246163922941165590) (lf 811091) (lf 811091))) (node (node (lf 1269787) (lf 7527091322972686172188) (lf 1269787) (lf 1269787)) (node (lf 100617327796375) (lf 8265096220299510841420) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901719) (lf 7674512142180183867400) (lf 8120901719) (lf 8120901719)) (node (lf 3219847) (lf 8781623046772594769956) (lf 3219847) (lf 3219847))) (node (node (lf 15235113123) (lf 1116985074618499112) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 1080992560946430054) (lf 14161600707) (lf 14161600707)) (node (lf 123709958095064) (lf 7969876220142187741192) (lf 123709958095064) (lf 123709958095064)) (node (lf 3350935) (lf 8560262135479863541828) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 1597573) (lf 1597573)) (node (lf 810742502000967812) (lf 123156845821996) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217821735768159698950) (lf 1130493675550572552) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273252903) (lf 5534689831825006821388) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112710479126669) (lf 3383707) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167022243) (lf 1080962874132447284) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707854109071898132676) (lf 1130511268944838682) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211051) (lf 693636808134836246) (lf 7584211051) (lf 7584211051))) (node (node (lf 1220629) (lf 15033491552) (lf 1220629) (lf 1220629)) (node (lf 132503030833297) (lf 1053944574500438074) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307530389) (lf 1130517868430622782) (lf 119311307530389) (lf 119311307530389)) (node (lf 958517) (lf 1071946878649925664) (lf 958517) (lf 958517))) (node (node (lf 10478020867438799912972) (lf 8633995046589074866204) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 34638710399003) (lf 963886875335639124) (lf 34638710399003) (lf 34638710399003)) (node (lf 136354476007638) (lf 765686706262507528) (lf 136354476007638) (lf 136354476007638)) (node (lf 3277079) (lf 8560289140584953397286) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 819750800901554310) (lf 1008900881242652716) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7047012361) (lf 1130488178260787212) (lf 7047012361) (lf 7047012361)) (node (lf 7047274537) (lf 6051207673089068548108) (lf 7047274537) (lf 7047274537))) (node (node (lf 81605370723245044590002182) (lf 92368305684520) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 128655075131446) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 138002668584992) (lf 7449862223) (lf 7449862223)) (node (lf 131957436039342) (lf 6493992586751244533782) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 5838659603) (lf 1117009265149542484) (lf 5838659603) (lf 5838659603)) (node (lf 12148170915) (lf 117661971955796) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215052822) (lf 1130531063107223622) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130743) (lf 891820483057057824) (lf 16712130743) (lf 16712130743))) (node (node (lf 6375596059) (lf 7896026211044618059816) (lf 6375596059) (lf 6375596059)) (node (lf 9224227823600260169882) (lf 8855491114249139077204) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 6272640657369000624136) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 8781623053369664536624) (lf 3260711) (lf 3260711)))) (node (node (node (lf 581639) (lf 3211631) (lf 581639) (lf 581639)) (node (lf 7046766629) (lf 8264961099116549947444) (lf 7046766629) (lf 7046766629)) (node (lf 5302231115) (lf 137998641659924) (lf 5302231115) (lf 5302231115)) (node (lf 136355549880488) (lf 882782497342226444) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 1187857) (lf 963869285364187188) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 8855446061760190873654) (lf 4228259887) (lf 4228259887)) (node (lf 7584096337) (lf 1130507971215212582) (lf 7584096337) (lf 7584096337)) (node (lf 132507057856689) (lf 7674701301061115166742) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 188425) (lf 92369446043676) (lf 188425) (lf 188425)) (node (lf 134152566751380) (lf 131956428636256) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076798002144061571222) (lf 5682227753418909384712) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056413) (lf 1071984262045827104) (lf 2056413) (lf 2056413))) (node (node (lf 2885984291) (lf 918826689671823400) (lf 2885984291) (lf 2885984291)) (node (lf 105015844126878) (lf 1053965465221382240) (lf 105015844126878) (lf 105015844126878)) (node (lf 1843297) (lf 7674638242969750470664) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 8781587032269226901566) (lf 3309873) (lf 3309873)))) (node (node (node (lf 92368641532036) (lf 3375481) (lf 92368641532036) (lf 92368641532036)) (node (lf 1044931881915957412) (lf 9150503893848021368884) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 44535388921869) (lf 1130500273559961622) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411765419) (lf 6051225691885624573972) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14027202705) (lf 1080963975187660854) (lf 14027202705) (lf 14027202705)) (node (lf 16040452263) (lf 12483084346) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 1130522265135022122) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 8191291199919214952470) (lf 2056437) (lf 2056437))) (node (node (lf 3959676955) (lf 9150404801462079504412) (lf 3959676955) (lf 3959676955)) (node (lf 855784546461073558) (lf 9150539935839179931724) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526963769429) (lf 6124994647185017716744) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293443) (lf 7969786164642314584102) (lf 3293443) (lf 3293443))) (node (node (lf 55528357437477) (lf 8855491090059883266088) (lf 55528357437477) (lf 55528357437477)) (node (lf 8338874188302428700867) (lf 137997837049864) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 7674737322161552801800) (lf 1859683) (lf 1859683)) (node (lf 3227975) (lf 8191291226307494019142) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204363) (lf 3473751) (lf 1204363) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 131952938975276) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117661100425350) (lf 1130507969201946632) (lf 117661100425350) (lf 117661100425350)) (node (lf 108203214782563847118798918) (lf 6124985642184786214924) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112711552966797) (lf 3506559) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633913990596238000266) (lf 102266795671606) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854107422429315212) (lf 1130522264061280282) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960551) (lf 792716001010778134) (lf 7449960551) (lf 7449960551))) (node (node (lf 99516339626131) (lf 835595) (lf 99516339626131) (lf 99516339626131)) (node (lf 8855234388183685070992) (lf 1080966172667330618) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119311307415701) (lf 1130534361105285182) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 1071950177184858144) (lf 2023543) (lf 2023543))) (node (node (lf 86321998758028) (lf 1080949679992913948) (lf 86321998758028) (lf 86321998758028)) (node (lf 34638576050203) (lf 1008922871475208276) (lf 34638576050203) (lf 34638576050203)) (node (lf 6375956507) (lf 891787497707929608) (lf 6375956507) (lf 6375956507)) (node (lf 3277083) (lf 7453340383171314171946) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000343173) (lf 3457381) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 9150593961442522431532) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047159877) (lf 1130494775330652172) (lf 7047159877) (lf 7047159877)) (node (lf 8121032805) (lf 7453160222693544607756) (lf 8121032805) (lf 8121032805))) (node (node (lf 1433745) (lf 1080956277062172683) (lf 1433745) (lf 1433745)) (node (lf 130303739125925) (lf 7896125297933001785398) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040730831) (lf 138004682096672) (lf 16040730831) (lf 16040730831)) (node (lf 62129856913457) (lf 7231871356900223533078) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118209782210711) (lf 1117010364392734806) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282388627) (lf 128657088397396) (lf 12282388627) (lf 12282388627)) (node (lf 135804653084887) (lf 1130525565817438282) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147497) (lf 1071964470836232224) (lf 8121147497) (lf 8121147497))) (node (node (lf 10671579287) (lf 8633913988392851816488) (lf 10671579287) (lf 10671579287)) (node (lf 4094074925) (lf 1008923971121053782) (lf 4094074925) (lf 4094074925)) (node (lf 6510338079) (lf 7453232278088559411208) (lf 6510338079) (lf 6510338079)) (node (lf 3522857) (lf 7674728344649111994430) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1630343) (lf 3342703) (lf 1630343) (lf 1630343)) (node (lf 89464347790445215167578120) (lf 102266661453876) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 7181262915) (lf 1130500273425743892) (lf 7181262915) (lf 7181262915)) (node (lf 58830516477995) (lf 7969759128750899150860) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 5435957261) (lf 12214255623) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 1116992771199893558) (lf 7449468971) (lf 7449468971)) (node (lf 132505178595533) (lf 1130517866820010022) (lf 132505178595533) (lf 132505178595533)) (node (lf 1085498367919587504) (lf 8781505945485701529622) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 270357) (lf 7822194192156302082076) (lf 270357) (lf 270357)) (node (lf 3691405335) (lf 16107044964) (lf 3691405335) (lf 3691405335)) (node (lf 1777753) (lf 7674476113383164837896) (lf 1777753) (lf 1777753)) (node (lf 7986733119) (lf 7231916400593078714404) (lf 7986733119) (lf 7986733119))) (node (node (lf 11208532131) (lf 9150539916047970631720) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 9150639026026098540640) (lf 4765294659) (lf 4765294659)) (node (lf 53332287299617) (lf 7305766411889671651336) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178809) (lf 7674737355146901635140) (lf 3178809) (lf 3178809)))) (node (node (node (lf 614411) (lf 3473785) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 8265105214304626065460) (lf 1400875) (lf 1400875)) (node (lf 1495237412451287052) (lf 1130514567211335702) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 9224444023324234301610) (lf 7674539170375017906196) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1812111379) (lf 918836583665713159) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672361) (lf 7822338323837052616762) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916739) (lf 1130507971886301232) (lf 14295916739) (lf 14295916739)) (node (lf 2023635) (lf 8560289131788860375062) (lf 2023635) (lf 2023635))) (node (node (lf 102814874558611) (lf 8633913981795782049820) (lf 102814874558611) (lf 102814874558611)) (node (lf 1107989974220062870) (lf 8634085144969901506636) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901717) (lf 7231799291609604079624) (lf 8120901717) (lf 8120901717)) (node (lf 3514795) (lf 7305766428382346068006) (lf 3514795) (lf 3514795))) (node (node (lf 88253503491431971867082756) (lf 7822230229749414133804) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6778691653) (lf 137999716098084) (lf 6778691653) (lf 6778691653)) (node (lf 15772442819) (lf 8781541966586139164680) (lf 15772442819) (lf 15772442819)) (node (lf 3457353) (lf 8560289158177139441734) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 286739) (lf 3457357) (lf 8781650092559614853200) (lf 286739)) (node (lf 99517413531813) (lf 9150404810258172526636) (lf 99517413531813) (lf 99517413531813)) (node (lf 954875284410613892) (lf 138002266234954) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13134604255219359170628) (lf 8560226073697495678984) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 90068884532267570048622602) (lf 1008905279423381556) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713566560397) (lf 1130534358420930582) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726061) (lf 891794094777696276) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013707411) (lf 13691314252) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 954865382295502906) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1744981) (lf 1130522265537675312) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 882790193923620890) (lf 1859795) (lf 1859795))) (node (node (lf 837756402512576650) (lf 117658213859356) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 991287) (lf 1117004865827799116) (lf 991287) (lf 991287)) (node (lf 123709622509781) (lf 8191029983444245594120) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293453) (lf 7674728331454972461094) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597603) (lf 3473755) (lf 1597603) (lf 1597603)) (node (lf 96218610196643) (lf 9150503889449974857772) (lf 96218610196643) (lf 96218610196643)) (node (lf 7047012421) (lf 1130522262853320712) (lf 7047012421) (lf 7047012421)) (node (lf 66527500755045) (lf 7305577262904345001996) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7527046286980775231620) (lf 810740301231980584) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055131661) (lf 8633913996089433210934) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 137999849668640) (lf 6376005711) (lf 6376005711)) (node (lf 110620845065368920025317422) (lf 936831191234117654) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117110136348821) (lf 16644104312) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691421747) (lf 116561923440716) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834291348) (lf 1130525565414785092) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974951) (lf 882809985133166624) (lf 974951) (lf 974951))) (node (node (lf 1302559) (lf 8633850937998068514856) (lf 1302559) (lf 1302559)) (node (lf 105015911276715) (lf 116555078467668) (lf 105015911276715) (lf 105015911276715)) (node (lf 190221015138330) (lf 1071931485487104008) (lf 190221015138330) (lf 190221015138330)) (node (lf 3277089) (lf 7231979457584931782704) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221601413) (lf 3424615) (lf 13221601413) (lf 13221601413)) (node (lf 2751782921) (lf 1080958476085936172) (lf 2751782921) (lf 2751782921)) (node (lf 7047094281) (lf 1130512367516958732) (lf 7047094281) (lf 7047094281)) (node (lf 7584161833) (lf 7010456379322219577356) (lf 7584161833) (lf 7584161833))) (node (node (lf 1302663) (lf 1116987274648551468) (lf 1302663) (lf 1302663)) (node (lf 1062946280693907620) (lf 8265096208204882935862) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714439) (lf 1130511269615927332) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792259289136) (lf 6494019608349008805910) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 7896026205551422750854) (lf 131950455947364) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3557187605) (lf 14362132566) (lf 3557187605) (lf 3557187605)) (node (lf 122609976631495) (lf 1130534362313244752) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905708437720) (lf 999913472794427424) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14966841503) (lf 11275108392) (lf 14966841503) (lf 14966841503)) (node (lf 4228341807) (lf 8855491115348650704982) (lf 4228341807) (lf 4228341807)) (node (lf 123710025162911) (lf 8781397851398063046664) (lf 123710025162911) (lf 123710025162911)) (node (lf 3309867) (lf 7674737351848366751806) (lf 3309867) (lf 3309867)))) (node (node (node (lf 335881) (lf 3482023) (lf 335881) (lf 335881)) (node (lf 128104984289447) (lf 12080414772) (lf 128104984289447) (lf 128104984289447)) (node (lf 927853687049044106) (lf 1130525562193559572) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407546245347) (lf 7969903243938975268876) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 5436088337) (lf 918834388870463542) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 9150639002936354357302) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353681) (lf 1130500274902138922) (lf 132506252353681) (lf 132506252353681)) (node (lf 974947) (lf 8560172038198548529174) (lf 974947) (lf 974947))) (node (node (lf 5972959241) (lf 810733701544968220) (lf 5972959241) (lf 5972959241)) (node (lf 34638307581975) (lf 131957099724906) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288983) (lf 7010429355525432049672) (lf 6510288983) (lf 6510288983)) (node (lf 210014103650366) (lf 8781505953182282924068) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 12013854883) (lf 92365822656552) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 1080992560946430052) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179345) (lf 7305793433487435923464) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244351) (lf 8191291225207982391364) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 8781695132953935151192) (lf 1138821)) (node (lf 810742502202319010) (lf 112161729380396) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 116561924366468) (lf 1130485978969063432) (lf 116561924366468) (lf 116561924366468)) (node (lf 13134604255219358924836) (lf 8560289124092278980616) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 81000833945388945089052676) (lf 3506557) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129205167038635) (lf 1053941275965554740) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510062301325) (lf 1130496975293464602) (lf 121510062301325) (lf 121510062301325)) (node (lf 1080994218401956012) (lf 7969786154746709934100) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 14161207443) (lf 14362402902) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849705) (lf 8634085135074296856634) (lf 132503030849705) (lf 132503030849705)) (node (lf 102762974708232082422267924) (lf 1130511271360757822) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 991349) (lf 8191327230915257237530) (lf 991349) (lf 991349))) (node (node (lf 15944730714125) (lf 128653330300956) (lf 15944730714125) (lf 15944730714125)) (node (lf 1405189058061565992) (lf 9150639015030982262860) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 123159866687700) (lf 7969687068957837836296) (lf 123159866687700) (lf 123159866687700)) (node (lf 3260687) (lf 8191291208715307974694) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 1409359877) (lf 1409359877)) (node (lf 783718705347707014) (lf 8855392013067104190508) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5436399625) (lf 1103463281961631756) (lf 5436399625) (lf 5436399625)) (node (lf 7584161895) (lf 8191020978444014092300) (lf 7584161895) (lf 7584161895))) (node (node (lf 385055) (lf 954855489039663144) (lf 385055) (lf 385055)) (node (lf 26941055082509) (lf 123157516910646) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 138001863180320) (lf 7449731147) (lf 7449731147)) (node (lf 131957436268718) (lf 1071939182068498454) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 954862087049461892) (lf 1008922873824018516) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 92484965266054652776169490) (lf 128656551526476) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 103367511432038939215151174) (lf 1130517868967493702) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798647) (lf 999903577189629984) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375612447) (lf 810740298614734888) (lf 6375612447) (lf 6375612447)) (node (lf 1126004372998078618) (lf 1053958868151615572) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832804045) (lf 7305649318299359805448) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 7674737344151785357360) (lf 3162407) (lf 3162407)))) (node (node (node (lf 73735) (lf 3441003) (lf 73735) (lf 73735)) (node (lf 26940786647049) (lf 9150666019036560490540) (lf 26940786647049) (lf 26940786647049)) (node (lf 12101532535098593296392) (lf 1130534357749841932) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 136355549880488) (lf 738667307118886924) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 1695903) (lf 12080021515) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 8634040096878999814198) (lf 1433647) (lf 1433647)) (node (lf 6510223437) (lf 1130534359360454692) (lf 6510223437) (lf 6510223437)) (node (lf 132507192074417) (lf 7969786155846221561878) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214780937) (lf 1117021359509012586) (lf 2214780937) (lf 2214780937)) (node (lf 93091568025196665124454420) (lf 15033204832) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804116066455) (lf 1130534363252768862) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056379) (lf 1071975465952673824) (lf 2056379) (lf 2056379))) (node (node (lf 10625756950164884652048) (lf 136350717116456) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 105015911309471) (lf 1053965465221365856) (lf 105015911309471) (lf 105015911309471)) (node (lf 123160269275294) (lf 8781415865796572561416) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178801) (lf 7969930293024530235454) (lf 3178801) (lf 3178801)))) (node (node (node (lf 756683911430455428) (lf 3424627) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128104447385737) (lf 136351522422836) (lf 128104447385737) (lf 128104447385737)) (node (lf 1053955576127045770) (lf 1130493676490096662) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 130307900137643) (lf 7010438369321756573716) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14026940557) (lf 100064618643510) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 117660227125306) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069898670224) (lf 1130512369530224682) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 679987) (lf 8560181045397803286550) (lf 679987) (lf 679987))) (node (node (lf 2080612379) (lf 819740900799725596) (lf 2080612379) (lf 2080612379)) (node (lf 105015642742935) (lf 954875277900152908) (lf 105015642742935) (lf 105015642742935)) (node (lf 729175) (lf 7969660047360073564168) (lf 729175) (lf 729175)) (node (lf 3227907) (lf 8781650068370359042084) (lf 3227907) (lf 3227907))) (node (node (lf 8338730055520019054755) (lf 1053934678895804456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 1117021358502264934) (lf 15235342531) (lf 15235342531)) (node (lf 123709958095056) (lf 8191237149027105013768) (lf 123709958095056) (lf 123709958095056)) (node (lf 3547567) (lf 8781650085962545086532) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 810742502202318980) (lf 11543543852) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 118211393151171) (lf 1130494775062216712) (lf 118211393151171) (lf 118211393151171)) (node (lf 65428391780423) (lf 5682263784414951669772) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 112711552868493) (lf 3408255) (lf 112711552868493) (lf 112711552868493)) (node (lf 6862972516324592599178) (lf 1116991671688282164) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8117504253868195217548) (lf 1130512368456482842) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856929871) (lf 7010456384819777716246) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 3557007381) (lf 1106020) (lf 3557007381) (lf 3557007381)) (node (lf 132503030800529) (lf 1080966172667314234) (lf 132503030800529) (lf 132503030800529)) (node (lf 117112149942421) (lf 1130522266477199422) (lf 117112149942421) (lf 117112149942421)) (node (lf 2040053) (lf 765703198936973344) (lf 2040053) (lf 2040053))) (node (node (lf 86322065875085) (lf 9150503880653881835548) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064422427) (lf 8634040113371674230868) (lf 33539064422427) (lf 33539064422427)) (node (lf 136354476007636) (lf 792708304429383688) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293463) (lf 8781695105466144456742) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483200005) (lf 3375461) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 1008900881376870444) (lf 1384489) (lf 1384489)) (node (lf 5973352517) (lf 76973665943564) (lf 5973352517) (lf 5973352517)) (node (lf 66528037642341) (lf 6272568601973985820684) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187979) (lf 92368037265448) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 131953610063926) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 138003205521440) (lf 14027448523) (lf 14027448523)) (node (lf 131407344681134) (lf 7010501420816051503126) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 5838921751) (lf 1008923973335646294) (lf 5838921751) (lf 5838921751)) (node (lf 12148170899) (lf 123159530176596) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 1130534361642156102) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 909834881834975264) (lf 16577650871) (lf 16577650871))) (node (node (lf 4228112407) (lf 819747498003709992) (lf 4228112407) (lf 4228112407)) (node (lf 4094124085) (lf 9150639019429028773972) (lf 4094124085) (lf 4094124085)) (node (lf 6510338135) (lf 6494001586253917896712) (lf 6510338135) (lf 6510338135)) (node (lf 3309863) (lf 8781695110963702595632) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122439) (lf 3244399) (lf 1122439) (lf 1122439)) (node (lf 3288670217) (lf 8633895980591412068404) (lf 3288670217) (lf 3288670217)) (node (lf 5167996995) (lf 1130493676355878932) (lf 5167996995) (lf 5167996995)) (node (lf 1925227) (lf 891789696731185164) (lf 1925227) (lf 1925227))) (node (node (lf 1140957193) (lf 98965375451188) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 100062404050998) (lf 7449485359) (lf 7449485359)) (node (lf 6510223377) (lf 1130511269750145062) (lf 6510223377) (lf 6510223377)) (node (lf 132507057660081) (lf 7969849206241004863510) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5972877321) (lf 6641602571436743295004) (lf 5972877321) (lf 5972877321)) (node (lf 1098977826827436180) (lf 136354475212896) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076770979996205891734) (lf 630578716770140168) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1941725) (lf 6494001601647080685604) (lf 1941725) (lf 1941725))) (node (node (lf 2886000675) (lf 9150503887250951602216) (lf 2886000675) (lf 2886000675)) (node (lf 105015575691422) (lf 1080987063388258400) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332690018385) (lf 7969786148149640167432) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309875) (lf 8191327250706466537534) (lf 3309875) (lf 3309875)))) (node (node (node (lf 106507) (lf 3408249) (lf 106507) (lf 106507)) (node (lf 1044928033423917192) (lf 8265096207105371308084) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 42336231399437) (lf 1130507970141470742) (lf 42336231399437) (lf 42336231399437)) (node (lf 129207851638955) (lf 7010456383720266088468) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 936845489248239752) (lf 12482723847) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16040583343) (lf 128655343566906) (lf 16040583343) (lf 16040583343)) (node (lf 696403) (lf 1130525563669954602) (lf 696403) (lf 696403)) (node (lf 2007219) (lf 8560226081394077073430) (lf 2007219) (lf 2007219))) (node (node (lf 3959644179) (lf 102265050841116) (lf 3959644179) (lf 3959644179)) (node (lf 1107989974220161190) (lf 8265105227498765598796) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510288981) (lf 6272568599774962565128) (lf 6510288981) (lf 6510288981)) (node (lf 3318163) (lf 8191147093527231856678) (lf 3318163) (lf 3318163))) (node (node (lf 55528894308389) (lf 9150638995239772962856) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 137998105485324) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 7969885227341442498568) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 8560226107782356140102) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335435) (lf 3490135) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 136350985551916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117661570228358) (lf 1130511267736879112) (lf 117661570228358) (lf 117661570228358)) (node (lf 108203214782563847118798886) (lf 6272559594774731063308) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 6346382602072256233604) (lf 102263909990407) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633913991695749628042) (lf 7527109351664846848054) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8707854109071898083468) (lf 1130525562596212762) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 61030076833871) (lf 855766396733489174) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 117108525670547) (lf 15704342535) (lf 117108525670547) (lf 117108525670547)) (node (lf 1080961229026328720) (lf 1116994970223165498) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9003002018649834406084) (lf 1130512371275055172) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 991351) (lf 855780690384781344) (lf 991351) (lf 991351))) (node (node (lf 120956816408724) (lf 9150638988642703196188) (lf 120956816408724) (lf 120956816408724)) (node (lf 11584834534455804051498) (lf 1008922871609426004) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 5570650139) (lf 936823494652723208) (lf 5570650139) (lf 5570650139)) (node (lf 3293467) (lf 7969849217236121141290) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11074084997) (lf 3506533) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241189) (lf 94564845912108) (lf 57727112241189) (lf 57727112241189)) (node (lf 5973254153) (lf 1130496974353940492) (lf 5973254153) (lf 5973254153)) (node (lf 66527500738601) (lf 7674521151578461880332) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1695889) (lf 11543085063) (lf 1695889) (lf 1695889)) (node (lf 97318390243469) (lf 918834386253217846) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 1130494776941264932) (lf 13893198023) (lf 13893198023)) (node (lf 62129856716849) (lf 7305658333195195957270) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 819742003734659206) (lf 123154362826848) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12550824099) (lf 131955623329876) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 1130531063375659082) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121032793) (lf 936857579513495584) (lf 8121032793) (lf 8121032793))) (node (node (lf 12819095707) (lf 112161460944936) (lf 12819095707) (lf 12819095707)) (node (lf 4094074909) (lf 8634085150467459645526) (lf 4094074909) (lf 4094074909)) (node (lf 778327) (lf 7674593206973476683784) (lf 778327) (lf 778327)) (node (lf 3162411) (lf 7969876249829001691198) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3375473) (lf 1122313) (lf 1122313)) (node (lf 97318121824421) (lf 112162266251316) (lf 97318121824421) (lf 97318121824421)) (node (lf 99740291179273090748661770) (lf 1130507970007253012) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545429098570) (lf 7969786150348663422988) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 2214731785) (lf 12214919222) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 1053942375477198902) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353743) (lf 1130522264866586662) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085498367919390896) (lf 7305793441184017317910) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 172041) (lf 774704904660156444) (lf 172041) (lf 172041)) (node (lf 4228309031) (lf 16643981412) (lf 4228309031) (lf 4228309031)) (node (lf 53332287348821) (lf 5534689829625983565832) (lf 53332287348821) (lf 53332287348821)) (node (lf 7449862207) (lf 7674638258362913259556) (lf 7449862207) (lf 7449862207))) (node (node (lf 11476967587) (lf 8265105207707556298792) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 9150666047623862812768) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457315920) (lf 7674701293364533772296) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227961) (lf 7969885260326791331908) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1155211) (lf 3506553) (lf 1155211) (lf 1155211)) (node (lf 58827831877675) (lf 8634040095779488186420) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495239061920055308) (lf 1130517865746268182) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 9224435015574619766954) (lf 738671705165398036) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1812127763) (lf 1008908580441292858) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672337) (lf 918836585276473402) (lf 62125695672337) (lf 62125695672337)) (node (lf 14295916691) (lf 1130511270421233712) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 8781650060673777647638) (lf 2023603) (lf 2023603))) (node (node (lf 6862900449933387776138) (lf 8855274910680699322396) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9076653868811560468630) (lf 9150593979034708475980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967257) (lf 7305586267904576503816) (lf 8120967257) (lf 8120967257)) (node (lf 3383707) (lf 7969849215037097885734) (lf 3383707) (lf 3383707))) (node (node (lf 88255274378863047984037892) (lf 8264952087519248678956) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 137999850315814) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442787) (lf 7674755336560062316552) (lf 15772442787) (lf 15772442787)) (node (lf 3490121) (lf 8781650087062056714310) (lf 3490121) (lf 3490121)))))))
set_option maxRecDepth 524288 in
private def p40066 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a411b911f227545066378151194902a60e180a9195644fe0a88c748153085c179807f21ee45040ea81bf038e069c0678753058e0a8c8a1807f0e9a02a407280e9227e32d48838cb2a2870b7403d91430f9e1da43c487bf050a22fc35080b4a2870b741805141838631cc0a88ca88f3b21643ce513f85ba01ec257865b050a1f043b6878b016a0394644913d8b3a32e289dc24d04a6306a888c74f01760f5287ec74f04fe1a744dd49a78e9a269c34e89a4a1ef1d3c3a681e5053d085e3a783d12222085a01cc1d500f612342428d2b1a8200e41ef800a842f43f46678ce50476085c87b5129a0ea0c0287bd0f71a1a1d3c89481c322730f4c1e8512985d244b287bd0fd19ca44a403f90f705421d4c3a7874d05f60b1c177829f0046445c6518079227244dc0728cbca2731d3c177874d225201fc14f80192242128487280d3038e353a89bc2d3222b014c87750fda22a070c87e5115a22a32f289ac26100dd445689680c905e6339488a91351859445689682f319ca032488a912921ee0afc6868243057633ec0eb805301ca0b441509132a26b44a487b82bb19f6075c02982bf1a1a0394168804522420a840358237223244ce1ad9131860241d410e512f91021eba896c74f07a944ae02b806aa25343dc3a99129010644aa894d0f70ea644a4895c2cb21ee449c65e815d02ca31a46168049209944a687b912705d21d3c3a6829f0046009c88b8ca307aa033c0e3846f1a9e16746a051278ea61d3c3a682c9059a020c1779122a24b0b34891c1df053d44863a790d581764352887c74d20fa121c2428d371a56108c6a3510b91061e2a87bccbd21ee070c88750f7a1f233ec88c90fd06de339416c81d700a60d6c65e90f721c201ec0ae816902ca31a46a58c2d007a040c0a0853f1a9e4394890910b00d602d411b9105a20a1e42890c74f21a943ae05a90eb0f49442e65e90e101b2037c885511f807601ba88ec74f223702040c150e9a1d2063403f8c4ea2331d3c1e850e18e0a1be402c805b06f6438288bc1bf219944560ad814f18d2321c889c103027d444665e836f221f0544643510d912a21aa87cc74f0e9a020c87c510b989e30b4884c03b00d9441e242846aa0c302148305105843a440e3bb87b6a2030bcc1bd50ff912e2136444884ca1fb321c0a88cbca1f71edc05a87770f2143c63a790f0a1f30bbc14d4217a1ee32f2107c20f0026085a87bc1a70e9e06a40d58ca3190e43d604090f0a1e7075c10e50f18216061a877c30121db02d43e790eb91021e22874c189031606346348c4f21cf010c04f50e58e9a12c425690e39a6e41f46a050e18e9e031c06483d8a1bf02ec05e83d8a1bb0bcc86dc1dd0459436602b8070a1af1474097486580b60bcc0ee822e8ef71dec43250d5817a0f52811d0230e81434e0209040a1a303ac03750cf899a1252866c74f219702040c350c98e061be420d841d098a15521e9c7050df20dea1e8c3d3019a0f42863c74f0e9a0bdc35b80cf07a9422e2bf84d50c86422a3a3c7190b121d1a0f4c1e703d21c323bec77d10fd431638c8758a18707342f050c18e4218c43a0419382e6064a85fc71f0ec942f63a0870f0ef221da859c71b21651dfe3bf90bb910a1d4285cc4d5216f221c2ef50b58e5a104c29750b386620d52858c735214542be2f08887905e1de63bc88870ea142b68328028a157178438984f51062204428650a98e2e13ec2c481270a41429e2ef90a5901e222441750a38e2e1d1a437c86f0de11e863d0881190f62042850c80d10432254410509f8a5e42764068817912a205a84dc74f075e0ec419f82988fb321ec3ec50998046009430050958b66425284bc1ed05e20a6284ac0950341424e398856b026e14c2848c2ef052d423e1768298a11b1d843618893112a217a845c7412113177c278c87910f620c2274c4e9017e13c2843c7130ac213d428550858022009420341e183c2077c1d95083875e0ecc840c08303be0bbc14c45478a96151c089507f80ae09bc038455987d6156283ec085097e0fac237507b8e360d4a5c2cb8520f6189431b8b8ca0f72e443138b8a970b2e1c5c2862d170141e683c8e03085a37da83cd0711c0e10c46fa5077860a41d63d7907391021f3a1d9c74f076541c6221842b1bf541be02e841aa0db0ccc1a9506b818a032c01450698e22183c833c751107621ec445506583c2078c386441980ba12fc20c5063810a1d346149061898211ba82fc6db0dc60bac26480d2a0bb16ac24d505b8df61c1c2aa50598946136282bc05700d94156081812ca0a716ac24f50518d1a1d623a5c7170e95413e25d84eea09b015c078826b00dd412e02b826f00dd412617586b48ab3021425f84668aa7156437e8552a08f12ec27780bb0b9d4116611859d185140e604283e52071173625c805d07c6106a2e4c5cd019e1722821c4b909dd410602b80f300dd40fe02b84b9083540f602b903b81e601b281cc481096e119a81bc4b9083140d62d98758a06711642d08751104240c644a8884a05f0bc414d502d83ca0a5a815c8771073222441c50298d1a409e2d58758a04b11642d3502390ea408644a8892a03f26441dd8af8a03b0f0450e469989fa13fc01446978d2e1a6405a501b83ca0bb411a50198b6e13e42d050178ace133c80947418e1e1d0280ac4d109aa2dfa809c4130895) (ReplayFast.packedGroup 6 0x2fb2054c1cb22ce01ec0019183038644fc10b83d305ae08dc3a980a9191a075c87887af0f621da43b687cf0f820a1432d8c99220e1b7c64d80e90d7e4612054c75322ce09f405482c703e2072c03d80032306085c1e982d7046e214c36f839712be282c35f8cdd03ae43c43d8876d0f821a541424a0b80fe070c89f82d70e9e1d344ce8bed163a024c8c9809d0d42451423580d122fd257e03d874f1a72463c66d80e90d7e44dc0ba8b1c90a71d4c8b3827d01520b1c0f881cb00f6000c8c181c3227e085c1e982d7046e03bc883918f10a60e5c66d81d721e21ec43b687c1050a1a544ce919312bd0e5e3a7874d0cb62c6c5f68be1072e05cc35e906913360fec04e8b8890a71d4c13e82c705ae08dc35c86dd04de257c32d86a710a61da43e7830292bf336c61190f101c241da054c1cb22ce01ec00181c3227e0f4c11b82170ea61d3c3a68a0b148a02a432d86a10dbe441c66d8c9902ea44dc461c0e51965072e8b3807b0006460c0e1913f042e0f4c16b82370eaa1d4c3a79127034246848d182a701b6282c8cd80a912be034436f8173118632346448a37039644da8d1c07b187a30d461c90f101ca06a487d48c38e9e1d344618a0b148a02a44af865b09c205cc2358c98a3431d3425084a9096a12cc8c78c471a5e34cc042846b054e173c27080a98e9a291434a80a8a3370b5c3a7874d1416291434a917ea2cf000c8c181c3227e085c1e982d722ce46246778c19096603848cd8c3f005a10bc2148cf319da40e46788c3f191e451c3aa874d034232a40c6919f08b2266a8cfc1a9031a02d4047919d8f1222043c0519ba336459c0019189183233bc03f842f085233cc67680ef091a011c051519ba2ce000c8c48c1919de070c89f87550ea6449c163807f008a10bc219842919e633d467680ef091a103c050851d033d46263a7874d01060bbc14d9189224d459e02c874f0e9a459c04182ef05360a7c8938013232f03ac03651678006460c0e1913f042e0f4c16b82370ea63344647916701e6464c8cb899d0dba09bc1638cc103a6087c3d787690f9e466461f80db055e0c128ccc07f0076027a8cbc74d232a05cc34a899aa32b1d3c3a68695163526763a78b1d02e626728c9c05900da46463aa803b007a068a8b3c21719de12cc0e1913f228e000c8c1805907a60b5c11b87530e9e1b7c67980e90d7e2c748bf8423017a459c6765107896e441a8c7c4af096634b28c6c77123171e3405a518980fe1d3c3a682ef05360aec139518790e61fd28bfc1c3227e1d3c1ec835b06121f3c3b487890f5e02d4111917ea30b1d3c3a68bed163a09fc182518380a6015466c517f82ea32328bac4c10ba5452e0e8829ea1e3075c10f43d387a643c406a914b00b244248ba517b9a0245e630d83e1082945d660d80df1955441e03f874d220d452e63a914b07a643c406a8057221145ce13f8b1ca2731d3c89c516d87c214b420a50f187a601fc10b915d0006334c1708053046e43c40d381c3037e31d4648807922e543c61e9807f0006334c10b917922f6339c8bf80d121e245b48ba50f183ae0b8402982370e9a44fc64890f1043e186c680907d1a0645ac8c0c59d1a1143c68ae82e100a61ecc3b8878d21e202d28bfc00319a6085c1e9917b19ce075c03f917922ba0b8402982370e9e1d3438286f907b20d6c870911106f60874069913f0f6632443b8878d016a06d468484c509823404681861b0cb645f60ba8b1aa2f701fc3a7874d05de0a6c15d829f00260064888806d04e545e63a7874d00f201ec6488ce7219a0bbc8bbc023053d45d663a915d05c2014c11b9173816a1e343b887b306c6014c3a7874d043a43cc0e88ce722e30bbc14f516d80fe43c21e9c3d3223143c665581a9035632448788c74a2d7152c2e95167808201b21e9c00319a6449c87c8ce703ae310410b915d05c2014c11b835b043a1ecc3b8878d07a601dc0d3916687a7334c89390f919ce075c170823700a60d6c10e87b30ee21e34620807722ba0f4c8b3c0b501b232aa8aec74d095e12cc681907d1a010f4e1e9913f192206a4655513f810243c2001c74f05e6000c0d383d481531d34523869d1495000e10b916b22ba02a400148c38e9a231434e88c28007449c87c82f30e9e0f441ea836f038e06fc89f8755034208dc8b382a722da12d403d82a701b6000a8b7d07d1a6545ae054912721f245aa8aec0a9224e43e48ae916b8e9e32a41e8836f02a231ca8aec0a9224e0bcc02d87550e9e44fc1e883d506de02ec0df81a122ce0a9c8ae8c6d22d631aa8b6ccb9193e45ae0c6895aa2bb05340a88c5522be45728b4cc9720fa32628b3cc3902a230ca8b2c03f20950c1e18380b4a2c700fc03747d58faa12a461251618f061f4644187d0a2bf00f4035513f8e9e32ac1e8836f227d02a605482f3042e1d4c8a781c322b2098413186dd22be31d464286bd22b5457e0a8915d82aa304a8adc74d16ce1a745b1515983ba455e02d822ea2ab039487751538f264546439878ca29f0bcc89647d585ae451461280b50d7e0c1e3c883070eef1ddc3ea514d84ae30428a5c1551835000e16b874d060243bc3e7800300a201543b48c7318f61efc83e82852293196c63e514780f201ec647514581d2038461240a985e61d3c05483d4a28731d48a0c14d18b944ee400845e8153016c05d81c32282)) (q (ReplayFast.packedGroup 6 0xd4c8ff837704ce1d146509201151e2a4c3138a98a4031d340fc8b5aa3ff1d3455a51fd86be32328f7c3c5078647a689f87050df21d3462fc37915690e8e1dc83a323de317c8f48c1123f230d415582a7191609ac64851fb8546322a8fcc03b01d6415a62fcc93183a44fc63b91f9188647c462f8149195947e615582a7198a09ac67e51efa3de47d664991f5195947de0c381050296317a8fad13f23e7053c63b513f837a44fa8f8c0810e9e04140cb8184a3df47a48f551ed98d6053c64451eb82ca32228f4d1e50e9e479e0df83d4a3cb0bdc17480a8a3c706fc3a782fb01520bdc1ea51e186560f141d051dd829e052c62a477f8efe1f8a449c895112642fa4d3d1c7218e085c8ee89a6a3bf323c32d8c98a3bb0bec8638003238e4384120824d04ae32fc60b803f224201ba8edc03f21b147661208cdaa3af09046465045a08a30428eac0cf0d6d474e07f9152a3a3131c35b51cf8e9a1ada8e6c4bd01a5472e2178cf2a39313242e751c785f6431c05451c587c2002a8e1c14f1831470601e90d8a37f03ac8cc5117820a445a873c0bb0182439a8ded1bd237e30c40c58c34a37f06440c68c52a37b3154644818f187146ee62b814918dd46e63a686af0d6e1ae42508306a36f32cc0d58c7ca27744ec63581a918d946ae0d38ca9035206ac647913f18e5442e05a910b0f81185e8d58617187d41fe01f907e9297053c63d47718e9a33c483e8cee8ed3014c16b80b50f1a1dc43d987890ed21f3c4a590f0a26f020c177874f0e9a0a6c1509136a36b1d34235916108e200b404751b383ae186c11251b180a643cc111861b19dd46be43987b2a35b08e41218c14a3570abc1538cc0a3531d34611907d1841454e02880b522a604e28d3c0e90169469644a87e2a347184c30d8d34a3431d3430d916786c62b7a8b0c74d010a41f42358c47090a34ba8a8c0e501c2304a8a2c74d16c21a6c8ad513b835606c46444a458f82230e3e883048c2f0a8c61d43038e9a2b9434d8ade815302a400191388153000c3a7874d118602a217fccdb0c3634b2054c0a9038644fc10b8003228e291430b861905fe336c34e8302980b458404843d3a1da0c12181c00307a6301410b874d20fa33643088ce30d360c0a602c0e901b633748838c3c8607085c001874d20fa3364259918307a60b5c11b8303060a1f3c3b48c04a233441c36f43038e9a41f466c82a3054e32fc61e826f220e305c2178cdc85ff085c00181c3227e02a430b8619148a451c1e982d7046e1d340298613060641f41cb82ff1a7e34f415184b5036a332c1378c2301c202d43c687710f6643cc1ad91188607085c30d81d707a60b5c11b8d2d2276451414287bf0ed21f3c18183010d7e036c6979107188d451634e8216a277085c30d86131a6a0f4c16b823705460a9c6648c4704de441c697914509521afc34e81d700a646845ffc7690f9e0c225e3c35b21e518663a68c8d1932186c83e8c968c2f29140e1913f228e02a41e98003042e1d543a9874d0cb6185c64686130c36328464b8397193e18641518c8b04de304434d8bff0dbe16fc2dc8bc717b6150c2f54bff80b212e42e6841f192a150c21f8c9c8c33075c8a84617842e29140e180a907a6000c1e18619227e451c2ce8ce1072e336430b86112306338c5ff865b095e0b5c11b919b054a44ec602c7890f7e0a1414381d502ea32fc05a826f01c2305a30cc217148a070c89f914701520f4c1e186190c3616748b382a5233630141cb8c08a0631bc43a8903110d546863c487bf016a05d4144519b8eca46263a89031112546168108836a2ff34bc1cb8d42a2d7311c1cb8c4ca2cf075c32d915185ae08dc14287bf22771da43e7869b06054436378910d106d2e2683386089117222c3a84a45838644fc054821700061d346688c8f0c3633bc83e8397146e33c24a5c69b0611072e022809e8153070c89f80030e9a02a483e81cb1296323c67881c3072e28de2ce8cf69417464c8cc494b8e9e1d34461c08305de0a6c8c4912700b21db601d91968397070c0548397227e085c1e982d7046e000c0e582ff0cb6230c646876d19c1230e03d805303ae43c414287b110af220c3e0476d842e000c11b83d30152070c0e5859d05ff01ec0e183970e9a41f489f80591932336c69e81b5096a44dc06a80e101b6308c8848c48839701ec1cb874d20fa44fc16b823705420a8c15381cb0d7e0bfc3b68c9919b634f40da805321e212d487d4853a2a21eca3b6c237095e196c3b6885700a6214a42bc237095e196c3b6807b10ae1dc43d988c290af1e3405a81b5035e32223b6c07b189a33346708d4300fe011402980ef014643c4238848d0f62349c3b683df2275072e1cb913f05ae08dc0e584af0cb61a9c42b87710f66252c670895f80a643c24a5c2370e9a252c461d0f110a7167464641cb80f60e5c3a6907d227e0b5c64c8cdb1a7a014c87884b5036a1ecc3b8878d016a03a40e58d38872f13148b541cb8e9a41f489f8c9905ae12e48b58d3d096a06d446180b48153085c1e982d7046e000c3a99167039601fc05482a105460a9442983970dba1b7c31180ef220e257c32d8d2d1996011413780a3184612342148d2092bf463c03d91830e9a1a9c5f0885510ae1db43b888010f6643c466c8cdb07c2117c1fd906890a71d348ca827f16c10e5e3a7874d22e6) (q (ReplayFast.packedGroup 6 0x493661c91f118a9492e06780cd0e9a12bc35b8d4ea48b196c69e523b85c633ea901c3611a25056e0ad816d241a44fc638922118e6477463e865b2296321a8eec0cf01821d3483e846f18f631e61f2842918f1452e06780cd239d056e0e081bf227e033c066874d02b631dc64186b72405314e06680c10e9a1d3c879821d229631ca0adc05f248a056c06f91511955056e922815b0486053c655415b82b6070489f81a7019e0304027874f24760b7c629814f18aa32e48f881051872061403b818924921edc41591dca4930334060874d0e9e43cc10e914b195149160e09245248f053c65c50e5896a4392922d23b029e4912429c8530445491606780cd0e9a1d7c65e86b30da2490c2238cb4a48732ec3678cbca47f32cc83e8cb0a47b1d7c67d523990b21fa20add239037e44fc027874f18da31dc06f82df02b648d41219205078a23e2902d13f037e31dc0e08c83247a069c06680b50f1222043e783090d7248120add13f0382320c91e81bf18ee0b7c63680df02da48340d380cf019a0304027874d0e9e48fc05a878911021e040ad8c33005a314c6288105030a0624047808d08e20a8423583a518fa31cc23a865b248331fc52b8c8682b744fc63691f102b6314291fc07b00ee31cc15b8c32a47b1d3425684b118fa41f463d5239837e0d9c91c523b837e48e60a78caca46f12b405a523599fa0d9c63a43df8e9e0ba41ef47c790561f1a919c6cf0d5d48c63a6874f1986339c0419122a45f0bac35b522ba456328a86ec1df21b948b602c81c50a7e0502915c39d19f51fe63f687f8856f01fc3a6874f056e0a6a914c6cf0d65489e8ce80b4a44b220c3c580b4a447339c1ce8cfca443020c90450dd8e9a1d3c04182b50539314e0a58c52996f437465b521f873a05e290ec0bb0631486e27c85b70b45486602d88f2a42f0ba41ea521588b22e02909c07b0505445e88b80b4830702043aa874f05ce0c6405d80ed030648468668105034905860b0815718a1483e172829ea4170edc57b52098e9a1d3c90551dd8f221e1c05a84a7095a12c48da8cb2a29b4334082913f23ba3144629c15b18d92316462920f192245349048c53118a08dc8e0520fa412314c4628237241e015c01e80f100dd483e608920d80ce23120e5c07f01da0afc0e5520b83ca0bb414f520982ba3222903c82b0ee9481689f874d019e07043598c8324071d7c64351e985ce08b21a9d1e306a5457e008803b034a0612875d0eb039d445e42c878ea1bb43746368167181d43760ab8153182532de6408cb7029e309a86dc0bb018e457a52bc6d10d651df63be881491e70b9c86d4353a3d21d3490188f3118a08dc37a8705240a295c1a983550092445c86e91d7191a3244123904d182148161c488c4a3d3480c8f48c92a4070e1446250f7912e208e444882290f321ec43c50738f2202d2549cc93227e31da462c74d065a272a461cc6b222e3142407c81f106a22721d1c889101d0cb63a6874f065a0f241d188c5152644fc8398cfd18ee014465681ab1186033406781c11a32480c675829f21ee009c66a846f05a6344c03e84ad22a9480e3a692030d6e3472901c4b5240d230e89f907318ee32b40d5805119fa23143aa874d0e9e061c0c18023004a04140d2920519d6230c9018d1d240e1284257846f1a25481e168807b22a9480e6568c770eaa1be43a68703239e12f426484c71a2a34642f78d110ab6176c2968bbe918733f467582d100f60394462874d01a211bc689920305ea33540eb82850d5a1f0435c88c2a40733f467582d100f6480c68e5205a27e31dc0d580510e9a1d3c1d2829f013a034416782f108d63474689807d240712bc8aa51e7853e33aa839d13f23c61c1437c837895270e8c6498a9323c51efe3df90730601478e3a6874f23cd2a4e54983a30e0a1be4115837695270f2419691e3118a1d3487b8a1b0dea1be43a9874d15260b1a8f3d1ff15ed23163a9874d010601fc16488c4a3c71d343a78af70746324c38286f906ee47fa8e3c0530e9a1d3c879821d2296323a1d1c3c90746471c64843c9865a1d3c8f191e523ce0cb48f191e50e9e32241e483d90386054463543c9865a478c8f287050df21d3c1ea81c306f61d3c8f283d5038631ac1e48c88a3c7478c900830b06261d343579145194548063a68a1aa3ff0f148ff51e3a27e1d348f183131435478e38286f906f2450c37a874d156a2d9c1e28c7706c6335413387451a362da431b8b5a865b0cb48a1c74d0e9e2bda547c75309c21b7a442c3090fc71ae435643a3a27e445c8f19142865b1d3c1d191e523ce0cb43f18895110a0ee454751ef8e5216ec3b24a8f97f21d421d1c3a3192644fc5478c7698bf344c2578d1c874b02043a6874f07492a3e0a88cac87bf06fc1ec43c984ca053c60843a3878a0e8a1d2c29d0536008c06690cc87472a3c1e187050df21d341d1913f18bd0e8e150874d0e9e323c1e4808303a20a72196c3b907460f0c54783a5065a0cac8f483c985421d343a78c8f01060a7414d8013004e077c0f280bd01a20b3c17282f108de322c6468c91194632641578053043a01f42578c350f6e028c41584710f22200c22f83df192a123464d80e9079202d2547c3c323de0f1454786f50e0a1be43a68ab506ee2a4e5ad826316c21d14650862716d12a3e37a87050df21d3464582a31922) (ReplayFast.packedGroup 6 0xda41ce82db016a319c3c588830f321f048a58179000e0a249358d331a9e41f4922526b98f249d2925c0cf019a1d348e790e51a66492c9354c67831201849108c7924e2070c1b482db073a056c8a381a7009e1d3405a878b11061f048a592951a66353c65c907d0316063469e8c67189a196c87382a1050d4a561b492758b3a1d7c871c74d21c50da63a68d111a3241f41b45271946e1dc263ccc7924e9499667582dd1a39470e9328ca898f3470c63c85b5038e47cc4444c79a52a49c40a79295019e03043a68c830b3a31f463c846ea52b470c09981c324c60da48e180cf01821d34237929388520f9468751c3a38649d2944d27919f549d68a5815b019e03043a6928324be11ba8e1d1c302b60184910914724ea069c027914b247602d43c788590fd232bc06680c7073a4a22948c51d0b2d4a3e238846aa51b48848e5528b98e630cc63790e724af075492b5289886a4a14943c26702ca32ea942c23306b60f2a695c4291a554a0e030922102b64a06906927fa3be328a93ec75f1a81470e03092212296470c67d527b87360e54818526780c2488493351c399521d7c8e152798ebe33da91dc2db247549de2148ceca4eb452c25984b11a9e0714939ccbd029e321a938c15518d949be4448cb8a4db0b6c1ce800908ba0a22657c0cf019a1d3435b816500c2000c6568061244205940ad874d0e9e32f46448ca9073a2bdc32d80cf01821d34659907d08de32c41f28caea4d741f469e52698a5a454a933c1c524cb053c639518fa31e34dc2558d40a4c734640e28c76a4c31e2405a5259a20e344a8e1c05f19ee07148e18c72a3e734640e291f2a4a70e745045241a49e0b546754bff816a2ffc3c44061819e03343a686b700c145a68a38c8f03ae314a8a2c74d095a12c48b450fb819a03043a6874f03a2075c92c47af8e9a12b42588d1320fa3442030c7af03860184125c24b05c20b8c66a424b99ca0b7c68e406180c2059465e4061a1f61ebc0e1824b02b61d340308ce11a32327c8a28cf7073a490425784b322df45bc69e5241a28a33dc0eb815b193e01e40d380cf0182013c3a680b50f16220c3e082890cb634f483e923588de34cc1f284291a4d45160ad8c9f00f2069c06780cd018e0304027874d0e9e0a7c01381d103be11bc6668d3d047a12bc629861b083634ca030d0fb0f5e070c9208061228a48d4066926124a6090c11e9230a4c3070c3af91e6a4a712d40d3804f00f202d43c488810f9e070c629875f019a03043a6874f19d633f414d82a10d360c128a2c7af0386056c3af8c9280c3490425a815b034e01ec0308c8d1922075c1219144a48312d487d815b019e03043a69241241a323492991df20fa11bc64b925f87ca49762148c94a4a7056c0d380cf019a031c060804f0e9a1d3c14f82b721ba009c0e88c35191601dc11e8c530c36106c64b52418f5e070c920875f1959490625a90fb034e013c03c80b500c21e2444087810f5e070c3af8079019a03043a6874f19d60a6c15b82a124a6310a91ac75f19a948a63af8ceaa3bb33b4214877080c312d487d81a7009e01e405a878d10e61ecc3c488810f021ebc0e180cf01821d348ee907d08d611bc238922907ca13348839235188a0184623818d2369311603c8cd7187a00cc0c6808e80c301e4027861b21e20184214919f188948d66588caf885232ba914c7af0e9a070c8ee907d0ebe34542178d10a3bb1d7c1b4c59d1a250d961b48365206143ee125815b01be035c0718c89197230e465a91070b3a32ca629d0fb043d1ebe0aa824b1906056c63591dd0d2f167463e424b82aa056c38286f90e9a1d3c0e381c506fe31dc6358c710d2e090c11e824b18ea31bc64290dd18e60e743d78c8718a6086c34e8aa698a705540e28c710d2e090c63a815b18d6071c63b823d18de4374639839d18a61d343a78b1a98a707140aa8c710d2e090c63a824b190a1ebc643815b18d6071c63b823d18de4374639839d0e9a1d3c32d8695163a31f436c907d18fe10bc63d47af819e03343a692288f0f128c05a469782aa0714638878702b631ac03c81c718ee0b7c63680df0e0a1be41bf81a7019e0334027874d0d2e087c3d786b718ea321c30d8c7b20fa31f425780b50f121e2c44088830f021f049208c73073a196c14447af8f0e056c635807918ee069c8f1914b190e1a7c8a24787819a03043a6874f03a2075c14f8c728d2f013c0aa81c5038e31dc0ad8c6b18e231b406f8c5300f20b7c38286f906fe069c06780cd0e9a1edc3d7882b11021e443e78787246a0c248f186b90d2e1acc6434787838a055463680df02b631ac03c8c71038e31dc16f81a7009e1edc4158791016a1ecc43987c30f0e033c066874d248231cc0eb839d05121a8435b8c86a483056c0e28c6b00f231b406f80cd01821d343a7829b056e0a849298c3298a701e416f81a7019e0334060874d0e9e314c3db87af0f6620ac44088730f221f3c3f380b507960e74639829f0536009c150846f060231f463a84af0946490291fc74d095e12cc91f525b85420a6a8a2c2e1009e038405a87890f1a220443987cf0f660c2410f86b90d26451292cc29f195122260e38cac90db222443686f0a4af0a841415255873a0f2a8f3c0cd01821d343a781d103ae479a929c02d031a0232928ccfb21ba333a0adc15502b5493e16d82d119f9)))) (q (q (ReplayFast.packedGroup 6 0x5de0ad859d1a8205dc67882dd21ca06d403c804f06ca02d43b7c0df19650d960ad859d1a8205dc67882dd00721d3c3c688730f6649f468983d906b60d946908cda82ef056c2ce8d4121ca06d403c907502ee1dba83ac0e101ae340c15b8c489a6b336c6818d2984861da2693cd4105de1d7c6894d2186de47cc052476f809e1d343a7808324120a7c66d8019004e07440ef82e1199608f4629841b05fd0d96027824721e50a061af8cda82ef032c062815b0b3a350487281b500f200e4027874d0e9e482414f8cdb004607440ef82e1199602d411e878d10e61ecc10e835b027e0f6405283671a25056e3a6815b02ee021483e84c3246905de0ad8079009e34f40bb8281059e0bac17a82f705e234246708d1919ee03840eb824303660d9469984bd0e9a1ab42e686cd1a4d0d9625e874d0956314c30a86ad0d9a3532140c76f02ef056c69e859f181205dc03c804f0e9a350c07184a30502034416782eb05ea0bdc1788d0919c2346467b824303ae06cc05a878b0f1a1ab444188730d721f043d983d3051243cc152865d06c90a0614091ce8b37090c184907521e50a060ad8d43098e10bc699415b82b60a0406880c30b3a1d34690907d08d612042cd86cd1a52347c2208d349a5310d42148d28a4cf013c258918d19fd491e07080d7188133fe02787b30852335c67f81d70486087a8eec59d23b93486068859b0d9a34fc21a8d2d0b9a1104690459b8e9a1ab20adc28105ee056c1b4842f1a29056e14082f505d60b3c06880c30b3616740da817700f21d340ad926720fa11bc1f29247085e10ec68f5247a48e34ba93ac24318a5499e027874d180e34e46818cdb01c6129c0eb8243016a314c3c4878b0f1a220444188730d5a1f3c3e087b30d720c14144821d054a17ec1b2415b85020bc42ce815aa48f10a469151f3829e32ca140c76f05011ebe3a6874f01060a7c00c87aea38b31241649105854e494a3d7c7530e9a1d3c041829b053e034c0ef926685031d3414084c30d6d0a063a686b70b3a34e4263842f1a59056e0ad877082ef05dc923817302ea01e402791f30502133488282cf05d60bdc1788c6719d61ebc67e80d7005a0a9c913808ca25b006c069510585021dbe25e91ce850347cc3aa87530e9a0a0404284c308d611bc1f2849f010e1dbc17b8c67085e0da23b7c2810986473a140c17702aa02920bbc17702ea0164140876f1a321e0e01c82f722591dbe03c80390ea61d343a7839d19ee020c90482f10536499414f8ce11a7a07440ef82df199a00c43b78d43097a49d23b7c04f0e9a038c25180b50f161adc44184c70ed6471469942818e9e47cc140836905ee00e41ea4281a3e616740bb817302ea01e4027874d09624a0c88284cd097a4a546338d1301ae00b4042846b08de11c41ed808f0f0a1e0c43988830ede1e2c005828101694a5625e928b8e9a444617b86b6a20b05d42ce91f309624a0c03c87550ea61d348828085098611ac23783e5093e021c88882f7085e319a888c07902ea16742589105010a130c02c803901a610bc8888d14a20b00e4027874f1a2634e417b80e307b20d6c1b78cdb05b2075c123910501694a0e02c803925060214261926519d60bdc88880d2a50700e43a78cf11a26496617783d4a3e716741ce91f324e20bc49329258a4eb1acc06986d124cf03bc16652658e9e020c3a682f1053e009c261846ea4b31d348e88d2ca3e70e740adc4b10b3a01e4027874d23e6133425e924b19e232a44a5808508d6037c0168471233e0b3c16a815b0d65492e25e92458e9a487e17886b6a3e716743aa87530e9a1d3c8a48085098611ac237802707ca127c043842f12960bc414f5149885e34e201cc0630071349e69384411a9932be6a7852d190d31e662791071a8d319e68c8d151886167492c494b99ee30fc679859d220e33c20adcce70da233ca01cc15b019e03343a68c790072325c83e91cf25051f0e69b8cb1231e12a40c691608d2f1d7c92242bfa51233aa059c75f1a79029634b8c8280c3353c2ce90e28073018406780cd0e9a319c0e381c5014a00e415f907d239e11540a780b288ab321c2578c7c857f07144a540a5814a0b6c16e91cf1a3902969108ceb239e48ea01cc03918ce07140e38c7902b601849109147034e033c066804f0e9a02d43c588830f321f04052907d239e0afc22a8179000e03fc1449149190d115663382bf038e16d41ce91f319590afe030922124ce32a2052cc7b19de344407f921e8073319c0e280a5229600e4059d23f197900e6030922118f24994657815b228e033c05d804f031a00e425484af22c2492a01cc18d016605c40b9874d0e9e438c8748c4f0946116c22a82a1057e351c5818287199e00e43e1926b90e61dba932c771095e33ea052cc67038e0184910914b014a495e91d9264814b319c0e2914b02e6062463c8caf02b601849109147034e02ec060804f0e9a02d43c588830f822004935925720fa49d465e8889196649b432d845f050e11c404582a1014a30e293ac17303120714657815b00c248848a3818b031a053c6288c3303964a2a92bc1891962062c0c68c61188e072c8739257199149ae03092212385319e633926b248f491c641526b98ce1d342ce894b20fa32cc925c14f18f9252e63c894b1961319e0308c7924964884938815b228e069c027874d0386) (q (ReplayFast.packedGroup 6 0xe5c8f9845481fb056c01c80fd244205dc6778397098a31cc2e9853b02ae33d20bbd22102ee0d9601c85cf086610bc69a41778976472a07ed23505c606cc0ad924702ee03f40ad81b300f20d9466fc03919b20e5c2628c710ba614ec0ab8cde86cb020c171804f016a1e2444087cf00721d343a78365019203442e98cd7072e14ec683824321920a741508300a193009c8644d079a0e055c63a4cd781061e3443987b30f1222043e782e30072013c3a6874f1a02090c3d782a1053a008c0e8821d06b60d9c09f8c7a8f5f0b8c1804365810600e43aa874d0e9e0a6c1508365098a174c2e787af0f5314ec2f943658f1222043e782e31a02090c18040fd81060b8c03c81b3009e02d43c688730f661fd401c874d0e9e104407e8cdb05fe340c121821f04460744004835b06ce0a7c20a8c7d019214a40a240fd80f2013c05a803907c20d9466980fd01a2173c219842f049f337c2f38cdc81fb020c3c588830ed61e2444087a900f2013c3a6874f05360a7c1508013004607440ef8cbf0062093c00581fd01fa0d0c219842918b2337c86b8cd686cb0f84041804f016a1e3443987f500721d343a7861b085e105429485d301a212ec14f8d0503a249d20bbc08300f2013c05a815b00721d343a782e521ba0adc14d829f054200640e8817719920d946964cc98eaa13142e985cf01a614ec07a85f286cb1e2c441876b0f1222043c08079009e3324623803106c905de03c804f016a1e2c441876b0f1222043c0924b0062499c66d8c3d07c205da933c04f0c3608f4629524b8f16220c3b5878911021e0403c804f199630ec1f0802d02ef05dc046524785c601e40d9804f016a1e3443987f5007233c4668924b19de0e5c262924718e5492e01c804f07c2186c20a842f0a5233cc25d85d2a46b056c8878039246a463c1cb9272a46b33ec041920919ca0f0c12581b300f200e491a8d37072e131464392478ba603fc1b3852922a548d601c8433085e352c6a384bb0bce173a887c74d0992443c90fc2f50d6d443e01c84c90ba634a48d8910f23ba0e5c29d924519ea055c63951dda3ba34b467784a3249634ba8eec4ab094a33c49258d38a3630b5416f8cd2a21f00e4264874d221e44b490f8ceea25b13242e98529036601e41cb924519a23484639510f807213242e7874d086610bc35b82f11a6b33cc2f38cf49a531324693c74d245d348607f836722a533fe3088b1a98f333846a7874d0e9e34cc633c61b16350ade17282b682b7056c0b28cb8890f1964818445785c60f1434d822286cb3484046845702ef05c4005415b82b600e40bb8365090e31e467f80df01ae038c63382f3188a000a67fc36502b605dc2438c791a3a0b7404290e5036a01e4027874d016a1e24440878119fe000c67e8369085e34546948c6699ff05dc243803905ce47740b28c4498f306d403c8cff05ce48d467f82e718f133fe67f8d2718f31d7c87282db009e02d43c488810f021d3483e8d371a1a10bc042874d18f2351c694c2a7096e4a3c6904d278ebe349a3b7c0bf0641121e0bb815b090e34d43b780e101ae038c63382e9221d1dbe0ad817706ca121c69a8d1d010a1d34068846f07ca0b3c83e90e5036a01e43b782e91a52499c81cc61b0852335a3b7c76f06d134d6042874d01a211bc1f2907d1a6933fe06b80e30ebe31e2243c1770072121c06f80e101c6443c622c99d1969121e1b2815b090e347416e874d02ee41f404290e5036a01e402780b50f121e3444088730f021ecc8d88d29085e44b48839039096e11ac2388cff0c3631146534d299a3a33646948d00a363056c8728079036a0d942438d1d05ba013c05a878d10e61ecc3a6817720fa00e44ce91b123bb1d3483e842f2387059465851b1a25a34ba4cec0850e9a2672896c2dd0072013c3a78cdd1a2a075c30d83d906b60892243c15b02ee0d940da8079073a1d7c243507587ca03b424f4487890e035c0718c78890f33940eb82db0e9a41f404290e5009e02d43c588830f820a0c6938d0d1a560a9c1f28c4f090e11b2693c74d20fa34dc0428039085e351c4cec4b701ea1366896846e86cb00e43a7836509b2488467582f307b20dbc8e144d986ca05dc042874d20ea136406882ef08de4a4c1b4476f8852343a26cd07502b60d9468e817700721d3c69384d907aa092a26cc74d010a1d3c14f802708da11c423784b705360a8483e90e5036a01e40278753016a1e244408781101634843b782b7013a1b7c2dc918d133a136466e861b1a5d46363a686950d3646540b9899a9a3b085c68e507586ca1d340bb907d02b643940da8079009e33ec6688ceb05c246c4693918d20e946c60bb80850e9a034423783e523b941d63d982e100721d3c1ec835b048e46c21b2c36501a241d291ac0e101c6443e92391071a0941d60ad874d02ee41f4042846f07ca34d63af8d2b9a5634da1b2c1771a4e0d949109271251a40e493b4d27810a00e43a6874f01aa038406b80e312960a7c00c80d3096e341415b8c4a86cb056c1e1824b02ee43940da8079009e02d43c488810f021d7c1b24d21805a02423b7cc4b085e311a1b2c08500f21d343a78cfb05360a7c150802703be11b46678471221e00c40488c4e82ef16740ad90e5036a01e46a0817706ca33c46908d1305e60ba43b78d349a4316740ad927c86cb05dc0ad859d1a4d) (ReplayFast.packedGroup 6 0x93c68e47838f06347222acb0308aa202c3f8800303b51fc60198b0302b600e42e985cf005a11544058d1d09524884266852900f21d543a782e703b60f641ad836f100217cc29d8cef18f60b748e94455899a00b40ad80391606173c2e980330eaa115468e81db0f8602a43d484cd0ea61b7c3a68cd91a02090c35f89f48f87173c2e987550e0a1be43a782e907b217cc29f837a88ab2c0c127d28b03b700b40ad80391606174c0198d11072e14ec63b81571a2d00b60ad80391606173c019802d085e076c405800303b2059c65641db885e00b4581803302b601e4027874f049e347425981db0f861fd4439878d016a06a40ba8cab195a02a4653861b048626ea127c42f02b600e458185cf00661d34219911103b334542f38d16805b10440ad80391606173c2e9803300f2013c37c874f0e0600b45fb82e7085e076468e918f08aa0b7440080b50fe2344c1278d388fe3196c3f8480182da1d3c0d4913b195a0dbc1ec47f187c20b9c02d80390eaa1e2c441880108be11c421a8429250e08bc009801f004e1ebc07a85f31a46161c2034455a442173c2e986f90e9e1c0c6798ceb049f179c1ec836f0aad0766173874d0d661b44580402d960600cc0ad80790072013c6938d1d096610bc66f81db0fea21cc3c680b5035200b46598cad02df0ba4622402d80662c0c6938d1d096601e401c842f19be013c0ad81db0fea21cc3c680b502de05d40d487f111021e040b687550e9a1d3c229845503b2021c016808f08b206844be41db8072173c12783db07c2076c68fc74d1a0f02142374cdf859e0b74170824b19a2337404180f519af4384069424f896600e42e985290b9e013c20a84330c36093a602c6b90d3626f24fac9f10d3a27d2581c15b098a2c0c8e14bfd93de1a544f84b0382b612ec2178b0182ca32d24dec74f232a2c723e1c2d705c2334a032c7550ea6021c23a849b0e9a1d3c581869d160100ce0ad80390e0a1be43a6874f078600cc06a80df01c2035c0718cab03b20e7461c807f00ca1f0c3d79161196632c465383971a4e0dfc6368cbd12ff0d9c4acc65b154d1f0e25d84c51a5d019601980df01ae038c61c807f01c232ac0ec839d01aa00e403287af08aa441c65a47af80b60b9c069406582b6130403244558e9a1d3c6938cb3197a329c32d8c6681fb34e46a3865b01f9076665482b7187105c667d82b7189d019601980e301ae03840ad84bb02ee34e46828c4b056e33cc1ce865b01fa03840718d050e9a1d3c0328435137a099c6a240078f321f04400800681fb1d343a78c6719b900ce07e839d03b200cc0b880850e9a056c260846f07ca41f468f80390b9e09f40b687550ea61d3c22a8d271a0210ec8b08087054e0b2465881a1031a256222ac74d010a1304235907d08a605b43aa874f21c612a48b08d2f010e13843e181a1231a25fa0b8c03302b6076425280850e9a130423783e5007211542e7403382b600e40ec84c10b9e02143a6846f07ca11ac238907d01fa0b6c0d98079009e02d43c488810f021ebc68f803302e2337c5fb8d0108764584153809097ef02143a6846f07ca006c235875305ce267406980ed20a505c60ec80850e9a056c260846f07ca41f401c85cf07b6174c29480fd05b601e40d9804f016a1e2444087af1a3e00cc3c588830ed61e040eb8365001631ec0b8853f236a111469847af885e115621984291a4a179c69141d982b600e40ec84a10ba611545fb8d2d072e14ec3d78c7c97ef03f40ec839d08b6450a22ac0390942173c25584a51a72179c65981671a75076607e82db0366056c03c8039009e02d43c588830f321f0440081d908aa001c6968397098a31f42e9853b0f5f055c69d445583b203f416d815b00720a1c2e9852908aa202c66f87af06ca34b41cb8c7c90171d3490f445580720a1c2e98d3708aa14ec0ab8d4a8f5f056c01c82870b9e17542e9852901fa0b6c03c81b3009e02d43c588830f821e24440880b073a16d43a6874f19be075c144845906ca115435686b920b21dc42708aea8ee345fc63f44559a6e0e5c6434365836601e46904287898a132469b41d981fa0b6c03c81b3009e02d43c5888310021f043cc815b00720d9400381d90b9e076e219842f1a76179c69c41d981fa0b6c03c81b3009e02d43c588830f321f044008365000e056c25d9148800f0e7416d81b300f21d343a7859f24da196c22f8289120a0a1c238800703aa076c0ec82a10eb605e40c483c1011640c45fb8bfd008a029a1b2c45502b600e43d780d105ea173c219842f06c911563b880fd05b601e40d9804f016a1e2444087cf04fa0f0c0ad80390e9a10bc0bb84550b9e0be421a84330d5a1ae460285e70d9a3522602ccdd1a0a090c18447af82b610bc22a477182b600e4217817708aa173c1758d470bce10cc6a5445580721d340bb85cf08661adc1b2cd470bce352a0bbc4bb0992351a07ec1b302b601e43a6874f01fa114c042907d098211ac2378471004e0f941b281772412499414f829d05ca0a8422a90e319b2340468f84a9048600cc8b08c050f5d11563a6907d096634aa1b2c0390982174c29480850e9a11bc1f283db0036009c83e83c3009e1d3c0bb920924ca0a7c12582e5016a1e3443987f51a560d9466b8cd886cb013c81c841482ef130422983650ee103f60ad8039221e48d407e918f095e))) (q (ReplayFast.packedGroup 6 0x335c63d84c502ad0006018802f02c2092c580874f010200e40c38105227e318c017824b006205845808003241a320422d83a50e9e020401c8187020a32bc89f90c90296314403e804f016a1e3443987b30f1222043e787810542000c9068243060a1a4c629822308b200040e98367012231bc15d8c3299031d3c0408039030e041489f903921912c0600180391946035c6488c99192e323403e84af160206dc66b839718d52c0612180e10106000c906804f0e9a1d3c05a878d10e61ecc6408c6b06ce1fc410e869303a22c02640c00300720e5c66f4161805e05849108d2301ad31a66308d010cb631a2630d0d7190d22166818ce70cb634320b0c031005e092c0b0823d807245320b0c411231e000c6518c99191a05840d68c8882c3186c03e80031922090c070804f06be1fc2017c23d101600ba0abc5d30a760584640402f847a00e4018802f02ae020489f874f030e005c0828025083631820a5cc75029631720abd1b1000600e464c8c97191a22142e9854b0a7631ac0ab8c9c910b000c03e8c9101c2335c64f9145110931962cc9030805f08f4405823d18ca44fc6908031195e1d3c0408039030e04148e782f1005e318a690c1b7035a31b2657c0df01c232aa017c3e1095601f48d8874f010200e40c38105227e013c05a878b0f1a220c439876b0f6634840178c5198e2052c62c402f8e9e020401c8187020a03e489f804f03ae002c0178c5d18a2090c1b390f298cb08f4001874d086a328435686cd08d710bc64d423d80721d3c06284c7047a44fc0c3810508d631824ced24f2482339a235c74f018a00e411e8187020a44fc25e842f18ca31fa11ec00302ef12f42638c9b085e325a018c00300721d3c0188c93152602048fb40319a6200e43aa87530e9a00c411e922105ce26740bb80d7099a0214235846f20ea1eba11ec031000600e43a6874f047a32bc042907d08de325c0128186995f08f46988031007232bc4ce82e51a471d3c0408039030e041489f8d2318c640e63a780810072061c082913f0006483432d90389a471d3c0408039030e041489f90c8995f000c01c8c971946035c02e808305ca1a5e6648cde847b00c400180390e9a32bc01880390d2e174c2948d3104964534208918f0006013c6518c8d1932035c30d83e121ba105464587f703a608f441587b7043d1a5e018800300721d3434b8caf810a11bc01283e5219a497234bcd310822092c0188003241a00e48c78d23133a0b94944807b0d2e1d3c0408039030e03e489f800319ae321c6578ce506ce454c06f8cbc9a47000c6518cdf8ebe327a4cec7550e9e348a06bc003250100c601880d701a2032c698922102ee44fc3a780c50072443a0bbc003241a00e464d8ca3133a477a06bc003006205dc06880c51a6200e43a6874f01ae337c89f81870046041414f90e120fa26746974cdf993612e464b417781a20314001920d00721d343a784bb02ee130464d8d39030e196c011829f19e5035e698803101a200e406b899d08a9035e0018cd71a62092c06880c500721d343a780d7227e061c0118105053e438206bc4a101a20314001920d0e9a1d3c6518c8d1932477c03e90dd056e0a7c6458c3503a2035c933403181a2032c0628d31000600e43a7842f19be335c8719221247600c489f910f830e008c6a24c458ebe3112871c003085e337c66b8d310496438a66fc0d101960314001920d00720a1c66484c119be196c69650e381a2031401c874d0e9e00c489f81870046041414f90e120fa31866308c7aa1c3000c90690392192196c631403181c6128406880c500064834027874d0e9e325c651907d23be326486e82b7053601f46458c35054202d40188475233a024286bc65b18e543266438c69829631a2631cc6318f9416667d861b19a140e66808c729a8b1c1437c8379046934ee16f8cd09a6b1b3c6504d23810244740c38017020a348c0694d318e9a0bac35b8003098e03143d480390e9e34c42178c9b227e061c63f810518cb052c6324d31800600e43a78d2b992e44fc0c38c7b020a31860a58c6098c7052c6314d2586ce49a2691c0ed0349348689f8c730e9e020401c8187020a34060a58c5a8f5312f43d44cdf800600e43a6874f192e33bc8bb818699af06dc0dd8c83227e327a65bccf121ba332a2cdc04f0b3531163a6916e97ef45746864b038942491252bc04f0486295a580c29d05420f4a442c04f016a1e2444087cf0e9a090c4424a5781a203143a6874f053e0a6c0e882a1226126ee26484bd1a85214e67b84c519dd20060d981b51a311fc642980b48f870b6487947a98e9a0bac52b476981ea0c5222acd430ebe351a18ac08305ca034a127c08508d5076e1af822482cf1d343a780830536056e18a80d28067334415b8c3c805b310c15b8cea800700e40ad80330006035406f80e101ae038c6568cab18720ba403f8cb50976335a001c74d1606059c01681db05e61adc001402d82ce1154016815b00722c0c2e785d300be1d3c17381db07b20dbc12785e7196d093e3aa87a91a5d059e22a802d02b600e458185cf0b6a093c0ed87c30ed2179c0b3839722711da603c80390e9a33746828d2f0ee2090c83e81b11a7212bc3b4913719e51f0e0ed802d02b600e458185cf0ba61c1437c874f0f860ba42f383d906f6152c0b3ccb102ce34c2127cb030066) (q (ReplayFast.packedGroup 6 0x33ac6788cd118e633ec02b80f100a603fc1b384af0ee249e426285d30a520d9409c879510b21ed465480d9187e00ec037904d046e33040e9821c8ee333ec600874d0e9e33bc82c8aa515be121e1cd83950b3e055e3ad8486815f1c1437c800306fe00043aa875305d61ea405788c5192632646088c8d191e31ac02b80f106ce1dc426380d300fe055a3b8cc8d18d60d9c462865d17f21be43a787031a52325c2ad8c9f0a5a2a840bbc75d07260e6463240af85d6000c3a680af23a21c1437c837f0072451c694817708d7344c111c59d1a3105de6948d270f520e7425091830eaa17bc052817701fe336c6968d3d02de34920bbc4a10e9e16740528ce1197226ec07f836701ce2a8c05a878b11061e640e68178815f02bc67841578936116447340af9a5228da001c0af000611bc111846b072e10440bb803906d20e5c208846f228e1dc4622839d072e03c402c874d0e9e12bc32d8903120a167400380d31972220c3c580b501b2055c6264771872e1044030446b82ee03c43a6874f0ee211ac689477181e201643a7839d0ee2336c6968d410c3626f448080d3061e01ca3b8c39d0eaa1d343a786190b9e174c29f85f303721dc432d8b1b234633643088ce28ee334dc6a584311aa118661ce859b0cb61d7c63c459b8b3a353a237d27f118911566028b20844702bc00184a10072451c11183970976460c22a8d1319b634b40b78d41016a1e3443987b3050246ca22ac003228e02bc0bb8223072e12ec2da80bf00721d343a7845508d733546888d1d0c36196c58d81732326266a22ac133073a115407e877088ab0e748c184a10e9a1d3c22a865b000e2c6c441878b016a039c653861b1961115625080bf00b21c1437c8ce5197a075c07380b50f16220c3cc87c105060a84874817901f20c161bb813e8447088c25c8305094200e42ce8d1919c2353c65c8d4300a60f7e0739225000d088e11183059a2608f693e8d3c8447167468c8d4f073a196c63c41b984e21b64328417780021d343a78c17183a308c616839d0cb641141cb8c671841000e3d4803902ee326c64480e70006349a0bbcd270f5200e4264800302de167465c80e7137505be69c80e71965058668a80e71959038e0008c1301ce309206fc6bb15c102be67880af19f612bc66880530002306407880590072451c65480df01c602d406c8c3f00fe034c0abc03b01e201648c9806f06164662071ccfb095e3344029878d10e61fd415f83970ba633bc29483e120b2105206fccfb00023064078922919ee214c25d8cf3084610b46768cf900eb01041388074815f000460c80f100b20bac05780d3001e01b2057ccf1191e132451b403980720b6c16c8cd4807334ec67540038992451c0018039015e47f464940af8942131c8c180b50f1a21cc3d984c9000202bc11b80df183a3354688827121e2185468d40df850216741af8ce0815f12842639183016a1e2c44187c1099202fc3d482eb06420c6436782a1015e0e7406bcd151a2210b468d40398942131c8c180b50f1a21cc3d980bf018a0bac01c8c8d192e471c0eb8225046e185469a8320807312842639183016a1e3443987b30f16220c3e084c901ae08dc879803881af131c8c184c9017e0bac19083190d9e0a84057839d19aa344468d81d70c2a0892057c28303ae00e666d802f8b3a3382001ccf1146e323a000c001000600e48a7400380721d343a780d7010a000c0c3802508de130406f400381ae02140ab802f015602bc000800300721d343a78c8d1922038c64782ef07b20a7c1ad802714ae11ba071c1570006324464682430e9a035c83e8c9708a6000490680e3042e02a430c90fd134a449c883846a81c700bc05580af000200e43a6874f05ee130c1ec86b306b61ae42cd40d7800200e43a6874f01ae02040c3802322e2035c89f800101c6085c0178003241a46ac32d91b681c7000406f84c92515037e89f802f01be053c0dc8cb881bf31b40d78c8281af055c01780ab015e00040018039009e1d343a78c8d1922090c06b808321f20bbc14f82a107b2074489940d7800600bc05580af000200e43a6874f01ae323c17b83d906b6166c35c81770d6500be11e803902c2000406f8223005d037e000803901be038c0b78cae805f08f40b081570e9a41f40008003009e323464b8c9104860b4c0178217015212cc30d9169117244da0b0c16102aa000401c874f05e60f641b7800302be230a111c74f05e60f641b7800323d9058600087050df20584111913f195e0dec1ef422381be000c6444161800200e438286f90e9e058416783d9044644fc1bd4223800647aa0b0c23d02ae00041e18003192232646468161095e1e0a0b0c2430006326403e80010072013c3a780b5226e1e3406b8c8f10e60bdc3d98bc707b1055e000800300721c1437c874f05d20f641bd913f23d50006001800123e9052e264880a8063128440540018e9a000483e8085000600e43a78d2b000200bc3a6808500721d3c0188187004a11bc21784b709821152018c0030062497c68f4031800612dc235402f8e9a41f400180390986347c01283e5219a32542148c96800300bc000922101ae1d3c0408039030e041489f8c63005e000491080d70e9e020401c8187020a44fc001920d244231a2000c161005e00c400180390e9e092c5808081227e061c0828001036e) (ReplayFast.packedGroup 6 0x482240658e9a1d3c5538459153d00ce03c8003034e033c8c18d27231e092c0198d1319aa347468891e707c2186c0328c7701fe024432d8ceb005a4374662803500161dac441878b0fe602d48b680d924dd02460328c770e0a1be41bf8cd5019e349c68e91a11a210196099859d24c500ce37c8003019e349c382809100ca000c0678d2704961be48c7918300f2069c06680c10eaa1c143a6874f01660dfc17f828704fa437415b829b053e068415081d1057e0c0c66c8c71194e00cc65f83e101fe063401a80d900161e0c046430380020d9c6078c7b18da31bc61981b90c360364642823f18a50afe0008303057e336460b86110372338a15fc303057e06e48d143038e9e2a940b98970857f00046108c0b1826186c0c68970850f1d343a78139050e06e415f8cd919a2338c1ce865b19fd0bfe00087550e9e30b46728c871a6e06e41b38d510c2a2a949158173056e06844b840b380ca1be400180cf1a4e1c140e2852d03720ddc2ce8ce106be1e6a032c6f90006033c693870500ca024666d8d4105fe02241bf8c7d06ce2aca044c1c50165019600180cf1a4e092c37c918f230601e40d3870501120dfc0328087056e024414382bf006633741ef8ca6857f0d9c461839d18e50a1e3a6874f0ee205c61ce89588273000460c839d10a502468c780790e9e33946438d471a6e32f4915836701fe039c552841322a501968c791830eaa1d4c24d81a1012204e466e8c3d194e11d4032818d078a25b209cc7530eaa126c40087c5099502463a78ce5190e351c627809106ce11d41ce8a9e8113000c0678d270496463c8c18079038a186415f90dd0b3a33346a18cb9056e0224626409180f2351c0b89251197a022623a80dd006a467a001c74d0e9e000c04182e5053e006404480911926328c34b800301061d3c3a682e5053e00640008091182203c406980891946323464c8c93056e1d5438286f90ea6325c30d830506fe31ac1b384cb09361d7c25d8c9e81231d3c001874d01060b9414f8019012204e42088cc906d104e6001827d012200b486e8cc5006a3354029808918be344c03c824b0e9e1d3404182e5053e074468883e1060a31dc07f81b100161dac441878b016a0364656409180f202243a780030e9a020c172829f00320a6c15082b721ba1c1437c81b301221044664823d02720c141bf8395050e31146a042878ea61b6c3aa849b00c20a1c265869d06050e560788019002622e209cc0010272308a11ec0f50972034a09cc001185a12bc60b805302710246044824b0e9e000c3a6808305ca0a7c00c82b70eaa1c1437c8753231e0c141bf823d0b6a1e5424d8091180e336c63e8d4105fe34e4624836715be2a9456080dd072a0d943cbc4f9206502463a98755056e126c04182e50e9a1d3c14d82a1053e460c0e8827d01221e5c473880186ce31fc61983c500c91e5e15b827d0e9a132c3e280330f2e3372265c74d09951f163a6861b1a5e311c3cbc4750d3a2b0a265cadf08b22b02048c079190e351c0b892511a6e03fc048423d811208f43a780030e9a020c172829f0032437415b829b0542022403c81b30f2e03c437c80d3099606e4182870506fe0a1c017879b8e9a1d3c2ce859f1a9e30248d18adf154a19643adc39b072a1d6c8184797a31e460c0008c23027214b43cac0f50f2712ec06943058e9e000c3a6808305ca0c1414f452d800230b40b3c75f185102263a780030e9a020c172829f056e1d5438286f90ea61c0c3d4849b02ce13242638089193e325c6498c99191a326c61a830508ea0dfc635855b06ce14b455e40898006059c26384c9011211aa0b3c74f0e9a020c172829f0032059c359408980f202243d4874d0006020c172874f053e0adc13e8d2923ba0c143c98cdb18fa34b469c8c491a7a0b7c1b380ff0a5a03748a947939a52460c03c82b70f521d3c3a6808305ca0a7c0e8829b0542437405280ff0b3a350c6998ccd189a02461f0803508ea0374048800b0f0749ac3c243058046006438286f9060904e60008c17184a305460582df006a11d406e80afa44e0242001c74d0e9e000c044846f036606c44008d1319aa33ac68e8c77072e196c688861b22f902260448c931a52335a044cd291001000e01c914700021c1437c800306fe02bc23787831202022460e8d1319aa347463b80f10cb60d8c07f805300023074208805d0e9a1d3c553817306d225cc26285d3232214a409c879510b21ed4879823700dd022638286f906fe00e43a6874f073a022466d8c7d1a82014c0eb80ff06ce2a9c3af869d1a7a089426285d30f6e14a441587970271022638286f906fe00e4208839d10a603c4044877386be239a143c59d014a0d9c6704089873a1d343a788d911b62a9c22d859d18c2196c22e80ff19ca353c14381d70ba614a41b281390f2a1e4c42c88730ee61f143cd800b050605e401580890542062404f8c4e92031e0c05787050df2000c1bf874d1202344c66a8d111a3a31dc30d865b22cd240637c80af0f0611bc382800306fe1d3c1ce890119b631f46a082ff06ce2a92480c783015e11bc1ce87050df2000c1bf885301e2015c3a7806d007a00ec8c891bd12ed239e1b08c7091871d343a7836718f6321c6308c66917309c4037485380021d343a78c17181e25fc6164783815e11bc38286f900060dfc01c80011832))))) (q (q (q (ReplayFast.packedGroup 6 0x14a41b28c0f072e45e461042f9810600043a6874f01a212ec14d82a10fa90a0e00091f918590a062da91b1036601e43aa81a100c203442e785d30baa14a41408ca7197a48fc61c805301b602d41b2878d18da21cc1cb87f522f232c2140c1b300f203941418c3d031a22841404283836601e40298281031a313c2578365016a30cc3c6916b10e60f8430d87f508290a063a6836883b700cc0ed91f90a59076e3aa81a1227a1d343a7859b0b3a30246268157831a25dc243898e80cb46c40008c1b19a632ac5fb8d0d0b3a34248fc806481fb014c0ed406580a606cc03c8c4101b202d43c688730fea018406885d30a520d9463a839722f5018604187530e9a1d3c892829a805f000c01991b1036601e43a982f9056e00bc052805700ca01fc07580d3094212ec26286df2306055c1ce80fd00c21e2c44187c10502075c0038ce4850303ac01d874f05060a24151865b199e412c57c86c11aa1055e67d8cf301671afc8ad4065800600cc15b87550ea61d3c16481a101660a0401780032362019425d85cf0baa0e52032c00300660adc3aa81a1016600bc38286f900ca075c029839d236206cc03c84a1098a055c441878b050e03f607e8d2e82af0e7403c87c1000e0a0c1538c4e81671d4c164874d0e9e33ec6008ca9187e06344ad8977131e167c1dc839b02ad0296000874d0e9e30b460c865b073a2bda017c00301660afc04891b1014a00ba15bc74d0e9e22149118af6806700cc3a782f10e9a020c14f81df05360a8400191b1036601e415b8cdb1a06332c65980530472039458190ee856f000c3a6803305e2475415b44cb8032004c000806d18350ade3a9874d01060bc43a7829b053e077c1668019054246c40d9807900022c0c15b84c901a603ac2658c1a856f46c40d980792302132c07580d3097a131c8c1802f00f206cc8d882b70f1222043e7874d0d5e1ae42ce8cb9199a039411c83088997000460b9151235a4452019c74d006603348ea4281a20a30f2059c0b3005d00ce38286f90e9e00cc678839d06ee0a0454e448d8c5e42321efc00120ae308a0e7ccf11a061d4c3a791c4806700cc25e8003236206cc03c80010e9a1d3c1ef8c1719a2334c653805701e60e7407288f715ee116c2ce80b519c21e242e788810baa1e940e7818b031a316461e804300d90f7e001803300a602cc8d884bd0b9e17541ca83df073a12f43a6874f15ee116457584e10d590f7e25e85cf0bce17548d8874d0e9e339c6548cf501ca0f7c57b845908b62bac896848d19de109467643df836601e438286f902e6073c3d388590f1e02d422d91dd23fe0e5c1bf439580a61d543a982c903420e541ef84cb0e9e494c30b8619807e40f2265c0010e9e441460543df873a1d3c6558c41031a25da1cac1b300f21d346738c3f1952063406d8369839e263c3d3845b222d0c163c780b48167014c00191b1036601e43a6874f057e0c141ce91810b3a32e40728af708b602d43c788590fd202ca182c087099a252a15fc7530e9e0b2451b91810b3a441462640b386be4952030c4a3234d00ce001803300ae1db403040a581d6014c0d98079146e0e740eb82b70f16220c3cc87c105060a848cc80b3031205e407f80a4856f0a1c6828cb51a86039491b4287894602d407480e7195502ce0758a0a80c31d5438286f90ea6126c0d08061099201962e785d30be614fc1bf806480c301841ce859d050d01863aa85ef187e32a467b8cf308ea176c5954033a36206cc03c8001182e309460c8c1b00a603a425180b50f1e21643f481b300021d5404884c90b9e174c92a85f306ce14fc60740038e9a1d3c00180c1019a02ec06781a70066324c64c8c8d00fa014c16f914b08de328c86e82b705360a7c2578c8b186a0a84009803500c202bc06c8c8880c30004608847108ea326c820831309d900ce00181a7019a0304000874d0e9e01e40198061183a335402991e7057e092c68e8c5f016633ac01690dd053e331401383951a3640fc309823f1a2a037462940b380c20afc68e800319aa344c0008c1d0066104405d80c70e0a1be43a6865b01660dfc63b836911120c1401d88b91a36184c8b343058eaa1d3462181a1031a0d8c4b940df9a2a344c3aa87530e9a310c24d81a108ea06344ca40b3882207141b44089802601ba030c0330006033406080010e0a1be43a6874f057e01846118cdb1a8202241bf8c7d06ce0c14678829f004e0e5469f903f0c2602cc06f8d38860b35043a6874f073a2a9c34e8aa481130afc0308d410112000a030c74f000603343a680c100c20a7c01380330607033c063841a82731d4c36d8d47189e354423a8b8480c3000c38286f900c20dfc15f80bb018e04e488487050df20dfc3aa874d0e9e0684181839d060a196c57b43058e9e339465e8c4f190e0d9c0c6896886071d343a78cfb1802334461f8c7319520d9c0c68969090e25ca030c2bf0066104400180bb019a03043a6874f038a14b48c982ff002600ec14f806085ff02ec063806c80c34a241ce874d0e9e16740308cb9189a196c0c6897c857f452c00140b38e9a1d3c6788cb7053608fc18989b280cb1d543a9874f0936068415f839d00ca0bfc1b38cdd194e02cc61e42ff8e9e31b463f80b318650afe6798ca919a230fc6398475031a0d9c4b642878e9e313465c8d430167063423a89788123) (ReplayFast.packedGroup 6 0x1d4c3a686df1a2a1afc5b3406b901613241114065800e000c910800100ca000c003806b014a01c4046839d01ae03cc02d806c81670774108408d81e606cc910899d228e016c3a98ce719f632a425780e5011a00ec037823704d21b7467c86bd12422ffa046cca918021d543a6874f0342055c61f4071814a000c003806b2442016c059839d01ae02348cb8070811b128c2578d4680e3000c9108007014a02cc1ce87550ea61d343a7849b00e2240c22c88fc80e3000c910800700d601c413086f50df209a43a28237014a02cc1ce81b3133a451c3a98755093604e4602808c80e3000c003806b24420294059839d01ae016c03840b38ea61b7c3a6874f19ce33ec6008cf30d7e2d9c2438af8814b000c003806b036648844ce914700b61d3417a802f014a12f407986b30d721b34059839d01ae40ea046c08d01be32ac06d8c3881bf039406c8c40811b02d43c488810f02037c6558cc31882063401a82ab0119037e30b83d281af1d543a9874d0e9e00f401d9191008246f424e897d08b225e2059cce7195247746778cf901ca015405a878911021f3c184823704a2458c66040a580060bd4003806b2442016c3a9874d101602fc26482bf00761abc371826900dd01ae910809102960292003c00300b600041738007183a099406b80071a26000c9108ceb0166347432d8001183a03c41328cad00b6447c06f400780060b9c02d8001000e308c132806b01af08bc009904080d701ac00381cf0002308c00180b31a82488467881b324ae451c69c816f0952035c05a41cf80a2015463e82831a59035e3c788590fd2035a003c0032442451c03580b3000e03c413282e70113016c044822e81af0e7413281b305ce016c94240078366488492b82e700b600043a6874f185a3064257865b073a2414481800711061e2c3f98855016a038c3ca81c5181e035c61081cf0db230ac6a285cd03ba307c60a86051629073e000922118320e7432d874d0e9e115206bc4af00020f8406b86b90db21a9c3088c2a81af1d3c3a6890300022c8434d84150a56411c2f38c26816701ac00182e70e9a1ea4264802f0d661b3c06b800305ce1d3403584c90d661b3c01787a9016634e4696842d1a7d02ce00182e70e9a01ac26486b30d9e00bc3d486912442451c0e780f101660e741438281056e0be465a42b78f5203c4132805b223e0ada17cccb1085a490a143c02f09921d3c0288055113e31ec0e287ae85030a1c14040b3a44202cc67942b781ce036462542878956128c697428185b603c413281b300b602d43c788590fd249541ad808923d1073e0008c25184205c62168c2a80d711ac001922102e234f4678839d24fa000461180f104ca34f4659805b0eaa1d3c3d485ef1a72176c035803d007646448de897a82e3000c91081710502073c67b4281a47a073e1ce81ce83b3442c144417180060b9c3d4809101e200bc13283210d9e05c42ce8d4282e316746a6842d1a6502ce677842d19f100be263880a800700bc6468053193201f40018c9323623244462874d0e9e32240d680e5050205c42378ca3010612bc05a878911021f3c05981d921de0c241508693053a074462940b3994632443a986df0166326a141c1c5072d05c66498c8d118a116c03e817101ca06b402980b50f1e21643f4878911021f3c3a6874f06120c1c1508283191e020c8174283918a1d3c13f83cb04362bd2140c003005e324464480e5192606b46468053193201f48d887050df21d343a78c9f228a02d43c4878d110221cc3e787b306ee475c1af8309153a238c8e386b908ae03443568ca283b3000460880f30472091464591651941054e020903c805f00bc66a800319fa0b4c0298d1300f232b40d480e502a6347462f80b50f1222043e7846b04820c2435c86bf1a2a411c0b481d883b71cac818415399fa32b407281a919aa0b4c02980790482167468c828103b602d42558d110992452c0a941db81ca0b4c0ed428199fa32b4072828703b71e2444087cf02e20c220a9c5cf03b20e5c0a98c7682e313243a687e2806700040b3402f8066000c8d881b300f21c1437c874d0e9e00bc06080cd02e2336c6818d411966014c072927d1a7a07141bf8c7d23c60d9c54e839d0d421a54678925b060d05c601780bb019a030400180330e0a1be43a6874f03b607141bf817105360a7c03082bb0506329c5fd8cbd18da0d9c140428385421c1437c837f236206cc03c84cb01ca478c22d828305f231c402882b685f3478c02982b78d2a0c1a141cce5199e014c11c90ee8503167c3a7836923c505c638286f906fe46c43a6874f056e0a046538ca9197a31b41b381708503167c0d980790e9e03948f1845b18c2014405a878f10b21fa4140865b0cb23004668836706ca2a74394927a850306cc6728cfb06ce49520e7c74d0e9e2bdc2ce865b1a9d00be0018033236206cc000802f1846336c6a08053039e49f469e91f91a0632cc07280790eaa1d3462481a100c20634068898f0b9e1a842ea90ea839f0004032cc23039e00ec07583de805f000c019802f00ca076c1408283197a2fec65387050df21d3c17c839706fe31b48f183670b3e0da632c875b15390be665e8bfb194e1d343a78cb10c362bd42438b60850746c4000828323f2305a141c28323f206cc03c80e500a612bc05a878d10e61fd400082f90ba6)) (q (ReplayFast.packedGroup 6 0xe9638c852087371d3433f413f80b204fa0a2c0590289051e02c814680e7015c03940a180fe028204fc07f013d050e02c8142828301640a043998e32149a1cbc7190a450e5638c851e87271c6429243698e9a19f21b2c74d0d010d663a6867886ab1c6c1aa43538e360d62196c7170e890c1e38b874885f31d3c1da42bf8e9e0ec215bc74f07590606040818082ff02040bf418581020612143c05d08390a0e02e841e800f114c003402d810600b2140c0012351094638d906c84970fac20c422f81e64592112c05b2035088e0008c2c839f000461441878002309a0c1c001184905de0008c2282e30004610416f8002307a0b3c001183505860008c1882af000460b414b800230520a4c001182504e60008c0e81f7000460540f98002304206fc001183903660008c2a816b1efc14240a580b2444a046c5fd005101be342875880db219c3e5406b81ca0c02032c35f005d01863e887c08073005c012841a806f0174210403190561faa017c2df00a606cc92a90f30f6621cc3f3400780061d3c1e8800305d21c1437c874f06f6070c1ea400380021c1437c87530e9e000c0b6913f000e0de41a9802f184631f49018057153a00c49108cf104fe280c16482c7007603ac89a4031805e32cc01780071a06476466d87050df2000c89f837918fa480c689874f153a23840db805105aa05b41a980e5006233c41d282a122aa1a845818d40806343cc13f9128805f01f4001816d0e0a1be489f837906a6001c01c806b046e00bc5498cad19fa01440d5803719aa4884130899d19d6331432d82a31a3a00c48aa403782da2a4c0d5805100fa0d4c3a7836305a62a7422d9155054209fc1d28cea805f01ac11b8003000e00e403e816d0e0a1be489f837906a61d4c22d8459006e4884130899d058e00bc03690cd019a01bc0308ca519520d841518a0280c306dc028899d02da1c1437c913f06f20d4c03091f100c901be3a78ce706c20292036c99d02da1c1437c913f06f20d4c082914101f601960db805106c203e2017c07d227e00bc06c4037800605b438286f9227e0de41a9800708b601ac11b803900fa02043a6874f00ca1dcc8d8806d006e07c403780cd034e070404680b501be03ec89180f881f7053462a40f98e9e03948778a9d04fe052462d40df80061d543a991f10936054c24e40b58e9e300c9188d090cba166454e839307321d74818408da27e31b463a80e5240901be89f816d06a601b406b80810eaa1bd4382874f223a061c0118105034a0d5404e821480d7000c00380390006035c02b806b017601ba035c00301ae015c04087550e9e44740c3810521a2069201cc7050df244fc1bc80810002307460d8c0f011a0d8403589b32412090460b4037a27e019403e823702da0cb48d8845b08ba116406c81b7006e033406f8cab194e32941b390fb24921edc41587910eea02d406d924d01f600e206fc1b7236244fc032806123e204e2030c0df00c203e430b90ee81f331046618ce7055600d40574037a27e01948d880d901021d3c0c380f9020a052c6538ca518aa0d9c0e98037043a002e00592070f6d052e3a78081030e04140db91b1227e019409cc13901ca43bc15083a5029246ec1518c5a8273052462e40d9a27e31b463a8c6f035a039487782a105460e94639408d80fa08dc0b6832d227e000460e8c1b181e0b5402881b722a201ac1d282a108b643ba017d2210e9a015448f8c7b005e3182035d13f0002303c609806b02923032035c0011832306c5fa87530e9e47c40828c0b0592433415392010382282432e81771851001e001816d000e023411b83c904ca01aa046c0072442016c001913f02da1c1437c875306f2060c1a988f323d20b2c035801301da01ba035c007244200046118c1900d6196c6164039806e002a016c74d0e9e483a003c003227e01940b687050df20dfc1a98001000e2a4c60e8d1319aa32b40d5807d027208dc1358271198a346c1b181d3007209f41d282e5005a0c4c06c808d0496347462f861318a500e603e8cd5007233ac879865b0f6e347441587a90f2234540b087868273000409c8c1c800f000c89f87050df20dfc00380f101ae415a09cc0d701c703c489540d7807a02043aa874f22bd029654e827f140502363a686ae80db11640368361155101c601f904c80db31c41af8aa880cb01440298c70800f05b41a9913f010200043a6874f182e308c6098c0f05be06b41b38007185a196c60c82e5053e008c86681c102cd001e03e805300021d343a782eb0f52309407184a3016a1e3443987b3000e08940e881d7053e3062003c2eb00021d3435786b70d9e131c61586151841000e0019221000e3264237802f192e12ac0328c91005e325c02a8c932442323c16d80011822451c64481ad01ca01b411b826123f643ba036d221192632240d68c8f05b6324407280011822476c648802f192e015417a9221191e451c64582a3237101960038003244211bc0178c970f52019464d842d194101ae017800118421ea4612817100cb0b9c3a69232800f000c910805b00021d4c3a6800700ca30746898cfd19d601ac68e865b00da03cc038806f007a00fc01d9191058e185c8de896080e334749108ceb19fa000460e87530e9a09a413086dd1a36331416386bd0546292a036c0651a26000c9108ceb000e01ac68e865b19fa) (q (ReplayFast.packedGroup 6 0x3c12631c5b90b4531863ab81a098bf0074060813e98bb1df42864c5b8322062c7264c5989ee239e473888a98ab282c2854c539cee06447234c51831606347114c4f85da07948ab4c4d85ce077412f915693b7011c05149d193b60fec4e84c4b8dce1bb429747e584fe1f920f5c1eb03da1c32624c70d03da0eca623c1dd04c6455a1f0c4af07c2186c20a4c459e4e06347864c4385be06ec8c54c4188e611e47314c3f8e4e1d8a61ec4c7050530e617282b503be0a5a61acc351bb2091c7bc4c3584b2090412b8dc49127224c43a45498a0215241f7870c910316b42c384fb110130ce2fc860c985b01343f34c2b983e034c04083b2985343dc2d14c2786ca1a141ef4c258cb6212a611c44508763b92610c049025d05e60d880ff02f1307e04182ef01a5307683e855918371a141d84c198222432a60bcd8b0cb6360260ac04d00510186168830100c2484a142c2d103aa0a8c142408981a202fc0444c13802644aa608c6bf0611051e0de810b028d303e29d8c0d898a0a0a550c4bf1541302e1d5841c98131984603c3c304fa0ada602c67d113a209c30b86950cbe0c8e373876086370c8c05e831a980709fc34a8fa292fb16cc4be4c01899241225ffd0210ec12fee2af90aa97f30d847604bf78bee18225fac4f50abe14325e3c5f70d36182430f8b858a4e20da590c5e1163719fc44e4b158dfe0d52581c5a90eb12c062d4839482ff04140bf4ac18d2a1d8a55ec3c323dd2a9e0828180954b0bbc1eb4aa38d061d62550c3eb20dd2a7e1ca86fd21452a4e3038a578eb6213a525c7131416144a207c68d080b101400a840e948b11bc3bd86c6946f03bc0514a0b8cf2121a4dec733214526ee2dc85e092971c7c4a549a586660eca4cec3a31072181c376850a93371d343ac497f86660d5a4bec09d034925ee199835492e71cdc2ad49718e6e0de24b4c46f0c2e19924b0c4fb0749256619883568f9314b43e4494b8c7a1d0248fc71b0eb1241614783b28cc71a54331490387860eb2480c82f0bbd23f62dc85a491e72094473c8110a1921ee38d887a8d031a0426548db840e206a46cc66f0eb123160928392918714b485d430d899a178a0adc30d02b522e637987589143049c1ab489f8ae21d0244ac28f0761224614782b6911f0ccc15b488d83be0a62444c12706a5221643c884e910717e43324881824e0e9243dc6870eb121ce27b85a690e3014c3fb91872206462c002821e90df01f4257874690d7093c68383e520a5219e16a83ca90bb41cc01883ca90b716b40d24859837a042c0bf48558d1a1272429c111066605fa03ac0f100e921461078211066a0d52425c2a303aa1eca3dec04b0f7902362ff808c909316bc86248478b621d62421c2e9063d20f61f783ed0e19076603d82db073a076241dc5ab092920d625c906e906704bc2d881a0905713ec1ca482989ee168240fc4c720dd206e198907a902b071409f480b8d0a0e6a404c0112255201e007905690030bac18c47ff846e44aa3fec35f08cd1fd636b87588fe7034427547f18db213ba3f7c5af0eb104c60968131020e41ea3f6c0f120ad1fae35480d28fd3040c0a347e78f4a102a3f2c77f073d1f8e26487c286d70dc41b5870c8fc31a0c1cd47df898a00da290c5210f691f6e2a580368faf12e427547d58da61d623e8c3e3080d1f3683282108f971c5c3ac47c585a6184c35e9077043d1f0e17b86b48f83047410180288f7f0d6c8a947bd8a3a102a3ddd06504291ede0e180a48f670b4452282848f5b008c086835504291eae33d846c8f531a1c16440b580f60a8c0ea80b48f4f00fc89547a587d20f9c38642c385861d623d1d1890ec11e6e01f90568f3346bc233437d82821cdc1bb437586ea1bfc1be40b585a202d2057c077015d1e560298c528f23014c3f8478f807a415a3c6c2d506111e2e02a91b28f1312b48b647878c4641e23c1c74f21051e0602e88b8847b017411e4775888a41c2305c7110c151836388860c82f301e40bc421d80a60872142c07b0509117e03e845e882b015420a422180a6088210fc053043d023e03b808e869f1c541a7450f8e26143a289c7130a25144638985108a1b1c4c286428980f60a22285c7130a151dce80e89908c1f1c4430746078e22181a304c7110c111dc643d886e8edb21ec423476b90f6206a3aec87b0f751d6e43d883a8ea321cc3ef474990e61eb23a3c88124c11d163f787e48deb1fbc3ed46f18fde1f3234bc7ef0f791a063f787a28cff20d4419467d906a20a233dc835103d19e641a88148cbb20d44044659906a1ffa30bc86710a1175643388488b9b219c403459f90ce1ff22cdc867107911ae44a846a8a5b22544254527912a210a292c7ed10b90cbe415832e8a4720ac42d452190b21f8228fc8830f55132e4488750890f223c3a8446f911a1d42236c8710de111ae43586f0865f1f5c1974469873a06cc16d83ca88cf014c3e1445d81d600ec895445b80b647a222bc5b12151115639987468843020c84b441f8106423a20ec0832121106e02e9036883303cc82143df810a119a053c07f014d028e03f80a286af1c6c1ab422d80b608b21e4c08508d10ed6042846c87631d3433d423580b608d2118c05b046108ce02d8232853f020c14f429781060a5a14cc08305310a6e041829a875f020c816429d81060a721d6c74f075d) (ReplayFast.packedGroup 6 0x6c00b8d1f219a024269bc3a30a1d34d634d861c9a671c1c37d855a8efb1df43a04d31886210f46f34d2f9a5e3f7c2248fe29a5f10fc2208ffa9a5b10a421a84331fd9349e219842f086a400a690c1d70f29257e16c895e9a2737ec2128df09a1b1a2c3ac4d0980ae059c065805b00ae006c68f8cf9800e05da625cdff08ee35724a3cc4b0c39250679a842f1e7124fe7a3842f1e8124ee49d8445088e3fea49dcff308923fda49bc46b10e924ce2138dea925f1c1c37d855691eb005c006812f025a23c638d903491db16bc4b048eb91d63c240c78e5691d706440c58e4a91d31bbc375852e91cb1a3404e849e916f22cc6b18d53031a3582459c8b31aae063c6c648b38322062c6aa48b183f2183a452c5f70c0d1fc627a90b484371fc402e805900ae005c006821b11de22940978d091162057c4598423029a35fa459c05900ae05346be48b180ba22c4217843b1d2522c602e80571ad6108c6b448af80b2015c69048a591d61fc406580c70b12174445248a98e52466a452ccf900b2015c21784231b0e37bc0a6851d1ae1086e47587f100ba016410d88a5085e10ec0af81551ce2147476f48a591d6086c3f8805d00b6016402b88a51b7635d40a68d650a3a3432452c8eb0436162445b87f100ba015c45484cf09aa22c445788f511ca192c34485af11e2104c0b8891f114922be09b88ae916324ec32588b0915f23ac2c480cb018e016402b85d11b0d22a602e805900ae23b449b81371afe104c4a0421b916e016402b801b001a344c693840b043623b449788e9127d086e00d800d0fe2102c10d805900ae1354499864b115222bc47488b29267016402b893311ea251c474c3fd06c635f210dc2370036003420588e90436016402b83fd1a5735f4694c1511b3523a647488ae9a4f1fc421d801b001a102c0aa805d00b234962178ede9a271fc402d80591a2610ec0aa8d091d79344e02d805700ba36ec6848d0d884636e2684c01b001a102a45bc7f100ae0cb445b8cf9085e10b47074cf980ba016402b8df902aa3bb24a2c733065923ae47587f100ba015c6928e09085e3fe249cc4f50a1523ae3f88d252146016402e85530e6a23ac222852a91d723ac2158d0891df1cd4680421b91de086c4a2493180ba016427d855691d324c410d88e8916322c4475821b127122de06580c70e661742295c05d00b2015c7048d870a5637e23f8cd1300ba016c02c80571a4a154c3f88e091b0e370c6fc83630a5642c447547f19a26428c6898d2500b201742a980cb01721cd43a587f1116e192c2778d0d19f223c245bc8b1115222dc2098d088fe3032c05c805b048e095c7c787f11eed349606580c7137a174268cc1591ae5344e68c8d129a43346c690815d1a4705446af4d2180b2346c02b8d1d9ae605346b14d1b82ca057c0aa8e6c9a33032c06385ce9a27346402b81cf0e2e032c05c8d1309d61fbc06580b909de1a242754d1380b2015c6894d198b1e1ccc1968d19019602e467e84ef0c9622ac123805900ae361c0a88da29a33016c02c80571b8605547614d159a2a3ff43098ffe9a2b185430d90109a273bd40aa8e049a1b032c06480b900ba016c27786b51f1e3fd430d900699f3016c02c8cf89a13017402d80591dda0d8c7c54d058e6a0cb2464c2b5063122964648381070a2292464c8a907122322681c5b30259340602d805906620dea67fc8ab0712233267ec05900ae33f46c181511b3d33f60b281551d4d33ee66189008f571cb43d590b499f33e3c1b18ef499ef09c40394867835a219a67ac1d319e70b8410f4cf1825e04ac2d8839499df010486c4ceda0d641ba675c2590611339e28083f387e61c32672c71b20a1338e0d0885b020a432a670c4c30ce20fcc1e44cdf88de185c32f49998c2e209a4b3c967022e046c4cc496792ce046453c4cdd80b2050400e80d299b7016c8ab801f01a533663a7875899af1c843a04cd589f6334e39b870c99a30ff4667c5f90c0d33362d685ee99930fec31e8606980b16e460286ed0dd2197c87f8760980b16e46028cb0998b1c7c3a04cc38ae618e465fc3fd1339142637685090c1932f63ab81a1033e010c0514cb98c5217dc65bc60708f6197441f447f88de173423f4cb58e6e1542549c5f91526197a659c33702420d5a658c5b90b4132be0b2816b0bc532b6346809d059132ae17d86c499531a7430f4ca78ca20cb2652c75b10c5328e385907a99430d847ac4c9f901a205c2984c918b6e324264ec11918dd326e389832b078a1f9264cc1f50c1d325e2fb87112061325664a8e3f08e638ea64ac47508ee3b8a649ced906c63e02648c1371d5605946c34c8f82aa37aa505ca0b18e532362c589bc98ef16ac63b4c89a0421d8a63cc08500fe0084007868518f1300e1e28c02990f0ffc3034c8587fe11b62368c838cf2142a640c67908d931fe2d9849a98fb0e6c1b286830d6931ee348876298ef1a2463b4c798816127246bc115034522d62d4858712c1229e73f818d1c3507ce45381f303f222d2453c8a703ea235a63bc08500fe138424d4c758bf21822639c57718e313dc2864c6f89ea15942864c6d84fe11647ce8ec906ce3dc2419c07f003a003c0408833033931ae237877b0d8531a6237859b0c0d319e0fa8bf698cb0f1447147e587721f92629c207059531466298c511d06063c7294c5398a6)))) (q (q (ReplayFast.packedGroup 6 0x1a745d95089a11233122b4c5692345406e8b08627203546b61fd914ca1ff458487f919ca3570ff48d4ccd11907320c41f41f783f207dc4d147498e9225928d3c3bf077a256a8d1c5b7203220943b5877106bb0d7429851698ec245a42ef51a18e9e40d282cc3e520b1467e0b6827d07650d1e24390310cf20d1c286519d8d3a1c9c3b0519989ee3152502c383140941de1ff899c910713dc2fc871f0e2641dc2dc8825104e19f43b88617113a0c944418c07217d3e767ce888aa32b0ef48ca519782da0afa62cc71318b146560fc9136a1c71c4c87151938e661c328c8c27d1105463e377834ea297452c41f518d8b761d828c1c383140546062fd869d209545fe2c18ba0a2fb15fc5ce517ba45e1b8a62ac71318a91f26389917b090d0ace2fc8c330c120fdc311849f0db61b8c043869105f6197c3e482b2a2f719e478651798e6a45928a2c7130af245128bbc1190a2545c634e8a96a2df138436d516d862e0c3c0694f39883e3ce28b5c63d19a145a626686910db5459e3ad8f090c1125a602280a68cbb0c9c0ed447d87fe1c4c243888b12d219743ad847d055639c21f9c3f107e54596325832ca2c71c4c0fc9137069e1bbc39f850ca2c317ec34e865e98f7188c63d86da8e930f044fd41fd8e9207f28afc3bd142145763ad8e70a2b704548a55113a22629828a9c83f10821bd433c9153069d455634e8a68a2a71bbc288514f81de02828a6c607205633128a5c6790a2545261c18aa8a09b12dc826514789ea239a8a2c63d2039450e2dd90aea2830fac25f83c8a27b0ce41e782b6a27716e48cd5139856e06fc0c051378bf22e2289ac2f70dbd337e2fc8cdea26712dc27746498c9218c44f351318dbe0c4c329512d810a1a641ca83a507ca047c01451298e5216fc8cd51259a0e12dc24f5123839a262a88fc0cf07ad13c62f084f10e813e2e7c58a6a918b16bc20188c4a23b213c3ad8ccea237033c09f5117876e2be288ac8231201444e1c18aaaa21f1404014510b8b561f2a884c7330aa1441e11d861ea20b16ac27085eea1fb19e441f50fb8c5a335a87bc7070df61542321c6430e8143ce0de810b030143c61c18ab6a1d70efc4c950e9a0c63312871c57d203943866738d06a1bb0f0c340c16d075906563408194a1af17dc3128c68a1a3135444350c9864a0eb2862c8610d8542ae26a86c2a1531c9c34d8760a06707c481950a18aba42c2847d08f1769425e5b3869b16c142461df8990a11f1a6c5d75083865a1d2c399858ea0f31a5434e8bd697631a5434e8bb0952b1a5454a507789ee32c2838c02906821e1e281870c8eeb1e1c3ba487389ee41c44395075996241c6850850a977b16fc5de506d82060dea832c503027625ca831c3fd133a21da82cc04d081541462df8c92a09b130c36f504b88261872822c6950c6e37fa821c3fd210d410633c887f198940ee2ae90a2a073185c44d8762a06f1a6c61f503385f60b32817c3bf13112b4e5ee838315a540b630a8dfea0471574183501d8ef221dc662501b910a335a7ffca570c113e763ad8f8f87fa30ca7c5c3bf131d3e0643b87409adf29741dd8964930b29841df8984972f159c5cb416382c635ba7bcc38315613dde0f282ed053d2a5634e8a9492d317e44b44f71876e0efc4bb48c387062ad2331c8c30cc5338e2d68ce28f83082c3e041d9836607623d6c1030f592f1e3128bc69a6b1c9c69a48f581fe23d2675c2d519d532e61fd8cb8982303a46084c4380a6310a3e2c2450f8935a6079878e9277133449d41938776064a697c6871ad124ce21a89329a5b34b46974c058d2a301266ac71919a91e36072878c8f170b743c5478980aa1e226c1c1c11b053d660e0818091cb16cc4724c798b5631e269cc62517ed342617a82348f0303c43c040018002418a3dfc74f030a00943a6911b019e341c0df800281ff1d3c00c874d01920a7c00b80c7219a451c02c8057027203e407f805d02e2006c0658d0702ee12ac684805b02ae0b4c69c81cf0ba614a40d8800322a21efc1ec44218ce610821d7c2ed075d3d1e0228214923b184c48e4f418982093a79cc33906ed3c3608d8c6e953f1d5c54f4f098c460cb277ac3fb0c0d319e3158c669ddb0b9c1194ee583ba08c2613cc2707613b7e385837a9d930ccc1d64ebd84be486210ec1d304760872749caed0776261273bc3bb130d39c61ff8c329adf346c6c2814d1add357e2d483a482c7346c0ac81631abd39b631c862f0c862f92731c8250cfa1d6c44e86090dce1d9249dc42f1a811e1e49d87869a4f0ecc15a87828eeb24ec70387751c1524ee693893a9ca72ecc1ff8b8c9c9b183c725cca50d89391e0e982df043938fe01e90549c7728d41ff8a2a9c1f077c1084dff8e3e408c3b04dd98aea42f26e2c3b307b1107e0f2841e9b1b0b7c1af87909b0713042e74d818d0a17f423183589ae30c6434583209a1b16b46864d6b83860f5a357c1dd04691ab635680d10d5d35a614782c69acb011c04f4d638aca15ac6b0c57117493576020905699ef03c467b4d5580e6436405f8015006d353e193903099e7186c6794d4d8b6606926a5c5af0725351e2118e049a8b13dc2854887910e178a6a1c5e90eb135066a0843b08823fda6a0cfdd088e3f8a69fc5b112c134f66cd8d9f0846367269dc4231b0524ce21689329a7316d406580c700ae) (q (ReplayFast.packedGroup 6 0x33405d831f20ae48cc454c23504e51e762dc8b4b143a1ca41de919a8d43475c05e90570d420afc20f82e511511a8617982e911510c161488333106617243a785b323e60c141e182bf21360bc405e80d109de2a7c535430585220ccc2dc85b310660d0419c81430b921d3c8f98189072229ac52c858119e23be47eb8f0f23ae01440bc81b105ee01e405e80d1059e1e7480684ef0d423d2c80080e706092966148833314d616e41a08339028620cc38585c90e9e16cc8f9858f118a33c48eb80bd20ae296434a8767112e2134963827d057e0bdc70881651ea533c653585c9019a02ec06784ef0d662a7e53684d5200d2a568fc88a984e648ca148c291075a0f0c3c182510a0b299c38a8fef0b7222a2148c5b323961d3c8f9850503421c5c011819f00261e0c148825119e2124c8d04517a0724b1a148c5b323960ecc0f6874f23e614148d18aa503421c5c624829101760c7c20f87830b921d0c3ac907b04ea124c91986ad0b7229ac54a8f6e8a0b0eb42d9819f2396009c01185050a2a1bf428b83b3083e2a7c1e79010953f472c01385b3154a02ec06784ef1a0e2a7c24a52c78bf21982808c14106f522a64548b449fdf0ef450b4f6f9fde3dbc302901098931d3c62491caa58b419c66752c38b02177a960c8c5080248d295fc3fd1a894af665286c6a5770ff48cc4cfb89aa33ea95cc4d50c72330c86252b787fa18e427b91a8a56b491c8e552b3826e1cc427c85b7243647f68fe8530a50b13dc2d19285104949ae28890fd199d459e8b3888aa4ab49ac92a52af8c522fda65cc3bd141e133c22c8cb914314a3e957928f0b9a283c2b992b187fa0ef48cc515da2ba222a957ca6b0aee0ff48fb9198a55b1fec22852ab907e196422852a783e209428c8d2a70b9a4aaa439c45907fe3514439881302da185c8c883b2a5572cb432089bea5531e9420452a7a54a173459652a589ee15cc8d552a396722984508871123294a861ff9198a5371d3c8e583b300464a6a901caa9165216dc901921aa53b208441b529589ee0ccc3a78115023a143494a816d25394a7e41e8036a53b472c1d9929b804e14140f552998e2244da94bc3ff23514a56406882124362ca2949c5550aae13142e7528f8b9a297a946c0bf0ba14a2e5b384d3165d433e1fb90cea513033c2755287821e050a8b4c82f112e45a2938c3a324e14a164089271a4e231ca941c5010e194a060b68c62a4ff16e427b83330aea49ec412889918c642fc93ec16d07863b2293dc81124f549d60b69274a4f749c4286527990be1b0a93bc115216549d63c18250a4e716fc41085a2a4e304541aa49018ae62402937c3f9099e49b62b990a71a8949ae41288111a8945a639485bb22d149a62dd90a890d319fc4344aa587662a941d652478026008c92352678a4e217a931c2fd1389498617282b69813218442f884d20421d843b386e71811497e34a872b0ec1497643e85d50c3d496e90f8a5ea4af046c639522783be489a480c3f9099e35141d185b91201173627b84590ae60fe4267850b08f61734409525589ee168a929cb7f248640945ee525189ee4092631c4f718c5493e8ec8a6ea49b41f42a8524b867e0ada924c57f166d491e097819ea48713dc5d250238af229da6b1c0c1204535866b085730b06358c5cd4d619ac215e49214d619ac22e4a922c081003e472a921c5611781445690d85b7222949062fd86930cc13246392872314a529665408c9114b148fe199923d824e0d52803c6950b72401a91dc1510a613f4622c88fc8bbb05f48e545d9a43628ca2ebc5d71fa2177479745d78bb2175c79552379e5a3f3c2ed8fd6a46b0cfc1a080288347020403f81a2a4670e041c489b2a4630e0455a522f8e4a1c8c556511ba0fa093c88d855aa4570e2c1c08ab88b4f42ec410921b0b4e2ca422c8b48a24b449424e522987022aba913c2e50531473e8e7837ea44b0f941e45223877a160485b521f88b2301290cc5fb0d3a302461f51978dd20f0c33085a30ec709f48cb466388b2198c23790bb04fa185c81082b707861d8a909c4fb0b120e52907c69b0c5a1b0a8dec4c7006d408e06681c7213532c61e1920c91fb42ec410846f0c2e16e447e8cb102da1bb43748665233609f48de4f3986723ce23b1c6950cbe1b9c3b148d78c46408a036c715111611bc3ec806d069e0ac404388d69207240c8f7507589ee41d2906c3390e6a3ce2904c1cd2285430e2dd90c2a40f104c69a5205839a42ba901c8250ed6424a900c3e507692ffe85d87270d3616ec5ff510989f644228ffc52f23fb1dac41251fb883e0dd27fac043013d3f9e09f855a9c0b3f9c7fa84291c0947de1de8a1aa3eb408455e51f38d121f2a8f8c68b19b147b61d58376a3d70c3c13951c38e9e470a8f4d0ff14d1479e1de8a18a3c70ef450a51b9877a07e48dc51df8b7243fc5ac51098b1244228eec2e70db92a5e87f8a969e733ce415b51d9877a287a8ebc3d72135475602180ed013d474e2df85b9178147461c58a66a39f107c15b51cb87660eb41778298a38f40ac3a051c58dde46ca8e1c33919a946f61e182bea3771c6434485af19b110c6221843d08623f725ddc5bf177546e644591b38fb21d6c1a791b30c1946de1c08adca36b0e1c52851b387ee04541c951b186720f3415b50dda1ba42fa8d1c7170e9e0ce439a870ca2c3) (ReplayFast.packedGroup 6 0xccc38d9007052225845ee924304a207c43c1816d1c222f7c5b68b7f24a64a747384e11852238445ee50398d12127a808c3ff229639c2806c6950c760aa24b0d0070b722582803c29116812b5656a838315153ffe31b82a8941747645054f9da54e38ea154c711054a1de485d913710c214b436282a3258d0a9615288611072213463a82a9258d3e3e88e92c69edf03a435f82d707a50ace24a845305651dc63b888249ea716dc88a90cf24a93d1e0fc83bd2292230c388915c926f24dc3a04e3b8e8240ac63a4b6d8d124682598c76b0a612cae398813711ad288e87e8e7091af47f42d14507a1fa30ca148c2910a0e2d3a42fcc8910bd209e1e18d4e8a0f141c1488b528a0f2cac7a38507052239345988e4d0e661c444138a231c7628ac8cc88d72589209e3888e4d08de166c413847d14e207e47c7482796da209c53b4b2b9e8e141c148845706662cdc2bd8b2a9e8f141c148874f0b6647cc7a984551ede3e747ff8f4703f21ccc2fc871122cd3e765458ba3077a3e727ffc3bd1e8f3d1c53b4fd78b120c1a7cec1f91dfd3d4e3a785b323e6141c14884571ea53dbe51d8f4714553d4e59b8b551e8f13dc7084eff8e223e72708c63907fa15ec8d44d4f8e5213e42df8c290ec9141e14885071a9e48341e18e108bbb008c2ee4e118e223842726d1e314c938465a18a650e5216fc8f1919a9a9f17e43888b4314ca2abc39484f923c6353a283c333247a141c19982911c222cda283c333247a1d3c2d991f305222d0c59b8b5509ee1ca42df86950ec2225c1d1882318de141c2d14e11968615945954cfb88d620dc63a4b2b90e62caa26cc08509b132e627991b28ee30c9c39887709933190403392ab1931302632c883e96431a6c7b64abd96421d922d3d18518e90c8e2d991f2855b0c8c330429185220ab45ad8b2d08b2477a156c291055a169c38885b9157a1de44178c09099e4b0a604cb2f16624a3c5934abd85220ab455e8cb923ed2af655e85b914d611648f44abd941e0ef452f482783f22af23cecf092329169e2dc85a70f3a286c22c90ff14311e762dc8711104e3f443bc8b491032225c27c91ef07861e72413c711077a29ac53185f908b21ca427c9019104a209c33e87710c2e22741928665180e47ba2d3c5b90e222cbc5078b2914be17e439484f9077a466c2d39031078605b48644b318e661c442d8858924260c1c1fb862325892af61fd8c3288fb116423e4a5984c60cb2156c2ad05222af422b85b914b22cbc9378b3c94b316e41998b3108b243fc52c8b3a96631ccc5988b2722ca464255ec333055a16e455e8b6716921ca427c856b1812424c2988ab502661cd48bc837b20f60d54678c0490165302639485b9103219ec411889d243649f43b24abd852216e41998abd08b243fc52c8355024e2cea55ec3330e2e2ca42b58abd15521cd41aa8127252a2c9a55ecb2909f216e41ad9093240619ec0b6889d157a3b22156c291055a3022658c5b9056e0ecc1e1816d23361ba42d14c09996216e435c8711181229ac945922298131d9c1de925a855b0a441568457181132c6507921f143530262dc86b919e23024597928b07fe49b2604c5b9066632c252cc57710e50ab62dc82ad0d722d249458a590ad6177c0b6882d23ea3b22156c333180a1164594927514b10a463a785b323e60ab45ae8291055a299c2dc87151fde2a563bc889721522d62148c2ad0522115c54a47638b721c4c3bc8763112e0c8a54ac333167216e42bb84d50bbe49c441742ad952a16cc3a791f305220ab43888a6d16ce28741de81f908de222c2cd881118660fdc9099257167d2a563a785b323e60a4422b82ad0b722cfc4b0c57706660ff493a92548ecf1c443bc90bb112e208429685b90bf21a543b391970ec1141e08a816d033d0ab638885b305220ab44198a95143627ec2dc85f912c2284408d850718e6280c406833910424a0495a49618d2a23042d98960952b0ab44198711052216e410d8c09152a29ac1de8a0b8236282a54ac291055a20cc2dc821b152a30223b1c5b90ef242ec44b88210a5a1d9c631866107861d8a283c4f70a0e16e4395925f112e208c4368c63064a05b495a4c098b6630245358b3d077a07e490983f70c7241a2604c5b30d2a33ec4b0c589242625840928401246a302267dc63925450ab614884570b7233c42bb8cfa854b17e436282a5055a3ffc9634cf186662cf4658c6951813302431c90aa952b1a5495c42918e9e16cc8f98a9516ba2a54148816d0b7229645a24a9f8c72393254ac29102da1d3c2d991f3152a16e45098a5914392a56148816d0e9e16cc8f98a9f0b721c4454a87792176225c4108a590b462d2437486950ec12a563a785b323e62a7c2dc83bd152a29645314a9f8b722d2c27c921b104a19f43b5889d212647bc6588ab6952b0ccc2dc8a59250a0d540938b3494b31ca427c921b104a19f43b5889d23de1d841e186950f3b48348498ab48d431c4496245058d2a4b1a182c7290e56294a036c1f900d90a461828291067216cc1998a6710660cfc3ce8504860b0a4419983390b6620cc19f83050d421e761e182bf2136107c17281a11e8e2a52350c3050e220a4419c83410b66050c2e4874f23e61a842dc879d24621a54356900d02b23bfa350c30505221c2c19983390b6620cc19f874f23e6163c46282150d42))) (q (ReplayFast.packedGroup 6 0x1b42ee8a31176e2dd422c8961099a0fec23d88050eb6220c619496196ea2edc22c85ad199a17cc2e2922d049e10141fd8f3702a23b8239ec10108d61cf2481c83921891cf65b48b410e7a1a243a788f11205141e2838d448e7b1cf45a04903a49e4aea413c3fd153d1cf695b8b6a8e634adc50e44e387fa29ac8fb8c5488d732340364101820211ac5a08b3310e62da2193c731064d11ae39e816d08d62cf45a484f70b7e168c41288111a8a0ffc597446b9206266439e816d09f216fc23584e3104e4832271c4f909c62982481c73d02f605b42ee8141120625844cccb3510e62ca24b0c5bf09f211ac2df84f916562aaa481c735241a0f34196907b188e0dea39ec06d0b5a1e0c8e5907b248d040639e810091af05ec6b142b38e521cfc3b0410196d201b4080874f0d1223c492784e1055a16b446b8a83173628cc0fc82b291af493c388876a85671a243888c5508de0fdc2cd82b282032dac34a8b4d0e520402441c1f103f241ec53d47d98ba6136c2f943278bf21c440fc832719f519f633e8b988e7b1cf43a7806d0b5a47cc59e88830e3a13dc3ec83fd02da142c1d6880d0786425c6444883967a1c5c94d816d0fb313dc1fe850b101a49cc5a4473d8e9e01b42d691f30e7a1f6427b83fd2352203e3148b628fb34adc39e477187fa18e48d4473d8e9e01b42d691f3167e1cf438e8695020228a433ec2a9172904062df867d0ec205b444b810107651cf638b929b02da1a5433e8883145119f639485bf09f230a43b04661817e174a2b4d189206d142634a888289c71c445938b3d15562cd481285f90ee111ae2d1882510224afa1c1c59b1a710ab627b84f917350aa6312869305510a9627184db01a50a462d883a480db01b45a7806d16b60a4403682ad052201b48e8923d08d60a440368383054a1cdc3878a1714ce0ef438f85b911fa466a235c2910e1e01b4235923d052201b4387838308d7299c7f78b450b7219f21c1d27f16710ab619c8333054b3de4533429180da0a441528a91055a0ce40368291236d0ab6036829114860a9454883bd0e2a19842dc8fd10ef211bc85d8b87112e185c41091bb19622fac13e869505590d769608392854b0ccc2b4406d852201b41998339054a0d745698a8886bb0d74152806d066629921aec38b05220a940368333151a1c2c1ae85b1147a0c94407435d88d60e0c330835d00da11ac33082a506722812235c3830cc20a94036833320450e0e33082a500da0ce419288d7140a17e438881f9077a0e0c8ca848708de42ec4458ac70e7a19e42cd846b0fb214248b148d78cc217e4152806d06720ccc37b83250e2227fc52a8a770e4a13dc197846d15aa0ffc5b68a70854b235c1c588d7054a01b419c829107022b9a46bc2a500da0ccc53547679e82446a152c2a500da0ce4148922b06720ccc8da45a58cbe26642d242a5854a19840368339064a1c2c1488767140e16e439588d7144e116487f8a4891af46ec527869509aa18e484647678b62203a152c06d06660a4450086610b720a9453a8459152d0a968dd8a9b0ece1a5431c82a4910718e4154480f8bf21c448dc476b8b7e19f2036c80f00da0a445ab4681912e226441c876b18ea2dfc619467d89f2121c894867d07861a042d1480f8716203c0368a64901f48f40368b53110601b47268a77228a203a441c883101e01b483d81f1120631d441b90210a5a486446b49038c4e235e2be8b9e9107203c38f907b03e221e631e8e3a82f316fc0bc482388020e4a407c06d052215a4546479f804e084239fc80f0a6115a691e866086bb1c4439f406d98c601b2197c6951ffd05e643b88751046408486e85a2820309f442692c680db01b42c1896114d6040403689610b7246d439b817911fa42fa0bcc89910f2252a080c06d12c20d741ad85f90e2216e438f8a6309f204041e182b7075a107c0b688d702660dd2080c4f903120e446a791ef02da225c44c91cb10da1dac0e881010a620cbc3cf817886bb01b44b0835d14a21c6464885f90e22298c2db84f90ad2116452f8b6d211629b21aec5f900da25843888a610b72220c439904514be29b42d9868908a6324452884f714c63d4c1ae816d12051cfe39f919498c70e2c03646eb8c7a331443b883922d50d7644b889910da1dac1ae406d8cc201b427d87190522258438886eb0e6e312453791d9090e19f4658841f23d91bae14889610bb348ac537406d8cc216c414889610e2229bc8ec888b217620842dc8cb104fa01b40b685d90b4607e427986ed238901b63888779112e0eb41e191290eca28cc375806c97bb1c4444b8899197221b25bfc4270a5d258691e866124fe258252dc141169a353c1e191ce9417080c105802892c32cf433085830e3e3e743138b3a91fb0f0c79c466185222d7c1488661147a258454681f9077a2f7477f90068ec7132c37a811b069d1986803896105221c443308a0b14011986148900712c21984192833916d21c4492790bb1042318c0b684f70bf22dfc81885b311fa1d8c395865b00da296a330c2910e22401c4b0924f11162044330925715311986388829112c2493c85d852d0ef2225c90c8e11171a0a448038961249e1c4485d882125020a444b086609c231c447e84b7fa49e11f459946618bf21c4492790bb0a5a0ecc13e8661075a0f0c2d985b923361bac036917092c3) (q (ReplayFast.packedGroup 6 0x15ec59e856f0cf90c9e00c923f064e11ac1a6c57b16810c9e2ae806d064e136c199871b0b5a076c2f6817b0ba50cbe2b78b9a864f01b42d685f2860b3b8c6928d7c8203155c40a85508033040400c859907160ce48da4101860a040438c834d16da00642cc8327236a0cbc38c806d16da16b43a788b509f61cdc09292a907290c9e388806d0b0e0c9c31e8cc510ea408443b884d107217e4664921914e5198e2fc8cc8869b0c1433180190b32040453585f900da18f42d6834d09f60e541fb914c8cc70c14080806d0b0e00642cc8a6b069b0d342eec5bf14c5107e1c591b4864f0c9c20f4305871600662cc830500321bfc19c879c8033040438c806d00322db418285ad0e9e177445a84fb024a0e5433187372551198e2cc874f02021c6400c806d16da177445a81250b5a0c1427d83950bb21ccc95445dd80320c14197441f8ed629fa197c06d0b5a17b42f988d709be174a00cc3050b32040438c806d0b5a1d3c197924f083e0ce49228019116a13ec39b8cd5024a0e5462489310f4a18040bd87bb0d5a07ac15b83cd0f2e0ed42ee8a4d15322fcc5f781f91641177638887310bba1bdc0fc8663149d1e5e15285f280330064080868f0e321d3c03687718b5a1d6200cc06d065e107c18280190d0305ec3b840198672491403685ad075a472c1d9909503420f3c1e68019183e0a942f884c523f21a023b8c5ad0fb21dc2340c64d0ee9177654d866314e9107e2cc85d9065f0c1439e8305216201b42d6874f0f961a3c1828101065e484c1aec48b0be50cbe03681010b5a1d3c3e583050d1e1c640ed877102f61f62193d1f714d50c162cc81010e321c4403685870b1a493c1938b6d10e60ce419788c3083e0d743888339109e230c0bd816d0bba01b42d6830507260fdc8338c32860b0ce4182432f90e60ce42ee810100da0c9c2c3832f02f6050434091fb056d1a062cc806d0202161c2c68719064e2db44398339065e1c4492788c3083e0d740bd81250b5a0f0c1e687970bde16d434088798e521c9c5e246818eca17e444b8bdd10721bbc619868107f62de23cbc74f0fea1f54375801900b633fc10a8274883f2a0c2df8a830f2e29d2197c3390e9e01b42d687190eb22db42c383ad23960f3c1e680190dd616b41978cbc86bb493c43c4327820201b438c85ad0e9e2014463810100da16342d68327124e0d72193c06d064e04042c385dd075a0adc0bd841f02820dd443948c7820201b42c68599118e01b4080858d064e0eb42c3811f02f6050415b841f0b320dd42ec48fd817a02ec1eb43278b320c9c080806d0b1a231e19c85d891871dac5e448798e2207e428bc76b14650c9e922810100da163438c85ad0e9e1d64347832710e60f3c1e685170766220c15288790726124c42d488392a6253c28488c690f3161c2d6851d032e33348ba84968a2f0f0c036858d0e3209f41d58c490e3a2da428b86950d3a2fc2439c10100da16342cc85d883b701b42d6874f154a358c0ed432780da04042c685870b321454427816d02f60c9c2ec484f80da16b40cf479da14617623b8c5ad0bd91cf637f90a28e633d6c7b5865b1ed91bde51381f914e91bce1f182868dd7137c2738c2a86bb1c2c0d1835c89b3130c26c465d84f21e6c13a4599a47e04021a3c62917e10cbe33085ee864f1774182c6fd14b50406080830506660ce419783470bf20c1419c83330dee0c94080832716da16647a391828b331c445288a5f09ee1c946424327868e0c1419c8333064a0c9c080434da08a29b2193c3270e2213dc1a691950c6e43c21a6c5f90e2229b452886370e4a24da1a3c101060a0ccc19c9112860b04041828347167a16641a68a6b14362cbc1de92a0869b0c140808347167a16640368b6d0d121384379871114d6286c19783bd0699166638d8b6d165e141e1ff8d450cf221fc4a5434782021bac1a3434d8ef223f438f8877112e31ec3a04347860a04041a38a6114221c7c0fc8878868f1c6c5b68b2708b2406c59d432f918629aa193d18313f50c160808305064e1c445368b3f16ce28741de84f70e3e17e41a3432782020c1431b8711064e13dc28386370e220cbc4fd871f203a331471d834d18b9141e53591f720390c9e59f8b3d0c6e4a8a182c101064e0c12271ca0b20f50c9e1938b6709ee49ec427889924322d8a23ec50119ce0fd2193c63721d10c1659e8a11065e2cfa0edc32703410406080830503b61bdc5b6833906661c449278b4108fa2da42fc84f709c61974503447da49e11f2271c1f90a0e0ffc59941db82020c140ed447d94ea2a6423e8a0083b70ce4199832503b6138c2cc92b11499166627184f707fa1dc428381f9149d138e54c92b71535076e3888a31176e29ec5668bb9077a17e40ed86950e221de466f88970b32497a193c5ad0eb21244666430580da3234193806d0b5a1d3c3e5868f060a0ce437f832d0c9648ca182c33314d60ccc19c83250e2217e427184f7060a0ff423644e38dfe0ccc39e432780da32341938333167a13dc27143278dee2db4199832710e61cc437f87110f3921ce27b877114d90c9e37b8b6d06720ccc193473d94221c443ce8a60864f0c9c508447b8d26412a193ca61166a2cfc55584f90c720c9a080c10108d62da423d81010e7a11ac4398a2707fa141c0f881f920f629d2402c68f0eb111ee080873d08d6) (ReplayFast.packedGroup 6 0x446e2d88392a11b189434d8727211920ee270883aa22b0a841c88296a2272bd41e28ab2a1ff0bcc1164f0785e20a7a73dc4b905053956325874a9c931c4c3bc46458c8a063c0c58e548c8b39240c88f068c6718cc713463f9cf2063474246339d0e063473d462da1fe18cc31f89eb0c5a279a31fc6270c6e27c2319c6330c7e19145f150ffa1fe27b431c89f8a1ff191c3208beaa1f305440b281691b092c0e38c8b02a1e307ac14b50ef87d2102274bc1ad1d2d1efe3df80f8a1db03d427650eb8176033c27650dd896e4892867c1c50289348e0ae8d1b1a45391603d80791c89304616b90ed182101860ea82a300c102d67108e1b016a387a864c07b05a20a8c8774eb186be3ac27a9c3631ea543160798072a17f1a1c28445d78bae48da85ac1e505da08b2855c10321b604fa5ccc10b1731428601e812ea13703d4132912aa12f16ec84ac1cd130d1dbe175876f2091424e25a84a90bbd422e8fc8272a0971a2c16350458206050a820c2f5046540c60e181449a6f20641fb8d36a05b188c682456389ea158c820850ca04b18dc811c711217a1b9c5c4501b824e42ca809c1f11035240e34a890318e9401e26883fb194b1b0c65286068a430d7c7718521071d190e31b83fd0af2183c81586429fff1aa41d84fd1878608641bb4faf8baa226a7d6c77b0c0e34d421186c29f3b40dc8c28d389f33089413a4f7d81d2129c8774e478bf2166c30b8e470c110e868d283a09ef341849264f6d809a2c82443c1cd0776221a145c293051601b23c9c0f300ae071c3c94f5981060bb406941ed85360a5c0f683589e83042c7ac493d87461fea3f7c6890fdd23561c088de8a573d04295821b0b2914ae7a0821b11aa3d0406580c70ba2245402c852b0ad6055477c48d591aa0e2c49e4f6b922a249c10d87330b76243a7b2c38b11993d6e30d902c9ea70d847be4f4788523fa27a0c5b912293b0e1b0835f1d8532ae3bd8caa9e6f016c02c87090df60dea77fc839109a2fdc723d2c703e209f416348958d0e2252005c1d30016391a72ed0eb14dd2f1e3938bc698230b5c60847498e6639721aec09d06b912668d38748892f12643ab84969dc70d7c7234ceb85aa41cc3bb8cea9ce31c443bc4e5f8232239a72ec58b060d227e391889e9cb7081c83d4e118096101a6eac1f10c1d1e862b690bc832713dc08c850d0f42064a6bed17b0db5358e2be917e9127224c66246b3817a02fc3594d4f819a033c3594d25810201fc0d04d1f80fe021424e4a759a5a37b453a8e0a99ff04ec2ab8a910aa933ee09d837a8f0f253c3c340eb81d6028a2ecc5d9245646d2669c7090df60de243cc71f10f132e60e383d4984306940d08105184132d6025812e996314041fa4c918e6e4a0a53bcd4514ed1cc654b8730991316ec85b4c85871a0e1c4d949a782ce269c07d4c7f8e9e1dc263dd06f18c7173c2ad4c5d8102020c1d94c4992c21b82590c0851641311e2e78d83186b071c1d64c2b98563e6472f82ab1ec130ae61582a3055e3972615ce5b054e3d6a614c759242206825bfc0d116fd307e17282eb07612f761728296979302ec9444b99837a05025cac0cd24390c6686a82e9063120064b0880096ff02fc18c49a7a1f2269c1538160965f077c14e4b2b837a042c09f4b2187ca00a256ac0d1052d2b4e177829e959b347c0014a9f8e160d5254dc37b06ee070c0a046618176198254cc2f322ad2a5e1c5838d13512a46262906e95130cc41be4a838662334a1bec37d06e929fe2dc8aae94f737547d684291f5d29d62138df694e720d440f86e094b7413412749538dc6254c36e4a2987c6266249bc937136528167d48f6505463e7a500c37b021e1c323c3c7370f0d27fe1cd86ab052d266e08e802893330cd419b8028929f0cec4a749738a8a14e43864961817a02fc35b48c78b0a231a4a9c4bd09d5253e19e802892971adc3704937878a26e2498c2f522ad235e57d83c51571231e2bd85811749231627586de91874554535488396461a7458f432f864e0cba43ac7370a060cf4386487389f216fc85a48558b621a64014811f0749213e04e8c7e8fb332d439b870b06ed1e762bc92488f2f1344809476b8e721c32398ca6f0712273a37bcab9070a273a340caed078a2aaa33ec13d12e517ae2dc8b568b33145c2a8cc3504b609641248db68a2f48cc4d445098b5a1f2a26dc10702121c321aec5b310a907660eb81d886831a1c4cd43278afa0c9a0edc0190aba01b42d6833f0032161400c855d03b60d741a08517216215bc5e4435d8032161400c855d03b60d0428b83390e22136c28490b106b9145e38c8339248a01b42d685168a1301b400c855d06821c640ed8339248a16b4284851789f61cdc624893102f61e5c1e68f388a1300640ed85090a2e15bc5e54517a142006226dc34103b60ce491e43418032161400c834103b511ae8c2876086bb493c28b43418aba01b48588339248a16b4441832f0e6e3ce41e783cd0f2d0cbe2bd832e83b700642ae806d0b5a076c19fc4e10be5076e0ed858500310c9e2b68b3483b70c9c2ec80190aba01b42d6874f0f96076c81d85ad0dfa0d741ca41db83b600642bd8a1083b701b42d6874f0f9600642ae846b191a0cfc0368c8d03b50cfe385833f068223141ca8401091641ac2f588d70ba5076e38b868103b511ae0368c8d0032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38740e18e2305be06f470b921d1aa60c7471080711c36074c3da92390f62147c0728e31034e02ec066815320ae0d7c0328605002600ac1e58e1f222a07fa621c615207d0c76253921d1aa6039418e90d305f609d218ec0bb0f35039690e8d531c32129c70e8c31185e0c7471082d301ca310a18ec0cf0176033413886d9063a13bc81490ea988748746a9822f1c3638642538e1d02a238540e181bd038a33ac7118e171c5e46bc03c8c43124312c44908e2699d7129c70e81c31c460d7c10e4921896a12b47198e2907d6207a489c1eb053d129e70c90d3034e05946a9826904ca05447188e211c2a03940e181bd038a388c70b8e2f00f2483471584a70bb61b046758921122617bc912c7570dc540fe81f8e26a41b434c0b28d5304d2054c71281691c5a054470a9225241a389a912c5431cf5488e06780bb09dd48460728e1885bb0b5c16e50d3a1a647de90e8d52a2e347dc70a50d3817601ca12cc2591c41426e0b48e18935f12cc25a84af1c4e38bc8b88e2885bb1af418442d1a256354a12ac2bf05a2387c1678623047a389c12a84351aa5095613290b504aa0db2168c2d105ba388471980f5097a1eba1b6d2111c29095613290d31c620db484d803f1c3618141ab8255135e34141c589eca43b059470c521b84d2484e2168e30a423054470c520d884e38c2044c089002a44aa901ce33103e47f600a9056a3f710e471251f782aa354a8fad0571aa530560d581ad1c2a0dbc7114769838e174a044c08920dd1d1e02b80f101a51a9e1b784a382a2385216dc07b05b6462a05ac6570169079616982d91c421da470f407d8f4a305203ac055094601f40738423085647d47128e2d1c5e01d471081e521ba462c3a391af0d4d43760d381ab0352385470b853f021605023f1c36f1c391a9e6078e2720fe386c3e787e319de1a9a3f1c1e5046e09a486e8e1d1c663b8c1848e230d721f8a8fac07d085a38c42118e2500ea38840f28e1901ce129402a81af20e61d1c88191f5017e35720f2c2cf05a20b4c70f8e1d03ca09a48ab51f59c32108c712842d1c6201d4710804101ce1f3c86c907f046e09a486e8e1b1c3a38cc77182d30612388c35c87c29827108c6ae8e248fef304c1eec0bf004e41ba11cc23907ba186c3fb910319e943d667b8e20a1bb47d4690c42f1aa5302e2138e248d4f108c712452580f63482291c2450472090c7188e1b1aa6148c1178e2a8a4710b4718842f20fe354a240c48121b9001607281af00090e9e2918e1f12be1ee429283a70d4d148e0e383ab1c3206ac87a8e14874f195c32d907d1c51001635e8613048a0b4c1d3807b00f2001470f8e170f8a087c1d582ef05421ee414d85250cae1a9a1d3c2d300a61e5483983d303a2075c29182a11c3e1a9c605841d0cae0e9c8e54f41835606a470a8e171a9a3d028fac2d70d7e08dc074826904de387470d861b19ea46bc3e98308a3e7070c0a2813f0a7e0044716842b086638ac81e8d52a3df1d7c71151ed857e1aec35e8e2b1c420ba411e43dd8c360f742598414a3d3152c8f1c75f1c5d32f63448cbca3bf477c6f6842f1fc9477e21184291c05476683d90b323af012409651cf876e2bb28e2ca5f07162cca8d4c68b062646a275ad05107722972754cab1078a2bca29bc5410a6e1c3271cca03078a2822357c6af0465346668c8da102aa3aa268cc16b1a3138d671a82ab054638e271ace35054e3ad2357c6af04f546ee2a7870c93fb253c4b8495d827a255e39b8554822f045c4ae811b12ad045e08b811913f941461de83b7141140d62d984949d4305940aa8ea0a05b394c5f24f03802a41ba77bc04122553b0e1f2840a99273b0c6494e7f876606fc15b48f38e1219cc6e245a189ee23cc2d04d23938a07344aa4d1d935207dc4e34d1b9a36348c68e4e75885e108c6f84cdf9dee05447a44c5388723fca0d1c1270b62068a4a6c08501061f824a4c07f0106314a15fc949057d23461c588d0929318f448c491182820de247dc71119bd238e3469034857f0afc4a68949057f40b431182bf11f6030c06083d5018a007c62f88e3065a0f1439982350ba6414448842bf81860304041808118ba0f5c15f4d418c4610d46a04e4f8e6a0c1a453c8a71ce937f67278f03031e39fa6bbcd430dc523ae30a8dfc8c6723ac3194b15962a0cb2403c0b7100d181670d86051c49317619c8c5c982f305c6bb4c7d818a030c042808318f936d66da865b1b8d26960418081134925263148948a3731a2c3e551b78c7a1c8c8dad1c7199d447631e911ca3670a3c69782cb01da02828d4c207058d401e31c9006a34f09444bd80490529465e1e08778a05740ac3055195907e19e46a2519188ba01c41645189890a03bc25b84eca21b443430351858bee31a28c1cbad0ae62f4a8bec57922f930462c18b9e958303a460845a588b216922d3c5a715810a561478295042145fe18882cca2f70bec72348478e32211a8bac1f518e945c629d824aa2d71c641bb837b0386280466a8140a2cf1c44833499d933a3e028b1c043014d457619a907a8f0f1e1c0144c35a57a183a0e0c1c1186911ee317847aa2ab28645b0827f15e9038607080e501d2367a39fc7290e7e1d928a4c5ad030144de3ab82c881d700ec0755129959a0f94001511da2d615e48e3509f916a16a42c3804b072924e649c84f5213d) (ReplayFast.packedGroup 6 0x1942f38e2f1c3224840d780b51c3a014c120810b00d60bdc1788e231c3e0d7c3cc82da80d71ac403580d28217015c02c9170816b3884908806500b60bd466d8f5904c61ac411b80b481ab38c40dc91f680f313b42d584ee80d731e42c6864c80c30e448658e16809f050470a403981ea0912018c6751e0d002670c84a3004a30c4617810b021a043c70b80091c6600c4713821d1c5e0b4c1d540318062002471982eb1c420bd470e824105ee388c1788e1f0ffa00c40048e3305ea3874029810b1c2e0bdc71182f11c3e0e740eb82eb1c42484406a80d100f2044c01287b1235e215c8c582890956195c2534009809e1ec401880091c420b9c70e82e91c460b9470f80391c4e0d7c3c5404f8216385c01880091c420ba471182e51c3e0e741738e1d03ae0344089802510ae0a2432b865b094d002600480391c4d00260048e1d00d6354c12b804f0216385c01882f31c460bb470f839d2422035403c8113096641cc3bb81752422018416e815a82eb042c70b8031001238741798e2305da387c1ce806b1aa6043412b82f9137101ae0858e170062002470e82f31c460bb470f839d021a0be405e80110ffe48440308e1b04c226e2004c031017a0044004823704860b42004d21100d638bc25a800881fb1864715400981aa014c0858e1700f2044c8c5918720e6440c03280391c4e186c679879100120d6c20a8529028900e601880d1007101ae01280fd095212cc715806b1c4d03f6029921101aa00c40858e1700f2044c0129073220603f471180d50216385c03c803101a200943ed8e270c36363207ec0d105de387c0eb8cf30fb6389a06ac10b03b2385a035c54b083500c607e80310072389a018c1751c660dbc00e801700ca03f406980d500d6388c0188e1d0216385c03c81130c3612cc70c81a908d221c43ca8e2f001216fc20a417586de007400b806501fa034c06a806b1c4600c470e80530216385c03c810f021a044c0128c31185e12b432b837104aa1c3433988f31c3e0d6c0eb84670f6246bc42b918b02ea0a221b8c0fd185e30c4032810b021a043c0358e23095a0dc47148e170b3a38bc2a6876886e319c433a83710e1912b607e806b2222388a253cd071c5111a603c879106b647ca1b7c0fd004a0dbc8378e2686df007403280fd006238742918e210e8e0dba1b8c3711b890dbe1238d5283b306a470c40fd8022076425f84b71c4e38ac05f80fc83b3042c70b80bf002238a42ce8e2f098a12ec7138e2b01fb10bc8fa406b8216385c03580fd0992130c1d58e2e81fb0094035836f01fa042c70b80311c3a0434087801d002e019406982550d6e014c0328c31185e195c234870d0ce60762234c54d0ba50dbe03580fd0216385c0188e1d004a0434087801d002e019406982551c5e0dbc1d5c59d1c510dbe70b8d0700a6195c33a81d983b2387a12acc31185e095471784b1095a389c71482d3a37a129c8dd425580ca30c4617821d1c4e12947158255095638a212ac6b509ca139c670870d0a9a174210ec54b237903f600b801d00ca035407280d3097a38aa035c017003a0194719806b01aa039428f80d280d738cc0858e17036600c470e805300f2044c03590732316440c8c3821d0a5247a4713861b082a002407e421da3c600c470e80530216385c03c8113036601ac8399103004a1f7c713861b06be363410e8523048e386c71080711aa501ae086810b004a12d425484b31c5e38ac7138547083500c6169836f1c46005c00e80650062035407280d31c5612f425d91e31c6500c6011915704aa389c02a810b1c2e0b4c1b78e23036604340878c31185e0dcc386835b00f2044c0358e33075638ac2529073006206cc089802308d20f2c70f83910ce63c1a1d5c10b1c2e0b4c1ad836f1c460954713802322ae01ac7198017003a019425e8e1901a603cc0b28d5280d708dc02a81b300f2044c00b801d00460194259907300621ddc1d58e2b0a3e034c07a8e191c4201ac43382a108d20e4414b8e1e8a3f38ac25d91e28757486c690425585a60dbc711813b004a46f401b8e33098a478a0adce3104c6386a089c023059e044c11a8113059e008c8ab82551c420b540ad425580ca0952169c0230469095613382651c62354c12a84471c55056e71186a71c31044e1678017003a008c0328e1d05c20b4c16c8e331c42387c30281130532056c35841139c3a0b6470f82df1c461e041d58025003a005c00892350c0a0b847198023186230bc339851f1c5e1da428190710a9a044a28fce1d05b2387c1708e330cea38a416f8e230a3e1e0670e806505be388c16c92591c3d181670e82d91c3e0b7c71182e11c660b3c0118065186230bc30283d9053e0cf470c867314020dc4251460585c238cc2618e29099238bc16c8e1f05be388c28fc3ab0b3a385a0f2c2e11c66019425e81e4894f130c3388d0680a3014402987e31c290c76263806505d61d1c00782bf0f0238c216bc42b1c4d091617591cc82d705ac6a9423fa44a17ca110c065059e0b5c3a38e2083ff08fc1228e1b00e23882032d21d1aa6019471380cf01763c0c82b40e581ce3862032c0651c5634840328e2b0176304a032c4a71c3a0394718824900ca0c7471080e51c6248746a984a71c3a02ec0388e1b1dc6074c71181c31c2a0d8c0ff822080cb386403284a283ff47f46214065894e)) (q (ReplayFast.packedGroup 6 0x17ec65441af835e06b4449423985fa08e2259c5f721523ebc69a44b187360d6417886b4895b217c361410d8d360432255c5810af615bc5c944a78b5e0e52157c2af1c6a38da252c55702060402251c37906f60bcc00444a185e608d2247c1bf07ad121639e907a88d316343a5441b8d0a468220ac7150aee046c20a87150ec5105637788e687c30ff41fd8b7287bb14fc86743d383a2180484c801302550f2e2b38c8887571cb440b8527128d0ea64ad83b912ed0e9e1e08a1483b313040ec439f80ba28a21c8cdeb08ea37a21b7cc951dc10d1e1a3836f13a90abe0438e351d660abc76343718026008c096436f87f227421b6c04b0fcd0d1e1fe89d0863b011c3f343159e2239441558f1686030684021819e85f30ffc93542ed8212443a170c043229d028602180a085bb0cdc0a142db907a0a1a16cc63d07f617e465b42d78e362664566870c85a71a0c343831e85a318bc31c89e6851318a431a89ea84cb39b4132863d0c622f8a132ce6d17d60966736834680f701ec31e91c684ab009c14b829d05e23602122c48f0fa9090e3458cbc847b008c0088210847318ec34d8e4b18cd08be343828f059508863449026843f1d34551421d8d561faa0ffc4031a9507a6198907b12e2083409d802883cb1a3416641d987ca341a0e9c5a90be507460128015025506e625b8485049d06562be8c1082f305e475581551b4505e60b281511b0d05d637e870b06f105ae066915682b73824706875f1bc1054e8ef843b1bed044e61b8194821f1a2c34684ec821b18942fb8ca482171a0c877835881fb0b6429240e581ea413a06ad0f91a3102c63a791e507a902b627c8178815709fc19583c507720e7a044c3f71ba901ee31e860e80eb1a1c147839a80d70834094835680cb03bc04f40618d1a213a02ac2eb0da20c7a028d07d092d013e35686b509860e6a01cc83d20dd00be17288c8800b00148fb400983d2455a002c11300aa38c40028e33001203cc71584c720de0f8c8fd4009a406001602a8e31000a184471386131c3a00e400480bd07ba455a004c0551c6200e400286111c4e184c0448e1c800b002471580551c6200140878e268013001471380552425001601c80551c62001405f84b91c563bdc8fd400580aa38c40028259000a015471882bf00ca03c43d781ff1c39001602a8e31057e01940028e1d0012388407887ae801300e40028e1d0fee38640178e2f0012388c0d680511c5612a4027405180724312027c0551c621af417d8691007238ac37088bd11762b02004c0551c621af417d869100720afc70c82f30f2608b471586e1182a01442548008805f015471886bd05f60afc34880391c32015c03284b5035e1d7c71182f301a608b407980511c561b84004c8bd158100160048e2f23de12d402a8e31057e386403280051c420ba43a3400980aa38c415f82211c32019400480b1035a06a47118e1723da0e9a004c0551c620afc110802f1c42484435e810d00a6015471882bf00ae00243e987cf235e21bc10f8cf51c52074470d83eb007e00a2017c0551c620afc110805700ca03c418a87471c3e0ba4711835f12be1ed491c800900ca00ba01cc0551c620afc70c805700ca01d471080f100d6039471580391c66013c25c823d05d20c3c2778e230ebe38bc2f380d4809f08dc03a8e2104d6386c1328e1d00ca015471882bf00ae01ac0728e2b007238cc3098cf50f6a48e405580ad01e2002402783150e8e387c1748e2306be00be01780610795013e713823700ea38841358e1b04ca387403280551c620afc02b806b01ca38ac01c8e330c2633d43dc87f9001212dc25d8e291c5e0f843c48529009d01ae03a8e2104ca387402a8e3100ae01ec0f282e11c5638cc18e806a80f7015471882bf00ca01d4710805700f638cc01c831d00d638aa03dc0551c620afc03280751c4201ec3a384a104ca3874029826b1c3608dc70c861319ea46bc07e918b035e38bc25d90dd098a38ac16b8e2c81fb38c448e8e1c80f701d471082651c3a08dc02a8e311c320b3c17582e905ca38cc7118e1f0c2606b429289af01a901d60858e2b01e61e6c02a8e3101fa38cc35e82bf00ae042c71580f300ca044c25c80d3059e484417d82371c36054c70e8f591c3e0b1403a807b0546212c45f83d30d3e28620a9c0551c621af416792111c32184c0e9821f0f8a46bc15187d31c3e1e341778e2281fb015471882bf00ae042c71580f300ca044c25c80d305f60bd413a810b01f9044e0858e2b1c4e0154718810f82a6302a085ce1909460154718810b00d50436908830880d710b4713405586da188c086852900aa38ac117806b1c3638cc84d8e2d0a8633dc86281531c4e38841348e250472387203ace19035e38bc86e80d480ab043470c800900ca30c46178055035e06b40d48e2f1c46385c2a5854d1c4e01d471484c11e820f7c86583a919cd015602a90f4821b0024032814080ab0154713810b9c32002403281410a8603560b48e2c80ab386403a8e290012108c712805700822c84252805501ca01946188c2f085638b483f8cef0282386c11b85450a7243240f58e1e816b2a841ac406b81aa38c403580f323ed01ae71086cd097a01ac71686b524220b3c17b82f105ea388c70f8e1d06be090423391af0fa60c041518e1b045e05aa035c6cd097a13bc2768e212422) (q (ReplayFast.packedGroup 6 0x95c6dc4c838dce1ba46418606995341dc7c04c898e3608822cec57d0b392806346809d0595266e3bd917b0d89249e809929892471164549466b8cd61d6248bc3b919112456386808d801a0232271c00d09c5242e3449052894f10042534907801a048c4cd48f5820605021c8c3911ab123be2148f8688f717ec23d48df9b12059475648d582a2362a466ca011d623ada460c38b14d522be0aa81511b4922ae2fb914c9147087c036460588523cfa10dc27f1f1d07961fe85f70c0903fe3858d5e8197049c88d40c981460672063c09d03c902e60938a9f22350176389914680b717dc27a872d07fa443202cc5f70826181c5c28d34801b003402c8f65124d016600688cd11aa0324063805b00b20dd42198f3700af468c1ea400d843600344558ca900ae0e1446f405791de195200dc2411b55003602c805701aa23d44578907043602e40648207063e230448b81f10e3603fc065805d00ae006c00687bd196e0ff448581271146027c1e08915124605546ce8d971aae108c1538cfd1b2a13bc6a186851119248e02e805900ae35cc2148ea2922b157410d8923039a24542c69025124d32de02c8057191f3a8469548f58436032405c805b00ae09cc18f8a83043602e4064831f120e1a3447a4907922e086c49180cb0172017402c80570036003448384ed08120fec2688c8f060923d607f884911e932a610d80c90172016c02b88ab064215424ffc68b123d243e1b0835f1d8914ae4ff8f828437086c487852a923717dc8a5860a921f243c10d8d011ec9243e487891a994b165406a490f8436329448787370a55329610d863100b601642b68ca506ea0f0c2df8892994b086c295c38711bd086e06480c700ba016c02c892704363234487852b0e6a0f5c48d88df08263d4c769835f1d7d14ae493821b191a243c02e805700360034851832d0b1a192c485840b122e246c455806707fa104c6f3421b924e017402d80591ed6086c19685b50c9622ac1c288df11de10cc2ad852a99431a4c3614c958bee18943034c898e22435a4f6c9ed0c6a19045f249ed93da18a44f947eb8fd6381c7a38ff690a301344284c7989763f6a612cf73048e373249dc35907360bc487848a787f601ea3f5c93b0fd637ea3e0d2670d89197e349865f0d851b067ed8fcd0cb63e8200bc025002e42cc3e0881a83230644453418b8316063c0c68e88831700140c58e588d771aec3608fb4832337f40c8818b1c8528a62dc8a2881d303a46124c53884e314a633cfed1ff6108c8014c4796aa16dc5a54c439ff24004216900a84c309848ed4c3782a23c92618c0c1134a0f52617c7110e262eb260ac69907251e1e648878698272f4c5f58c0517d130463a9922105910dbe64a836f1c7a11e47784c0b8206436c0a04b939eaa3d0c30d8f1a89cf01d42618894851b07c47ce41b794be0efc4c141b3871629b20d8c4e70dbd06ae34385ff051a0ec20d4c1a9036206ac0db8f0483532e4c0d481b31d3d2e4e74b8e94958305540a68d66954739bc0af8d7a8f530a3c3d44a83840e0d4a525d07917b528a62df8a7c8cbf11cc32f4885a1f622149204a0186c63282479c8f320b527fe1b18eda93d7001474682a71d1d279e4bd90b307a127465218a4f1f3a29224d7cd151f291af680286bd1f61269e1e892351549267607a84ee91431c2c27e84ff141622824bbc3ff2296321a49ec49b1aca1252225c561210e24f4225495f8c5217dc77a47ab8ace13e42db87aa92bb1c9c2dc8764832707342bb8192928f41bc2ad486f90de21da3c4c63d0f1124be837867c9243171c4ae491d87aa0ba489a48f3952224ba468c0c3117b253c45e48bb917625da464c201041200a245ec737220227f245dc3c512d521c627d8b0090df0e8c638447f9c9220bc38983f9099e15cc52585e3032211fa433d021187d217e5ef85771771215e4b2838b1325213e4e6838914d9212e59d869d167920ee27086e29047099c7bb82c48f1b1e345a947ff94ce0e244e347fda3a22d7a088c111030914be27c85bf0a5d1fbe38c87ee8ff31c7c8da44b58e4e12d2368c41b0da112ce31284b2851318bc14447f78e5246323f5c42d1ce91f9e0d188328c3316a430c47e385423ad202ac0f500a91f7e2d788228fb7449c4d347d98d1220ea3e7c74d217d1f1611d8ee280ef01dc72247b989f6427a3dacd1100061d3483e446d8e2611b2260c4c1188d1ec634189fe895312a47b747af8b6244b23d6c0110f591e6638d8a828f2b234449546498c7a19223c9c04921590bfe00a802505fe04fa3c8c5ab0be510ce37e8ede82a7054c8ef8433085610946f5415382a61e4421f84371be91e467ee84451bcd054e0a98fde8f1b07344c7478b87fe15d44ce47898e1e222c85e875b0dce33223c2c4cd0d8d1e0660490168eef104410c87d88ed31ccc7eb47638d16211a377c14d1d551b46036868d23411ac626786b08c4f1c8431390bc8d633bd41fd92aa8d4f1a6c25643ab88260eaa34fc2190c4119c638988e68c3316341d246058a46410a2e8c68d108d16763898e5e83fb07f43c2454d8d1a33622a5c729217914ce84e85328a8f1c4431485f720ce3bd2292c70f2039148e87e86068a3f0f04445450787f2351219fc5ab067d12fe2bc850682a7054c7f944a18942089415b44bb89762fc434e8bf289771a5434d8bee896b) (ReplayFast.packedGroup 6 0x391c16687ef0d220b8436f4ac389aa2dea0a3c147070e2ad255dc2070cc71a2c1898f86848b1a2c56486631c8e2aec34882450dbd21b61738234828f48bc56186310e8221dc41c922f0c621c3c20f838715562ab455984f50bf621b4192907b03e22fdc55840c9828a051c82280bb01912b3e38d8770819722840654ac3883e0e1c7c085b1245e18c43a0887710721c6439d88a1024e446c1d283f70de6165467b8f951586333c5584ac390fa175443b8839159e2b642098ae512be05c41108ac29f2b2b5c6678ade9f0f0b1c166822521153e0691786310e8221dc38783871f023d943bc4f81883e1c3c72d83331ea61de26a0c68b040e0c4c16687190b522c0c8f883d10006350488c4ae595be2b945678f738bee481a664d123169d07fe38581fe91471d3c45149ed8b663322324c64913d914be394852e9217138448548a183462282617c70f185d1f7e27e87de805b1d4c166802d059500ee3aa803b007a0692005c05300153dc619891d89edf1a1c8d9456d8ada46da290c23b0a4111ee396847a9edb0ef45014f6b839a2aba69fc04b026133f60938d3e95db28441dc8aec8523049c67e82909ecb25ac1e08a02874f0e9c4c44f5994260f044c34f53953a0eec4b54e779cee2bba7a3cb53167a2fd45a44af794360ee457b4f419e8215c473b4f418ae22bba79bcaeb0776260a792c74110ee20e465f8663164d025e346809722fd3c6e1fd8b709e2f3f246f184291f85321e34682071506396c19a830b0262026c14fc2cd053e0b2a185ca01018e0a7e185829e89ff1c2c27f84fd14160d5a57ec3fd15752b2e1fe83fb15f9022604480b8815702ac5654c31818630c24b7c5850a4925b60d18ec7080202e2473c73f14160d4a0ffc3350e7e07fc4cc47258aba17cc6b046e989f22cd22cec70f11161d6c3bc88770e821b9c37487250b3a2aac64388e7023225b22cec7250dd22b242ce896e8d7b26a41de89a28d771aec35e4af5876e2bd2787d1e714d13c168af8a609e073fbc5334ef7a22e29b2579caf3076e299a584c06d15f128be0368e2a81572ed451780ab16113bd60a1904509fe357a0b9c3bb02e53bc60e685e29dc729a41df898c9dc3411406a41c987a20722145cec9111e05ec14580d29adf3dc46b74e758d5e09e25dec5b9177939b673a898a982b39b44aa4a19931a0f0450c41cb84a20ccc60a4045808a072a0bfc17f06a93b7e1dc8af09d8f3adc10582031d653b1675f835702460bb42524ebf8e160cdc0804eb7a0f60d4c09189989d6b071c0e185529d67266448383549d632a741dc8a028fc741443f189fa9d570e1c4b5448f86660944446848f0f0522361998251111a0ada74bc2e924c13a5683d8355047a475a747d1a9040e0c4c7cc4df58d1a21226f3ca1d077a29b2330c6610bdd35064ff91a924ca000a690c5c71a4124ce6a089331bce10e46fa4e8d93321cfc1aa4e89942e2d6c13f8af29ceb0f0450b4af9943a0ee457c43d99a9e0f62736c3c1134539a61e091429cbf0c4c728c2cd23f209ea58bcc9b162d392e05f831e9c9328dc6304e4585d609e2721c4db0259128e38484a29c7b15e42c18ba29adb0e2c530492189f6161c49048b38c6610d421688b31ad938de7348f0f031a3d2a498cc4f12620ec271ad157126247720e5c09f0396312267fc73719fd38ce1c689549c63139426e80d29c5f426426d4e2d871629a2644c74f191138ae50b83b915e538a650c83b915e9389e90a8be09c4b0cc48ec8875a13221d2711c3131a5d388603685fd0f0d18c6318863d16b1387e87e860c9c3b0e344e343a987520eec1e08a089c37009c00a82109c332e641ba4b8186de2e020bac2f50cb900260ba80089c2f13ec2ad41ed83da0da270ac38b1451383605d80bf0b9d37f605d928c9bf733e43ed4df78662050408183548e7f04a439f431d892a0c7424d4de98eae17a436d4dd58d1245ba6e2c907216510263dc84089b2b1d5c36e48718f72161c204c40910e136362e98ccc959b02c4566473f824200a2099c5bf09f20ddc1bd83c302661cfa006c11f0019362e1df8a669b1308a410182769b0f282c40d4d6589c2031c030905911c9356e1998d59a0f6082c3c1897b1aaf04140964d538d32129a41dc689107534862d48d209a57161c4384d218b0e17b268cc3b91ce1345634488f08eff1a544cd417382e61dfc8f047638b5633921bfc51b06a907ae0f5829c82270ce43b182b7075a313c879837e8117022c08948a38ec61c642d888a2982b30543c14d1182e64aca625c8370a5a4b1a1c8d0eb0bdd0dbe1b781550722312c23984791ab51fb619082c484eb09dc3f682749a032cac0cf4cfd824e2a7a67bd1f910b5320e66680d301de216a0dfc1bf190633342488c60982b0604553823d12fd00360068c148f0f00343c34793801a1e4a450c00d1141232600688c8917b003445e48d1801a23424d3c00d134d33d6006916c83d300340f442ed801a0bb216bc00d05ad0876006821c80fb003403e4cf3801a3db24fec00d13f92c860068b2090ab003442a4999801a2662152c00d05491bae00686ea929f00344a74a0b801a282a3d7c00d0f5d33ae006905e81a700340694029801a00a234cc00d0d31336e13686de99b316b4686821f003133262a6841b03b532f62c790b0990743ac66646378c6e0ffc6418ca8996f)))) (q (q (ReplayFast.packedGroup 6 0x4a5a527ca4f17e62c945748c9b1771244e3cd9057007a0d4a162c2c5059a1a1c4894ad19f2609047d94ac799be2afc0a88f4308463cea55fcee708463bba2abc83d0aad292e2cb8c1894833adc102820d1d6528ae1b78b7c8e5f1404673870d092e17f434745a794560ff45638ba1173e1cbc2d34a3b8dfe1c2c6314a2595fe2afc5c18c9b144928d65688b0d179e300c51a4a39948228ec56d4a2187f60ff4510491797520fe45c1421b922e086a515cbd107fa2e8a48bca2b14722f5448b8b0e945741e47178a2a94772eac58b8be684372f445258b111476086c5ed44098b0e34ac3d28408960f02ec09f8d1a853730bc14d87e5161626045838b189a631d543a9874d000644a47ca4177800605dc3ed8ebd000d34b63c38cfd8bfa1c1c046859719fd2b9e38f807a82e705cc57345558b2e04c400a8a9120de36142aa4c1999fa231c0c347d1983206723b3c767004a0ed22e3c5f30be2171c8a444499f9e10ec7df44438a6e1faa21fc7750fa210f621f8dc7089210f42218dea94eb29d46968d311a25381e7038d119a2210a421d8fc69c0f3ef46ed842f1f71380e2748e02888b18cc45b84290c8a0014222818d1cf1380e2028dc69be310ec2178faa888b3a142148e86887f371c222843f086e381a222cdf1088a3fa2700c74d0d0635da369c6d31a85361606780a4984b125455087ea9297087c4a541bf838e06fa56bcbe1174e2b5a611cef3184636120ffc1a3024e07fa526c86d04f50a6e6128a4c83df0a6c0f74ded9c1605947a64dd3a44600948c48dd1a19606826e3cded1b8e10e421d8e0a9b8f380c22090029a7716c42d984049a2337742118dde982f2c4c04283e51d192f2e342839a95ab092c61e828315aa0d921bfc32d06fe1d2a591cfff07bd2b1624b8ac482e72fa44cf817316452e9e60b815502ca3a9474d865b1d5d28f65e58178946718e47c08178860b0d8c1828ba71a75283613288ae940f281c5068a3d146634444b14ac586de2b12694ce011a7a34a40a88d3b9a7635fa30ac14101a9184e45786150c2536f647782411b7a374c53d84231ba105ce388817286ff1bfc1bf4bc18b0a2f0254fca9f072d0e6e2d7849c85e3101420583e50d0a360401285fd07360bc414b812d12f5184e3098dbb0c22371a30ac8af02ca055475186151d313e662028b21101537be02783b09a8f37bc6a38df895fb2bf455f4f979dae412402785fd20d53b5e1d88369010a02326f6cfed1fca111c6f6404b8096102a475c40502a5184e30988ea9b7f36fc12082471bad36fe6e082571ee92fe65fc836306be3b5a5fccbf91efd237e5db83f9171d22be45788de91df23bc6df4f95893e093a77dc26f0f3f3d340a88efa809b0134202840b0ec61e7a7c6c025002a04b27c4c13106a53e161b18efa9eaf1cec3264ee9856a489a72cc4b91339373601b8152984b28c47178a42926720f4835929e84b7096c6e682491265096e12d8247184a3e5c32d8f8c9b63095c12982471ead36be6d78db1084636b26dfce591b7d0f6617b83d8827305240a881389cb336e42118dba9b7b091c477c8ef087610bc7c248ef91de3e226dacdd10846374a499cdb51b791fae49987ea982f305c709c15106c6364a700c155174e0c12694cd2906092e9e21d84291dd12c4e025804d06a528fe3178639174e2b5c51f8c9b162537367008dcd0cb6384a72bce59085e395a689cd2d1a25060e0c1816f084605c27c0c5bf17852f2e2df8bca9edb1e6c82b812906a53c9628e81ff880207fa5e0c5810ade2f0276fd1c123b60d4a758c4e902a51aee35d900f1f661afc8014e678e120fd2723d173148d2c1e08c8e2e945b2c1c13f8a2c9c5f0ff48a58cd09bb309fc5184b05899e2e42515ca2b173a086c5824bbfa0f60d540249054975f3e745d74b97972e15cc2b08bbe972f2e5c5d04d3f817e0a0a68ec04b0f7a00940964ac99a7e0d4a509c71308de166c1fe86070dda3152443c4d5110d112e268844a940318942fb897688970fe4209844a8e471f64830910488f72dec23d8b7688f31c843918b4688e711cc23c8e6693371a5434e8ae0910b3db4528485197ee2d823fcc07f016e030c19082c882ff214c0bf457595da15d41c3478ba05e2992050c0bf01411ba627b86e88cbf0ecc73f8aa6870f3b7c50a41ff83fe0d52065c58501950226044888881970e1c065838d1365189e2cb8100883f0bf4509424591ca2c8403041f79112049c42880b883eb07dc68e81f513f5032e1c380cb1569051e08c914a81970e1c0a380cb0489051e1c381470c622ac45598ab70bf21c8487d8693236a21dc43e899b109a1dec346865f155109165588f650c4e2aca0a3c3870196107c345820706260b3438d863115662ac43908cd710ee21f485e88391ea63a3c564874f19a20912065c387028e107c065888115562acc390911d1561032e1c3863101961e2c0368eb1155e2aac55987211bb11e2e3fc80cb070e107c3188207156e2acc39088850f1609f450047f9870e1fe40368eb11566189c55847f981960e1c20f8631040e0c4c063871f1e4a2ac23c5caaf15562ac43c58aa8819718c41c3841f01960fdc3fc8ab085ab0b547be4ccf975e257c5b84ca19c5e04b25bdc4d519412b961c589fa95b3283c1dc8aea9593081c4bf874f0c6221dc41c8ccf07ee032c43e83130d16) (q (ReplayFast.packedGroup 6 0x23340968025117d23362c785970e6645920c2c00b0416041c371835501ee04b40828bbf0d0a080c178893b030a281c105812d021200940f68947119a279a4a3c7330949061607b88c70016080c10582f1020e1b8c1aa8bbf030a24ee0968109020a0094342858f0b2e1ccc4a381ed0ab6411c706879b1a511b8e199899904aa2f42083c0f7020e1b8c39ec64b21051b8e08380f70016082c27486e312761cf414389e6940f2a9405d879b01a9279e255820b04060bc40a9891304de37f46218b0d18cd1cf6012812d0e7a0d5249dc107137a1b8e00584e9020e082c05380f704060bc43a6871b0b1e1ccc371893b133200a41aa8503020a136c2fa89e7128f2a9406781c1128d279e274820b014e07c41e889e7122609bc05f906f158e27ac503880f1991281e795842d1e51203e31c880e93d7444c3148ea893cf0ea42748d2920de2a8406880bf063e39d431189a706de2cb24d3c711171107b6837881f154203440f6493b841600940968d1b115309bc84146e38b1e2cac5df87ad0a860ccc1a8813f01761e6c0e441078016082c053820301ee0bc42cb88c7020e1a0c454893b0dc626640148355020a231c2cb88bf154a02ec0678bc90f36373245fc3d1117d1b8e3a68025025a1b8a49dc00b041603dc2cb81070d0622a4463820305e222cc4cc802906aa041445f89a706063ad245fc8bf119b35a406a48bf81aa01c4137826114e62fe46338ab10c522aca459c0250bfa04b41aa897b0dfe1ec41f58ebe91531d3438d8bbf0f5a1c2c37f8709066626640a18ebf07d624ea083c00b01ee082c10182f109d2041c463859703091b8e4f3837f86aa1bfc385897b0e36346c489807104c202f45fc90f113d6280a0c2c2650c9a1e7a083c597177e266432682ff087903de00581070d0603dc489807104de03cc37140f78e9a041c341837f0016082c1018e8d0bfa1a6438d80f706661c340c2873881ef1d34083868306fe002c101820b1d1a009407b88cc86ff1f2c325837e90931d34424418592f60ccc38d8025030202ec1b288b281ef041c005820304163a342fe8025030a22a43d88c1708ca118c1f580a701ee0d540e486ff17920d9a07bc2030d06009410586990e360d4445980bd062e0a5c07b8e750d9a3b5a3d8c6830f620d62085cb210f62042a459c5fd0e9a035429b851d07ea34a4232846309d522a62fe80250e9a1c6c09f80cd0176033c14b809f10161f8455084eb182e054c0e4835112e5041e005820304163a342fe80250d321d3438d8107117e0ccc38688b3004a050c4548025119b050c65248bf840622fc489826f04c203cc05e80bf052e00940a186b505062e0c60b85c907a22fac2e48ac7161a18bc6498ab2917f00940a18d1b004a050c2fe874d0e360d443868ca5115317240bc80d5161a1d0c45741078016080c1058e8d004a041c19988a91167244c05d81809153002c101820b020e0ccc4bd83650e9a1c6c34c8e8d0bfa1c3439987758c9a28323a3c0cd01760c7a0c0c18115490d9659587b70759041e74681f1020e0d541cf8d1b122602f405d80bf052e173c1b2439f9d1a1f7c05384e906aa0ea40128699027e2cac40a80bb1eda189c1cf8543072d189e1e89109088a1556628854f9d56264a222c1c907ee3aa445d88b320d107261e884451176381a083ce8d0bfa009434c874d0e360d44386873304ca193408388af122603cc05e80bf052e1ad45c18c1d182e2b1a083c13f0a8a153c05d92231eda1dd2005c35320f6041c38586ff001604c401e81c922ca165c77091650aaa189a0e4c00b06a604c401e81c9208a163c06a41c980160d4c098803d002a094483d83350e121bfc38581070e8e02f405f81c88e8f0ebc09f8c7b0ab30344254c31f11510ebe06680cf03930a5c35a8c26801741ec1a9810704a20cd439f818502521c2437f870b0e9a1c6c00586831276119423184a9208a17240e48cf50ab202f43558f6d07620ebc1394559814e0a5c11a82750c96165418a44a98e3641ec38587090dfe09443a68683127615641a98ebf0a36087a1b3c13f0b9e385a005d07b06a6041c12883350e7e061409486ff17aa02f405d80bf052e04fc2e78bd106ca04a40538251052e002c06a874721460c561d48bc11856283c5038789142d002e12882970252029c03b84e907a206a439f85cf07b608dc2ae851d046a1ad41418d290e8e2fac0fd800b119a29fc5f341fb826a05441578ecd1dba3b5445f84a8826b3c7c79986bf1e55002e1d491131d5238e4157815103f61c4418a83670016151c868813516ed2fae6238c93156d2f9e75c81511e252f6e76d81511e610d9638486ff1c2e0fac35a836497ab3db45ea8f6d20f60d4c12883350e121d3438d904501aa146c28e87590d0a13a456a8d2897ab0d4c094907b066a11545264bd391ae381a526c64d149a09d25e8c709101626625e7cbf325322faa586cb0d188d2eee61c8f9697570a5c6f74ba19742000a4f5c9eb029a390476782a71d951a9e39386a6974731f43c34ba18e9a1ab4054826d04d603625cfc5fd1dae41ac35a480b88c6202a5c1c5fd06c92df6388871317552c3e5878d3917a631cc5d64b25976615dc5ec4b1798e22eaa4d0c9a117e22f7c1e0872722752c461ff8bb8961f31c45d94b0d8b722ef43128bba95ff11841fa48fb82e623ec6094ae989ea) (ReplayFast.packedGroup 6 0x218426a847b1455029e72d8335040e2932015c00b0056356c015800b07a2029c09a835306aa1c1437f83370292244c8fc826f01760c1c09f88c706fd052637f90a30196044209ac3d1019604d4489803d1c7e35a4078813104de09840a48e55118e2fe455c414981961acc84188c70d76293a09ac0cb00e23954088c8c707a2235c07dcde102ca3cb2038c07101a9029e015800b0b2e029c1a983551152082c19b81f1022203ec583809e81f7233468d813f244623342c78543027e03346a787471cea188c1d483d1039211141fb9069199204d451c40a78056165c053803d115204c2072c711134e18e423783e10b361832053c02b06e2163c2cb873307a2002c053820b025a0bb401280e5013e02fc84c82d681cb1c6c2cb812d0b1e1ccc07d90991c85029e466859700e20dc42c7873320f62b24098870b002a010c05381a704ce0394188904e814f23342ae83a909d234a48a083d1015e0dbc7548e39072e188c509911316e60aa45b8407186e22efc052835100ed00ae00581a900560f440a48e5500e20d4c1aa8a9f04161c2c38286ff066e26641f184a70202029c0a18bc106fd01c60a4812100e246fc873817680e304a4090802b029201c46b480fb055e080c5058699094e05fa157cd6902421c6c15185af02ff2f240bbc13f01a901c6090802b0292002c065817f02ee01c406a417f825200ac0a48e5500161c6c83d817f0e161c1437f8999122603c40f584a701760c54090813f0dfe1c2c949417787a2050c40a845511ae05da0bfc12107a2032c83d86ff22ca235c06a881502ef175c5ab4149875200ac005817f0406082c746802502921f7c0538177179204fc68d818d81e6244a0bbc3550dfe45940388d1b0b2a00940f88b2b245a150c313414982fe080c1058e8d004a00ac005851d0a3605248df80a7013e439c34484e5027e125483e8d288293146c0bf820304163a34015871b02ee35a407d87d50fea05241e8839e8293009409f80cd1ce903ee1e880df0f7e052407d818d117505de0bf820304163a34015800b019605dc038c91300e209bc62441778a3a0d4401283d10e360abc69483eb07de05dc29b85950c960e7e057839793d622ba157c51d07a2050c2a1845517a505fe1e8802b0016032c38d835320f632cc09485150a3a146c38286ff066a26640f59165055e244c8fc80f3017a02ec81c813f02fe235c11a80cb06c20e5c1f5839f133e26044ba896318da265a1cfcb3318820e7a1cbc54f072e108c1cfcc451cc10e5e79481511da50d9e5ed8361085a10e47dc43619daa054479542afa0f61bfc8b283530a3a0cd438487050a361454094871b05460abc8ea809f06230c0c13942af8b2a0f44065903911ae0c4405742a38faa1fd413d402b801600ac0d4c33312f6123c09080cd030100ae005802b03e2080c10586991d1a00940d4891304de03cc05d813f0546129c1d4874b055d0a8e0d48913017600ac101820b1d1a009409f800b01e6098413791f903e20ea415187df162a0abe065826519be40545e742a3804a02ec09f86b3017e07c41d480cb0e360d4428e82a306ce37f414183d1055e22ec88989eb1726337c7b58361157d0d9e37d85890a8232c425d845311f50a8e012813f07a234c41d4883d0b9e0d9c15182af97b62c3420b41a98056080c1058e8d004a1a640d482af06aa0e5c37f83e31a3604040a142af8406082c34c83d106a20354012871b028604fc06680cf24461d1c8738d311cea1934399883d128d06a60158203041606a40f883a907a202bc151cea9222627ac0fdc5f7134d06a6746802503e20f4438d8143027e16241cf8545019e488c873929106a2146c698872f0eb100ae1a9907b02521bfc19a802b0352244c05e823504ea428c32641a981aa029403bc0cd017612a2015d07b001632cc1a981290056244c05d813f23f21c1438d870b0dfe07ac05d885301e203cc19a807707a206a435980bd046e08d413a864d0b1237f40fd83d11c72444c5f582af02a21a6c61b8f1d05463c520fdc1fb188e105e76c81511e5d00ae83d800b066a32cc01588e68623150c3b383f4860702f411a402b81960d4c83d802b0a3a0cd4094830304e6293411a8589017a034427782831a510c0e065870b0056147419a8709025203dc6948a4d0b120a0c0688e4a81ef13a472c8aff1339014e1e88179015e22bc62386391d5100ae28e83d1208a02942c4854324462f4a005c74d00160a8472d820715061a1c38586ff0e120ccc1628abb01ee04c456480150056010c16582cd0622014c06a9045014a0c0c25240b588923782029c58f00a602d40d3904f04cf20d42ad41a7892e2a8469440b589d234a440f80b480c70f440bc88af00c602be057816502a235ea057ce9f02aa3662031cea90c720f84750875f1be5014e2cb858f0a7e150c05281a72446105c238908304ce0f4470388ef1176014c1af82df1ed634f472b893f00c617040574417814a488c2c78543044a06161e88e0711de3aa445d835f1ed634f44a083fb15f903de0058e5b06661c2c19a8a8302523a343a682070dfe0b1419b87090d0e03dc0c2814301a90b1638d891323f203c405e82c4830b12941f58107882e12c207bc00b15061a1c3a6851b123d002e07b8185119a395407b8185119a002c10581070dc60d540968105177e080c1788a07118e))) (q (ReplayFast.packedGroup 6 0xfec1fe8b748353326c5f441a796321f945214149829228c20cacf2b02ca377a0c2ccdb0db506063d6814282ff1e7c58681739e96054477c41638ee63e7450c41018782264a07fc19522fa3e7471e40f1839a2d5a053cb250ad2217a052c0cd0e8e39d2050c0770b9e38342ac40518e0e31f434c402b929a087476b400b801600ac48991f901e202ec03488fd01e601440538f890406081c137823f01421e4420240a18e9602947c480790142014c2c288d6814f002c015891301e6074c028c02b122601a40288f89040e00ac48980bb00d201440528f8904c209bc10180f3017e23f48fc8d31017a03c4005871b00f2029c646832d0dfe0d547c687bd020203fa0adc4231f8504c621684271f7904067008c4881ff0a0c35a836713d6444c66f8b9302a22afa053c0a51f1201e42ae871b0142088470084050196235c02940a5866625ec6ab8aa481433e2403c80a1014a0bc406588d704ca2f6a052c05320a6235c34280ca81430ea420280ff00a501e63d6813e80a70d845ed84391da2054479340518056244c079800b0b0e16a4330402b805601e40058051191a00ac199897b06ca09441058e5b0e3616340968f8d00960414143878300a600ac199897b04a2082c00580510b1a04b40828aa51cb603341d98783191a3e34143804b06ca1d3c38d87471cea1d0c26d866d1a8634a2028c02b00a201e64bd833300e30d9406a405180560ccc4bd836504a2082c72d800b0e3601440968f8d009604143c18aa5019e41bc0538053843e17a46944051805625ec28e800b0b520ccc1b282510406396c3a7871b00a2087c247830f00c61b4c0294063894209e2028c02b066625ec005836512f614742c381210b520ccc72d80511a52060438d80cd21d601bc247405192f6269412882030e7e0ccc3a7871b0e7220f2015c00b00a2003c00e80c1018a00ac09685a900c6163464685d30bd9018e0288c5f01aa014401080c5001e007405b802b025a002c2c380370a3a16a462f808500fe028469484ed1796032c49540518016014403180711cb6081c5418abb066e0354242813100863e3456483d11656029440a80bb019e17c4087807909da0b2c24e91250cea040407d8585069904061e888bb11ae161471b815b0ebe05947a7407180c601c41aa86ff214601c41a9835504162664382820300c60144005871b020208840b1835312d20d5419b83d11656050c45980cb11ae1552080c163066e04fc053c0cd02e501c60288f8d0096018c03880d500a23e34053800b09be018c5df904502061c2c37f906f020105265db87e5161501c6028806300e1029e031815300a23e340058a910be1018e02880631506045472d86ff0e0a15741e8800b014e323419690450ec6188c0578ea9222604d42fb8e9312ee3cda053ca83040e2b2472d8705157615741e8800b0b261d8c05381490bd2381c0bbc543015d05262ae80a707a202bc1ee83910149029e75488d70c7a167480f8e930c6e3cda01cc5410071018e005806306aa0cdc0a48c8d014d05260318355066e0d4c101820b00521c2437f87050e160144005871b0b26346c09f8149019a101411081738e8e193473a41499656150c09f83f50176027c0e485e91a86120c875821f0ecd018e0058063191a411402883d1015e0ea42ae8ea913d6284c340406f8e9a01ba09acea9222627ac088d16701ef17dc303895f07fa2c9a031c0511a3a01441e8800b01ee0444031800b0b561c6c3a686851a8634a4550849482230dc408a855d177e0f740528103064a1c241a891050e8e04b413d80150c460ebc06588d7053605ca07bc05101ee15741d483d1015e03fe75488d70c7a167207bc59306e20f44005871b177e150c05281030e0a1c241a880cf025a00541ef80f70196235c70385e9054643aa07bc7b1075d014600580511cb6081c5418d41066a04a407b8485149903de028800b0b1a2a0c2c3904507a203dc031c0cb00c503de72d87050b5221ea028c00b00a203dc07f835481ef002c02880f71dea035207bc0510016035469080a480a3002c2c3805106aa0cdc053c1431a350146005858d0b0e16a402880a18e36087c06583d1208a018e46b80ae80a734a460785ee80a3002c2c390450a3a1454090858d075201440f883511416014c03185e701960f440b98a3d146602bc94c8ea880c741141e8871b1a520fac1f780030ed5014e090805106a2002c2c685870a2a04a438d874d011a1daa028c00b0b1a04a4029907a8017002c05b89a51862244c62f80c50182173c057817918ca16e447f402b98be346a005c00b019600ac72d82070e161c1437f8333058a014403190a30221018e0158a83040e014409880431cb61c1438583330dfe0b1455d800b190e13a456483350aba163c35680a11a52104429d8aa100c6188c1e880af06de3aa48898f370e22284c2fb877916e6211469a40a18b1e150c05280cd046a13a40c240518056396c38282070e160ccc37f82c515762a0c09480512146014e19a8a4c80a300ac5418e5b066a1cfc38282070e160ccc37f82c51576002c28e8053150604a428e851b014e162472d8333066e050c6948705040e01441418ce50141014e72d82070e162aec38484e901ee1a347c3405187a202bc75487111a520fac028836f0b923cdc0bc8053188e188c411827322260bec3bc8a45108a) (q (ReplayFast.packedGroup 6 0xf9405c83f1004e112409a8e5b040e1c1423ac6ff058a0a8a09ac4e907a204c41cb84530aba04d2224c4e900160f9405c83f10142112472d82070e0a1bfc16284750b1e054a23ac3f10ecd1126274844900160f9405c83f10142009c1e8829d08ea11ec703826f06a610dc4a39045085511ee00580b91c72054c138826f01d610dc6154475889213a400583e501720fc4229802507a215743a1813505fe381a224c3e5014200ac06588d707a213a425d8fcb1faa108c7e240a1802a0094013802b001617f4050817586b22e0c3ab8687052e02f406680a31ba1056e75486812226105c38885f709ea1cb46408c6e814302840ba800b07ca02e40ad855d060e1ccc255415b89d2028400583e501720fc4229874d0fd6056c72d82070dfe0b120adc4e907a204d4098c15b02623ee421c8fc6826b3aa4340813507fa41d41c340a182ea0f940508eb104de121221bc353128e12aa050c17509d2188c1f2800b01720fc401283d10aba1d0c17f80a11506045470380f79d521a0488983fd229603da17fc9130b1e02ec7068fe681933aa4340841703ca444a050c71b08ca05d43a1844900160f9405c83f10b1e02841a882ff0eae067c68080c881430094013807701423f9a0bac3e502ea002a1aec6310e3e331485e88771c562bb483b8ad885ff11942fe8025004e2eac066813f147505d605c84e90c9a165c1cb402b87a2002c0158031000605d42d98d251d8e0f8c1ae8d150d5905d6015881f001600ac01884c7004e0f8c1f78d09017205d417f843722ca192c37f835512c21adc3c78e44886f009c78391a90196235c0138f0707c6005426383d103a63eec7cd89610d6e1f5c05182eb1f7a39847d38475054e289a17fcabb0f6105d601580271a120f44005803100060bfc35683ef002a00c4263871b0722412425882830eae1a1c39980a3122620f40ba827285ff19340138d09002a0bfc103827485ff1934005802b07c602e40138d09002a131c2748597118e0e7c07582ff06fd00c604283eb1d8d00ae1e8800b005600c40018d15086d06a658c8add148606a45d6435d8d0a16cc68f835d088b3b1c2fe843f84aa202a21bc00b005616cc38d806f0d5900c6015800b006210dc19186f922c910de005802b010a3b1c23180cb07ca02e446b80310d120f442cb88c71a2e23c2018c00b010a3b1c23186ac8057002c0158031052339548b286ff06aa049c46640699d521a04889841709ea17dc70f850e806300c400586ad0522396c103806911121012148c39100160a442028d3b13b6049c0d2429180560e4448984e907a200c4001800b0522054a1c8c0bd017e1ad2148c6ad0e3602e42c7806920f60d54101820b023a063463e83911d8d0636356808d0ce6199c0618b9e80d31c2c3848068821741a45af406987ea31f4763402b80d2081c33180691cb61bfc385820700560f44018800300160b1414884051d6101a6005802b07a200c40018069021606321f4c5fd0f610636148840514ea06341cb410b85221c6c36688c7080a054c239891306a641ec05e80bb017e047438586ff21e204fc21b406980d2042a0bac3510349042e005802b052213a4202839680d3002c0158291006213a4475826f12260d4c83d80b7017a01a4359811d0e161c2419a8ec7052e3e641fa402b801600ac763810b040e22242cb402b8106003c00e80b70182030c06287e718be34942c887570d6a472449580cb1a6600aa085c175002a0094013800b0b2e049c05c85b107d2042c4b089db034910c621882f51c8910c635a8e4b1ce905d600585970b2a049c2d888a10c9a0d5468086ff0ab6132460086b5017a05d2064cd830ab5015675488d70d020ff4573403180aa002c0428ec7004e00c48d4820709861ab482486871f0d015600580851d8e0f9405c8015004e130c1e8843100aa03242c7843e87bb28bc16bcaed15ee404456c40798e220b5a02ac71b19c2002c0428ec707ba0d5483d83e5017211142cb807908e61b3402a84c3049e1aac6b48e7488e7054c137839680f3130c35a80cd00f247242a9444987e61d34127444587e20f941c887330e9a1d9a1eec00b010a3b1c00a86ff07ba3afc064802708620f9405c84c307a210fe2558437885613a427586cd01e629d2218c675053910ae0a9839723f209c4134826f17f230ac50143dd87ba002c0428ec707ca02e426188cd0d6a03348e443dd8016021476383e501720f742c74417955a0f14577415b9fa6056c7e443dd8dfe002c0428ec707ca02e41f88025004e130c670855b027e093c0668669119a2eaa1e0d17d23050ebe4cd8ade873f10fc8768278872f0e7c21883971fd210ac7f1439f98ce314c7f2842d1fbd0e5e21b84251fed0e46399847c860b0c14477437f84ca101463390031fda3e4c55084731f0a2bf21b7cde31fa610bc7e443679bca3f1421d8fd486c3193413284bb0d5a3fc21a6c64d04ca31e20e9c1c903a62eb2195c0cb11ae069a18acbaf17690c46388888b253241a43ad83fd199d0bc646b85790d010b5e3898ce9145a2ea2165c88b10222ce42838a24855f039438886ed0bf2132c3a282af0c72180c62a80aa855f41a45098f1a82233aa40889112854709ec4368276834f2c6456e8be90656069a11fcfbf047e3e7a14dc1c904cf4abc6198bee847f237c0e48a2d03a70fe41fe8b868393) (ReplayFast.packedGroup 6 0x22600580311d8e1f9c69285b30eae2524041800f003a00ac76b80cb006a031405b84eb080e0afc0618085003e0f44325811120de08d410d89131a2100d64a8892d1286173449a4031806a00c4747800b00620a440158035011e032c46b8021004e0f4414e809507ee0f8c1f38089185e06a40508883029e05d42fb862901ba31a2050cfdb1f4618a40d38175163d022669d83f7024e0e947928355033e0c940b680a1015603dc4418711011218a452487e517dd02ae7ed8fcb086a3792050c0eb03490256013829d01960f4405c873d11ae06a40988883029e0ff40ba86291f85023e747805e806b00c401583d100161c6c311864b006a2aec02f80cb015616cc344808f07ee07fc1f283e3185e06a400187d5093602546ae80b51106053c050817594922fbc64d8ae2811f00c40558689001616cc0138abb0056017c14e80cb006a192c31183d10e3602e40d48131029e0ff468787d5206a0fac7dc8e07011e186c1348f7a829f45845db41319f8a3e8c1fe81a68157002c0188abb0056017c06580350c96188c1e8871b01560fdc1f283e3080a34ec001812711121f541aa819f04de0c940b680b5011203de5f2869d17d102264418089011e20dc1d080dd8d3a2bda05acfcb1faa10bc6f240ab81960f4405c8c2f035207247e2808f0143229434e859b15ee11ba047ce290d422fba02fc015004a009c6c0868307d23b5c232829717ba02f446240358c96188c46b91131d52032c34185fd06b20f9405c82f10d02418c8604031804e00ac1e8800b00be360406580f704aa00c401a83f703fe0f8c1f380a1069a02d4055828d011e18e43148bed148e2c7464d8ae0816b0f447ed8fa301ba05da050d1131d5218a405a40358056017c0058031006a0282055c0ab147102861e880271b0203dc05c8255014228e40558e891f45028605c80271b0203dc12a83d101420a341fe8fc31f36037631486391c8e2fb2050c3d1101e3f6a01ac00b017200ac02f8d81004e03dc018803480f317dc30e8b850c1100d675487110d02444c1fe89eb1fe2229409890668063017c00580270056360407b825507a2188c0ba803103fe01e40a7802b00be3604005802701ee00c432683e707c607fc1fb81750c4600d4047c131051a41a450981f10aba10da01ac3f70c46360401380f707a209547d1803503e2183c41c88610b3609bc6f283e31f9601e421786c3014100d61f2800308e206241a182371ece07544788493091639947ea80dd006a023c15581fc834f2edc6ec8b0a8063002c05c81750c46017c013802b1b0203dc12a83d100f200c40a7ce2b147228d4237877b09aa1b0c055c69516b500c60d3800b006200ac02f8d81004e03dc32680b902ea188c12a847107b60f440558fc51f363eec098828d0cb612bc22f88030f8e053c5cb8a12829f10443da80250e361ccc41e814f04de0d446ed815f1d21053e7b182851f4e09c43a38ddb027e3a82055c175034e00ac02f800b1b0202e4311802701ee0f441fe828d029e07c40558c750629053e018814f083247e424b414f804a009c03b8de5027e3b740a78f32851b2ec484741a787a205d401281a7089241ec1378e07244604fc057421b9f8a3ee47cd8fbb1ef6196c30d8b60815720e44308837234a0ff42d380ab062a2dec59d41a7801600ac02f8d810c9a02e40ba802701ee09542d983d107e2374c10d8733034e381a10dc3d1001602e4703826f06a641142c784ab0855069e0128021004e002c13782ff1d8905d6311800b004e017c0158d8101ee05d41fb80b482eb002c015805f1b023aa4311802701ee02e434083fd016903de103830a816b3aa438891131c7222942cd80a10e2211bc1548af681432c24237405f81420f8c02f800b01720f44018800307da009c01580f7016a04d472d820708e904d61e8829d026a05d40bbca390c5e28fc5f0417589d218e43148b8b07c22f5c2678fbc826b3f0c7ed86c1122e0ff484740b593d604445418115016903de05083ef00be002c018802700560d645c18687052e2f7411280bd0cb9017e00580a107c602e431183d107da193402f8a83022a02d40188003040e396c37f82c5017212140bb858e8193389c5f08be3180a2f3205ac6810af603da02fc00b0056028401883e30192009c14e805f07a2002c015864d0172188c08884e9090a07c41378135062228e451a8b390ae602d209ac13106cd017e005802b014200c41f180b901921934013829d09d2188c1e8800308221c6c2ae8743181e20f4192811100f2017c0f8826f06ce04c415782ca82632be457b86931c51017e1e880b900f20d4c08a81311c5628e451a846f09aa167c0ca805f089d04c60988fbd1f82086c2ed8f2682630ff456583fb14421f945b8411182222be41c38af7243e2b62064c3ef002a0094013817480d31a0420b856500d1028600580a107a204d400180c90e3611ea064c0c9026a0284015800b017211241aa8115034e04c418386fd0df60fd2098c4e907a2157409889eb01ed069e06584bb11ae30bc1e884491f8a396c83d902d149e0a340d340c987a204d400180a100161c6c064847b9a7610140938a83100903262748135089241ec064826f02a511263858e668193002c32687430aba02e42748623026a00941e880c91c0e09bc65182fe8193032407b8cb1022a1c241aa41358016))))) (q (q (q (ReplayFast.packedGroup 6 0xfbc083400b8e36002c01585ad00a6087c03491f1091e16b438d821f23e20ccc128878319120344127830f017a25ec0cb82030e9e0d9491f80cb080a244c031864b0faa098c56285f30bde164c29d830480d3002c015871b00a6022403482210df21c148b28355024e164c19f40698056002c2d6871b00a6087c038820703e22cbc044818100ee192c23491650dfe0d5408a806907a2056c057408f8882111c7de407787a2032c46b8077024e33dc0524089801600ac2d6871b00a6087c0658c8d11ae0f440448689044231dc270800301be3b1c23091f910d502260158c8d00e2002c2d6871b00a6087c06588d71102081c59781f107a210140e98f9b034e02241aa811503a630bc195829b107e19e42bd85128113082c10385ad066e0d440cf80b5034901c61e8800b005616b438d8053043e032c83d88890e161c1437f8d0d044245940f588d700e201de2028593065e08fa038c00b005616b4029907b0e0a222437f9165185e1c6c10f80cb11ae08843b88d0d064a1c2c1e887670656052483d870b0e361c1437f81eb22ca0cd41a981231112032c35c8237080a0ff47b18f9b1f7601c43ea86c90daa3ef409880e91f4d01563cf815902d23ab2029c0550666094410184a112f6002c1b2802b1cb61d3c2d6871b00a61e0c247817b017a03444898775191a142414185d30d1e17bc4f6848b090605e403b80af21021ab456b808915b61a6c09a4089974e2d6a03bc6ad029d014e02a833312f6002c1b2802b0e9e16b438d807700a603dc284841b02b602bc47e80ab037e13b46c6405380ee002c02a897b023a094410589a5011a0ccc1b2802b1cb63b1c91f8c8d0c9a023c6c084050112244c6b488fd00a5022612884050666080c250820b0e9e09e474b80dc80ef002c02a897b023a094410589a5011a3b1c199802b1cb648fc3a785ad0e360f0c15b829300ee03dc284841b0112056c337840502ea0cb473a86fd063e34fc1fa41758056002c2d68055066625ec0ad836501aa48fc128840504060474105874f0e361d0c4998d290bce05e40a7c75f026b04d40b288d4826b3cf47a284291b4d03de02a897b0666002c1b2923f0c9a09942c9832f0f3d01de02a8333001625ec08e8251041626940468ec706ca00ac72d923f0e9e1c6c646864d04ca023c6c0807681bb396c38d8e75063e02fc07a8443073d01de280870d115e35a402d80770a9214dc2f84077880a0e5c29e875f01b9016e07b8f5480ab002c01585ad026a00ac02a8c8d004a0f4400585ad028601dc1aa81a50e160c9437f91f9065a1864311805b014b2b045514077801600ac02a807707a216b4646815b022a049c83d81f100d200940a180ae80ef00ac00585ad00aa32340ad8127004a050c1e883250dfe0cb431180af00b71a047549113082e1c4c02d405580aa1ab406583d111ae0d3202ac3d10056002c03b907b06aa07c408a811d024e0154646814300d2029476380b7122602ba052c3d1001601dc1aa81270056015483d874d0a121a142028c8d0406396c2fe8ad503e2045403485ad02b6082c08e8143029e02948658e490fd5056e4898d690cc1053e13780ae80d31a0475483fd00d10156005802b0b5a015409acd251d8d0156005807720f60d5409381f11cb60f443268265011e01546c084051f86074c2c2835c80ab0bc402a407780161c2463e8ec7002a00ac2d6813502ea002c3848c7d1d8e005419b8335064a1d3401585ad06a6222408a814f0f9e14243718ad502b601dc81e8661122501de20287cf002a0f4403b90cb1c92381a0a7c14f001505d6005870918fa3b1c00a802b0b5a04d4005802b191a053e3848c7d1d8e005419a864d00e104d61a8820702230cdc0d286e3033e02d605180bb219501c615182750606244a01ac3b915f500ae005871b00561d3c4d2833304a225ec7638e5b040601b41b285fd006a01c4341835907d60fcc26084a1016a1ce432586dd04d6184c5de8178816b00ac199800b247e2694763897b06ca396c03685fd006a01c4341835909820fac466855280e3002c015833312f648fc03880b5022217241b284ab02fd044605a802b001648fc2c740f782a23c0206ecefd02a23d4205ac07100560ccc12882031cb6128405a88fd1086197205ac0b50e3600ac199874f001626947638e5b00da17f4050923f04a200d46c0820300e212844bd8365075a065c46384e906fd02d638d802b06661d3c00589a51d8e396c03685fd247e02842cb40718056002c1998e5b00da269476385fd12f6094491f874f0e3609bc32680a10b1e01c2055c0d1223d02862809192812b31c459c40898e9e0eb415b81990cd500d6005802b0666396c91f80350e7a0224047c391122610c2044c00b005648fc01a873d0e36023c3688088811f1f0c17b911e8113002c015923f006a1cf42748251080a0e4413789a5066625ec1b2828b098e34a201ac02b00161c6c368802b00160ccc72d806d0e3648fc128897b06ca165c463803501121aa4202808f11fa244c275843c811f00ac128820306661284005923f118e165c4bd836517f22aac55c8aa9097e2ac2044c6d11c0613a4075826106fd00d6005802b066648fc2cb897b06ca0944018c26f01a900ae00580311d8e020c007801d005634943ab8ed7019625242d987e7057e021400f8407006a022439e81110269) (q (ReplayFast.packedGroup 6 0x2a00cc09500160cc4018804304a225ec10180190312017e39b8f39079a0cc4128820302fe25ec3c18105134a1c6c03681990dd6171c666922d0b8a0dec67a8263129500660058031008609444bd83310406006480d8188803300c4005833100860944101817f12f61e0c0828115012a18c439d805f00da066410d83cd0dd61c9400c405f8016010c01883311ab1010e018800b0c620cc404a805f00ee010c0d3801f004203040628601159a33520d3d01b0b5e1cdc34483310e3642cc0948121008a35a403281a70802127440d8ce701b21b6413187db06ed069e0148a0b045207b46c44045a166048409485af20361cdc1988d87080240e440d809f008a098c025d0d506ed010e04a800b0c6200c402f80770086012c2ba873b0782249c6b140438e6e1a2419884e1008642cc83d8acf0246069c0c29057218e03641318376808716ac3448043216604d47c687228097002c03b809500be1a2431883310e76012c83d88cd11e2292c1378d48809701dc04a805f0d1200c400588cd00861c6c3aa8e24808742cc7c6804b03aa4494021812c83df339c18e41c984c6206a03bc09500be002c0e4901b0b5e1a2401881ef09c217cc03b8129026a03b448540778b5e002c80d809509c21a24018808900ed07be04a805f00160724018873b0b2a07bc007801d016e030482b861483df16bc80d8689066242cc094812100c609ac1148a9b0df6080c8f581ee84d704a46a9873e83930c9c04a805f0e76164c19f8031001642cc08a833120f607c4318871f0e8221dc1358e2b039109ae38f874110ee0e8c41c8c751e8d07b636c8272826303b409881a7862e069a076c09f01da069a02fc00b0552017a0b4c7371a562484900840902a702c4001405f801600c412781f1216604542c2863100be0b5c715405fa17a1b9c39089a716b100c602f81a9012a017c0188c89134a093c10582030e9a002c198873b0e3634b439d809500be00c4644897b049e002c31883310b2235840a98ded04c205a41e788f50f3d054e4bd833104c609bc0b483cf02a500c602f824f012a1d34005873b00621fbc075c0db04c6097c0d8820b040642cc153812c8063017c127820b0406002c0188055024242ca02ac23f04e900c602f824f001618c4198873b0b2606c45df803100a9017e127820b04060254341874d001618c4198873b0e360a6c06d805f00a203ac4d2897b0e7e2c0c2fe85850b2a05a41e7836b1df6054a0b4ce190759054e47a80d481d70aac02fc00b049e0a6c06d863106621cec197859300be2efc3cf805f0016093c14d80db04de03aa02fc73b0016093c14d80db065e017c4bd81150e3e07c404a86830c621c6c63f874110ee20e41d181ed02d103ae39d859306622efc06a40db8416080c3a683310e361cdc5d1837b06ee17f409d8c311415017e04a824f04060a6c32b86310d721cec11b826b065e164c02f82790cba03ac05e80da80bf1cec04a800b049e080c105828b03ae164c1978683020e1c7c3a6871b04de0a443b8811d047e282c02f86cd02a50a46318829684d709b41358290852f0ea485e40db852e036a14dc24f0416080c3a6800b0c620cc438d826304c20a6c02882af134a3a342fe870d056f0dcc45742af85360aae00582a9a03618c41d4896e85371c6c127820b00160cc43a6820305362e8c131825f012a1a0c39d82a71ee202343b880b712a50a9e859871b06621d345d185fd0d0600740ea8d7719f90a6e127826104c618c4149c73b05230cbc2c98dec843b08741d841d7a166002a06dcf931cd63e947d980db03ae0a9c3d9428ba10a103467983e8850b097c13186dc84eb023421f8028849f206c005423f818230c463e814119a502562c28094846b3e747e88bc683d732e44b841d5821233fa04ac00b012a406c31881d503d5086e1988251040605fc446822b06f907fe4ac8129087e1cfc114864d04e907f6304859b10fa11e43a0409580160cc483d81f1216604540fe40198032331443b83a3012907f6318871f0e8221dc1d18095107207b63048bf70dda0e8c2868b3a83d7002c198907b03e218c40f58e2b217a1c845ac41eb83d61b9c3908e29134d07ae3a090bd10ee20e457c8e2b1a7238a20eac25103e207543908a190a4907662fb861e83ab1d0443b8839217a39b43b98d39143107263878778814b16a428e80a507e906c62d98d25088906a63428848834f25840d8419f89f6129c39f88ec831b48645b241018202287a0c4d1cb02fe2a9a078c0f11325060669e8941087618120bfc0cd053239fa0bbc993143e2d5c5a680f11cd105d65b482a9143d05a68be809482b32cac55281c30759053e5b28b3307fe435a0a4c2b71cfe0f5a09ac51d009504466f18fc308763f4a044c0890cc224f2023c111008e069201ac035143d04c627090531d8624f207bc0f71e2d041e55081ed004e0fa203bcd1f00ed03fe07f8d6702ca3a0a07fc15f02ba366207bc0f71bb610d47dc40f78882109c6ee404b9f1a012a074c54521c103762ae882b1781029e61780ff014d02d605a815d02a239ba05ace83029a3a7a029c5ff00a502966078e7b0bdd022624081d90bdd01de27f839280e32aa41e28aea805707b401585fd15a901a6899849c80c746fc6b4905700c6126c05f84011a0d018e8df8d69093d014e046818d01063b5a015caa103da) (ReplayFast.packedGroup 6 0x75c028892b0016206c094807704be08ac101873700621a2419888db0e3601140cf873f1e4a38c426e8065073604f435b8ce7015225c203bc00b1036080c39b80310d120cc446d871b06ee0dec86a8c31027a027c022819f1e4a02c426e80e9073501460eb81290242018c00587370662006438d892b00a1018e0eb824f041601dc00588db005600c42d7868900c613840768089093d018e2d7800b11b600645e0859500c617248e98f4b02ca382203bc00b11b600c419881d7024204a411f8055004e138a029c25f04c620ea015c0190056011e00588db011500ae005833111b600c434280470e6e075c02982a704560a44383824f04160dc439b8685025a040c1bc83d5038e00ac33e40538e9a0cc466a81210252014a023c00b11b600640eb8047185e04541d4888b1022069a023c0310d0a002c46d8121025208fc0298055040607fa021c581110d00c638d8031008e1d3c4d2833304a225ec7638e5b0406082c08e8043001602e46468e2080bf17f403640438062011c128820b04060ccc72d89a51d8e48fc3a780190e36002c02187870bfa017c03b40438016006402383331cb60944018897b023a0454101923f0e9e1c6c072878300da05fc10d819903aa010c1e686eb0e4a3362072c031008e48fc00c897b022a1d3c0218683159e16446b085c923a6074c2028fea819330bc62c846f17662eb41c18bb8808f00c400583312166206c08e80e5017226f400583310062206c85980e50e6a236c80d811d017232348bc804703e204542ae83dd01923412025c2610096415a064c1f10c46098c18883770786032408387130dca2df45ce8b6f099e0a3425641078ef2121c44b8679206e2c5a072c0470016236c018881b03e2406c00c81d3006a05d2023c03100321c6c3a6804700160cc4859881b0e6e036c091811d0406098c5d1808d065a24aa023c0310032011c072800b11b642cc40d8115024604740f88203047e0234763810722f20fa401a8c2f1ac21644125877908de17248e98c59112e166c7fc8bb3175a2e945cd8bf70c221fda083c40509d2163c56a847281cb011c01880190e3616b410f800b11b60cc4859881b022a04740f880b9006a056a05cc735065a098c54d40478062222409380b9034616c4103804706a902962688ac280ef10140e983608063041c4bd81150666396c12889690416080c0f889a50e9e1c6c32f81890062002c06d8ba30e6e098413185f50bfa19dc0468e8d1c2204ec4b883c300ee32348b28e4f0aba029413380a509d21de4243846f112e19e42cd80e5206e2c5c1f0860c81cb03945c04077820e002c199803104a2080c72d897b0312082c4d2871b0e9e2e8c046813b0bfa3a3432f842101b6098c00c8cfd0bfa23cc03b8de9043d02960b18e6c8063041c128803112f6080c10583331cb606240528297001502964d281210d3202348d1800a8063041c12883331cb625ec08a81f10032042c0528019020e0ccc72d825112f604544b485a9006101de0808076821730bc0e98101065e466413a8bac814b00640838251014a0ccc72d820312f6062438d821f029d029600c81070666396c128897b022a25a401880190e36041c19982510416269410186991cb625ec0c48121011a3a3432f81f1043e09943a7810b07ee0e5446c80a4821704040854079882601e2083c28b0016236c0eb916302d2041c39b83310e360a9c40d8f71177e098412f88750fb625c2153c00b06622efc1bd428b8516002c0838737049e296406d428b803205a40e982a70016236c809828a854f05a40eb81150016041c46d83a906e20aa4127820b01b604b412f8263054d0aa600c800b2026056a028c08d00a105a608384550552002c08388db0662006438d90b3022a458c0b480308553002c083873711b60cc400c871b0e9a075c2048cd5022a458c09081290bfa17fc0468ced20d603042e791090061041e005810705520aae14b881a8553002c083873503ae0a6e19881211536296412741078032041c127800b11b607c41d4817516be1c443bc8879108a0fec5c68b8f16f218a48c0428b875205d65af871102e9056e617846f0b362d7c13a902d1a720a2a083c15b0016093c08382978e6a0cc45df8a5906f5041e0eb824f03e2056c00588db0752006414b8683020e002c46d8203080a0cc47c68bbf0b260a6c130826314e90a6e341837b06ea1bec20e8b230f610a5e617826508de042c2cd902d17ee2d7a0adc00b11b61d3400c81d7022a458c0ad868322f22c0c01840518e9a45ac386822900a109e62df87a282b7075c094800b024208fc04688db0e9a0cc400c871b049e080c56a80510e1a1cd4326815b23a6172427485951782310a0adc00b0e6a193413288db02420cc42d4815b056e09e43a3921706f90a46114822b1755099e388826685172c445c84275890e11bc33c859b0c1a1bb42fb85111765099e4c58b39169e11fc59641ed978a2ecc2af8bd8829f19340a74077985e01dc5b540058c8a18fc00241d5975a2e1c5e18be917ca116463785fb1026203430b88210cca467c92841a7969a31bc5a04175a0ce099a0a7c59304ca101419781d31fd9010e0218b6a80630404018409585c217ca045cb6b16be05d45b240318062287a03bcb5f029e2d02021cb5f065e2d945998a01168100c64c98b3301e2022a00cc01911b6))) (q (ReplayFast.packedGroup 6 0x12d4310861f118210443488e231b0200a44a7813b03d641920e4c00b0e761e5434681070e6e18c40f882010412098c71d88c1007e00a44a78cfa8353002c0ed868d02e615fc31881b3198a06a40e4887c83b7002c318873b02e647142bf83fb03dd075e6578450820f076c0fb810703fe07940ff800b0b0a07dc08386310366080c17d8cc510fa1dec3c281d68407002c6b680c703e21c7c32141ff801616140fb868d020e16cc3188719198a21dc7ab8313043e38b4460869d1dfd076e2c2810703ee076c39d8595030e002c31885d11ada0ff47ab831308f238b406387410bee07c481541f780161cec8e2800b07f6161431881ef915638b20f2c3131ac9076e138826f018d041e39d85850c621934345810703b606743488dff0b6a44120edc107001638b42fb873b08f2161442b86310b2a05cc3a0887710fa21fc1d185d50cfe07940ed8d6d07fa45da0f2c21904d2188420990951b4210bc2f141db8e76165401d82871c5a161470a85c91ff23d6c7c84107801638b42fb85850c62041c0f881fc807f16bc01f840108c60aec24e402380460cec1148a9a83830f5c0e08ccc83af002c47281d5813a16cc4be81d5034100361008209001a23220eac1051969074e37c88b883a30b0c610417782ee325a0e4c77f1181071e1208bc683633f2430d8f82834f1a6c77141a38e9a1fba0cec4e1226237520c7c5f70f55062626a8ef082d325ec03b83330cbd058e5fb8867106d01ee1fd858500f5041e0b1810682631d3419887370e361022083d1d1026205a4083881b036d041e098881b02d206240c781691ade12641fd856d020e3e2a0c7ca63077e261a0c4c169093235bc0c4878b020e3e2c267845905b106260b481311ade1cdc19c874f097e261438c840882d3058c0b44185871a26fa0b4c73b02d247120bbc345134d05d64378cc482e70e2c53241698b0a1e220b1c81b0261056e1ff8510826304c4642414fa41e108c69a41318e76002c2ec412b8bee1d6c3b6910717ed049e34180cd05de087208bc1f92045035e0058ede8083070c093403f8bfa202a01dc4fd094d00b6895803b08ba00fc009802d0e0a00f41ab87550e0601041c98c57022e1d343a7829d1982331c00a8753224a0ed46658c3b08ee035c645818f132a09fc4bc41138e9e044a094c08b0f75049e6fb9030821718e40f24107851e3dbc0088015020e1c2489c8904820f01d427383de82071a1c1478dee81db424453640eb8e0e1c0425140e9916a1ee427d858703a233fc09540e59eee2b4c1bb40e1882e036e2099112819315ac86140b98e9a2452058c0831a4a1d5c3fc40a980fe0672031c063139d029e22e90c5092d0286041807f016e030c3f6409f803e0084300408b80161c6c3e6408980163a52043cc850ded018e0318b6a80ef002c8d3406f989631d2032c00b03ed018e17e8a1e80bf002c1188ee522b901461ff9184809701ac83d82051d1900c62c1857113bd00ae07a84ea803318e4509401793260eec57d400b8e3600c400b8051191a018c2d98d251d8e002c3a783330142396c02f400b802e01444de80170016341438d801700a21ccc0318457006216cc6468d251d8e002c19890b31036019400a804b22ca236c0d886ad04aa0d6c00c82370686098c136837b06ee04f42a190d507aa034416784ef030223bc01580e1071e1f743a8912f0fa6059423383091b921afc6e74065a2ca0db41f28f091741018e127800b00c60a5c00b4063802e115402840558b1a42c2029c4d50795014600b805100160cc4859881b023a02e2028c00b03ae0154029805080ab005c39a829a80a7005c00590b10b1a0aaa028c0170e6a163c15381c91c9d011e2d5806e805729ec6f88db4802f00c400c871b00561d3c4d283330016236c40d82030416011c3c38053002e023402840538056002c40d8203066642cc46d81890056002c4d2881b0416080c38d83330e9e011c3c390b303e2045446d803100321a140d4808d0bfa036c6ab813b117a097c13183b3075a09f433b842107860f3c0298e310dc1014e617810113a2121c265846f0cf21bc42cd82b1010e014c4d080a7161d014e152905c808f00ac018871b008e2db4005802b11b6206c10190b3066606240238031005632240d48d6100320ccc5df85910b92474c0b940478056002c46d803100321c6c023841b00a3076c5af40478056002c40d82032166236c19981890016006446d881b03e242cc01881a90202045419780c8808b0a3c32f402b80621c6c01585b3008a014400583312166206c39b81230406011c34480531a4a37141768597009630643c3883d03de155c87b84dd027a173a029c0310d12206c1988acf09c2014c0c290c706ed011e00c80470056002c46d81b10061014602280310056006400588db2166206c08a8123023a07c4101805500a2018c6b0803518b22d02031c6892166047440d8331159e014c37c8a9a80a32dac50f8b5f16ca2bec5b48d3904fe295c2824045806225b4015c02b008a0144031824f00160cc41aa820b0e6e00c4344871b19422efc1538971218e0a12031c00b00a2011401588db006203ac40d4051808a00ac00588db003200c4028824f041601946b0806280cb1a242d5813080c730bc0bb4051808a00ac01880190e361d341108d610b2217248e980f11e950116015801900c6) (q (ReplayFast.packedGroup 6 0x2d345b2872d0e2205dc5b4869d04f105de5a68b650e5a16a438c85bf043e1c445b5869b0f45037600680dd02eb2d940568b4081bb00340058b6516ae0374006854716c903768e285af0b7218a439385f70e22222c3bc9185134e1e8c8cd876d105e0fdc35186a501ba26ec85b81ad09ae108c4928929231618848d787c4824b0fec3c0895e807700ec42a8403024a0e62063c0c7107d054e27a85612355053e2688c3482131354084411f89aa177c43486c2815b18a41fe80ac822f0ff4782410d8bee05da084c71101cf1a6c63540e5906e149c7b940c78cf2143a056c7112309026e8e78a6080fb1354481407b8d5a13a4132864d0976402480a8b0517bd00c6194818e805339346f38f0f09aa0432006c00d0052003c00f80310422206c54b803180521cec0058794805300343188029001601ec1c68c150062438c4e04031801a00a4005807b071a305401883310e3618c403e873709f61ee445a8d2b02420fdc05c86a1139501f6006802900160e3403d8c150e3e18c43d089c280f700a40058631203642cc08a838d138215f40ba40318052002c0068631006238cc03d8877198a0e342c189c480f71c441c69197134500c6014800b0c62406c85981150f3a331443b83a3071a31c44e04029801a01f4014803101d235b424c9144806300a42c2800d15ca1264318809b0a96298a014c0291ada15f4014800d0c6201ea014c58500fa02b438f8d2b07ee22d408f87b909f61c6439b800d15ca18c4662802910ee02e419c8030815b16140068ae50c62026c531889f10ee346452e8339015901f60b9857f001a2b940b9863106b601f204dc3bd022d01f638f8cc50a4a16e443f83b9077a37fc449908909e219fc46788cb21260b8c07381af10b901ee29290e91e0901d665f8a1080631f8c73840298e8221dc41c91b5116229aa006c029010600c4006800b00fa1a3463b87f8805301d4006881b040a07c4859804906621c6c014863101ae036414987870bea18242cd887d0b0a331203ac031001a206c10290b300921c6c01486310b523a3406b80d900ea1a3413584011a86309203ac00d103600c438f800b03e2061403a8585029d01d640d82052166012434c8121203607c4318808d0262229c2ae8b0107ee305c83480751e8100c6006881b03e2002c38f80310d1a01ea018c00d103642cc024800b0e3600c4041801d00fe021461880c70ff2000c03e809b0b5e340a04dc7f5093501f6006881b00161c7c0f8807b80f60612018c00d0e3e206c10281f121660cc4005871b005218c404d8031203601f42d981090e6e23c42a680d901ca4642084c73b022a35840ed407d801a1c7c40d81f1001618c403e81848063026c006871f0e76206c10281f12166012419880290c6200c40a9812d177e3e34084818903d20f0c4638597112616d44ab41898e7635842c88e3b0f1a3d320a9c73b103608140f890b300920cc438d86311d1a09ac200855d1c761e3465d8f3b01ae16546d28737107a10a47a140318136003438f881b03e2002c3188185006201f62c281c880630034005809b103608140f890b300920cc438d80290c623a34090814f0aba00c439b80d701b220f403e8d12829f1c7c3188cc51c7621dc41c88508137003440d8205216601243a6809b2036047475988f1001a18c43a683310e36206c8598049011a32440f8800b02a500fe102803f1d19026e006800b0e3e206c8598049022a0cc4318814f1aae24140d4873b1ac2026c85e414f801a002c719874d103608140f890b3009218c474686990bfa1e6401881fd198a17dc43f8b4716a219fc06440c7810601fc164400d829e05cc2bf873b0e6200a43188e2d0bee430443b883912be4714346800d1ada0ff4661860b036607c472f400d8e7638b40b9857f218221dc41c895f238a1a3443e877b0e4217dc3ca87310c6216bc0c4809d034606cc18980c703e238ec006860a8347135469c90330d8d062639d8e2d02e615fc86088771072257c8e2868d0e6200a442b818903660c4c728873b1c5a05cc2bf90c110ee20e44af91c50c62215c0c481b30e4207c471d81a31181067e468819e831315fc860887f0cfe0622006c8c107ee00fc006414f9c5a17dc2c2814f0e761cc40148631062620ec8d691c4829f161471685f70c6206cc87d887710fa20e42ea877b029e32520cfc3d51972033c49740958d16206c10290b30e36220449085871a5616a4581819f012a305c8f88003242e449a0f2c331003a0304618891083b738ec3be8c711679072671d8ca9167906a639b833120f608148598f8d177e07a4432837a833b047412241538e763584662887710721c7c0c28ca917ee2cea018c38d006100a639d80290ca5041e00f800f0425026e74985631ced00a608380291eae0c4c345800b0c621cec71685f70e42054c2d584e1033a1a4404d82cd0be647e42ae82730e82086492e409b801638b439085f70c6207c404d8d6d0af20ff4815874082a7002c39d83130d1647140a982c7059a47e413984bf24422c0c6b64153801638b4390868b03e2026c6b68579114d026e1048201001603a44908587108e1ebc0a94029801618c4014879d1ada0ff47168cd710ee0e8c6a2402983b61a34083800b0c621cec3ca81730afe06a41898e2d198a17dc390887d0baa0724166809b23f209cc10c822b0452) (ReplayFast.packedGroup 6 0x1a5c226825d104e186c5a8407580ea2cfc320858107fa183c08dc83f22b642ca03ac63b0b021354033807519320ff411c8b3a80eb284403a83fd255901f60218019138a27044e683fd198618e43fd882f02e9010e00c80e500a6046c80d873500860e9c1988a1516aa2624931863900ce1c44806851f134e2d4c3ae85f50e9a097410c916a8087006408d901b06621cd4388858100ce010c03e8773132207348a18455169501f6320871109aa0bf4363886110c620e43ae91750c1209742fa8219232e45ac3a6898e80871c4450e895b00fa010c50d81691411046e80d8c150e22348c4e289cd00f31604868405381ca1cd400c805321460cb42ae862300f2046c1c48a6114d20ff48ca8bf682371af44d489c11392046c1fe915317ed01e639a832d0c461c5c22a8079023d054e1c489fa80f30064081838914c629a4394812500f2297c46185af043d047e00c84550e6a0cb431190a30aba040c35e89a91386272439485bb17ee104c41b8841102e1bd429a88e9029a0d3a029c01901ca014c08f81030d7a26a420a89c080a7039422a80530032047e4278103041e1354427831b0712019c4fd82fd1ebe43146d5405380321af400c884f02061c4402989c2820727141c48a6481db0e244b240e583e2206c00c81f481bb0dc4063c0c7153241b454d40c786f20ddc0b588f480d301a4274409b86461012004c7350e2e00241ba4099813602640b28dae813708ec47740939eba095c6d6401b8126006a04ccf11048e364200dcdb1003636a2049c24d0476094c6db406fa286274a023c53906d500a668286510033002c0148795005200640058c5d106635ba014c00b001a011c01491791cba493c04d868b06262bec3a7806f16d2024c5818d6516824714537857b06920d2c8084093801a002c023802922f23974927809b15f601bc5b4833906262d5c5b285b90bf21a748ce8897109a4b1c13e83b3195a05b42d291c480df0ce4189868b0f522244482828f01260f3c04c821c8053011c005800d00523974927809b15f60ce40638b6901362bec5b2825900de0d2453740c78672224448283cd0132040a04dc3b714dd00a6023873500523234851832d0aba163431180ed01ba002c04d8339018e047c53040c780160d2411a80c701c9026e0058ef70136047e07281531c5e0d2c53140ed8016047c19c873521461634646871702ee1f3c1a080ed1dc6069c2d585f7200e06da0bbcde71e1e3c1411a810b0692298a08fc7e30f9e35ba014c00b023e29b4023811f005205dc1a48b6716c60ce4314806f8d3a058c603806e823f011c014817702fa002c532800b023e29aa0bec04706920ce439a817d046a2d420bec735069208d403e8b6082ef002c77b817714d6047c532417786920edc9058af100fb18e403e40298052011c005868702ee0ce44488905051e0f0c1e68def013203b477181a702fa189481b81f1113632ac697417d851e1a1c0058def01323e7477140998bfa05f404688c9013208ba0bbc00b008e00a41508ef702ee299400580471dee00a41508177030a002c53441858016011c77b84d50d36423495c85bb013611545314177808e0d241db88f711f22bc411b8af5022f18945fb869b1f3a2f1c41b883905be408443090a90d861b142de8f7c8053011c0058de700520f0c787800b1c9a189426a86a68053002c3f183390e6a0eb41bc8b990052115408b411f8d2a18e42c085b9023d056e19e8cfa821b04340ae86ee821b39cc0a88e8a815b17248e9900a80c307e403c404780c200660238c8d22f200640308455008f011c030873522f2002c0068711015a428c196855d0b1a188c06e8779108a225c37480e525321a540638727096a30fc0868520818f2cec5a38a6907fa046c66884f5018d039659e8b61169229ac1fe811b035903765a58b3f16c603745b340ad80c245e439a815b20761c440568b550c722d0c85d869b0b7e0eaa056c711015a16e485c40ad8ef220645a58c470e5213e491d9142808f01848bc8047191a115400cc0e5015a15ec00c41758af613540eb40ad815a2d8a072cb3b167e042459b405189ee0612023c0610e6a45e438b800b02ee05d4851832d0aba188c0c781a3008e298c0728188808f01440d78047165106be08d855d07fa06b627a80c71929068e2fb81a31502104c1fe87270b7e24e20d1c11b16960ff427a85230a1d063e2ae801916c506261fe8c94830b11b46a283451026166c305417780c21cd48bc800b046e05d4851832d0b1a188c59d8727121a29844848b3f166a1a6c2098f7300f212cc2ea876d03f2170c44d8863206e1b0c16a86c482eb01843a6917902b61c440ba872716aa2d0c34d827882eb002c8bc815b0c5217dc2e487110212311c5a5817514d90426314810882eb1cd438b84130ace1eac192834505b604cc7b482631ff9056e5a88711168e014c5b140e99446056a030c00d00c205d2028c71100a10376396862919a22e148c0406181ba002c006871902ee1cdc45a8d2b03122da40c2806115f61d3c19c91c30f4a0f4c4f6887080c3002c0068b650d3a34ac1fb80e90c52248c7c78a93238a09fc22984e100c2287a0c4c0dd0b521c6410f818581ba05dc69583f70b0e00345b58b6504b217dc393869b192a20dc8108527206e42a469a81d9078616d43bb40798c5201e20bbc0dd001a)))) (q (q (ReplayFast.packedGroup 6 0x3244c94041802e1c4402040298052014e00c80090c9100d63158b6480530084004800f06620064006806d0e6e014c80d881b2166386c08a8123120e02cc1bb83c303e200a401a8b4103c213dc2f5816d1cc6168a029c02100da014c007833100323a540f88009001a040400783312532269c2fa85f719aa1d345f7407583f627ca014c9a70dda17dc014406d8012003c38d8019001a01d480d881b216607c402481150422383c03d806d03c244f43418199032e30a203dc035008501d6004800d0e220404020cb57169a03c42b591428043003c19880090e36006400680210082406c40d90b300922dac03a862d06621c6c859811d1036012439b8a410a0202e40f8901b0c9e1ab425d8d5111c61e947f882351ca501d60f880b30422078c316873706f60c6c03187370c9e342c4b98fb310be08d459240418012006431680210012003c00c800d00ea206c10290b300920bb439b83310e36193c0d481210172436403d80d91be9008600480190c5a003c0048019001a00840208074808f1ab4023408382062d92020c0190012193c007881b21660cc400680850082024415a865e80830064004864f001e206c106800d05f6020c02088af08ba44ac3d483910976016a042c019001e206c10283312166031c37d800d0012193c0f8801725322da4343808501221dbc15a83b0812303c4791408580320024327800f1036083417d80830082435489588ae81070064007881b040a0cc485980c70012193c006808306ea302c2a889ce8107098415b407fa166003a03ac05303e200340048101134e015e2fb8b6480a7206c007404789763eda021c711134e222c37685f710222ecc0f6850c8063028c3ed4029964a19c45d94021a03635842c8864f0159007e3438930803b13d439485bb022d003e00480190e6100260148019001200c400e800f003e206c10890b3025a341419880c1010a01fc04180810e6a1c5c69280b118c21d5489b90a300421b3c626836915120dec04f804680631154010c73503c900260148019001e0afc0608021003a1cd438b8043001232340a090a30aba1634205805307fa015c63b80eb129a00c202bc107016e003c89580c301420c840a981f30125002602180190052041c05b800f225601fc00e8081001204bc05480ed0322094c45b40538712234a004c455003200a405b800f2256031406180c1010a007c04087350e2e33742e5809122ae03ac004843300ad010e0148019115900c61c48a6314d62ba452f40298e6a00a4851858d191a00640288043006213dc2ae83fd0a16203440b838914c621cc06e403180321cd40148c8d2146163402880310085014619880532166031c102881a808700a464680190e6a0cb402184f70c46428c2ae89c907fa17dc072850b00a2203403a89aa80871cd4851858d00322702018c38914c100a601880190052010c859881b040a046c59b820d03e2045419887350e2e031c17681a91a0a047485186230172157408f411b8032010c01880292166206c102820d03e2045419887350e2e32f41768d052146188c0d4855d023a02e408d811f9c5e0ff448d8b6082372cec59e884b0e4e31d42dc846a822f045c0ae8151193e2fd208bc4f50bc22fec4188113829a2cc2081c63b0e4e1a6c09588630d8a09340e3404b8692045a014c0290e6a0cb4021803121460064081804b071203742fb8a610c4615741fe80670d62297c08d8a6b022629746a28339112220341e1902112b9046e27b91aa82271d34191819312c9012e00c89a90e6a0cb431190a30aba00644e083fd14260d2c1a4914b0c1d00c6021801900620cc4859804b004e0cc439a8455018d00c60218029006200640818735065a188c851855d08aa0e2453187110e5203742fb841310e61eac40e83250baa1a7c09940318032040c39a90a30aba115407280310226228c1e18d23023500c600c81031352006422a89c30e22272401889b8823716e455e40e58e4e1ca44f040dd871229a203ec3fd1381014e198805301ba0d5c11e806f953621948ac8379019a0502029c331103642cc091811d01662a6a021c0e50e6a00640298d052146188c021807d0b1e157459b8b5100de0ff45fb8147131101f622a873521461574682862316a22d0c5fb883700eb205c439404380a6006402187352146163c1988e9500df0cc439a8717103642cc70d91db0246241c70780b303c60ddc1bd854312e61d3c3a690c702c2055c0b882170c364552021c04308aa014c80d80e500de1cd48518d050c460064033855d0e2201d450c898d24122d1a03ac55d00fa0fec1fb8bf7106e20fc40b867f023e046c84a909702a21c9c03a411b8aba0c3408d411f93060324594411b8d1216bc81c849508ba092c0c0407d8c1e20fc32c867f089a01f420980c9131901f67ac906880eb104c29a406f8e6a428c2ae8d050c46006403789e50bee2fdc41b883f0a4e19e403a89d907fa49dc28940759a0a279431183310e6a11544ef872d0826188410c8a9b024208f41ab406f8e6a428c2ae8d050c46006403789c113920ff408d8bf680df006480d8c151a46115439a90a30aba3414311801920d20fec1fb87111ce201bc41786890b5e178c2668423087640e424a845d04963672021c05301ca0064021807d00ea28545aa8b3724c618ec033857b07fa183c41f88410cb2) (q (ReplayFast.packedGroup 6 0x431c90b925901f2073c0b8822302ce058487281b50c3609048a880fc80631d4c3a68c4f10ca31340598003195a296a00bc041003e1cdc006833100161c6c004803b022a00b46468455214647041b68b390aba010c018837b06ee04f44b98543007e1a2c4ff81a911c6206c0cd8199024602340228d27008e36f42668017169d011e4f489d50b9a278a022d259242e0b2201fc01f0e6e0034198837b0a7200c4005871b007e386c3c94043801a007c0208009001600ec0168455189e010c34589ff0352206c0cd8c4d0591010e006800b19e200fa020c01f0e6e00340058009194e00b200fc01f001900fe40d800c807742cc006401f8016002400f802d9c3a2d7a00fc33100161cd402890b3024201bc40d400d801a007a002c0050c66108c0c58f0b0316316c73e40239c0a351c217843b1fc1005e2dc90a718e100360069179002d003e01f89ba801b00340118c8d002d0036006800f002f00243fe400f804600245ae8b4f014a115459c857716b216e4016400d80121ff400b802308aa002400685b3013a1a340ea8c2111ca025c034400d969e2ce42bb800d199200ec007403fa14a31c201dcd8b131500c639b815a8047002401191790ff9008e018800916ba2d143fe873500aa0cb459c862316b2008c2258b2c804700c400487fd0e6a008c02a8717002e16ac346854d00761f3c04e8c21053d00ee004801700621ff438b85ab0a9a2bcc5a2805516721cd4851855d007d00c600487fd001200c45a78b5d165a134c0048b4f168a15ac5ae85bb005a2d62018c009169e2d142b58b5d0e6a16ec5ac803124d21a6c59c889709ea0e8c159814d0a1900c601885b3004600ec0048b5900122d145a785bb16ba005c018809d005a13346a6851d11c900c60048b4f168a33242b58009168a2d3c2dd8b5d0bc220b4810926916b1005e0188016806b03744e44017802e01046468034808301040048b451672002478187c914cd0106004801700aa2d7a01fc96700b9005e0188017006b00245af403180124742016c5df163642a2014c69b0919007e00487fe80330044012813b0a06067c4fe4017801200645ae8b4f1e06007c006801714ce00a42ed8b590c5e039a00bc017169d007e22a801e80531c5454a401f801200645ae8b4f1e06299c38a8b5917fe2d1200cc00922f21ffa00bc00d001e15dc59c400fa1a22d72006c7130e2a29e2004c00f00120034495400f802e003c19880090e360064006801f0e6e00fc80d881b216616b408e812303e2045402180310ca60814014803500a634343458e3501b20ddc890802c805327cc4fb89dd046a13dc4fc80e90d1647c471a89d709c200a2018c737001e0cc4004871b0032003402080b306ee273c01a8b69168201143a790c721aa0c64547912b00610116094822109e60be45994043801e00fc40d90b30246047400b85ad0032007c39b833100121c6c006821f0172193c28082ed139e29040ee831b2382154201fc019001e007c198803f03523a52020c62d008900fe00c800f002e007c004800d007e0254029403f802e00fc00f89210b0e1ee427d88b50032003c39b83311036072c70d808b01663de41bb91c121aa3fd46fd403f803e1cdc00b800f0662006401f8e950e3622d409084fb0f7202e201fc3310d0e06a440d806b007e04c200fc0170012003c38d8019001a010c80d881b216601440f881150df2007c029822116d22ccc5a0832f2021007e00c800f0086406c02886fb103642cc091811d002e16b4004871b001a087c32789cf00821a1c102801f008e225403b91b1009d011e34380470aa2117486d8ce2808f307c5dd40418b5a1c6c10f864f024602cc18d80408087005c004801900fe010c3248009001a003c08a83310e360064023881b040a031c37c80530d16088458182ad16d22ccc17c8b4080a72dac04189ce808f0024006800f06621c6c00c8101008a206c0f88049047a386c8e080b31c1e2a6c37c822100ea2da4329855116fe20041e4825a808b193c031831b008d010e00480190c921d3403f8017001e0cc4004871b003200340218687103607c41068205018e1bec498804504422c0c5df8f8d02d20dd41e190d5024e44ac1ea80cf07be1f841ac8c390d22014c329855080a7058c4f94045801e206c10280190d0e24c40f88331001200345b5864f139e01145df837507863e745b24045840a1a1c498820d024243642a882b5183e3e5a021c07f002e003c19880090032003440d8e95139e1c6c2d4821f0636193c02480b30083035c2a8402980520104066891c808300a465c85ee80530df41ba81c50bdd00860a88d78802f003c014881b040a0834859802105da1cdc08a833100121c6c00c800d002e06a408e80b90c922da45a08b570aee38ba00bc00f0052206c102820d21660084176873703e20024198871b0032003480d81210ca602e486c864901b21c342fa801716d231d441b90210a5a063200bc017134d0086029800f0052206c102820d2166045401083310012006400680c70df201042c88d61008601145998b4100ae25da022c71b0b6606743ea80ac8087003400c8009001e42cc08a89cf1ac2164440d8331041a07c46ab8043120a0ecc6938c4f0ca62b42021c00d0012005c0214041801e00a440d8331216607c4004800d203601040228b6918ea20fc33f8b57169a) (ReplayFast.packedGroup 6 0x1d2c234832d0aba1c74009800b005a0e144aa89c31392270400c8c9d082613d4299402d80122ab4555896b156600b464e4013802600245288aad15562acc786802d8826203440b852e80270e044b28a6114c629a427a8c9d026e104c2994003807e004c05e802d0f361d2400480cd028a000c19682830df21d2c01e85e7115e05e4017800b0a12017c01989b30c6a2aca019c385139218bc30986cb139900be2ee8009070216fc556402d807e1d240048013019a051405e832d0dfe41ec0168517006a01cc31a88ae805b00fc19686ff20f611a42d6802d00a609ea016c03f065a1d240048013019a051405e800305061bec3a5803d0bce0ba4172830f20920b9c2768c1b005a009c02d83af135e1d7c0d8402d901e00ba009c009000600fc3a5803d065a1bfc2f385ad03a600cc0408013017603d40798c831cea021c082812320f601448654013801216b4001803f007a0cb40e98033165602043a484690df200b414186ff01a6043c0bd8041034a35a4031831f1cea004a031c03f00121b5c04d8e750d5e154449b80f6808347e40cb849106aa13b436b80868067068418080ef010900b638b85ad07ae0f4447e817b0eb2020c0df4013805a22ba001c0410026137c06880cf096e02fc004803f0e9202ac0a2832d00061bfc019832104661544043850920f60d54024806300a301440a44063801224dc0574033802616b425b803f001202ac00184690e2e010426f80cf017e03440058e75063e07443e582a304ee0ae4160803319c5010605f807e802702fc06885ad001200fc19686f90dfe01040a487cb044a018c82b80730026197415c82d30531018e031803f0e921fac6068ccc80c7002401f832d01a21bfc0208149044a16b437c87cb08d202fc037865d010e41ec5898051857a383a020c03f00da00243a480bf01a2018c03f86af1cea154449b80410de60142043c0090d5e39d42cc40638b5a018c2f7406f817e034404d840f063d018e01f806d0e96157406780090e92051423485ad098a018c005805300dd018e06780bf01a203146b88ceb064100fe01f806280ff47e43c7885a80db00240554053a3f201b201ec009007a0f4401e832d0dfe1d242d6800903820334029403d8b5a0cb437f8749007a0eb40bd80538ba617ba01ec7490012014c3a484690e961574141803d00dd01061b780411f8e10d46ef406f8012333468d80af0b6a045420b91130d0213d403f8d370fd500f623485ad23f233dc8e0800b00d900be5ae862f16b10046045803d126e00bc07d808b007a24dc0178010807b00f40438093010e00bc01e80910116023408e806f01aa26f40a1408d9b7e02340b28dc0811b08ec1af8247153a36cc61c8dcb073a363c42c80d4807b00f4071808721560234120808e81273c641238da081233dfc1238de0811700bc447825112f6012404582951dd1022e017808701163ea47ba835f1366022c043897b1b7e42ac047cf2102a23b3a045c97b010e022c6df82412156023678c81511d81022e4bd8251009200bc764888f010e26cc5fc81bd0fd2022c4de89ce81170a54065402f91fa0f44045825112f6012489587b701a900960178024811723f4039808701160ba46df8516811735ac06a4087810e23f487f82f307ae004c895808a810f3b94776808d216a023c50289a3208208c47ec81ab010e412c4fa408f811a24dc11890b524950236776808d04ae094c7728f60811b02341188233002602f4895408d9bae09347728db28117070c06a40878d361a544f740858922043c51b408384861f2a03fc5610fe101ee0e6807a807f002c0374025866600fa00bc0170de60a1c73d80250286308a019c22703ce0522013c90f0a55001e00a80270e9e01fc003803300aa055c3a6874f002a0094013845320fa2c84140816f0306109c0dc80d90db21b343ed822301be186c88940338ea61d3487f845b045a037c001904d019a0bd452d82230dbe13842e78032800f005403f874d0e9e0094013800721fe116c06f800302ce41f45908937049a060c0a59189182202ca003c01500fe1d34012802702ae020c0438cf9000e41f45908085050205bc0c18249084a03d425b84ef01b2061c32a858b028604e2043c01500fe055c041874f02ce090402a80858446055c3a684530502186c5fe40838e9a1d3c012802707b23c1c6a786b301be000c0b090cd09b20d7c07c82eb073a059c12089b080ff1d3c22e912b017e03cc86f8d3080fb1a6c39590210a4e40dc1af81d880f715dc007407580120f42037c009010d00460048011238202d2036c1a503420414850401180e6436405d8011027d01ae0a2814301762022034cf7b048e376a031c0090bb1011602284270882367202ec1df042a002c7074057849639ec379849480ab0f440014053a19e3332028c111011e377c21c8dda809f107c5a54047801642d40a482f3111d011679a84351b35010e3a783d10006114c06f80e105010106223842d1bb900fe0a482e9111d00ee00591c108ba01cc4bf835701761f42016c02d0c8e0a243208be2806301f44e3402d85120b444f8401f817a1fca00cc9b3026e270a00bc283050e02fc8fe400d8ebe02ba004c00d00122462006c01f0e6e0034198800b0012005c3a78355103601240168ca708aa428c8e080191ee200c41bd837702ae04f489f853f0a86))) (q (ReplayFast.packedGroup 6 0x1e006897b066600241b24005866641ec00480070009003600680d701a9003601f874f066641ec4bd874300820004004800b02b2035c647800d0046163401840238002002c691923f0002002c01840118002002400589b2801b00fc3a180010666002400b874f008635cc036802908463674011881f0022369c26280ab001a368a014c03f0012005c6c983330e9e002c1a18d9f005236744db861b0826369c01686cd072212f42c584ee808710ec21481551d4600a475340418a3a00ca00dc74f0002006c004893701bd00f622a803e805735f400f802b0d6e365201dc0391e7e3d2421a8d9e807300e4217842d1b4900e66ce84471e85001e0058006806f002c4e6401b8e9e01d2008c01b002100a600d80288067006c616402f8036350a011c01b1079008600089c4803b000449b401b8e36004a00ac013001600044e04011807200da000c3850001001e1e888fd004900161288093111d0006009803f003a08dc0048c8d00a20014000800712f60944008804d0b1a011a008c005000e25ec004801d191a014411b856f00221634019897b066600241b28ab107fa323a002c01d191a08dc004845d00e6201c67790d92382476c6aa90c50176005401d803d000a25aa003c009003a3234028802f0b1a00cc0208001000e006c3b1840500a6019c6d6823b1b71006e0208007003600746468051000200bc0048019046e2dfc18d8b950db21b540a28283013214240474007803a010411b802f0b1a32340288001009a008c0f880330aba00241e887290b7e001c22980210fb2014c03480db12710086646823700120c6c0278021219e090412b8dc2800f007464680510b7e13d439488290b42044c4124001846e002402a80070b7e0002011c009005e008c04b81f1008208dc00e858d00660f44026876300a601a40488ea9011a01c2011c237003a1634019855d191a0144394871b00121a2c0218d430f96442c02685bf0bca008c208893900a70fe457e404f8012025c6468237063600840278094805f002400e8c8d00a208dc85186fd005e357c023c56f002100be00e90a30dfe32340288237001200bc01940418012017a017c56100220d5200ec03f008e08dc004809b008216e402984550b92014411b800915662ac4209801d010e019c01784530d1216bc04280571bf1014e0208237008e002404d80190c46004c019890115622aa4952807b156a25ac3a68d1480a3002455640478d7208dc328801880830024557403d86ae3adc4294035857a0172014c4b9007239ea00ec5b7203213e439684130ace47fa00bc333008d004e0318013070200fc00e864b006a4594399871d002e29a453181370b76104c29a881d0cf6175444e8a670eca18a42fb808a803b005c009838114da299c31c84d514d21a6c03e9278802f018c00e8013070200fc01e8c8d0012192c0148a6d14ce298c2b78413026e005c0858a60802f163477a80171dd500a6009838114d1004e00980091565004e020803f002600a46468019001201fc5568aab0c962adc0858ab08053323400c80090b1a16a4851807f155a1bf43258395156e016455840138082004c1df803f0e2a0064004807f0102192c0e68079156d004e020803f0026018c00c864b0012020455b84d50e4e29fc0144013802600fc38b801900123234031864b12d62adc5588aad13da15bc55483fb12be30240374013807e010404e809f00c6006432586230012004c55b869b0e4e3234004805b00a21d840dd8a9d11ba238455683c71ee601840298f7d0f81027e0048aaf003200fc031864b0082002454e8ab715620edc084409d846e018e004806280ab1d3c02a404f809e0bf409b8a028137273404bc385156d025604a8241048e35e204acd7504ae3aea049cc3900ee3ba2048c241196d023e09a8d1a80430084646800902ca057c0aa8e81208a3a72010cc8d001636ac6cb8009047a050c010408d8c720fec0a7405b8c72014481b4045808a016a045c35f0c4101ee08c807a810f18a4092408599de029a040c009245101fe004923280df18bc3cb406d82aa384a032c519080901462fb869b112e226444d88390eda3eb201ec00900ca2a2c543862f02e62a3454285f7007a15740288455166e0ff4303883f0cf229da028ca8714fa104c5428065151628a4259403d950e17dc52a8065151605cc54689bd14fa1a6c028841300da15bc09b900707ee005c775803d14e101b60858b3680cb05cc54680650c960072032c009135a0e1452a4063a466145c1c28a5080b73d0c79d84291b4901661fb805080a718e434d8f7324ce1b0a028c63900b1012e3a7891e807b41149438d4a806b160400ec019070200740018a64803b002c00c8003070a271200cc00300122abc00480130e2200d400c856b0e5216ec00e8aab007a01944b58f65240900f60048a030ad61c44528888503f239c485784cb103205440ae86f5231e14c201ac0350033006401f4035807e000c00485290ad616ec01a874b0d160cb48b486f90dfe39c400e91b9155616c428d85c91ea60564086403585421c44004803d006a23744708ab71566012c5ff4035807a00d400580418012294201ec009156e040c5594035801226ca019c009155500be0048aa8805b294c00589b48033000c0048aad0ed2420a009c0091561000e0018749007d000e0018009007e) (q (ReplayFast.packedGroup 4 0xc1e88007007a0004002800d0016005401085770022348c06b8d9902be003a008c00b001a0084003803d00060f44002801101ae006c00b811d015e00fc0008b2b027e02ec00c8323010601941a38ddb02ca3c9a00cc001139a488c26a8194802f035c00183d1000a03fa008c03f137a001e00b8007000a002c8228010800f0014003400d800a0024006801780060f42006c0090019004605a806b01fd003601f8c8d001a0d5416e80b4801b00fc6469045000f035c057400580060024005801c8007002c4bd91c1000a00fc0018011000e0ccc3a7800d08d21d8c044400d802200040058d22800b000c0068007008a00ec24584890095000e002800300220004006800706660024005815901ae348c45780391b3e10d479f4003800e000a002c03f0022001c199874f0012002c83d897b009200143a58469005e0dc46ab83b3154a0af414a817e800b00fc199907b12f60124003874f001213a400f8149000a01dc01a87cb12a602fc015401181ae0ccc0048159001a001c00b88af0022323c21384411b7635fc1b18018802300fc199907b00221ccc91f874f0065004606b83330012056491f800701aa000c2c7400d807e001c4a2833320f625ec0038009002e002c1418c3d1cf602fc06780ab0f4e00943f485510dc200dc16880270021) (ReplayFast.packedGroup 0 0x130012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40066 : (runProg 6 (evenMask 217) (s40066,get4 s40066 0) p40066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h32 h36 h45 h46 h54 h63 h64 h76 h80 h94 h96 h100 h109 h114 h115 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40066 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,Z7843,(R u1 Z6 1)⟩,⟨Z891,Z5206,Z891,Z891⟩,⟨Z1743,Z5906,Z1743,Z1743⟩,⟨(R (R Z2556 u114 114) u115 115),Z6872,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3866,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1034,Z5387,Z1034,Z1034⟩,⟨Z1951,Z6220,Z1951,Z1951⟩,⟨Z2771,(R Z7071 u80 80),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z404 1),(R Z4404 u115 115),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1203 u32 32),(R Z5537 u115 115),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2123 121),Z6508,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2958 121),Z7292,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z647 u109 109),Z4977,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u28 (R u12 Z1397 12) 28),(R (R Z5738 u114 114) u115 115),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R u36 (R u12 Z2260 12) 36),Z6758,(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,⟨Z3372,Z7602,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z941,Z5258,Z941,Z941⟩,⟨(R Z1817 u115 115),Z6004,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2637,Z6890,Z2637,Z2637⟩⟩,⟨⟨Z295,(R (R Z4069 u32 32) u96 96),Z295,Z295⟩,⟨Z1076,Z5422,Z1076,Z1076⟩,⟨Z1977,Z6288,Z1977,Z1977⟩,⟨(R u63 Z2839 63),(R Z7194 u80 80),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z476,(R (R Z4457 u32 32) u96 96),Z476,Z476⟩,⟨(R Z1233 u96 96),Z5581,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2185,Z6608,Z2185,Z2185⟩,⟨(R u57 Z3020 57),(R Z7440 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5054,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1470 u61 61),Z5770,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R (R u45 Z2316 45) u46 46) u61 61),(R Z6789 u80 80),(R (R (R u45 Z2316 45) u46 46) u61 61),(R (R (R u45 Z2316 45) u46 46) u61 61)⟩,⟨Z3454,Z7658,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3783,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z975 28),(R Z5300 u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1834 36),Z6060,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2682 36),Z6913,(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4202 u32 32) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1118,(R Z5459 u115 115),Z1118,Z1118⟩,⟨(R u71 Z2018 71),Z6356,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2897,Z7223,Z2897,Z2897⟩⟩,⟨⟨(R Z541 u76 76),(R Z4654 u115 115),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u121 Z1280 121),(R (R Z5615 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,Z6672,Z2223,Z2223⟩,⟨(R Z3092 u64 64),(R Z7471 u80 80),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5117 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u62 Z1520 62),Z5800,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 (R u45 Z2415 45) 63),Z6814,(R u63 (R u45 Z2415 45) 63),(R u63 (R u45 Z2415 45) 63)⟩,⟨Z3519,Z7773,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3827,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z999,(R (R Z5342 u32 32) u96 96),Z999,Z999⟩,⟨Z1898,Z6144,Z1898,Z1898⟩,⟨(R (R Z2741 u54 54) u61 61),Z7001,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4319 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R Z5500 u115 115),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2070,Z6440,Z2070,Z2070⟩,⟨(R Z2929 u128 128),Z7266,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u12 Z561 12),Z4933,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u28 Z1347 28),(R (R (R Z5643 u32 32) u96 96) u115 115),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u36 Z2244 36),Z6732,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7518,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5160 u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),(R (R Z5853 u114 114) u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6852,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3585,Z7800,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3677,Z7848,(R u1 Z17 1)⟩,⟨Z902,(R (R Z5222 u32 32) u96 96),Z902,Z902⟩,⟨(R (R Z1761 u100 100) u114 114),Z5942,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2582 u54 54),Z6878,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨Z259,Z3875,Z259,Z259⟩,⟨Z1049,Z5399,Z1049,Z1049⟩,⟨Z1961,(R Z6236 u80 80),Z1961,Z1961⟩,⟨(R u126 Z2812 126),(R Z7077 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4429 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1207 u32 32),Z5548,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2145,Z6524,Z2145,Z2145⟩,⟨(R u121 Z2962 121),(R Z7300 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z652,(R (R Z4984 u32 32) u96 96),Z652,Z652⟩,⟨(R u28 (R u12 Z1408 12) 28),(R Z5743 u115 115),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2271,Z6762,Z2271,Z2271⟩,⟨Z3382,Z7613,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z945,Z5268,Z945,Z945⟩,⟨(R u36 Z1822 36),Z6020,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u36 Z2669 36),Z6895,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u7 Z303 7),Z4130,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1081,(R (R Z5432 u32 32) u96 96),Z1081,Z1081⟩,⟨(R u7 Z1987 7),(R Z6304 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2854,(R Z7198 u80 80),Z2854,Z2854⟩⟩,⟨⟨Z486,(R (R Z4463 u32 32) u96 96),Z486,Z486⟩,⟨(R u57 Z1242 57),(R (R Z5599 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,Z6624,Z2189,Z2189⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7454 u80 80),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5075 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1485,(R Z5775 u114 114),Z1485,Z1485⟩,⟨(R u126 Z2386 126),Z6793,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3488,Z7701,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3789,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z979 28),(R Z5305 u115 115),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u36 Z1838 36),Z6080,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u36 Z2686 36),Z6924,(R u36 Z2686 36),(R u36 Z2686 36)⟩⟩,⟨⟨(R u71 Z328 71),Z4254,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1126 u94 94),(R Z5467 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2023 71),Z6376,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2905,Z7232,Z2905,Z2905⟩⟩,⟨⟨(R u12 Z547 12),(R Z4688 u114 114),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u28 Z1299 28),(R (R Z5621 u32 32) u96 96),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2232,Z6696,Z2232,Z2232⟩,⟨(R Z3121 u92 92),(R Z7481 u80 80),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5122 u32 32) u96 96) u115 115),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u63 Z1569 63),Z5812,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6824,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3527,Z7780,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z179,Z3831,Z179,Z179⟩,⟨Z1006,(R (R (R Z5347 u32 32) u96 96) u115 115),Z1006,Z1006⟩,⟨Z1920,Z6168,Z1920,Z1920⟩,⟨Z2748,Z7031,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z344 7),Z4330,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),Z5506,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2077 u100 100),Z6457,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2940 57),Z7273,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z4952,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨Z1359,(R (R Z5648 u32 32) u96 96),Z1359,Z1359⟩,⟨Z2248,Z6740,Z2248,Z2248⟩,⟨Z3318,Z7549,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z853 65),(R Z5179 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1695 65),(R Z5858 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2491,Z6857,Z2491,Z2491⟩,⟨Z3610,Z7810,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,Z7852,(R u65 Z21 65)⟩,⟨(R Z913 u114 114),(R (R Z5237 u32 32) u96 96),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1765,Z5968,Z1765,Z1765⟩,⟨Z2619,Z6882,Z2619,Z2619⟩⟩,⟨⟨Z270,Z3879,Z270,Z270⟩,⟨Z1060,(R Z5406 u114 114),Z1060,Z1060⟩,⟨Z1966,Z6252,Z1966,Z1966⟩,⟨Z2825,Z7137,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4436 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1220,Z5569,Z1220,Z1220⟩,⟨(R Z2161 u46 46),Z6576,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7398 u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z663,(R (R Z4988 u32 32) u96 96),Z663,Z663⟩,⟨Z1447,Z5750,Z1447,Z1447⟩,⟨(R Z2291 u76 76),(R Z6779 u80 80),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3388,Z7627,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z967 u115 115),Z5275,(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R u36 Z1826 36),Z6032,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u36 Z2674 36),Z6899,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u7 Z315 7),Z4154,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1101 u54 54),(R (R (R Z5437 u32 32) u96 96) u114 114),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u7 Z1995 7),(R Z6324 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2874 u115 115),Z7202,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4570 u115 115),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u121 Z1265 121),(R (R Z5605 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2212,Z6640,Z2212,Z2212⟩,⟨(R u57 Z3034 57),(R Z7459 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z716 7),Z5088,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1497 u94 94),(R Z5780 u115 115),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 Z2393 126),Z6801,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3500,Z7723,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3806,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z983,(R (R Z5314 u32 32) u96 96),Z983,Z983⟩,⟨(R u36 Z1844 36),Z6104,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R (R (R Z2715 u100 100) u114 114) u115 115),(R Z6933 u80 80),(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R (R Z2715 u100 100) u114 114) u115 115)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4264 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),(R Z5488 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u36 Z2042 36),Z6404,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2914,Z7257,Z2914,Z2914⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z4716,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨Z1322,(R (R (R Z5633 u32 32) u96 96) u115 115),Z1322,Z1322⟩,⟨Z2236,Z6712,Z2236,Z2236⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R Z7486 u80 80),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z811,Z5138,Z811,Z811⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5840 u114 114),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R Z2452 u127 127),Z6831,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3546,Z7788,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3840,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1015,Z5366,Z1015,Z1015⟩,⟨Z1924,Z6184,Z1924,Z1924⟩,⟨Z2757,Z7046,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z366 71),(R Z4350 u115 115),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),(R (R Z5514 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2082 u100 100),Z6472,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7278,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u45 Z606 45),(R Z4961 u115 115),(R u45 Z606 45),(R u45 Z606 45)⟩,⟨Z1386,Z5713,Z1386,Z1386⟩,⟨(R u12 Z2252 12),Z6745,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3322,Z7572,Z3322,Z3322⟩⟩,⟨⟨Z864,(R Z5184 u115 115),Z864,Z864⟩,⟨(R u65 Z1703 65),(R Z5866 u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6861,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3642,Z7817,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R (R (R Z5242 u32 32) u96 96) u115 115),Z917,Z917⟩,⟨(R Z1813 u100 100),Z5984,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2631,(R Z6886 u80 80),Z2631,Z2631⟩⟩,⟨⟨Z290,Z3883,Z290,Z290⟩,⟨Z1072,Z5413,Z1072,Z1072⟩,⟨Z1973,Z6272,Z1973,Z1973⟩,⟨Z2829,(R Z7189 u80 80),Z2829,Z2829⟩⟩,⟨⟨(R u12 Z453 12),(R (R (R Z4448 u32 32) u96 96) u114 114),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1229 u96 96),(R Z5575 u114 114),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2173,Z6592,Z2173,Z2173⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7419 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z685,(R Z5015 u114 114),Z685,Z685⟩,⟨Z1458,Z5758,Z1458,Z1458⟩,⟨(R u45 Z2306 45),(R Z6784 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3443,Z7639,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3776,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z971,Z5294,Z971,Z971⟩,⟨(R u36 Z1830 36),(R Z6044 u80 80),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u36 Z2678 36),Z6906,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4171 u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1106,(R (R Z5441 u32 32) u96 96),Z1106,Z1106⟩,⟨(R u71 Z2010 71),(R Z6340 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2878,Z7212,Z2878,Z2878⟩⟩,⟨⟨Z519,(R Z4602 u115 115),Z519,Z519⟩,⟨(R u121 Z1274 121),(R (R (R Z5611 u32 32) u96 96) u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2219,Z6656,Z2219,Z2219⟩,⟨(R (R Z3069 u115 115) u127 127),(R Z7463 u80 80),(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5102 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 Z1509 62),Z5786,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u63 (R u45 Z2404 45) 63),Z6810,(R u63 (R u45 Z2404 45) 63),(R u63 (R u45 Z2404 45) 63)⟩,⟨Z3506,Z7769,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z988 28),Z5324,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u45 Z1879 45),Z6120,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2731,(R Z6941 u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z336 7),Z4313,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R Z5495 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2054,Z6424,Z2054,Z2054⟩,⟨Z2923,Z7262,Z2923,Z2923⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z4923,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R (R (R Z5638 u32 32) u96 96) u114 114) u115 115),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2240,Z6723,Z2240,Z2240⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7492,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u1 Z828 1),Z5150,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1605 u127 127),(R Z5845 u115 115),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2461,Z6837,Z2461,Z2461⟩,⟨Z3566,Z7793,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3860,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1021 u92 92),(R Z5376 u114 114),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1937,Z6204,Z1937,Z1937⟩,⟨Z2766,Z7060,Z2766,Z2766⟩⟩,⟨⟨Z387,(R (R Z4371 u32 32) u96 96),Z387,Z387⟩,⟨Z1177,(R (R Z5518 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6488,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u121 Z2954 121),Z7287,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z620,Z4968,Z620,Z620⟩,⟨(R Z1390 u92 92),Z5723,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u36 Z2256 36),Z6753,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3331,Z7586,Z3331,Z3331⟩⟩,⟨⟨Z882,Z5190,Z882,Z882⟩,⟨(R u36 Z1723 36),Z5890,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u57 Z2512 57),Z6866,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3651,Z7827,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3668,Z7844,(R u1 Z10 1)⟩,⟨Z892,(R (R Z5209 u32 32) u96 96),Z892,Z892⟩,⟨Z1756,Z5910,Z1756,Z1756⟩,⟨Z2563,Z6874,Z2563,Z2563⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3868,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1044,Z5388,Z1044,Z1044⟩,⟨Z1953,Z6224,Z1953,Z1953⟩,⟨(R u126 Z2800 126),(R Z7073 u80 80),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4405,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1204 u32 32),Z5538,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u121 Z2125 121),Z6512,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2959 121),(R Z7293 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4980 u32 32) u96 96),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u28 Z1398 28),(R Z5739 u114 114),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u12 Z2261 12),Z6759,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3373,Z7603,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,Z5261,Z942,Z942⟩,⟨(R u36 Z1819 36),Z6008,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2666,Z6892,Z2666,Z2666⟩⟩,⟨⟨Z296,(R (R Z4070 u32 32) u96 96),Z296,Z296⟩,⟨Z1077,Z5424,Z1077,Z1077⟩,⟨(R u7 Z1981 7),Z6292,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2842 63),(R Z7195 u80 80),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z483,(R (R Z4458 u32 32) u96 96),Z483,Z483⟩,⟨(R Z1234 u96 96),Z5582,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2186,Z6612,Z2186,Z2186⟩,⟨(R u57 Z3021 57),(R Z7442 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5060 u32 32) u96 96),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1471 u61 61),Z5771,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R (R u45 Z2318 45) u46 46) u61 61),(R Z6790 u80 80),(R (R (R u45 Z2318 45) u46 46) u61 61),(R (R (R u45 Z2318 45) u46 46) u61 61)⟩,⟨Z3458,Z7659,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3784,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z976,(R Z5301 u114 114),Z976,Z976⟩,⟨(R u36 Z1835 36),Z6068,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u36 Z2683 36),Z6918,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4236 u115 115),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1121,Z5460,Z1121,Z1121⟩,⟨(R u71 Z2019 71),Z6360,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7224,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R Z543 u76 76),Z4668,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1288,(R (R Z5618 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2224,Z6680,Z2224,Z2224⟩,⟨Z3105,(R Z7472 u80 80),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5118 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1553,(R Z5805 u114 114),Z1553,Z1553⟩,⟨(R u63 Z2420 63),Z6815,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3521,Z7774,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z3828,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨Z1000,(R (R Z5343 u32 32) u96 96),Z1000,Z1000⟩,⟨Z1903,Z6148,Z1903,Z1903⟩,⟨(R (R Z2743 u54 54) u61 61),Z7003,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4320 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),(R Z5501 u115 115),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,Z6444,Z2071,Z2071⟩,⟨(R Z2930 u128 128),Z7267,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z4935,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R u28 Z1349 28),(R (R (R Z5644 u32 32) u96 96) u115 115),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2245,(R Z6733 u80 80),Z2245,Z2245⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7531,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z847 65),(R Z5172 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1689 65),(R (R Z5854 u114 114) u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6854,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3589,Z7801,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,Z7849,(R u1 Z18 1)⟩,⟨Z904,(R Z5230 u115 115),Z904,Z904⟩,⟨(R (R Z1762 u100 100) u114 114),Z5956,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2584,Z6879,Z2584,Z2584⟩⟩,⟨⟨Z267,Z3876,Z267,Z267⟩,⟨Z1051,Z5400,Z1051,Z1051⟩,⟨Z1962,Z6240,Z1962,Z1962⟩,⟨(R u126 Z2813 126),(R Z7079 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4430 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1209,Z5549,Z1209,Z1209⟩,⟨(R Z2157 u46 46),Z6528,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2963 121),(R Z7302 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z653,(R (R (R Z4985 u32 32) u96 96) u114 114),Z653,Z653⟩,⟨(R u28 (R u12 Z1410 12) 28),(R Z5744 u115 115),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨Z2274,Z6763,Z2274,Z2274⟩,⟨Z3384,Z7615,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨Z948,Z5270,Z948,Z948⟩,⟨(R u36 Z1823 36),Z6024,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2670,Z6896,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4138 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,(R (R Z5433 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R Z6308 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2855,(R Z7199 u80 80),Z2855,Z2855⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4464 u32 32) u96 96),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u57 Z1248 57),(R (R Z5601 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,Z6628,Z2198,Z2198⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7456 u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z710 7),Z5079,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1487,(R Z5776 u114 114),Z1487,Z1487⟩,⟨(R u126 Z2388 126),Z6795,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3489,Z7705,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3801,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z980,Z5307,Z980,Z980⟩,⟨(R u36 Z1839 36),Z6084,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2710,Z6925,Z2710,Z2710⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4261 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1127 u94 94),Z5470,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2024,Z6380,Z2024,Z2024⟩,⟨Z2907,Z7234,Z2907,Z2907⟩⟩,⟨⟨(R u12 Z548 12),(R Z4693 u115 115),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u28 Z1300 28),(R (R Z5622 u32 32) u96 96),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2233,Z6700,Z2233,Z2233⟩,⟨(R (R Z3123 u92 92) u128 128),(R Z7483 u80 80),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z762,(R (R Z5123 u32 32) u96 96),Z762,Z762⟩,⟨(R Z1574 u32 32),Z5814,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2449 u109 109),Z6825,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3531,Z7781,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3833,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1008,(R (R Z5348 u32 32) u96 96),Z1008,Z1008⟩,⟨(R Z1921 u109 109),Z6172,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z2749,Z7032,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z361 71),Z4334,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),(R (R Z5510 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2078 u100 100),Z6460,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2941 57),Z7274,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R (R Z4953 u32 32) u96 96),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨Z1379,(R (R Z5650 u32 32) u96 96),Z1379,Z1379⟩,⟨(R u12 Z2249 12),Z6741,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3319,Z7553,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z854 65),(R Z5180 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),(R Z5860 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2501 u128 128),Z6858,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3611,Z7812,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z914 u114 114),(R (R Z5238 u32 32) u96 96),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u36 Z1773 36),(R Z5972 u80 80),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2620,Z6883,Z2620,Z2620⟩⟩,⟨⟨Z287,Z3880,Z287,Z287⟩,⟨Z1064,(R Z5408 u115 115),Z1064,Z1064⟩,⟨Z1969,Z6260,Z1969,Z1969⟩,⟨Z2826,Z7145,Z2826,Z2826⟩⟩,⟨⟨Z436,(R (R Z4441 u32 32) u96 96),Z436,Z436⟩,⟨Z1221,(R (R Z5572 u114 114) u115 115),Z1221,Z1221⟩,⟨(R Z2162 u46 46),Z6580,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7408 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4989 u32 32) u96 96),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1449,Z5754,Z1449,Z1449⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6780 u80 80),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3425,Z7628,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z968 u115 115),Z5283,(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R u36 Z1827 36),Z6036,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2675,Z6900,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z316 7),(R Z4166 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1102 u54 54),(R (R (R Z5438 u32 32) u96 96) u115 115),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u7 Z1996 7),(R Z6328 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2875 u127 127),Z7203,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z493,Z4578,Z493,Z493⟩,⟨(R u121 Z1268 121),(R (R Z5606 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2213,Z6644,Z2213,Z2213⟩,⟨(R u121 Z3047 121),(R Z7460 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5089 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1498 u94 94),(R Z5781 u115 115),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2394 126),Z6802,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3501,Z7728,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3818,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z984 28),Z5318,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1871,Z6108,Z1871,Z1871⟩,⟨(R (R (R Z2716 u100 100) u114 114) u115 115),(R Z6937 u80 80),(R (R (R Z2716 u100 100) u114 114) u115 115),(R (R (R Z2716 u100 100) u114 114) u115 115)⟩⟩,⟨⟨(R u71 Z333 71),Z4276,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),Z5490,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2044,Z6408,Z2044,Z2044⟩,⟨Z2916,Z7258,Z2916,Z2916⟩⟩,⟨⟨(R u12 Z553 12),Z4722,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5634 u32 32) u96 96),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2237,Z6713,Z2237,Z2237⟩,⟨(R u126 Z3197 126),(R Z7487 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z814 1),Z5139,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5841 u114 114),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6832,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3547,Z7789,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3854,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1017 u92 92),(R Z5368 u115 115),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1925,Z6188,Z1925,Z1925⟩,⟨Z2758,Z7050,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z367 71),Z4354,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5515 u32 32) u96 96) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,Z6476,Z2083,Z2083⟩,⟨(R u121 Z2949 121),Z7283,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u45 Z609 45),Z4962,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1387,Z5714,Z1387,Z1387⟩,⟨(R u36 Z2253 36),(R Z6749 u80 80),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3323,Z7576,Z3323,Z3323⟩⟩,⟨⟨Z875,(R Z5185 u115 115),Z875,Z875⟩,⟨(R u65 Z1704 65),Z5869,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6862,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3644,Z7823,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,(R (R Z5243 u32 32) u96 96),Z926,Z926⟩,⟨(R (R Z1814 u100 100) u115 115),Z5988,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2632,Z6887,Z2632,Z2632⟩⟩,⟨⟨Z292,Z3884,Z292,Z292⟩,⟨Z1073,Z5415,Z1073,Z1073⟩,⟨Z1974,Z6276,Z1974,Z1974⟩,⟨(R u63 Z2830 63),(R Z7190 u80 80),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u12 Z456 12),(R (R (R Z4450 u32 32) u96 96) u115 115),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1230 u96 96),(R Z5577 u115 115),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2175,Z6596,Z2175,Z2175⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7421 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z696,(R Z5047 u115 115),Z696,Z696⟩,⟨Z1459,Z5759,Z1459,Z1459⟩,⟨(R u45 Z2308 45),(R Z6785 u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3445,Z7652,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3778,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z972 28),Z5295,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z1831 36),Z6048,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2679,Z6909,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z320 71),Z4177,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,Z5454,Z1108,Z1108⟩,⟨(R u71 Z2012 71),(R Z6344 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2884,Z7216,Z2884,Z2884⟩⟩,⟨⟨Z535,Z4610,Z535,Z535⟩,⟨(R u121 Z1276 121),(R (R (R Z5612 u32 32) u96 96) u115 115),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2220,Z6660,Z2220,Z2220⟩,⟨Z3071,(R Z7466 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z725 7),(R Z5110 u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 Z1510 62),(R Z5796 u114 114),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u63 Z2407 63),Z6811,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3510,Z7770,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3824,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z990 28),Z5325,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u45 Z1885 45),Z6124,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2735,Z6955,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z337 7),Z4316,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R Z5496 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2058,Z6428,Z2058,Z2058⟩,⟨(R Z2925 u128 128),Z7263,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z4924 u32 32) u96 96),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1341,(R (R (R Z5639 u32 32) u96 96) u114 114),Z1341,Z1341⟩,⟨Z2241,Z6725,Z2241,Z2241⟩,⟨(R u63 Z3229 63),Z7508,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u1 Z830 1),(R Z5151 u114 114),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1659,Z5847,Z1659,Z1659⟩,⟨Z2463,Z6848,Z2463,Z2463⟩,⟨Z3570,Z7796,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3861,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1022 u92 92),Z5380,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6208,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2767,Z7061,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4372 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,(R (R Z5519 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u121 Z2112 121),Z6492,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2955 121),Z7288,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z628,Z4972,Z628,Z628⟩,⟨(R Z1391 u92 92),(R Z5732 u114 114),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u36 (R u12 Z2257 12) 36),Z6755,(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,⟨Z3335,Z7597,Z3335,Z3335⟩⟩,⟨⟨Z883,(R (R Z5195 u32 32) u96 96),Z883,Z883⟩,⟨(R u36 Z1724 36),(R Z5894 u80 80),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u57 Z2518 57),Z6867,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3653,Z7828,Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3674,Z7845,(R u1 Z13 1)⟩,⟨Z895,Z5215,Z895,Z895⟩,⟨(R (R Z1759 u100 100) u114 114),Z5926,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2576,Z6875,Z2576,Z2576⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3873,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,(R Z5397 u114 114),Z1046,Z1046⟩,⟨Z1954,Z6228,Z1954,Z1954⟩,⟨(R u126 Z2806 126),(R Z7074 u80 80),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4408,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1205,Z5544,Z1205,Z1205⟩,⟨(R Z2131 u109 109),Z6516,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2960 121),(R Z7298 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4981 u32 32) u96 96),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u28 (R u12 Z1402 12) 28),(R Z5740 u114 114),(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R u36 (R u12 Z2262 12) 36),Z6760,(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,⟨Z3375,Z7605,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,(R Z5262 u114 114),Z943,Z943⟩,⟨(R u36 Z1820 36),Z6012,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2667,Z6893,Z2667,Z2667⟩⟩,⟨⟨Z297,Z4126,Z297,Z297⟩,⟨Z1078,(R Z5426 u115 115),Z1078,Z1078⟩,⟨(R u7 Z1984 7),(R Z6296 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z2843 63),(R Z7196 u80 80),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z484,(R (R Z4461 u32 32) u96 96),Z484,Z484⟩,⟨Z1235,Z5584,Z1235,Z1235⟩,⟨Z2187,Z6616,Z2187,Z2187⟩,⟨(R u57 Z3022 57),(R Z7443 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5068 u115 115),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1472 u61 61),Z5772,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R (R u45 Z2319 45) u46 46) u61 61),(R Z6791 u80 80),(R (R (R u45 Z2319 45) u46 46) u61 61),(R (R (R u45 Z2319 45) u46 46) u61 61)⟩,⟨Z3469,Z7683,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3786,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z977,(R Z5303 u115 115),Z977,Z977⟩,⟨(R u36 Z1836 36),Z6072,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2684,Z6920,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z326 71),Z4240,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1123 u94 94),Z5462,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2021 71),Z6368,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7225,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4674 u114 114) u115 115),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u28 Z1290 28),(R (R (R Z5619 u32 32) u96 96) u114 114),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2225,Z6684,Z2225,Z2225⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z7473 u80 80),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5120 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u63 Z1566 63),(R Z5809 u115 115),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2432,Z6816,Z2432,Z2432⟩,⟨Z3522,Z7775,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3829,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1002,(R (R Z5345 u32 32) u96 96),Z1002,Z1002⟩,⟨Z1909,Z6152,Z1909,Z1909⟩,⟨(R (R Z2744 u54 54) u61 61),Z7008,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),Z4326,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),Z5503,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2072,Z6448,Z2072,Z2072⟩,⟨(R u57 Z2933 57),Z7268,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R (R Z4939 u32 32) u96 96),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨Z1352,(R (R (R Z5645 u32 32) u96 96) u115 115),Z1352,Z1352⟩,⟨(R u12 Z2246 12),Z6735,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7535,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5173 u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),(R (R Z5855 u114 114) u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2481,Z6855,Z2481,Z2481⟩,⟨Z3596,Z7808,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3707,Z7850,(R u65 Z19 65)⟩,⟨Z907,Z5233,Z907,Z907⟩,⟨(R Z1763 u114 114),Z5960,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2585 u54 54),Z6880,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z268,Z3877,Z268,Z268⟩,⟨Z1056,Z5401,Z1056,Z1056⟩,⟨Z1963,Z6244,Z1963,Z1963⟩,⟨(R u126 Z2818 126),Z7114,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4431 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1212,(R Z5566 u114 114),Z1212,Z1212⟩,⟨(R Z2159 u46 46),Z6532,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2964 121),Z7362,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z654,(R (R (R Z4986 u32 32) u96 96) u115 115),Z654,Z654⟩,⟨(R u28 (R u12 Z1414 12) 28),(R Z5745 u115 115),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨Z2280,(R Z6764 u80 80),Z2280,Z2280⟩,⟨Z3385,Z7621,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z964,(R Z5271 u114 114),Z964,Z964⟩,⟨(R u36 Z1824 36),Z6028,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2671,Z6897,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4140 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1087,(R (R Z5434 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u7 Z1992 7),(R Z6316 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2872 u115 115) u127 127),(R Z7200 u80 80),(R (R Z2872 u115 115) u127 127),(R (R Z2872 u115 115) u127 127)⟩⟩,⟨⟨(R Z488 u76 76),Z4548,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u57 Z1253 57),(R (R (R Z5602 u32 32) u96 96) u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2207,Z6632,Z2207,Z2207⟩,⟨(R u57 Z3032 57),(R Z7457 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z713 7),Z5081,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1495 u94 94),(R Z5777 u114 114),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2390 126),Z6798,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3491,Z7707,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3803,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z981 28),Z5308,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u36 Z1842 36),Z6092,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u115 115),Z6927,(R (R (R Z2713 u100 100) u114 114) u115 115),(R (R (R Z2713 u100 100) u114 114) u115 115)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4262 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1128 u94 94),Z5471,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2030,Z6392,Z2030,Z2030⟩,⟨Z2910,Z7239,Z2910,Z2910⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z4704 u115 115),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨Z1305,(R (R Z5623 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2234,Z6704,Z2234,Z2234⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7484 u80 80),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5124 u32 32) u96 96),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1590,(R (R Z5838 u114 114) u115 115),Z1590,Z1590⟩,⟨(R (R Z2450 u109 109) u127 127),Z6827,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3534,Z7785,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3835,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1009,(R (R Z5349 u32 32) u96 96),Z1009,Z1009⟩,⟨(R Z1922 u109 109),(R Z6176 u80 80),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2752,(R Z7038 u80 80),Z2752,Z2752⟩⟩,⟨⟨(R u71 Z363 71),Z4342,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R (R Z5511 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2079 u100 100),Z6464,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z2945 57),Z7275,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z599,Z4955,Z599,Z599⟩,⟨Z1381,Z5710,Z1381,Z1381⟩,⟨(R u36 Z2250 36),Z6743,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3320,Z7563,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z856 65),(R Z5181 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),(R Z5863 u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6859,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3613,Z7813,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z915 u114 114),(R (R Z5240 u32 32) u96 96),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1791,Z5976,Z1791,Z1791⟩,⟨Z2623,Z6884,Z2623,Z2623⟩⟩,⟨⟨Z288,Z3881,Z288,Z288⟩,⟨Z1067,(R Z5409 u115 115),Z1067,Z1067⟩,⟨Z1971,Z6264,Z1971,Z1971⟩,⟨(R u63 Z2827 63),(R Z7173 u80 80),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z440,(R (R Z4442 u32 32) u96 96),Z440,Z440⟩,⟨Z1224,(R Z5573 u114 114),Z1224,Z1224⟩,⟨Z2166,Z6584,Z2166,Z2166⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7410 u80 80),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z678 u46 46),Z5008,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1450,(R Z5756 u115 115),Z1450,Z1450⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6781 u80 80),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3427,Z7630,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z969 u115 115),(R Z5292 u114 114),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u36 Z1828 36),Z6040,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u36 Z2676 36),Z6903,(R u36 Z2676 36),(R u36 Z2676 36)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4168 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1103,(R (R Z5439 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u7 Z1997 7),(R Z6332 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2876 u115 115) u127 127),Z7204,(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩⟩,⟨⟨(R u12 Z497 12),Z4584,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u121 Z1270 121),(R (R Z5608 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2214,Z6648,Z2214,Z2214⟩,⟨(R u121 Z3048 121),(R Z7461 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z720 7),Z5093,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1499,Z5783,Z1499,Z1499⟩,⟨Z2401,Z6806,Z2401,Z2401⟩,⟨Z3503,Z7729,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3820,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z985 28),Z5320,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u45 Z1873 45),(R Z6112 u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2717 u100 100) u115 115),(R Z6938 u80 80),(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩⟩,⟨⟨Z334,Z4278,Z334,Z334⟩,⟨(R u7 Z1137 7),Z5491,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2047 36),Z6416,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2917,Z7260,Z2917,Z2917⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R (R Z4908 u32 32) u96 96),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5635 u32 32) u96 96),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2238,Z6715,Z2238,Z2238⟩,⟨(R u126 Z3198 126),(R Z7488 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z817 1),(R Z5142 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5843 u115 115),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2454,Z6834,Z2454,Z2454⟩,⟨Z3550,Z7790,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3858,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1018 u92 92),Z5371,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1928,Z6192,Z1928,Z1928⟩,⟨Z2761,Z7054,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z370 71),Z4358,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5516 u32 32) u96 96) u115 115),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),Z6480,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2950 121),Z7284,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u45 Z615 45),Z4964,(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R Z1388 u92 92),Z5715,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2254,Z6751,Z2254,Z2254⟩,⟨Z3325,Z7584,Z3325,Z3325⟩⟩,⟨⟨Z877,Z5187,Z877,Z877⟩,⟨Z1706,Z5874,Z1706,Z1706⟩,⟨Z2507,Z6864,Z2507,Z2507⟩,⟨Z3645,Z7824,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3721,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z938,(R (R Z5244 u32 32) u96 96),Z938,Z938⟩,⟨(R (R Z1815 u100 100) u115 115),Z5996,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨Z2634,Z6888,Z2634,Z2634⟩⟩,⟨⟨Z293,Z3885,Z293,Z293⟩,⟨Z1074,(R (R Z5418 u32 32) u96 96),Z1074,Z1074⟩,⟨Z1975,Z6280,Z1975,Z1975⟩,⟨(R u63 Z2836 63),(R Z7191 u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z472,(R (R (R Z4451 u32 32) u96 96) u115 115),Z472,Z472⟩,⟨Z1231,(R Z5578 u115 115),Z1231,Z1231⟩,⟨Z2177,Z6600,Z2177,Z2177⟩,⟨Z3018,(R Z7433 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5048 u115 115),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1461,(R Z5768 u114 114),Z1461,Z1461⟩,⟨(R u45 Z2310 45),(R Z6786 u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3446,Z7654,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3780,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z973,Z5296,Z973,Z973⟩,⟨(R u36 Z1832 36),Z6052,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u36 Z2680 36),Z6911,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u71 Z321 71),Z4179,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1109,Z5455,Z1109,Z1109⟩,⟨(R u71 Z2013 71),(R Z6348 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2885,Z7219,Z2885,Z2885⟩⟩,⟨⟨Z538,Z4614,Z538,Z538⟩,⟨(R u121 Z1277 121),(R (R Z5613 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2221,Z6664,Z2221,Z2221⟩,⟨(R u28 Z3080 28),(R Z7467 u80 80),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u71 Z742 71),Z5111,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u62 Z1518 62),(R Z5797 u115 115),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u63 Z2411 63),Z6812,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3515,Z7771,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3825,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z993,(R (R Z5327 u32 32) u96 96),Z993,Z993⟩,⟨(R u45 Z1888 45),Z6128,(R u45 Z1888 45),(R u45 Z1888 45)⟩,⟨Z2738,Z6978,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4317 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),(R Z5497 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2059,Z6432,Z2059,Z2059⟩,⟨(R Z2926 u128 128),Z7264,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z4927,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u28 Z1344 28),(R (R (R Z5640 u32 32) u96 96) u114 114),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2242,Z6726,Z2242,Z2242⟩,⟨(R u63 Z3230 63),Z7514,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u65 Z840 65),Z5155,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),Z5848,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2472,Z6849,Z2472,Z2472⟩,⟨Z3581,Z7798,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3862,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,Z5383,Z1023,Z1023⟩,⟨(R (R Z1949 u46 46) u54 54),Z6212,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2769,Z7063,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z392 1),Z4377,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1195,Z5532,Z1195,Z1195⟩,⟨(R u121 Z2117 121),Z6500,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2956 121),Z7290,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z631,Z4975,Z631,Z631⟩,⟨(R Z1392 u92 92),Z5734,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u12 Z2258 12),Z6756,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3337,Z7598,Z3337,Z3337⟩⟩,⟨⟨Z885,Z5198,Z885,Z885⟩,⟨(R u36 Z1726 36),Z5898,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u121 Z2550 121),Z6868,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3656,Z7830,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3675,Z7847,(R u1 Z15 1)⟩,⟨Z901,Z5220,Z901,Z901⟩,⟨(R Z1760 u100 100),Z5930,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2581 u54 54),Z6876,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨Z247,Z3874,Z247,Z247⟩,⟨Z1047,(R Z5398 u115 115),Z1047,Z1047⟩,⟨Z1957,Z6232,Z1957,Z1957⟩,⟨(R u126 Z2807 126),(R Z7075 u80 80),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4426 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1206 u32 32),(R Z5545 u114 114),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2136,Z6520,Z2136,Z2136⟩,⟨(R u121 Z2961 121),(R Z7299 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4982 u32 32) u96 96),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u28 (R u12 Z1404 12) 28),(R Z5741 u114 114),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨Z2269,Z6761,Z2269,Z2269⟩,⟨Z3378,Z7607,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3738,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z944,Z5266,Z944,Z944⟩,⟨(R u36 Z1821 36),Z6016,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2668,Z6894,Z2668,Z2668⟩⟩,⟨⟨Z298,Z4128,Z298,Z298⟩,⟨Z1079,Z5427,Z1079,Z1079⟩,⟨(R u7 Z1986 7),(R Z6300 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2848,(R Z7197 u80 80),Z2848,Z2848⟩⟩,⟨⟨Z485,(R (R Z4462 u32 32) u96 96),Z485,Z485⟩,⟨(R u57 Z1239 57),(R (R Z5598 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2188,Z6620,Z2188,Z2188⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7453 u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z705,Z5069,Z705,Z705⟩,⟨Z1484,(R (R Z5774 u114 114) u115 115),Z1484,Z1484⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R Z6792 u80 80),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3472,Z7697,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3787,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z978 28),(R Z5304 u115 115),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u36 Z1837 36),Z6076,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u36 Z2685 36),Z6923,(R u36 Z2685 36),(R u36 Z2685 36)⟩⟩,⟨⟨(R u71 Z327 71),Z4246,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1124 u94 94),Z5466,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2022 71),Z6372,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7227,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z545,(R Z4682 u114 114),Z545,Z545⟩,⟨(R u28 Z1291 28),(R (R (R Z5620 u32 32) u96 96) u115 115),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2226,Z6688,Z2226,Z2226⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z7480 u80 80),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5121 u32 32) u96 96) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u63 Z1568 63),Z5811,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2434,Z6817,Z2434,Z2434⟩,⟨Z3524,Z7777,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z3830,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨Z1003,(R (R (R Z5346 u32 32) u96 96) u114 114),Z1003,Z1003⟩,⟨(R Z1919 u109 109),Z6160,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2746,Z7023,Z2746,Z2746⟩⟩,⟨⟨(R u7 Z343 7),Z4328,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),Z5504,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2076,Z6452,Z2076,Z2076⟩,⟨(R u57 Z2939 57),Z7270,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4946 u114 114),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1358,(R (R Z5647 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u36 Z2247 36),Z6739,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7538,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5178 u114 114) u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),(R Z5857 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2485,Z6856,Z2485,Z2485⟩,⟨Z3609,Z7809,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,Z7851,(R u65 Z20 65)⟩,⟨(R Z912 u114 114),(R (R Z5236 u32 32) u96 96),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5964,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R Z2586 u54 54),Z6881,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨Z269,Z3878,Z269,Z269⟩,⟨Z1058,(R Z5404 u114 114),Z1058,Z1058⟩,⟨Z1965,Z6248,Z1965,Z1965⟩,⟨(R Z2821 u114 114),Z7124,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4434 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1215,Z5568,Z1215,Z1215⟩,⟨Z2160,Z6572,Z2160,Z2160⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7392,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z657,(R (R Z4987 u32 32) u96 96),Z657,Z657⟩,⟨(R (R u28 Z1416 28) u32 32),Z5748,(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6775,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3386,Z7624,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u115 115),Z5274,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u36 Z1825 36),Z6030,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u36 Z2672 36),Z6898,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u7 Z314 7),Z4150,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1088,(R (R Z5436 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u7 Z1993 7),(R Z6320 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2873 u115 115) u127 127),(R Z7201 u80 80),(R (R Z2873 u115 115) u127 127),(R (R Z2873 u115 115) u127 127)⟩⟩,⟨⟨(R Z490 u76 76),Z4562,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1256,(R (R Z5604 u32 32) u96 96),Z1256,Z1256⟩,⟨Z2210,Z6636,Z2210,Z2210⟩,⟨(R u57 Z3033 57),(R Z7458 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z714 7),(R Z5082 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1496 u94 94),(R Z5779 u115 115),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2391 126),Z6799,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3498,Z7713,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3805,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,Z5310,Z982,Z982⟩,⟨(R u36 Z1843 36),Z6100,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R (R Z2714 u114 114) u115 115),(R Z6932 u80 80),(R (R Z2714 u114 114) u115 115),(R (R Z2714 u114 114) u115 115)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4263 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,Z5477,Z1129,Z1129⟩,⟨(R u36 Z2041 36),Z6400,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2911,Z7244,Z2911,Z2911⟩⟩,⟨⟨(R u12 Z551 12),Z4714,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1313,(R (R (R Z5632 u32 32) u96 96) u114 114),Z1313,Z1313⟩,⟨Z2235,Z6708,Z2235,Z2235⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7485 u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z5125 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1591,(R Z5839 u114 114),Z1591,Z1591⟩,⟨(R (R Z2451 u109 109) u127 127),Z6828,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3545,Z7787,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3837,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1012,(R (R Z5350 u32 32) u96 96),Z1012,Z1012⟩,⟨(R Z1923 u109 109),Z6180,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2755,Z7044,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z364 71),(R Z4346 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),(R (R Z5512 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2081 u100 100),Z6468,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2947 57),Z7276,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u45 Z603 45),(R Z4960 u114 114),(R u45 Z603 45),(R u45 Z603 45)⟩,⟨Z1384,(R Z5711 u114 114),Z1384,Z1384⟩,⟨(R u36 (R u12 Z2251 12) 36),Z6744,(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,⟨Z3321,Z7565,Z3321,Z3321⟩⟩,⟨⟨Z859,(R Z5183 u115 115),Z859,Z859⟩,⟨(R u65 Z1701 65),(R Z5864 u115 115),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6860,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3620,Z7816,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z916 u114 114),(R (R (R Z5241 u32 32) u96 96) u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1802,Z5980,Z1802,Z1802⟩,⟨Z2630,Z6885,Z2630,Z2630⟩⟩,⟨⟨Z289,Z3882,Z289,Z289⟩,⟨Z1070,(R Z5410 u115 115),Z1070,Z1070⟩,⟨Z1972,Z6268,Z1972,Z1972⟩,⟨Z2828,Z7179,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z452 12),(R (R (R Z4446 u32 32) u96 96) u114 114),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1227,(R Z5574 u114 114),Z1227,Z1227⟩,⟨Z2171,Z6588,Z2171,Z2171⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7411 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z683,Z5010,Z683,Z683⟩,⟨Z1455,Z5757,Z1455,Z1455⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6782 u80 80),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3428,Z7632,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3775,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z970,(R Z5293 u115 115),Z970,Z970⟩,⟨(R u36 Z1829 36),(R Z6041 u80 80),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2677,Z6905,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z318 71),(R Z4170 u115 115),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,(R (R Z5440 u32 32) u96 96),Z1105,Z1105⟩,⟨(R u71 Z2007 71),(R Z6336 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2877 u115 115) u127 127),Z7206,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨(R u12 Z503 12),Z4594,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u121 Z1271 121),(R (R Z5610 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,Z6652,Z2217,Z2217⟩,⟨(R u121 Z3060 121),(R Z7462 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z722 7),(R Z5097 u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 Z1507 62),Z5784,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u45 Z2402 45),Z6807,(R u45 Z2402 45),(R u45 Z2402 45)⟩,⟨Z3505,Z7732,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3821,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z987 28),Z5323,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u45 Z1876 45),Z6116,(R u45 Z1876 45),(R u45 Z1876 45)⟩,⟨Z2719,(R Z6939 u80 80),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z335 7),(R Z4292 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R (R Z5494 u114 114) u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u36 Z2048 36),Z6420,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2920,Z7261,Z2920,Z2920⟩⟩,⟨⟨(R u12 Z555 12),Z4921,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1339 u94 94),(R (R Z5636 u32 32) u96 96),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2239,(R Z6716 u80 80),Z2239,Z2239⟩,⟨(R u126 Z3207 126),Z7490,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z823 1),Z5146,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5844 u115 115),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2459,Z6835,Z2459,Z2459⟩,⟨Z3560,Z7791,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3859,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1020 u92 92),Z5375,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1931,Z6200,Z1931,Z1931⟩,⟨Z2764,Z7059,Z2764,Z2764⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4369 u32 32) u96 96),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u71 Z1175 71),(R (R Z5517 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 (R u45 Z2089 45) 57),Z6484,(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨(R u121 Z2953 121),Z7285,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u45 Z618 45),(R (R Z4966 u32 32) u96 96),(R u45 Z618 45),(R u45 Z618 45)⟩,⟨(R Z1389 u92 92),Z5718,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u12 Z2255 12),Z6752,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3326,Z7585,Z3326,Z3326⟩⟩,⟨⟨Z879,Z5188,Z879,Z879⟩,⟨Z1712,Z5878,Z1712,Z1712⟩,⟨(R u57 Z2509 57),Z6865,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,Z7825,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3722,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z940,(R (R Z5245 u32 32) u96 96),Z940,Z940⟩,⟨(R (R Z1816 u100 100) u115 115),Z6000,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨Z2635,Z6889,Z2635,Z2635⟩⟩,⟨⟨Z294,Z3918,Z294,Z294⟩,⟨Z1075,Z5420,Z1075,Z1075⟩,⟨Z1976,Z6284,Z1976,Z1976⟩,⟨Z2837,(R Z7193 u80 80),Z2837,Z2837⟩⟩,⟨⟨Z473,(R (R Z4453 u32 32) u96 96),Z473,Z473⟩,⟨(R Z1232 u96 96),(R Z5579 u115 115),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2183,Z6604,Z2183,Z2183⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7435 u80 80),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5052,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1469 u61 61),(R Z5769 u115 115),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u45 Z2313 45),(R Z6788 u80 80),(R u45 Z2313 45),(R u45 Z2313 45)⟩,⟨Z3447,Z7656,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3782,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z974,(R (R Z5298 u114 114) u115 115),Z974,Z974⟩,⟨(R u36 Z1833 36),Z6056,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2681,Z6912,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4201 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1114,(R Z5458 u114 114),Z1114,Z1114⟩,⟨(R u71 Z2016 71),Z6352,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2888,Z7220,Z2888,Z2888⟩⟩,⟨⟨(R Z540 u76 76),(R Z4650 u114 114),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u121 Z1279 121),(R (R Z5614 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,Z6668,Z2222,Z2222⟩,⟨(R u28 Z3091 28),(R Z7469 u80 80),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5116 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u62 Z1519 62),Z5798,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u63 (R u45 Z2413 45) 63),Z6813,(R u63 (R u45 Z2413 45) 63),(R u63 (R u45 Z2413 45) 63)⟩,⟨Z3517,Z7772,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3826,Z141,Z141⟩,⟨Z997,(R (R Z5341 u32 32) u96 96),Z997,Z997⟩,⟨Z1894,Z6136,Z1894,Z1894⟩,⟨(R (R Z2740 u54 54) u61 61),Z6988,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4318 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R Z5499 u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2064,Z6436,Z2064,Z2064⟩,⟨(R Z2928 u128 128),Z7265,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R Z4932 u115 115),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u28 Z1346 28),(R (R (R Z5641 u32 32) u96 96) u114 114),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2243,Z6731,Z2243,Z2243⟩,⟨(R u63 Z3231 63),Z7517,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z843 65),Z5158,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),Z5850,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6851,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3583,Z7799,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3863,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1032,Z5386,Z1032,Z1032⟩,⟨(R (R Z1950 u46 46) u54 54),Z6216,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2770,(R Z7068 u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z398 1),Z4396,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1198,(R Z5536 u114 114),Z1198,Z1198⟩,⟨(R u121 Z2119 121),Z6504,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2957 121),Z7291,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z646,Z4976,Z646,Z646⟩,⟨Z1393,Z5736,Z1393,Z1393⟩,⟨(R u36 Z2259 36),Z6757,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3341,Z7601,Z3341,Z3341⟩⟩,⟨⟨Z887,Z5201,Z887,Z887⟩,⟨Z1729,Z5902,Z1729,Z1729⟩,⟨(R u121 Z2551 121),Z6869,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3658,Z7831,Z3658,Z3658⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40066 ok40066)
