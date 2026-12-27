import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s25518 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116991671687872519) (lf 57349) (lf 57349)) (node (lf 11745435815) (lf 8265096207105371308084) (lf 11745435815) (lf 11745435815)) (node (lf 121510062301325) (lf 7305631306099873546252) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507124990160) (lf 8191327260602071187536) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1155211) (lf 756690505345335324) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 8855401031261475225664) (lf 3288719403) (lf 3288719403)) (node (lf 46734814781461) (lf 7969885233938512265236) (lf 46734814781461) (lf 46734814781461)) (lf 3244303)) (node (node (lf 46732801187861) (lf 810740295796162600) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120623145) (lf 7674476113383164837896) (lf 8120623145) (lf 8120623145)) (node (lf 136903762043093) (lf 7969903251635556663322) (lf 136903762043093) (lf 136903762043093)) (lf 3539277)) (node (node (lf 990879889489035404) (lf 8264952087519248678956) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 117111747289283) (lf 936823494652854280) (lf 117111747289283) (lf 117111747289283)) (node (lf 16577798343) (lf 8560199068592405823526) (lf 16577798343) (lf 16577798343)) (lf 864776899422322716))) (node (node (node (lf 1335431) (lf 112159514787898) (lf 1335431) (lf 1335431)) (node (lf 3288670245) (lf 1080962874132430900) (lf 3288670245) (lf 3288670245)) (node (lf 7449731147) (lf 1044912086343614476) (lf 7449731147) (lf 7449731147)) (lf 958565)) (node (node (lf 7526974222789667537028) (lf 7822230220953321111580) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62125695672361) (lf 9150666036628746534988) (lf 62125695672361) (lf 62125695672361)) (node (lf 9002984002601856041108) (lf 6272631657866327261206) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3211559)) (node (node (lf 84023517546408279781031942) (lf 8264961092519480180776) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11584834534455804051482) (lf 5903633718300100444168) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14832804045) (lf 8560145022098342395936) (lf 14832804045) (lf 14832804045)) (lf 3375457)) (node (node (lf 6510092321) (lf 864785693166534700) (lf 6510092321) (lf 6510092321)) (node (lf 5973270597) (lf 8781532959386884407304) (lf 5973270597) (lf 5973270597)) (node (lf 7047258153) (lf 7453376411968333201450) (lf 7047258153) (lf 7047258153)) (lf 864783496760524840))) (node (node (node (lf 9463472261) (lf 954875280517398604) (lf 9463472261) (lf 9463472261)) (node (lf 127554691580068) (lf 7822338321638029361206) (lf 127554691580068) (lf 127554691580068)) (node (lf 5436465229) (lf 8559964871516177481748) (lf 5436465229) (lf 5436465229)) (lf 2023639)) (node (node (lf 1187857) (lf 1008892084880883740) (lf 1187857) (lf 1187857)) (node (lf 4094074917) (lf 123152013983834) (lf 4094074917) (lf 4094074917)) (node (lf 122609976631495) (lf 972859988790083606) (lf 122609976631495) (lf 122609976631495)) (lf 3178801)) (node (node (lf 5972860937) (lf 864783494143279144) (lf 5972860937) (lf 5972860937)) (node (lf 96111964126363120197550110) (lf 7231844327605877866504) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15034212558) (lf 936838887815643172) (lf 15034212558) (lf 15034212558)) (lf 3441009)) (node (node (lf 11476967587) (lf 7527091336166825705524) (lf 11476967587) (lf 11476967587)) (node (lf 5973352457) (lf 8781623031379431981064) (lf 5973352457) (lf 5973352457)) (node (lf 15973843114) (lf 936857579513495600) (lf 15973843114) (lf 15973843114)) (lf 810742494416699403))) (node (node (node (lf 1237127) (lf 1117015861950873696) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 1116998268757737530) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898670284) (lf 7969732111551181389844) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 210014640652350)) (node (node (lf 1812111379) (lf 1008892085149630492) (lf 1812111379) (lf 1812111379)) (node (lf 100617327796375) (lf 1103492970520854566) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769431) (lf 7969930271034297679894) (lf 66526963769431) (lf 66526963769431)) (lf 3309887)) (node (node (lf 18143888236565) (lf 9150548923247225389096) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 747672308155727880) (lf 1597507) (lf 1597507)) (node (lf 1013431976714764496) (lf 972868784883105830) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3416479)) (node (node (lf 95119098552453) (lf 7527136372163099492404) (lf 95119098552453) (lf 95119098552453)) (node (lf 1679437) (lf 8559955859918876213260) (lf 1679437) (lf 1679437)) (node (lf 16175194287) (lf 8191264200311683235902) (lf 16175194287) (lf 16175194287)) (lf 98959939239947)))) (node (node (node (node (lf 155659) (lf 864791193073483830) (lf 155659) (lf 155659)) (node (lf 6715398561535624495238) (lf 963869282344288308) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8117504253868195217548) (lf 7453223273088327909388) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 974931)) (node (node (lf 1155085) (lf 6641602571436743295004) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 8855446067257749012544) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486509076) (lf 8191327227616722354196) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3293463)) (node (node (lf 99516339626117) (lf 7896017203845363302440) (lf 99516339626117) (lf 99516339626117)) (node (lf 434217) (lf 5903624711100845686792) (lf 434217) (lf 434217)) (node (lf 123159866687700) (lf 8191093047033168429088) (lf 123159866687700) (lf 123159866687700)) (lf 3424597)) (node (node (lf 6375612447) (lf 819749694074175532) (lf 6375612447) (lf 6375612447)) (node (lf 112163408068740) (lf 1071931485487235080) (lf 112163408068740) (lf 112163408068740)) (node (lf 16577519783) (lf 8560262118987189125158) (lf 16577519783) (lf 16577519783)) (lf 1008892087766876188))) (node (node (node (lf 1597579) (lf 136347495383051) (lf 1597579) (lf 1597579)) (node (lf 7046766629) (lf 918834384642457654) (lf 7046766629) (lf 7046766629)) (node (lf 14027448523) (lf 7453376395475658784780) (lf 14027448523) (lf 14027448523)) (lf 2007253)) (node (node (lf 647199) (lf 8855247889082935050268) (lf 647199) (lf 647199)) (node (lf 91882494649641645491191848) (lf 9150593983432754987092) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 48934106488855) (lf 747680004737122326) (lf 48934106488855) (lf 48934106488855)) (lf 3326247)) (node (node (lf 963870385950048390) (lf 864783491727310888) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094124061) (lf 7010438362724686807048) (lf 4094124061) (lf 4094124061)) (node (lf 53332690034775) (lf 8560262115688654241824) (lf 53332690034775) (lf 53332690034775)) (lf 3514795)) (node (node (lf 123708011454621) (lf 8265060173910305767468) (lf 123708011454621) (lf 123708011454621)) (node (lf 7047094343) (lf 8191246156226359771144) (lf 7047094343) (lf 7047094343)) (node (lf 8121032745) (lf 8191264189316566958122) (lf 8121032745) (lf 8121032745)) (lf 963862688562855976))) (node (node (node (lf 10000375941) (lf 1117004866834595916) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 8265096208204882935862) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 7674539170375017906196) (lf 62128917192783) (lf 62128917192783)) (lf 13872496543863466164312)) (node (node (lf 3288473609) (lf 7896071240443822080028) (lf 3288473609) (lf 3288473609)) (node (lf 99517816152213) (lf 136347495727194) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 7969849206241004863510) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3375413)) (node (node (lf 729121) (lf 7896125290236420390952) (lf 729121) (lf 729121)) (node (lf 105565935550638) (lf 7969714090555602108424) (lf 105565935550638) (lf 105565935550638)) (node (lf 53332287299617) (lf 7305766427282834440228) (lf 53332287299617) (lf 53332287299617)) (lf 3539313)) (node (node (lf 12013887651) (lf 819754094939258932) (lf 12013887651) (lf 12013887651)) (node (lf 12101532535097922191368) (lf 5903624713299868942348) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 1974509) (lf 972891874627551280) (lf 1974509) (lf 1974509)) (lf 864785695515344940))) (node (node (node (lf 335881) (lf 131950724382820) (lf 335881) (lf 335881)) (node (lf 11068262641749675245580) (lf 1117010363385823290) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1080987069898653840) (lf 7453250299084138692628) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3252619)) (node (node (lf 12013707411) (lf 6641602578033813061672) (lf 12013707411) (lf 12013707411)) (node (lf 855784546461073558) (lf 1103503968992739416) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120901719) (lf 7231844337501482516506) (lf 8120901719) (lf 8120901719)) (lf 3227975)) (node (node (lf 10477894764999764770828) (lf 8855446054063609479208) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13356277955) (lf 7674593206973476683784) (lf 13356277955) (lf 13356277955)) (node (lf 1013430876934635680) (lf 7969849215037097885734) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3539325)) (node (node (lf 810742502202319010) (lf 8265006135112823734324) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 44535388872717) (lf 675616913140924428) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 7969885260326791331908) (lf 1974385) (lf 1974385)) (lf 864790093830291508)))) (node (node (node (node (lf 548899) (lf 963870384875814966) (lf 548899) (lf 548899)) (node (lf 22542605918217) (lf 9150548929844295155764) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898083468) (lf 7453232280287582666764) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023669)) (node (node (lf 81000834017446539126980612) (lf 8264916049926136627228) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 7896161338824648720460) (lf 7449600047) (lf 7449600047)) (node (lf 121510330785941) (lf 7010483406417541988374) (lf 121510330785941) (lf 121510330785941)) (lf 3375389)) (node (node (lf 810733704834072708) (lf 8855247895680004816936) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8120705065) (lf 7231790284410349322248) (lf 8120705065) (lf 8120705065)) (node (lf 136354476007636) (lf 909815090625511456) (lf 136354476007636) (lf 136354476007636)) (lf 3359063)) (node (node (lf 6375596055) (lf 954857684640153644) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 7674701293364533772296) (lf 1630279) (lf 1630279)) (node (lf 135255501095078) (lf 1044928579018031146) (lf 135255501095078) (lf 135255501095078)) (lf 774711504212951080))) (node (node (node (lf 7158066364012550996100) (lf 105562176782400) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128457) (lf 7527136373262611120182) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893198023) (lf 8560262104693537964044) (lf 13893198023) (lf 13893198023)) (lf 8121147479)) (node (node (lf 1433745) (lf 7527091322972686172188) (lf 1433745) (lf 1433745)) (node (lf 3959857203) (lf 1080981565830021206) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038389123694614) (lf 8191102048734865047574) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3195179)) (node (node (lf 2214780937) (lf 92365688094760) (lf 2214780937) (lf 2214780937)) (node (lf 4094074925) (lf 7674521149379438624776) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 7010528450110397169700) (lf 6510338135) (lf 6510338135)) (lf 3506533)) (node (node (lf 123158188531868) (lf 8855401020266358947884) (lf 123158188531868) (lf 123158188531868)) (node (lf 7047012361) (lf 8191264170624869285896) (lf 7047012361) (lf 7047012361)) (node (lf 16712016041) (lf 999903577189630000) (lf 16712016041) (lf 16712016041)) (lf 1008898684836642856))) (node (node (node (lf 13221666949) (lf 1080980467862077524) (lf 13221666949) (lf 13221666949)) (node (lf 10994520702000933650442) (lf 1116992771199811638) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7584096337) (lf 7231844334202947633172) (lf 7584096337) (lf 7584096337)) (lf 1121531563521933528)) (node (node (lf 5436219409) (lf 9150449837458353291292) (lf 5436219409) (lf 5436219409)) (node (lf 134152566636692) (lf 1117024657037197412) (lf 134152566636692) (lf 134152566636692)) (node (lf 9076798002144061472918) (lf 7453367393773962166294) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178809)) (node (node (lf 50031738740763) (lf 954855486019764264) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362592289) (lf 6272631650169745866760) (lf 4362592289) (lf 4362592289)) (node (lf 1585320401054597152) (lf 7305793448880598712356) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3424633)) (node (node (lf 55528894308389) (lf 918833285130829876) (lf 55528894308389) (lf 55528894308389)) (node (lf 99739700883462732043010058) (lf 666609713886167052) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177901) (lf 7674728344649111994430) (lf 16175177901) (lf 16175177901)) (lf 94564040146955))) (node (node (node (lf 756683911430455428) (lf 1117024658043895920) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 95119232770189) (lf 9150503900445091135552) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 972858889278455828) (lf 6107619411) (lf 6107619411)) (lf 3482023)) (node (node (lf 14161207443) (lf 7822194198753371848744) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220062870) (lf 5682227753418909384712) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901717) (lf 6272631660065350516762) (lf 8120901717) (lf 8120901717)) (lf 3457353)) (node (node (lf 88521223397525) (lf 9150666016837537234984) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161600707) (lf 765686706665242632) (lf 14161600707) (lf 14161600707)) (node (lf 13134604255219359170628) (lf 7969876236634862157862) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3441023)) (node (node (lf 810742502202318980) (lf 7822338320538517733428) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1495239061920055308) (lf 7969669056758351577100) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129454063665) (lf 8191291225207982391364) (lf 62129454063665) (lf 62129454063665)) (lf 954862086377865268)))) (node (node (node (node (lf 1204357) (lf 1116992771199516679) (lf 1204357) (lf 1204357)) (node (lf 57727649128487) (lf 1116991671688183860) (lf 57727649128487) (lf 57727649128487)) (node (lf 6376005711) (lf 8560054939110678544396) (lf 6376005711) (lf 6376005711)) (lf 2023603)) (node (node (lf 112710479093893) (lf 6715425576528734748700) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226791) (lf 1117004865827717196) (lf 12819226791) (lf 12819226791)) (node (lf 119311307415701) (lf 7674566193072293806102) (lf 119311307415701) (lf 119311307415701)) (lf 3277089)) (node (node (lf 954862087519248516) (lf 7527091329569755938856) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 34638710399019) (lf 7969660047360073564168) (lf 34638710399019) (lf 34638710399019)) (node (lf 1558297154224209946) (lf 7453340377673756033056) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3359067)) (node (node (lf 4362346525) (lf 7527136367765052981292) (lf 4362346525) (lf 4362346525)) (node (lf 14430036163) (lf 7674728314962298044424) (lf 14430036163) (lf 14430036163)) (node (lf 7584161893) (lf 8560145027595900534826) (lf 7584161893) (lf 7584161893)) (lf 819747500218302504))) (node (node (node (lf 1409392645) (lf 1116998269764829248) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402149) (lf 8265006136212335362102) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040714439) (lf 7231799298206673846292) (lf 16040714439) (lf 16040714439)) (lf 7986667575)) (node (node (lf 1433735) (lf 9150404801462079504412) (lf 1433735) (lf 1433735)) (node (lf 12148170899) (lf 9150593984532266614870) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 855766396733620246) (lf 122610110881943) (lf 122610110881943)) (lf 3440941)) (node (node (lf 729111) (lf 7822284270745919422504) (lf 729111) (lf 729111)) (node (lf 35738356244535) (lf 5903651732698609958920) (lf 35738356244535) (lf 35738356244535)) (node (lf 6376087631) (lf 8560054952304818077732) (lf 6376087631) (lf 6376087631)) (lf 3309935)) (node (node (lf 2617548835) (lf 9150593961442522431532) (lf 2617548835) (lf 2617548835)) (node (lf 7047159877) (lf 8560226073697495678984) (lf 7047159877) (lf 7047159877)) (node (lf 16040960171) (lf 936856480001851440) (lf 16040960171) (lf 16040960171)) (lf 1080956277062172683))) (node (node (node (lf 188423) (lf 1117010364392734806) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 9150666024534118629430) (lf 1417261) (lf 1417261)) (node (lf 132506252353743) (lf 7969714097152671875092) (lf 132506252353743) (lf 132506252353743)) (lf 1941725)) (node (node (lf 10805715081) (lf 954848889621086236) (lf 10805715081) (lf 10805715081)) (node (lf 3691307031) (lf 1103489670777962516) (lf 3691307031) (lf 3691307031)) (node (lf 5973401685) (lf 7674737329858134196246) (lf 5973401685) (lf 5973401685)) (lf 3440955)) (node (node (lf 85772310036618) (lf 9150539916047970631720) (lf 85772310036618) (lf 85772310036618)) (node (lf 12953567392) (lf 7453223270889304653832) (lf 12953567392) (lf 12953567392)) (node (lf 123709890961617) (lf 8560262117887677497380) (lf 123709890961617) (lf 123709890961617)) (lf 3187075)) (node (node (lf 95119098552483) (lf 1008905279020417076) (lf 95119098552483) (lf 95119098552483)) (node (lf 13893214411) (lf 7453151215494289850380) (lf 13893214411) (lf 13893214411)) (node (lf 7584210991) (lf 7674737351848366751806) (lf 7584210991) (lf 7584210991)) (lf 1116987273641295883))) (node (node (node (lf 106507) (lf 6715371533333206204444) (lf 106507) (lf 106507)) (node (lf 129753983303820) (lf 8855392024062220468288) (lf 129753983303820) (lf 129753983303820)) (node (lf 14430134467) (lf 7674728321559367811092) (lf 14430134467) (lf 14430134467)) (lf 3195149)) (node (node (lf 1946329107) (lf 774711501595705384) (lf 1946329107) (lf 1946329107)) (node (lf 4362526761) (lf 630578717843881992) (lf 4362526761) (lf 4362526761)) (node (lf 794713) (lf 7453250302382673575962) (lf 794713) (lf 794713)) (lf 3391821)) (node (node (lf 720662262378037388) (lf 7527082324569524437036) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5704884293) (lf 855758700152225800) (lf 5704884293) (lf 5704884293)) (node (lf 13134604255219358924836) (lf 8191246172719034187814) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 774704900767711243)) (node (node (lf 10846928735012546469894) (lf 8855355988668131672116) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 114912724082829) (lf 7305604284502109274124) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192107241) (lf 8191291226307494019142) (lf 132507192107241) (lf 132507192107241)) (lf 98962757812235))))) (node (node (node (node (node (lf 155653) (lf 1116991672695062580) (lf 155653) (lf 155653)) (node (lf 12282306727) (lf 954862083760619572) (lf 12282306727) (lf 12282306727)) (node (lf 130306155323533) (lf 7453205258689818394636) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507124957392) (lf 8560262142076933308496) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1269899) (lf 8264898035527627112476) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 9150548936441364922432) (lf 3288719399) (lf 3288719399)) (node (lf 12544308436063486623812) (lf 7674755343157132083220) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3293455)) (node (node (lf 99516339626131) (lf 7084360464600666636328) (lf 99516339626131) (lf 99516339626131)) (node (lf 991287) (lf 7969624018563054534664) (lf 991287) (lf 991287)) (node (lf 136904298930391) (lf 8191264180520473935898) (lf 136904298930391) (lf 136904298930391)) (lf 3342673)) (node (node (lf 2214846491) (lf 810742497637990444) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289221) (lf 972852292208689160) (lf 117111747289221) (lf 117111747289221)) (node (lf 15637995687) (lf 7969930279830390702118) (lf 15637995687) (lf 15637995687)) (lf 954848891969896476))) (node (node (node (lf 1597575) (lf 9328869434) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 1116991671688265780) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 7453340366678639755276) (lf 6375989319) (lf 6375989319)) (lf 958549)) (node (node (lf 7527046280383705464964) (lf 7896017197248293535772) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446957) (lf 8265105231896812109908) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002017000365523092) (lf 738672805482364950) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227943)) (node (node (lf 118209782145171) (lf 819747497869492264) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575931) (lf 6051207670890045292552) (lf 4362575931) (lf 4362575931)) (node (lf 14832803997) (lf 7453376406470775062560) (lf 14832803997) (lf 14832803997)) (lf 3408225)) (node (node (lf 87046201075363972919820304) (lf 8855301941074556616748) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7047012421) (lf 7453376393276635529224) (lf 7047012421) (lf 7047012421)) (node (lf 8121098345) (lf 7674737340853250474026) (lf 8121098345) (lf 8121098345)) (lf 954855489039663144))) (node (node (node (lf 10000343173) (lf 112159246549068) (lf 10000343173) (lf 10000343173)) (node (lf 1044928033423917192) (lf 918834386253217846) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62127843434573) (lf 7231817312605183361044) (lf 62127843434573) (lf 62127843434573)) (lf 2023607)) (node (node (lf 1140957193) (lf 85768618328092) (lf 1140957193) (lf 1140957193)) (node (lf 4094074901) (lf 1080987063388209242) (lf 4094074901) (lf 4094074901)) (node (lf 118211661586583) (lf 7231979443291280621590) (lf 118211661586583) (lf 118211661586583)) (lf 3211569)) (node (node (lf 729109) (lf 8855301938875533361192) (lf 729109) (lf 729109)) (node (lf 106115691372719) (lf 7305631303900850290696) (lf 106115691372719) (lf 106115691372719)) (node (lf 123160269340878) (lf 972867685371478052) (lf 123160269340878) (lf 123160269340878)) (lf 3457393)) (node (node (lf 12013838499) (lf 7822239241346715402292) (lf 12013838499) (lf 12013838499)) (node (lf 7047094281) (lf 8560289124092278980616) (lf 7047094281) (lf 7047094281)) (node (lf 130857723052202) (lf 936859778536783920) (lf 130857723052202) (lf 130857723052202)) (lf 810742500255236140))) (node (node (node (lf 1368199) (lf 1117015862219309152) (lf 1368199) (lf 1368199)) (node (lf 33538393350181) (lf 1117004865827602490) (lf 33538393350181) (lf 33538393350181)) (node (lf 1008921229322190992) (lf 8191093040436098662420) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 210014640521278)) (node (node (lf 1812127763) (lf 8855446047466539712540) (lf 1812127763) (lf 1812127763)) (node (lf 105015642742935) (lf 909820591069544490) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288983) (lf 8191291199919214952470) (lf 6510288983) (lf 6510288983)) (lf 3350935)) (node (node (lf 18143888236557) (lf 92365688356904) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 7231871349203642138632) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714764448) (lf 1044926379994775590) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3441021)) (node (node (lf 99517145063557) (lf 7822284277342989189172) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535388921925) (lf 8781316788803793485836) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194287) (lf 8560226103384309628990) (lf 16175194287) (lf 16175194287)) (lf 98965375107124)))) (node (node (node (node (lf 286731) (lf 864791193341919286) (lf 286731) (lf 286731)) (node (lf 1384489) (lf 8265105214304626065460) (lf 1384489) (lf 1384489)) (node (lf 8707800064226900869260) (lf 7674584201973245181964) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 811091)) (node (node (lf 42334217805837) (lf 774704901707366428) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243499) (lf 9150593972437638709312) (lf 4228243499) (lf 4228243499)) (node (lf 121510599237843) (lf 8560262109091584475156) (lf 121510599237843) (lf 121510599237843)) (lf 3195163)) (node (node (lf 117108525670533) (lf 810740297943646248) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120606761) (lf 6051198663690790535176) (lf 8120606761) (lf 8120606761)) (node (lf 1117015867454570708) (lf 7453232291282698944544) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3473749)) (node (node (lf 4228112411) (lf 7084369473998944649260) (lf 4228112411) (lf 4228112411)) (node (lf 116561454579844) (lf 7231979435594699227144) (lf 116561454579844) (lf 116561454579844)) (node (lf 135255904026822) (lf 855777391849898026) (lf 135255904026822) (lf 135255904026822)) (lf 85768618082315))) (node (node (node (lf 1335443) (lf 136348770959418) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 954863182198292534) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448519) (lf 7674755338759085572108) (lf 14027448519) (lf 14027448519)) (lf 2007221)) (node (node (lf 81605370723245044590002182) (lf 9150395794262824747036) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91882494582086001678942224) (lf 1117009263874310228) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 47834326425623) (lf 7231871356900223533078) (lf 47834326425623) (lf 47834326425623)) (lf 3424553)) (node (node (lf 117659959222406) (lf 954855485616898088) (lf 117659959222406) (lf 117659959222406)) (node (lf 4362575925) (lf 7231799291609604079624) (lf 4362575925) (lf 4362575925)) (node (lf 53332690034767) (lf 747687701318516772) (lf 53332690034767) (lf 53332690034767)) (lf 3391845)) (node (node (lf 123708011454609) (lf 7896161321232462676012) (lf 123708011454609) (lf 123708011454609)) (node (lf 5436399625) (lf 8560181037701221892104) (lf 5436399625) (lf 5436399625)) (node (lf 13282196226605860028456) (lf 8560262121186212380714) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 92368037167144))) (node (node (node (lf 11074117765) (lf 1008922873824018516) (lf 11074117765) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 954863183272247350) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6510223437) (lf 7969687075554907602964) (lf 6510223437) (lf 6510223437)) (lf 136905775456473)) (node (node (lf 5435957257) (lf 8265006121918684200988) (lf 5435957257) (lf 5435957257)) (node (lf 134152566751396) (lf 1117024657037197402) (lf 134152566751396) (lf 134152566751396)) (node (lf 8191327264458147414166) (lf 8191210135125922136086) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3424565)) (node (node (lf 729097) (lf 8265060171711282511912) (lf 729097) (lf 729097)) (node (lf 12819284142) (lf 8191075019440519381000) (lf 12819284142) (lf 12819284142)) (node (lf 1585320401457315920) (lf 7674701308757696561188) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3252619)) (node (node (lf 1351717) (lf 8855256909476329340980) (lf 1351717) (lf 1351717)) (node (lf 12101532535098593296392) (lf 6051198665889813790732) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 1941709) (lf 999917870841004080) (lf 1941709) (lf 1941709)) (lf 864785690750451723))) (node (node (node (lf 92918464454789) (lf 136348502524004) (lf 92918464454789) (lf 92918464454789)) (node (lf 11068316686594672508940) (lf 1117015860944044090) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1728595) (lf 7969759133148945661972) (lf 1728595) (lf 1728595)) (lf 3293443)) (node (node (lf 14161191059) (lf 6715389554328785485864) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220161190) (lf 1103509466550960216) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510288981) (lf 7305631313796454940698) (lf 6510288981) (lf 6510288981)) (lf 3293511)) (node (node (lf 10478020867438799962132) (lf 9150593959243499175976) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 13624713411) (lf 7969741112153366380552) (lf 13624713411) (lf 13624713411)) (node (lf 6778806339) (lf 8191210143922015158310) (lf 6778806339) (lf 6778806339)) (lf 3359103)) (node (node (lf 774711505958748292) (lf 864790091213045812) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1495239061920104516) (lf 7231799293808627335180) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856913489) (lf 8191246189211708604484) (lf 62129856913489) (lf 62129856913489)) (lf 918833285130780683)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008906381149601846) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 1008905279020679220) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 7010528436916257636364) (lf 1695823) (lf 1695823)) (lf 2007251)) (node (node (lf 95118293082253) (lf 774704904525938716) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 8855392030659290234956) (lf 11745452199) (lf 11745452199)) (node (lf 117112149942421) (lf 7231844335302459260950) (lf 117112149942421) (lf 117112149942421)) (lf 3440925)) (node (node (lf 954848892909928580) (lf 9150395800859894513704) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 991297) (lf 7305577260705321746440) (lf 991297) (lf 991297)) (node (lf 52232909840411) (lf 972865486348222496) (lf 52232909840411) (lf 52232909840411)) (lf 3408215)) (node (node (lf 6375858207) (lf 1008900880973905964) (lf 6375858207) (lf 6375858207)) (node (lf 47834057990211) (lf 7969849198544423469064) (lf 47834057990211) (lf 47834057990211)) (node (lf 135255903748262) (lf 7453340383171314171946) (lf 135255903748262) (lf 135255903748262)) (lf 810740300963545128))) (node (node (node (lf 1089541) (lf 105562445217856) (lf 1089541) (lf 1089541)) (node (lf 7046766601) (lf 7822284278442500816950) (lf 7046766601) (lf 7046766601)) (node (lf 14966972619) (lf 5903633724897170210836) (lf 14966972619) (lf 14966972619)) (lf 8121147447)) (node (node (lf 1695889) (lf 7822239228152575868956) (lf 1695889) (lf 1695889)) (node (lf 3959873587) (lf 1117010363385856086) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748167) (lf 765694403246637078) (lf 119311441748167) (lf 119311441748167)) (lf 3244331)) (node (node (lf 270359) (lf 1080956277062320168) (lf 270359) (lf 270359)) (node (lf 4094074909) (lf 7969669054559328321544) (lf 4094074909) (lf 4094074909)) (node (lf 6510338127) (lf 7453250307880231714852) (lf 6510338127) (lf 6510338127)) (lf 3539301)) (node (node (lf 1008911880453062800) (lf 9150548925446248644652) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5973352517) (lf 8781559980984648679432) (lf 5973352517) (lf 5973352517)) (node (lf 136905372803241) (lf 1044939574134423600) (lf 136905372803241) (lf 136905372803241)) (lf 92368037249064))) (node (node (node (lf 13221798021) (lf 117656804606038) (lf 13221798021) (lf 13221798021)) (node (lf 11745468587) (lf 9150593966940080570422) (lf 11745468587) (lf 11745468587)) (node (lf 101553901350691461298487312) (lf 7305631310497920057364) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 136905574121688)) (node (node (lf 9731940489) (lf 8265060165114212745244) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 1103492968507588616) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 7674728322658879438870) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211577)) (node (node (lf 85231410240267290920763402) (lf 8265096200508301541416) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356162593) (lf 738665108900970504) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025179345) (lf 7674728330355460833316) (lf 123710025179345) (lf 123710025179345)) (lf 3449251)) (node (node (lf 55528894341157) (lf 954862082686664756) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175202411205714526218) (lf 7010429357724455305228) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15906480301) (lf 7969876249829001691198) (lf 15906480301) (lf 15906480301)) (lf 1008900880973791243))) (node (node (node (lf 92368171745412) (lf 1117024658312331376) (lf 92368171745412) (lf 92368171745412)) (node (lf 130303739076749) (lf 7896161332227578953792) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 7453340371076686266388) (lf 14430150867) (lf 14430150867)) (lf 3514795)) (node (node (lf 12013756563) (lf 7895981175048344272936) (lf 12013756563) (lf 12013756563)) (node (lf 4362526773) (lf 5903588682303826657288) (lf 4362526773) (lf 4362526773)) (node (lf 729173) (lf 738675004505620506) (lf 729173) (lf 729173)) (lf 3490121)) (node (node (lf 88521223348365) (lf 6715425585324827770924) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 7231889363602151653384) (lf 14161633475) (lf 14161633475)) (node (lf 13134604255219359170596) (lf 7453376409769309945894) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3473791)) (node (node (lf 1368103) (lf 7896125296833490157620) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 6051225687487578062860) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657386792662138960) (lf 8560226106682844512324) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 963869285364187188)))) (node (node (node (node (lf 1335429) (lf 1116992772206690358) (lf 1335429) (lf 1335429)) (node (lf 2751782921) (lf 1008905279289163828) (lf 2751782921) (lf 2751782921)) (node (lf 7449747535) (lf 855760899175481356) (lf 7449747535) (lf 7449747535)) (lf 1728691)) (node (node (lf 112711552835717) (lf 810733698726395932) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452263) (lf 1008918473428697164) (lf 16040452263) (lf 16040452263)) (node (lf 121510330671253) (lf 7969714098252183502870) (lf 121510330671253) (lf 121510330671253)) (lf 3195173)) (node (node (lf 1237015) (lf 7822239234749645635624) (lf 1237015) (lf 1237015)) (node (lf 34638710399003) (lf 8191020976244990836744) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101305045) (lf 7674701306558673305632) (lf 15101305045) (lf 15101305045)) (lf 3391835)) (node (node (lf 6509830173) (lf 7822284272944942678060) (lf 6509830173) (lf 6509830173)) (node (lf 14430101703) (lf 7969876220142187741192) (lf 14430101703) (lf 14430101703)) (node (lf 62129454227497) (lf 7305793452179133595690) (lf 62129454227497) (lf 62129454227497)) (lf 92362869374987))) (node (node (node (lf 2483134469) (lf 1116998268757737483) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402121) (lf 864791190724673590) (lf 128104447402121) (lf 128104447402121)) (node (lf 16040845519) (lf 7305586274501646270484) (lf 16040845519) (lf 16040845519)) (lf 2040055)) (node (node (lf 1695879) (lf 864776894657544220) (lf 1695879) (lf 1695879)) (node (lf 12282388643) (lf 1080981565830103126) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415303) (lf 882787994900496406) (lf 135804250415303) (lf 135804250415303)) (lf 3457325)) (node (node (lf 2214764553) (lf 7896071247040891846696) (lf 2214764553) (lf 2214764553)) (node (lf 4362592315) (lf 7453178234893030866952) (lf 4362592315) (lf 4362592315)) (node (lf 123710025162959) (lf 855774093315014692) (lf 123710025162959) (lf 123710025162959)) (lf 3342703)) (node (node (lf 2885984291) (lf 1116987273641754668) (lf 2885984291) (lf 2885984291)) (node (lf 5973254153) (lf 8781587002582412951560) (lf 5973254153) (lf 5973254153)) (node (lf 15906463915) (lf 999906875724562480) (lf 15906463915) (lf 15906463915)) (lf 1080956278874701864))) (node (node (node (lf 319495) (lf 136348502523994) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 918839882200645690) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353741) (lf 6272631656766815633428) (lf 132506252353741) (lf 132506252353741)) (lf 16376496348)) (node (node (lf 14026940553) (lf 9150539909450900865052) (lf 14026940553) (lf 14026940553)) (node (lf 34638307581975) (lf 1103492969312894996) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 7969885235038023893014) (lf 66526426882133) (lf 66526426882133)) (lf 3211583)) (node (node (lf 85772310036618) (lf 8265105207707556298792) (lf 85772310036618) (lf 85772310036618)) (node (lf 1581246) (lf 7674584199774221926408) (lf 1581246) (lf 1581246)) (node (lf 123709890961569) (lf 7453250308979743342630) (lf 123709890961569) (lf 123709890961569)) (lf 3219847)) (node (node (lf 99517145063587) (lf 98962757861428) (lf 99517145063587) (lf 99517145063587)) (node (lf 13758980291) (lf 7674512144379207122956) (lf 13758980291) (lf 13758980291)) (node (lf 1648379043718479918) (lf 7969885257028256448574) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 1116987274916986924))) (node (node (node (lf 221195) (lf 756690503197851676) (lf 221195) (lf 221195)) (node (lf 1062944631225090188) (lf 9150539929242110165056) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134419) (lf 8191237155624174780436) (lf 14430134419) (lf 14430134419)) (lf 3293453)) (node (node (lf 3557007381) (lf 8855211866882985787432) (lf 3557007381) (lf 3557007381)) (node (lf 532535) (lf 7231754255613330292744) (lf 532535) (lf 532535)) (node (lf 8120967257) (lf 909811792090628122) (lf 8120967257) (lf 8120967257)) (lf 3440973)) (node (node (lf 990879889489084564) (lf 7822230229749414133804) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 6778626117) (lf 882780298319101960) (lf 6778626117) (lf 6778626117)) (node (lf 16577847529) (lf 7674755353052736733222) (lf 16577847529) (lf 16577847529)) (lf 810733703893778460)) (node (node (lf 10846928735012479320070) (lf 9150503893848021368884) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130305886871693) (lf 7453178237092054122508) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192074449) (lf 8560226107782356140102) (lf 132507192074449) (lf 132507192074449)) (lf 98965375451188))))) (node (node (node (node (node (lf 286725) (lf 1116991671687872523) (lf 286725) (lf 286725)) (node (lf 12282290339) (lf 8855392017465150701620) (lf 12282290339) (lf 12282290339)) (node (lf 130305886822541) (lf 7674566187574735667212) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506990739664) (lf 8560289168072744091736) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1400971) (lf 756690506016423964) (lf 1400971) (lf 1400971)) (node (lf 4228259887) (lf 1116998268757950528) (lf 4228259887) (lf 4228259887)) (node (lf 12544308436063486623764) (lf 7969903248337021779988) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3227927)) (node (node (lf 117108525670547) (lf 7527082322370501181480) (lf 117108525670547) (lf 117108525670547)) (node (lf 532533) (lf 5534689829625983565832) (lf 532533) (lf 532533)) (node (lf 136904298930389) (lf 8560262112390119358490) (lf 136904298930389) (lf 136904298930389)) (lf 3375445)) (node (node (lf 2214846487) (lf 8855247897879028072492) (lf 2214846487) (lf 2214846487)) (node (lf 116561924366530) (lf 999873890375565320) (lf 116561924366530) (lf 116561924366530)) (node (lf 16577847495) (lf 8191291208715307974694) (lf 16577847495) (lf 16577847495)) (lf 954848888546885643))) (node (node (node (lf 1204363) (lf 123154631229498) (lf 1204363) (lf 1204363)) (node (lf 57727649128485) (lf 9150666023434607001652) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731143) (lf 8191210129628363997196) (lf 7449731143) (lf 7449731143)) (lf 958517)) (node (node (lf 7527046286980976582794) (lf 8264952078723155656732) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62126769446953) (lf 9150548947436481200212) (lf 62126769446953) (lf 62126769446953)) (node (lf 9003002018649834291348) (lf 7674584207470803320854) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3260711)) (node (node (lf 100065692762246) (lf 8855256902879259574312) (lf 100065692762246) (lf 100065692762246)) (node (lf 4094124085) (lf 6124994647185017716744) (lf 4094124085) (lf 4094124085)) (node (lf 14832738461) (lf 7969903254934091546656) (lf 14832738461) (lf 14832738461)) (lf 3440993)) (node (node (lf 106113677893777) (lf 9150449846254446313516) (lf 106113677893777) (lf 106113677893777)) (node (lf 4765294601) (lf 7674737322161552801800) (lf 4765294601) (lf 4765294601)) (node (lf 66528037642281) (lf 7674755355251759988778) (lf 66528037642281) (lf 66528037642281)) (lf 954855489308098600))) (node (node (node (lf 11074084997) (lf 112156897542155) (lf 11074084997) (lf 11074084997)) (node (lf 127554691580040) (lf 9150503894947532996662) (lf 127554691580040) (lf 127554691580040)) (node (lf 6510223439) (lf 7305604288900155785236) (lf 6510223439) (lf 6510223439)) (lf 16577650871)) (node (node (lf 3288473613) (lf 1080949679992553500) (lf 3288473613) (lf 3288473613)) (node (lf 3557072917) (lf 1117015860944044122) (lf 3557072917) (lf 3557072917)) (node (lf 135804653068487) (lf 7453340372176197894166) (lf 135804653068487) (lf 135804653068487)) (lf 3244337)) (node (node (lf 270345) (lf 9150449844055423057960) (lf 270345) (lf 270345)) (node (lf 12886466742) (lf 7453205256490795139080) (lf 12886466742) (lf 12886466742)) (node (lf 14967029966) (lf 999889283538354212) (lf 14967029966) (lf 14967029966)) (lf 3482023)) (node (node (lf 11476983971) (lf 7896026217641687826484) (lf 11476983971) (lf 11476983971)) (node (lf 7047159817) (lf 5534689831825006821388) (lf 7047159817) (lf 7047159817)) (node (lf 15839346858) (lf 972888576092618800) (lf 15839346858) (lf 15839346858)) (lf 819749699509993516))) (node (node (node (lf 1630343) (lf 131950455947364) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 1117009263874179130) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080978823360118928) (lf 7453232284685629177876) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 210014103650366)) (node (node (lf 10134659219) (lf 9150593952646429409308) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 1103492970789290026) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901719) (lf 8191327228716233981974) (lf 8120901719) (lf 8120901719)) (lf 3547567)) (node (node (lf 15944730714125) (lf 1116985074618417192) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 7305658325498614562824) (lf 5033730115) (lf 5033730115)) (node (lf 1013431976714698912) (lf 7231979452087373643814) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3473789)) (node (node (lf 99517413499013) (lf 7896071253637961613364) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388921869) (lf 6051207673089068548108) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958095) (lf 8560262132181328658494) (lf 1958095) (lf 1958095)) (lf 864790093561856052)))) (node (node (node (node (lf 548875) (lf 918834388602028086) (lf 548875) (lf 548875)) (node (lf 26940786663461) (lf 963869283015376948) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854109071898132620) (lf 7969732107153134878732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 811059)) (node (node (lf 80999653353768227677749252) (lf 7084324429206577840156) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 1116998268758032448) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530437) (lf 7453178242589612261398) (lf 119311307530437) (lf 119311307530437)) (lf 3277083)) (node (node (lf 117110136348821) (lf 8264952085320225423400) (lf 117110136348821) (lf 117110136348821)) (node (lf 991285) (lf 666607514862911496) (lf 991285) (lf 991285)) (node (lf 136354006221012) (lf 7453250305681208459296) (lf 136354006221012) (lf 136354006221012)) (lf 3490133)) (node (node (lf 6375596059) (lf 9150404810258172526636) (lf 6375596059) (lf 6375596059)) (node (lf 954875284410613892) (lf 7305766411889671651336) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135255904026790) (lf 909820588183650346) (lf 135255904026790) (lf 135255904026790)) (lf 1116978478555529244))) (node (node (node (lf 1597587) (lf 918839886160166976) (lf 1597587) (lf 1597587)) (node (lf 3288670217) (lf 100062269489206) (lf 3288670217) (lf 3288670217)) (node (lf 14966989007) (lf 7969903243938975268876) (lf 14966989007) (lf 14966989007)) (lf 2023543)) (node (node (lf 1187979) (lf 819740897981153308) (lf 1187979) (lf 1187979)) (node (lf 91882494649641645491159056) (lf 9150666041026793046100) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 52232641372183) (lf 7453232285785140805654) (lf 52232641372183) (lf 52232641372183)) (lf 3522857)) (node (node (lf 1543675913) (lf 92365017006120) (lf 1543675913) (lf 1543675913)) (node (lf 4362575917) (lf 7305586267904576503816) (lf 4362575917) (lf 4362575917)) (node (lf 6510338139) (lf 7453232293481722200100) (lf 6510338139) (lf 6510338139)) (lf 3424613)) (node (node (lf 105563922071696) (lf 9150539918246993887276) (lf 105563922071696) (lf 105563922071696)) (node (lf 7047159879) (lf 7674755336560062316552) (lf 7047159879) (lf 7047159879)) (node (lf 16712081641) (lf 909831583300042800) (lf 16712081641) (lf 16712081641)) (lf 92368305602600))) (node (node (node (lf 13221601413) (lf 116557293060180) (lf 13221601413) (lf 13221601413)) (node (lf 10994466657705893576714) (lf 9150539923744552026166) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7583965261) (lf 720657307461222420) (lf 7583965261) (lf 7583965261)) (lf 136905708437736)) (node (node (lf 3288604689) (lf 864776897073512476) (lf 3288604689) (lf 3288604689)) (node (lf 134152566751380) (lf 1117015860944076896) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076798002144061571222) (lf 8560145016600784257046) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3506485)) (node (node (lf 32437673631771) (lf 918826689671823400) (lf 32437673631771) (lf 32437673631771)) (node (lf 1581121) (lf 8560009900915381501960) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315872) (lf 7969849213937586257956) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3375481)) (node (node (lf 29140078370853) (lf 9150404814656219037748) (lf 29140078370853) (lf 29140078370853)) (node (lf 12101532535098593280008) (lf 6124985642184786214924) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 1941677) (lf 1044953867785797680) (lf 1941677) (lf 1941677)) (lf 918828887084204043))) (node (node (node (lf 756683911430455428) (lf 136347495727115) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11068316684945203691532) (lf 136347495727162) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5839167571) (lf 909808493555744788) (lf 5839167571) (lf 5839167571)) (lf 3318163)) (node (node (lf 10403111059) (lf 774711498777133096) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974220161174) (lf 5460866824533992112136) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526963769429) (lf 7453205266386399789082) (lf 66526963769429) (lf 66526963769429)) (lf 3408201)) (node (node (lf 10478020867438799962124) (lf 1080956277062664232) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 14161584323) (lf 8191102041038283653128) (lf 14161584323) (lf 14161584323)) (node (lf 6778806307) (lf 7305793449980110340134) (lf 6778806307) (lf 6778806307)) (lf 3383707)) (node (node (lf 810740302977712260) (lf 8855301945472603127860) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1495239061920104460) (lf 7453160222693544607756) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856913457) (lf 8560181070686570725444) (lf 62129856913457) (lf 62129856913457)) (lf 954862082686615559)))) (node (node (node (node (lf 1106053) (lf 100064618643510) (lf 1106053) (lf 1106053)) (node (lf 3288670247) (lf 98962758123572) (lf 3288670247) (lf 3288670247)) (node (lf 5436465227) (lf 7453250294686092181516) (lf 5436465227) (lf 5436465227)) (lf 2007219)) (node (node (lf 112710479126669) (lf 8855211860285916020764) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226795) (lf 9150539935839179931724) (lf 12819226795) (lf 12819226795)) (node (lf 121510599237829) (lf 7305631311597431685142) (lf 121510599237829) (lf 121510599237829)) (lf 3490077)) (node (node (lf 954862087519248530) (lf 819747495050919976) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 991273) (lf 7453151213295266594824) (lf 991273) (lf 991273)) (node (lf 1558297154224275530) (lf 999887084515098656) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3424599)) (node (node (lf 1318945) (lf 94564711350316) (lf 1318945) (lf 1318945)) (node (lf 12027664488512300269574) (lf 7305793433487435923464) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1908841) (lf 7969849217236121141290) (lf 1908841) (lf 1908841)) (lf 810740295393411083))) (node (node (node (lf 872488965) (lf 1080969472745799744) (lf 872488965) (lf 872488965)) (node (lf 89464347790445215167578120) (lf 7896071254737473241142) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 16040714443) (lf 675621311187435540) (lf 16040714443) (lf 16040714443)) (lf 974935)) (node (node (lf 1433739) (lf 8264961085922410414108) (lf 1433739) (lf 1433739)) (node (lf 12282405043) (lf 1008923970986836054) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748119) (lf 7453250300183650320406) (lf 119311441748119) (lf 119311441748119)) (lf 3260715)) (node (node (lf 188425) (lf 1116985074618155048) (lf 188425) (lf 188425)) (node (lf 4094009373) (lf 8191029983444245594120) (lf 4094009373) (lf 4094009373)) (node (lf 6510338079) (lf 7674611236765148987428) (lf 6510338079) (lf 6510338079)) (lf 3342697)) (node (node (lf 123158188531856) (lf 1116987273641672748) (lf 123158188531856) (lf 123158188531856)) (node (lf 7047094341) (lf 7969930263337716285448) (lf 7047094341) (lf 7047094341)) (node (lf 136355549880488) (lf 891820483057057840) (lf 136355549880488) (lf 136355549880488)) (lf 92368305684520))) (node (node (node (lf 7231862348606289805445) (lf 117654455762955) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611234467) (lf 1080963973644058678) (lf 11611234467) (lf 11611234467)) (node (lf 123709085573325) (lf 7453205263087864905748) (lf 123709085573325) (lf 123709085573325)) (lf 25502318652)) (node (node (lf 10805715085) (lf 7896161312436369653788) (lf 10805715085) (lf 10805715085)) (node (lf 4228309031) (lf 666609718516678668) (lf 4228309031) (lf 4228309031)) (node (lf 1777753) (lf 7969876227838769135638) (lf 1777753) (lf 1777753)) (lf 3359035)) (node (node (lf 85232590831888008332066826) (lf 954855486690852904) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362575905) (lf 7231862342004387381256) (lf 4362575905) (lf 4362575905)) (node (lf 123710025179297) (lf 7674737337554715590692) (lf 123710025179297) (lf 123710025179297)) (lf 3473785)) (node (node (lf 88253503491431971867082756) (lf 963869282075623476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12175256455500821782538) (lf 7231790286609372577804) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1957999) (lf 8560172060188781084734) (lf 1957999) (lf 1957999)) (lf 94564711235595))) (node (node (node (lf 92368641532038) (lf 6346436651858344083484) (lf 92368641532038) (lf 92368641532038)) (node (lf 95119165653132) (lf 8265096213702441074752) (lf 95119165653132) (lf 95119165653132)) (node (lf 14295916739) (lf 7305793440084505690132) (lf 14295916739) (lf 14295916739)) (lf 3383707)) (node (node (lf 14161240211) (lf 774711500924616744) (lf 14161240211) (lf 14161240211)) (node (lf 450613) (lf 6051162634893771505672) (lf 450613) (lf 450613)) (node (lf 8120901717) (lf 7453223280784909303834) (lf 8120901717) (lf 8120901717)) (lf 3195211)) (node (node (lf 121506840682645) (lf 810742494819418156) (lf 121506840682645) (lf 121506840682645)) (node (lf 945866985711370435) (lf 7453250292487068925960) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 107598678058756990325784612) (lf 7674737338654227218470) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3506559)) (node (node (lf 88858040197222780681601030) (lf 8265060178308352278580) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121510062301387) (lf 6272586616372495335436) (lf 121510062301387) (lf 121510062301387)) (node (lf 1657386792662138928) (lf 8560262135479863541828) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 1008905281637974068)))) (node (node (node (node (lf 1597573) (lf 1116992771199516683) (lf 1597573) (lf 1597573)) (node (lf 7046766631) (lf 8855446060660679245876) (lf 7046766631) (lf 7046766631)) (node (lf 5302214727) (lf 909804095509233676) (lf 5302214727) (lf 5302214727)) (lf 135256306499762)) (node (node (lf 112711552966797) (lf 7084360458003596869660) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040583343) (lf 9150593979034708475980) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834406084) (lf 8191075027137100775446) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3227941)) (node (node (lf 5838725143) (lf 7896026211044618059816) (lf 5838725143) (lf 5838725143)) (node (lf 34638576050203) (lf 8559955857719852957704) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305037) (lf 7969849211738563002400) (lf 15101305037) (lf 15101305037)) (lf 3440987)) (node (node (lf 53330676293661) (lf 7896071249239915102252) (lf 53330676293661) (lf 53330676293661)) (node (lf 963883583311200390) (lf 8191237149027105013768) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121032805) (lf 7453367404769078444074) (lf 8121032805) (lf 8121032805)) (lf 92368305340456))) (node (node (node (lf 4630618117) (lf 1116998270033264704) (lf 4630618117) (lf 4630618117)) (node (lf 128104447385737) (lf 8855301946572114755638) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125297862) (lf 7674521155976508391444) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16712130775)) (node (node (lf 1695919) (lf 918820090991296540) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 1117010363385938006) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 909809593067372566) (lf 119311441649815) (lf 119311441649815)) (lf 3506477)) (node (node (lf 270357) (lf 864783493472190504) (lf 270357) (lf 270357)) (node (lf 4362592311) (lf 720650710391455752) (lf 4362592311) (lf 4362592311)) (node (lf 123160269340878) (lf 882795691481890852) (lf 123160269340878) (lf 123160269340878)) (lf 3375473)) (node (node (lf 2886000675) (lf 819754092120686644) (lf 2886000675) (lf 2886000675)) (node (lf 7046995977) (lf 8191327221019652587528) (lf 7046995977) (lf 7046995977)) (node (lf 16040681643) (lf 1071964470836232240) (lf 16040681643) (lf 16040681643)) (lf 1116985075625295912))) (node (node (node (lf 581639) (lf 123154362826848) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 954868679756480570) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556881) (lf 738671705970737172) (lf 123709085556881) (lf 123709085556881)) (lf 7449862207)) (node (node (lf 14027071633) (lf 8265105201110486532124) (lf 14027071633) (lf 14027071633)) (node (lf 105015642841255) (lf 1103500665894404116) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973401685) (lf 8191246163922941165590) (lf 5973401685) (lf 5973401685)) (lf 3244351)) (node (node (lf 10403070090) (lf 963862685945610280) (lf 10403070090) (lf 10403070090)) (node (lf 12953567392) (lf 8191093033839028895752) (lf 12953567392) (lf 12953567392)) (node (lf 123709890896033) (lf 882796790993518630) (lf 123709890896033) (lf 123709890896033)) (lf 3375485)) (node (node (lf 99517413499043) (lf 1080962874132086836) (lf 99517413499043) (lf 99517413499043)) (node (lf 13893198019) (lf 7969660049559096819724) (lf 13893198019) (lf 13893198019)) (node (lf 1974511) (lf 8560181067388035842110) (lf 1974511) (lf 1974511)) (lf 819754097288069172))) (node (node (node (lf 352267) (lf 7084306414808068325404) (lf 352267) (lf 352267)) (node (lf 129753983254668) (lf 8265105220901695832128) (lf 129753983254668) (lf 129753983254668)) (node (lf 963886882651390098) (lf 8560172037099036901396) (lf 963886882651390098) (lf 963886882651390098)) (lf 3162383)) (node (node (lf 5704491029) (lf 9150359772062875484200) (lf 5704491029) (lf 5704491029)) (node (lf 8120705079) (lf 7305541231908302716936) (lf 8120705079) (lf 8120705079)) (node (lf 991321) (lf 7453340374375221149722) (lf 991321) (lf 991321)) (lf 3457357)) (node (node (lf 990879889489084556) (lf 7896017206044386557996) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 6778691653) (lf 891787497708060680) (lf 6778691653) (lf 6778691653)) (node (lf 16040927431) (lf 7969903258232626429990) (lf 16040927431) (lf 16040927431)) (lf 810733698323546123)) (node (node (lf 100616656707747) (lf 7896161325630509187124) (lf 100616656707747) (lf 100616656707747)) (node (lf 130306155323589) (lf 7674539165976971395084) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057856721) (lf 8191327255104513048646) (lf 132507057856721) (lf 132507057856721)) (lf 1080962874132037643))))) (node (node (node (node (node (lf 548871) (lf 1116991672963498036) (lf 548871) (lf 548871)) (node (lf 12282355879) (lf 9150539922645040398388) (lf 12282355879) (lf 12282355879)) (node (lf 8707854109071898132676) (lf 7010501415318493364236) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 974947)) (node (node (lf 1663115) (lf 9150341751067296202780) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 1008911876358930496) (lf 7449485359) (lf 7449485359)) (node (lf 12544308434414017740820) (lf 7969930269934786052116) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3277079)) (node (node (lf 117110136283283) (lf 7822230227550390878248) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120705077) (lf 5682263782215928414216) (lf 8120705077) (lf 8120705077)) (node (lf 1117015867454570708) (lf 738678303040503840) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3391829)) (node (node (lf 4228128799) (lf 9150395803058917769260) (lf 4228128799) (lf 4228128799)) (node (lf 954875284410613892) (lf 1044909887320358920) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040648871) (lf 8191327237512327004198) (lf 16040648871) (lf 16040648871)) (lf 954848892238331932))) (node (node (node (lf 1335435) (lf 136348502523962) (lf 1335435) (lf 1335435)) (node (lf 2751766537) (lf 864791188308705334) (lf 2751766537) (lf 2751766537)) (node (lf 7449862223) (lf 8560145011103226118156) (lf 7449862223) (lf 7449862223)) (lf 2040053)) (node (node (lf 7527046286980775231620) (lf 810733701544968220) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91880723694654925561987088) (lf 1008922871475208276) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1761367) (lf 8191093041535610290198) (lf 1761367) (lf 1761367)) (lf 3309863)) (node (node (lf 117657878806662) (lf 9150404808059149271080) (lf 117657878806662) (lf 117657878806662)) (node (lf 4094124077) (lf 675614714117668872) (lf 4094124077) (lf 4094124077)) (node (lf 1826911) (lf 8191264183819008819232) (lf 1826911) (lf 1826911)) (lf 3490145)) (node (node (lf 123705863938193) (lf 7822338316140471222316) (lf 123705863938193) (lf 123705863938193)) (node (lf 5973352519) (lf 7969885227341442498568) (lf 5973352519) (lf 5973352519)) (node (lf 7584161833) (lf 7969903260431649685546) (lf 7584161833) (lf 7584161833)) (lf 963862688294420520))) (node (node (node (lf 13221568645) (lf 1080976070084001868) (lf 13221568645) (lf 13221568645)) (node (lf 127554691563656) (lf 7896161326730020814902) (lf 127554691563656) (lf 127554691563656)) (node (lf 7583965263) (lf 7453178241490100633620) (lf 7583965263) (lf 7583965263)) (lf 2039929)) (node (node (lf 5435957261) (lf 1116978477548388380) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025196665124454420) (lf 131948912345178) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976533143) (lf 7674701301061115166742) (lf 122609976533143) (lf 122609976533143)) (lf 3309873)) (node (node (lf 5972959241) (lf 7822338313941447966760) (lf 5972959241) (lf 5972959241)) (node (lf 12886466734) (lf 7674566185375712411656) (lf 12886466734) (lf 12886466734)) (node (lf 1843297) (lf 1044925280483147812) (lf 1843297) (lf 1843297)) (lf 3506545)) (node (node (lf 12013854883) (lf 8264961099116549947444) (lf 12013854883) (lf 12013854883)) (node (lf 12101532535098593296452) (lf 5682263784414951669772) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 15973564586) (lf 999910174259494960) (lf 15973564586) (lf 15973564586)) (lf 94567328596012))) (node (node (node (lf 1122313) (lf 131948912345099) (lf 1122313) (lf 1122313)) (node (lf 11068316686594672508964) (lf 1080981565829988410) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1080987069898670224) (lf 7969741118750436147220) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3195139)) (node (node (lf 10403094675) (lf 1116978477548732444) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322647) (lf 134703730999344) (lf 135802505322647) (lf 135802505322647)) (node (lf 729175) (lf 8560262110191096102934) (lf 729175) (lf 729175)) (lf 3211591)) (node (node (lf 18143888187405) (lf 1008898682219397160) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 7453232278088559411208) (lf 5033746499) (lf 5033746499)) (node (lf 1013431976446263456) (lf 7453340380972290916390) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3506557)) (node (node (lf 6641602578041397330052) (lf 864790090541957172) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 42336231399437) (lf 6272568601973985820684) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958063) (lf 7674737355146901635140) (lf 1958063) (lf 1958063)) (lf 864790088797028363)))) (node (node (node (node (lf 286739) (lf 954863185621057590) (lf 286739) (lf 286739)) (node (lf 2751782949) (lf 8855401024664405458996) (lf 2751782949) (lf 2751782949)) (node (lf 8707854107422429315212) (lf 8560027917512914272268) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 679987)) (node (node (lf 81000833945388945089052676) (lf 7822194192156302082076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 9150666030031676768320) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530389) (lf 720658406972850198) (lf 119311307530389) (lf 119311307530389)) (lf 3293467)) (node (node (lf 117110136283269) (lf 810740298614734888) (lf 117110136283269) (lf 117110136283269)) (node (lf 532521) (lf 7010429355525432049672) (lf 532521) (lf 532521)) (node (lf 136354476007638) (lf 855771894291759136) (lf 136354476007638) (lf 136354476007638)) (lf 3539285)) (node (node (lf 4228112407) (lf 864785690750566444) (lf 4228112407) (lf 4228112407)) (node (lf 116561924366468) (lf 7453340364479616499720) (lf 116561924366468) (lf 116561924366468)) (node (lf 130857454583974) (lf 972870983906361386) (lf 130857454583974) (lf 130857454583974)) (lf 1116978478823964700))) (node (node (node (lf 1597603) (lf 954868683179196480) (lf 1597603) (lf 1597603)) (node (lf 7046832169) (lf 1116992771199549494) (lf 7046832169) (lf 7046832169)) (node (lf 16040730831) (lf 8191264172823892541452) (lf 16040730831) (lf 16040730831)) (lf 991351)) (node (node (lf 1187975) (lf 7084369465202851627036) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 117654455795798) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 7969741119849947774998) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162411)) (node (node (lf 188437) (lf 1008898681950650408) (lf 188437) (lf 188437)) (node (lf 4362575901) (lf 7453160220494521352200) (lf 4362575901) (lf 4362575901)) (node (lf 53332690034719) (lf 8560036937906308562980) (lf 53332690034719) (lf 53332690034719)) (lf 3457381)) (node (node (lf 123156108116112) (lf 963864884297777196) (lf 123156108116112) (lf 123156108116112)) (node (lf 5973270537) (lf 7969903241739952013320) (lf 5973270537) (lf 5973270537)) (node (lf 16175145129) (lf 972881979022753840) (lf 16175145129) (lf 16175145129)) (lf 1008898684568207400))) (node (node (node (lf 11074183301) (lf 116554944118795) (lf 11074183301) (lf 11074183301)) (node (lf 10994520702001000833034) (lf 9150548930943806783542) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 62128917192781) (lf 7010483405318030360596) (lf 62128917192781) (lf 62128917192781)) (lf 136905708437720)) (node (node (lf 5436088337) (lf 8855301932278463594524) (lf 5436088337) (lf 5436088337)) (node (lf 1098977826827436180) (lf 9150666047623862812768) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076770979996205891734) (lf 7305793441184017317910) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3522869)) (node (node (lf 50031738724379) (lf 7896161319033439420456) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592305) (lf 6125057697579801018376) (lf 4362592305) (lf 4362592305)) (node (lf 1585320401457250336) (lf 8560145024297365651492) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3408249)) (node (node (lf 55528357437477) (lf 864790088797077556) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663051) (lf 6272559594774731063308) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 7305793463174249873470) (lf 16175177933) (lf 16175177933)) (lf 954857684640038923))) (node (node (node (lf 79174032212100) (lf 136348770959460) (lf 79174032212100) (lf 79174032212100)) (node (lf 11068316686594672459788) (lf 1117024657037197370) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 6107603027) (lf 936830091722620948) (lf 6107603027) (lf 6107603027)) (lf 3416479)) (node (node (lf 12013723795) (lf 7084324435803647606824) (lf 12013723795) (lf 12013723795)) (node (lf 1107986125593821334) (lf 5534653800828964536328) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288981) (lf 7674566195271317061658) (lf 6510288981) (lf 6510288981)) (lf 3424585)) (node (node (lf 10478020867438799912972) (lf 1116985074618499112) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 13624729795) (lf 8560036922513145774088) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 7674728331454972461094) (lf 57731139018789) (lf 57731139018789)) (lf 3408255)) (node (node (lf 810742502000967812) (lf 9150449850652492824628) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1495237412451287052) (lf 7674521151578461880332) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856716849) (lf 7969930296323065118788) (lf 62129856716849) (lf 62129856716849)) (lf 954862086109429812)))) (node (node (node (node (lf 1138821) (lf 1080963975187660854) (lf 1138821) (lf 1138821)) (node (lf 26940786663433) (lf 1080962874132348980) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465223) (lf 7969759128750899150860) (lf 5436465223) (lf 5436465223)) (lf 2023635)) (node (node (lf 95118293049477) (lf 9150359765465805717532) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 1080976068271882316) (lf 16040452267) (lf 16040452267)) (node (lf 121510599237781) (lf 7453205264187376533526) (lf 121510599237781) (lf 121510599237781)) (lf 3522845)) (node (node (lf 954862087049461892) (lf 7084369471799921393704) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11511308769138041061416) (lf 7674512142180183867400) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 1558297154224275482) (lf 7231979448788838760480) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3490135)) (node (node (lf 6509830175) (lf 1116987273641410604) (lf 6509830175) (lf 6509830175)) (node (lf 13893165251) (lf 7453367386077380771848) (lf 13893165251) (lf 13893165251)) (node (lf 66528037642341) (lf 8191210146121038413866) (lf 66528037642341) (lf 66528037642341)) (lf 810740301231980584))) (node (node (node (lf 2483101701) (lf 1116998268757737479) (lf 2483101701) (lf 2483101701)) (node (lf 92919941079177) (lf 864791190053584950) (lf 92919941079177) (lf 92919941079177)) (node (lf 14966972615) (lf 7010438369321756573716) (lf 14966972615) (lf 14966972615)) (lf 974903)) (node (node (lf 1695883) (lf 819740900799725596) (lf 1695883) (lf 1695883)) (node (lf 12148170915) (lf 8855446079352376918102) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 7969759134248457289750) (lf 122610110881991) (lf 122610110881991)) (lf 3309867)) (node (node (lf 5972877321) (lf 7527136365566029725736) (lf 5972877321) (lf 5972877321)) (node (lf 1564735) (lf 8559964864919107715080) (lf 1564735) (lf 1564735)) (node (lf 6376087639) (lf 7969759141945038684196) (lf 6376087639) (lf 6376087639)) (lf 3285391)) (node (node (lf 1335331) (lf 1008900881242652716) (lf 1335331) (lf 1335331)) (node (lf 5436383241) (lf 8191291192222633558024) (lf 5436383241) (lf 5436383241)) (node (lf 16040960203) (lf 909834881834975280) (lf 16040960203) (lf 16040960203)) (lf 1080956277062172679))) (node (node (node (lf 73735) (lf 1080981567373705302) (lf 73735) (lf 73735)) (node (lf 783720904639398026) (lf 1116992771199893558) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 132505178595533) (lf 7674566191972782178324) (lf 132505178595533) (lf 132505178595533)) (lf 2007277)) (node (node (lf 14026940557) (lf 8265096193911231774748) (lf 14026940557) (lf 14026940557)) (node (lf 4228309015) (lf 1103463281961631756) (lf 4228309015) (lf 4228309015)) (node (lf 53332287348821) (lf 8560172038198548529174) (lf 53332287348821) (lf 53332287348821)) (lf 3391803)) (node (node (lf 85232590957989897410068490) (lf 8855392010868080934952) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362477601) (lf 7305649318299359805448) (lf 4362477601) (lf 4362477601)) (node (lf 123710025113761) (lf 8560226089090658467876) (lf 123710025113761) (lf 123710025113761)) (lf 3506553)) (node (node (lf 88255274378863047984037892) (lf 98962086772788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175256455500754599946) (lf 7305577262904345001996) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211023) (lf 7453376422963449479230) (lf 7584211023) (lf 7584211023)) (lf 1080958476085461003))) (node (node (node (lf 92368641532036) (lf 6641584557038233780252) (lf 92368641532036) (lf 92368641532036)) (node (lf 129753983303844) (lf 954868680830386240) (lf 129753983303844) (lf 129753983303844)) (node (lf 14295916691) (lf 7453367392674450538516) (lf 14295916691) (lf 14295916691)) (lf 3178765)) (node (node (lf 1220629) (lf 8264916056523206393896) (lf 1220629) (lf 1220629)) (node (lf 8120623157) (lf 6272523563778688778248) (lf 8120623157) (lf 8120623157)) (node (lf 8120967257) (lf 7453232287984164061210) (lf 8120967257) (lf 8120967257)) (lf 3375437)) (node (node (lf 121506840682637) (lf 7084360466799689891884) (lf 121506840682637) (lf 121506840682637)) (node (lf 1613893) (lf 7674611221371986198536) (lf 1613893) (lf 1613893)) (node (lf 13134604253569890156580) (lf 7969885243834116915238) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 756690508633669660)) (node (node (lf 10846892702916925472774) (lf 918833286741590068) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 130306155323595) (lf 7231817308207136849932) (lf 130306155323595) (lf 130306155323595)) (node (lf 1657386792259289136) (lf 7969930297422576746566) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 1008905279020367883)))) (node (node (node (node (lf 1204359) (lf 1116992772475125814) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 9150593965840568942644) (lf 57727112241161) (lf 57727112241161)) (node (lf 6375989323) (lf 972854491231944716) (lf 6375989323) (lf 6375989323)) (lf 991349)) (node (node (lf 6346382602072256233604) (lf 7527082315773431414812) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416605737) (lf 1117004865827799116) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834406036) (lf 8560009908611962896406) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3162407)) (node (node (lf 5838921751) (lf 819747497198403624) (lf 5838921751) (lf 5838921751)) (node (lf 11584834534455804051498) (lf 5682272789415183171592) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101304989) (lf 8191210140623480274976) (lf 15101304989) (lf 15101304989)) (lf 3318163)) (node (node (lf 6509830161) (lf 8265006130714777223212) (lf 6509830161) (lf 6509830161)) (node (lf 5436399685) (lf 8560172030501967134728) (lf 5436399685) (lf 5436399685)) (node (lf 66527500738601) (lf 7674728333653995716650) (lf 66527500738601) (lf 66527500738601)) (lf 864783496492089384))) (node (node (node (lf 2483200005) (lf 954875280248963148) (lf 2483200005) (lf 2483200005)) (node (lf 92919873962120) (lf 9150449851752004452406) (lf 92919873962120) (lf 92919873962120)) (node (lf 1712209) (lf 7969669061156398088212) (lf 1712209) (lf 1712209)) (lf 16712130743)) (node (node (lf 927837190414745734) (lf 954848888547131420) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1482805) (lf 9150666042126304673878) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 936831191234248726) (lf 135804250415255) (lf 135804250415255)) (lf 3522861)) (node (node (lf 172041) (lf 8265006128515753967656) (lf 172041) (lf 172041)) (node (lf 4228341815) (lf 7010483398720960593928) (lf 4228341815) (lf 4228341815)) (node (lf 15034212566) (lf 909817289648767012) (lf 15034212566) (lf 15034212566)) (lf 3408241)) (node (node (lf 11208532131) (lf 7084369478396991160372) (lf 11208532131) (lf 11208532131)) (node (lf 7047159889) (lf 8560262102494514708488) (lf 7047159889) (lf 7047159889)) (node (lf 15973843146) (lf 909835981346619440) (lf 15973843146) (lf 15973843146)) (lf 1116985075893731368))) (node (node (node (lf 1122439) (lf 123152013983755) (lf 1122439) (lf 1122439)) (node (lf 33538124898341) (lf 105559827677242) (lf 33538124898341) (lf 33538124898341)) (node (lf 132505178579089) (lf 7453223277486374420500) (lf 132505178579089) (lf 132505178579089)) (lf 210014640652382)) (node (node (lf 1204243) (lf 85768618590236) (lf 1204243) (lf 1204243)) (node (lf 105015642841239) (lf 1103492969715548186) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288983) (lf 7674755344256643710998) (lf 6510288983) (lf 6510288983)) (lf 3277119)) (node (node (lf 1286173) (lf 8855401018067335692328) (lf 1286173) (lf 1286173)) (node (lf 1581216) (lf 8560027915313891016712) (lf 1581216) (lf 1581216)) (node (lf 123709622460577) (lf 909818389160394790) (lf 123709622460577) (lf 123709622460577)) (lf 3391869)) (node (node (lf 99517413531813) (lf 1116991671687921716) (lf 99517413531813) (lf 99517413531813)) (node (lf 927853687049044106) (lf 8191020978444014092300) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175194319) (lf 7969903271426765963326) (lf 16175194319) (lf 16175194319)) (lf 98959939239943))) (node (node (node (lf 614411) (lf 7822176177757792567324) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 963875880085143616) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 7674737328758622568468) (lf 1744981) (lf 1744981)) (lf 3211535)) (node (node (lf 5704687637) (lf 6715425583125804515368) (lf 5704687637) (lf 5704687637)) (node (lf 450601) (lf 7453115184498247565320) (lf 450601) (lf 450601)) (node (lf 123709622509781) (lf 8191210137324945391642) (lf 123709622509781) (lf 123709622509781)) (lf 3490125)) (node (node (lf 990878240020267148) (lf 810742496966901804) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042086981) (lf 909801896485978120) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040927399) (lf 8191264187117543702566) (lf 16040927399) (lf 16040927399)) (lf 810733704162213916)) (node (node (lf 100617059377319) (lf 954862083089530932) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912724033677) (lf 7231844329804901122060) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507124990184) (lf 8560262136579375169606) (lf 132507124990184) (lf 132507124990184)) (lf 1080962875944468532))))))
set_option maxRecDepth 524288 in
private def p25518 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe4e0228e3e86c3031402d805f03720834132803b03ea1a9c34f871f0eb21a0c335867b0d121b0405580130122048415583610726110c2538da11c463692346c28500fa06f46bf868d1919000e046800302a535fe0de807d00b60a1416d8f3d05b606f403e805b050a0c746bf82509e7b2fec12e824d1aff35fc3594f2f850a356c67b8cad182201f40c5831d01c6097412786b70e3e1a3c0a9816302ca342c75e8c649daf174c2034d7f8e961a8c29c468d863a0944359874b0d46016c1428f2f0a730854752415780fa0204128824f0376096476b8d2c825b038c0c580c9063a01f4142812d02ae054c0af85391afe04c468580d5026e3ce46be45398a6e14e4342412d80fa1a3439b86b5049e04c409682591a161b546324f3b8abe119a79cc555035d3cde1288f019e021a32796c0dd08c91b767968f371e5e1b745b3813519591b8638f86e08dbb3ccc36e8b7f026a32f236ec34f0dba32d409a8b748dbb0a3402d818b1e1e1b747524f33842a3cca79bcb8f026a331279ac34f1b191b76351874b0db93cce10d8b7e9e630d3c1a88d109e5f0b5416b8cac9e5b2cec09a8c8c935f14c44d7498986762622795c02d00320e2a794c1bf03d53c9e2f485da9e4b011c7134f23808a389a790c30114c13c7e21680be9e3b22b419e88ba9e37010471f4f198aaa133a78bc15f035907e60fc80aa9e2b0a2475246e78dce1bd63ad86f49e2700d40484f11837a085c0fb467d8cfa02aa760cec10155245619d89149e1f0c741a046c786a60ab20fcc6c703f11b7e39b86de9e1b1c7c35b4f0b80c212e40934f09831601ec1a081530dc21c7c3474f078cfe02aa125c31d04953c1623885290a2d3c0e03e824a8daf1d8436b4f018e6e1ad277fc24d011a3bf635b871f0cf53bee0ca835c9df301847554ef78baa164a339c6730e191c6e3b0871a8ea31d4c3a84ef58d0602aa38bc7170e521dd2383c7610e0d39662d786048d5f1abc72c82a69dab0a2476a46698cd21aca779c6350a62198a778c6d506bd3a7e02080d31c791db6159833f06411b5606a8e9e8ceb19d436a476b8eda1dac7464e9981b23a62777c04500e53bb621780be9dd710ec2a04ee9808601ca773c0e71d293b1e3ac86ae9ccf011473346698cd21a8c7634ee580b607e2771c74b0d451a1602c80ab0d0a0482770c76d0da93b7e06e855f03693b763588eb9055519e63ad86789db73a841554ed98cc6387e32a8e1f0ed5392672485728ec71d8c32a4ed78096027a037c061008201ba76ac07d00b606f4763824d0d423b4e3ad86b08d8f1b1c3514ed183520d7a767c05b1d8d3b361bd8e4a80df034c0374ecb8082010c0bf46818d0202aa374c74b0dd13b26353871f0dd53b1e0de81f69d8b0104030806e9d53017c7544ec386ce12b41ca4ec18d0219a435181f69d7f0a64101834a9d7b010c71f4071808a01c275dc08d054e19e475cc75b0d8501de02180d900ed3ade0438eb5885202fa759c0cd06ae3a8a342c6850d8f1d2c340466d8cda1b1a74fc08102e63a7a758c357054d3abe3ac869e80db017c0364ead8eb61a2a755c0e502491a1e34387370d493aa6020806e9d4f080c17741f18cda1a9a0f4c1e9003607c20aec08302b93a960de81f482bb03b40ae4ea3854e3a8605586c10eb219f274fc049013d3a76058834a9d37018c14c81bf041101ce02f80728e8717d4338c6710e853a66058835f068d3a5e31786611c27384c3244e9581060572735c4f708a2168c735464f8c5214043274e93838e187204ac525012919ce33987569d2318a432d4e8f833615320b5c14f02d53a3631786629d17192430f866f0e9d3a0e3158e829d1306541af46758cea1d763ae86549d0f1144742c75f0a953a0e15a82cc9d0318fc73a4e7f8a9a1d7e391866f8cde1d7c32a4e7d9cee153273dc1c3006139e631384730a02043424f4e778e0e1d843914e758c4e193a349c6930e131d4c3844e73809e07aa738c6270b5a18ec32647058e0a1c663b687188e231c143b687108d971d4c3654095834a02540be4e6f823e12ba736c29504ad39ae32484698a961d443a9872488c3118405984689cd3188c26c846d09050e1e00c802d070d399e02f823d00e5399628e81ae9cc70b24074811089a30dbc26842cb8c560b2a730ce61176a0ea45d34e619caa2ee41d68ba49cbf044401581ec9cbb0aac72dc69f1cb31d643604e57816606ba72ac3bf074e2eaa729c0650c820e72728c0d900dd393e2c0861c9c9b02dc05d80309c9718842bc8e498caa1cb43a987628387070c30e4e4780ca10c41ce4e4581b206b2721c41508a5153e296854e9c8303640d74e3f81b238f602f806e9c7703940894e398a3a104271bc5d30cb5194e31386529c6b155c719c42d08cd38c62da863b0c9d01c602f823d00e11346043843107bd132e2688617099538be2ae865a9c5b19042664e25810e0dac7124e2b8856119a714c557085a1502713c05f01b601ba712c3f308520f7a711c42b07393886292865a9c3f1db43ae4e1d838a095a70dc74f0e571d84395426784ce1aee32a86bb0e8a1d9270cc6131c2f174c70ac51d0cb5384e3a68e118eda1daa0acc0f502b1383e30b85910b160a6c1044e0d865e0cd44d14e0b919e0cb444a4e0988ea11dc0184e07854617da53ec4e509ee29f2324c61f0c912a7622684511539) (q (ReplayFast.packedGroup 6 0x1a84769824d04b21b5409f8c7282a70b4c79981bd0506377c3508ed304a2093418e825916761b5409f8c46828311246d2412d85d2186417840e180060b4c67b8d671ab6357c18e828b01c2304412e824f0d6a1b7c1a78de081c3359c6ad8d5f00060b4c74f8b6701c2051468540e199ee062c18e812d01c205cc63240e199ee0c740c580e1025b035414581ad02ae0d3435a86df0681038667b80e101aa04b465680c900ae062c145831d00f6057c0a98f091d5a0d343358f07036a049c209802d02820e746be8d730a8a157c21183ab1b0919fe140867e8ec301e475d475b80b63b020fcc05b03f11d660218e3c849701f412546c7850a1b1a3a9c41f1d851d2e2ca8e608e8b1494732473b809e397a39cc0791e251cde1e08e548aeb18842ba45778c4215da0a9c07b02a507d602d81f4812301e4048424d80fa09320aac07b02a9023603c808c87a701fc1e9439580ba0e520fdc05b03f507de02d81f68243016409043d180fe0f421eac07f07a9023e03c808e8e5b113c1f542c78c4a0b1a244c6230911121e3118486890b188c242425180fa09421ebc07f07ad120e3118482849f01f412747299c1a382a2bcc6210af115c631085708ae718842b947158ea61c52377c7530ddd1aae3a986aa8df31d4c39646e58ec21be234ec74b0d3919f63ac867c8d9f1b9436746bf8dca1afa356c6e50d591a5e37286968e4f1ca4393470d8e521c3237fc7290dfd1bce39486f28d2b1ca434a46fd8e8a1bf2378c7450de11cbe3a2872e8dc71b8c39d47358dc61cd2381c6e30e051c7e38f87388d331cdc34c40138eb6004a34dc75b0d3519563b486548ecb1d9c32a46678eca1952009c6670025378618e818b05160d026efc05b1e29375e069804100d935fe2918e788c9f18f43274cfd810a39b2662c04f1cc51b760328e228d6f036c71546b181ba38d21efc08707bd029e04080a68147020405142cf8c560b3a104c0630411095e04282568d5f021470e449f8c52127a095c061025501d602f807481430204050409f8102027a052c081014904a60308128824f018409344a58c521292250c62909411276314849c894718a425142cd8c560b32168c62b05a11936313864c8ca3189c3284159810605620adc08302b50e76032839c8d4f0dbc723468b81b601c2341c0471c7d038e0b983608157100c32d406f853a3bb2001c0e30006359c6d68cfd1b260a0c03d81bd01563464066806f1846097410a83570cfd01be0558d1900de05145c7467f8d5e0932055cd93037a33f403d8dad05063be463980ab1846031412e803902ca3bfa055cef918e633f40558b8f1b5a364c030812b0cfe06346f084b90282377a33fc217019206f403d828300b605046ef84bd0972375c3458de081570354762400381c6000c055867f0d062dd477c86a3827e31a2345c4231d811a0e142807d0d0633dc59d8bfb037a085c334c25d0cd20932341c07d1df20a140c5831d0d0606f412886b30e961a2a341c07d1822319412e80e102ca093c78081528157000c055867f99f6357c06fcd8d00f60c7414681bd0cfd02ae00180e3015633e45ba80df07ff051468641258b96196a06fcd5b1e6a018409280e518d2006409580d5042e016c0c5807b050a037c0a08da681bf032404084bd097236846d484231d46096405183ab074a36941ff8d9c8157000c07180ab01bd19fe12886b30e9619fa06fc0df0d062cec0a28cec8d0701843418eab0d4d1a0e142807d037a0c7412886b30e961a8c02d80e10d0605847888b448d4f0a1403e81bd063a0944359874b0d46016c7888b1481bf01845b38d0b02763aac63240ab8006038c06f80aa8d170a1433fc6a300b60b547998ea481bf06f403e828500c20494015801901be03bc072867f15be2cec10b8669049a0b3412c825b03de33d2334c05b0cd119fe06a80810d06057c050809f0ba61712055c00301c62d9c67b80d500c2049409580e518ca19ac11680aa8cd70d340da81411afa12f42af8d73075635ea055c0df00320c740c580c900ae2b8406a807d050a0d840af81530d161d6c33f86c301560ab40a084130bd2111c6be8f3b1af50d8606a80810142027c70b81ae8007038c0018cfb06c2357a29cc06102490d866c6828d00f606f418e82510d621d6c36d818b06c20b547988f0e86c30184335812502be037c341400381c6000c29c83611a1a018409e812501ca31a234fc033008a34cc10682651d7514e6142807d037a0d84037853917f633b412e824d0d621d6c36182150d1f0a143474539837a01f402d8285063a0944359874b0d460b5429c468f819a0d4c153468d849a1ac435b875b0e3e1b0c33d82a7011a0d3478b468984ba096c604468380fa062c18e8f3702a519ae1ad8e4480070a146ad8cf700fa062c18e83611a1603340378c1104ba058c12786b70e3e19ec347800288873ae4358436180c2049400c80611ca1038e36e80e31ace36b467e8d93198a0d840998d1886c306f403d828300b60d84611825d049a1acc3a586a305b214e21b0c1bd0506016c16c82151d4a1a8c3a586b3025e093463982590da9038e1b08cfb1abe363465e807b03160c74071828d037a0b6c12886b10d6e1d6c38f86db0d1e3c3c0a9834d0332057c7228d1086c30a1474f8f2f0d1a33e465a8c1500f6062c07182db06c234cc1c981331a19) (ReplayFast.packedGroup 6 0xe4141807d037a00d412e80c5049a1acc77182150cfe0bec6ef4035807202345fd821501c200d40a28e9f1675038656f80d501c6311c09f8ea91675023603e80390506016c04680cd0306114c10a8149026604f46168bed17b2039429c81271e160b4c25e8c2f1bbe03846144453811a00e474f814508a519de21b839c88a7060c066807d0506016c10a8149026604f45d78b2f162a039429c81271e160b4c25e8bb11bbe03845d1403b84c200ea223c2b1063d10ee290849e807333dc01c8d5a880717f432d4361805e0e2201ac03519d909ce0e181ea8283189c32d40ab850617b472e81f68123040c0ed8030811b00e410a803580720a0405580c904e6024405580390806037406481bd050200d4229808d04ba09343358f0d0cf6113439c408d80b601f40a58135185a2fb477c80e505a63c2c6ef8c2f1dc6050201ac1bd05020d8412e80351d8e093201ac6770192097401a8739011a19ac0b2844d1905100e04880ab007210ec06481bd00b60a0403e8403029604d46168bed1df2039416981271e16377c25e8c2f03e2111c614467989320e2a334c4c31c9d10ee01c81bd0156100c048836088070324140807d04ba00d43464361827e2f62048c0ab019200e4140809104e701f409f8c5500b6052c09a8d25192e039429c81271e160b4c25e8d271bbe348c0c680e183e20ffa048c0ab019200e40de807d01aa19e409f80d501922b6c0a58091190a317c025836102ee03840da855f1906196c0c583b718ed038656d804b06c205dc06a80c9037a01f41a6867f0cb609640c580a318ee100c1db8c82815700e40de828100fa02ac07086691805038613980c1018a2bfc1788c0901c23af45ec4273837a0a0403e827308762bfa139c0d905e209ca229c1bd050201f4615843b84ba1a72139c1bd05021a643448272815702ac74f8b44812306f4140825b012209ce12682fb02a7054c35940ab81aa02ac0688f1b15a62eb40718b1501c22d64025836102ee09cc32d40ab81aa000c04080391e362b4c0718b1501c22d64025836102ee1a7c12c80a3025e2cbc055806107c2016c140807d175a1ad41698ddf0d5207c475787030d8210ec5d985ef08360ab4352845288770a7405f841308763bd40c68bb08d6b053429c46a58a8e0d340da469f837a0a0403e869d849a19fc3598ee305f607d2139c2730806028a34cc07d012219fc12e8c088cf31b540b982590cfe0d340d6466b85023b741264447831a0ffe2118ef4829b00ac07782cd03dd00e601c83ff045e08846c08e671a5900e601c8d0b029a05145b3444186d20e22127c3690715053601c8d0b019a3a7c608816306ae001612e828100fa1d84002867e8277173413c403b807606ec0468efd0499024603e825b037619fa01cc2810276304412e80c501220ffc10580d900ee31940b28039011a19dc763824d037634b40a3c04500d9024660884471a5a02446328393028d02466088ebd16ce111c696804f01220d340a680dd1af604d465680e5024e052c1d58d7d097a35ca0a6c1b5029604d46be8cad0abe03940938d7b097a0eac6b94091806a015c062825d050201f415387610d861b040af86791da60244127814b026a05346be8cad0cfa039471d8127088213fc6bd852b81ba06ba223c0c504ba0a0403e803b0376093433f86b30d3a0c140ea43ff845a2d9a155c51d0365068e1b6861c8317012c139840501450556139865a828f04fc5b34141831a1064340413b9d3e2d9c570813f01c63192070c28104b600fc047c1bb058a09340ea869d0d65000e00182d301c2023c6d68cfb1b1a0a2c18e81bd04a21acc77181fa81bf387c32f408f81be038400182d3028e04ec6c98d0d011e05145ba408f982a34341a98cf902c603140c5807b15c60a0c34f814102c60d4c10a80c5050600140078f090636062c03d8ee503f21a843528eaf0cf23ab434c86c1011e05540d186c70a56113c0a48e8482af1c9c2a54141842a0d4c141805b03ea1a940f88eaf1c7a1a6477a86c101b6068c0a086c6828f038410a800301c204ec67c80df182a04b40628d93031601ec571828300b60b4c1ff8b75006a3cd433586a103e23abc15586791dea1b046998413055a055c0a58447011e369c6d283e1028e1a8e06e84628cd7364c60a812d16ea3cd401a80c505060b4c0fa81b7037234cc0ab876104b204fc63480e5009e049c32282eb059207ba0abc15f02ca055c63442ab806a031475786c10d421a6c33c8283037209940eb81d5054e1ce4155837b065611341f584498dfe1d921ffc0d905d30ba469982f1808a38f2174c0c5050600ec0dc826503ea1a8475786790d820234153815f069a391209dc0e10506037c00182d3037a04ec5fd825d05d2093209dc1bd050604ec174c6b31dc608540fa41539dc6377a09dc251049a0c7412e8c2281bf038474f813b1b5a037c67d413b9d3e04ec5ba83ff15ca038c35141478aaa157c6d484191b49038e02480e28277038474f800302a604ec5c781451a3104ee0de828305a604ec10b8b4516760d4c18e8de104a23b4c36d413b837a01f4141805b05a6377c35086a503e23b4c34c8251049a0c7412d8b3b19da33d4064813b06a604c40c38c47191a3bd4072815702be068c0a385331a023c2c681415781ca3314093864505d5054e0de828305a6054c5c782171bbe))) (q (ReplayFast.packedGroup 6 0x1940318c991c8e164a671cce3026a2eda3bac06500c6018466e82d91af1055e33181570ee93c5e31f864c970f08345c34f15802a00842e981ee9e273c4c17a82ff0f253c4e3cc83090fb93c460318061056a0bba64cc06100be32645988133168d32660a2813519313c3e75c8ba29c8f02ec0578e469e1b0d3c10a82ac9e170a0c3ad4f09897a049a783c1b9051e07da780c04700e53bfe2f2858a9dfb3a4c1044efb869e08bc1564ef580b2064477a4ef388f21872773c30f060a244a46cc62b1c6d1fbe0be8ee70e711e0e3c180fb01fe23623c1c8a701fa280a3bdc7ef0ef603fc3c147ef81fa03ec3f74edd80c2049c01280be9d8f11cc762c6450c393b0e28f85649d830dec2ce85709d7718bc3244eb989d616642bbc37d1845120630584810aed3ab604586670dfa0fc2755c64509913aa629685149d4b11243964e91828a052c2a84e7d8ba6027413c4e79810e02142e24e6d8df21d02732c081010a077c13a4e6381fa33ca730c2f5100d397e19b835a9cbb073c2bc4e55815a39460d7835e9c9f16b43264bef889a17ca5f5ce4f17de0f8c5f54e4f87ca0f9c6694d6b8c761932665cccb05b235aa723c5fb08cd39162278e849c6b04d45cc4e2b8c7639d2711c5031859387e04380810052005c2e58dc29c3b0dfc2b84e178e1a120a706c5250819382e2ea86609bc302d41a5835a9b8f17742ff47c586061f126e1c38b081d36a604080851b5134ee04080831b85300e28d84ff1805306e130825b1835301e603825d1a7537166e281cd03a61ed26e2c797039e1fea6e1c51f035205f26dfc4ef0f0f11bc242477f8efe03f407d87f08eff1dfc07f878699e711b426e848499e318e408f84dd01fa12bc38884848e1f1b3c387468d8102009400b80830d1a05e25f9c081010a020c5f98cf104ba33ca6d6c6670ce217ca6d4c5d104f11d0e3a186669b4f199c39785709b4b0cfc19d880a9b43387c330459f8b3e165c3dd4d9d8b3a3a2a6c9c4670819363601285389b0319cc2424bfd82ce05845fe4d7d88de2dfe5bf8762985f30bc24148238a5a208a6bdc04d0145251e4aa837b128d07260e4861c9ae701f41408ef48dcf10741b383950dce0f5a6b3c5550a85357e2108367072919f603f841f0cf9356e0e082569a5b00b46768e09022534966928b870436358a693c0d9028d34961178215045a2dba3b5c76b0e99342e0308d0a95c7147c27f847315c5348e1bc837d108534661f283e317a934463388754826f2f7409b8bc49a1b171c2e583de9a1701942654d0381ba03545ed4d01809e045a67dc085052a02fa67cc4d119ef172c2e040f381e63a5267ac053006133b6321861c849b0a040dd825b049932f600d806c997317bc1564cb58a4a02740c04caf995e32d4489859b144532d62d28597121d32be51289110b3e2882656c3371df5325e16b8cae98db11b463644d788da135c2988e7d090932363958572990b14c47798c738a9a1c9c3ba4c6d89ae3bcc24287090ee131a630c82cc98cb146c32d41198a36127208ac1190032045262fc0e702b531562e4865a871f188c6178488870b0e1400e838e988f199c33885f6985f1c343b24c2d8c7a39d2615c6fd07d930a6296854c98471c1c39585710c16120a60ec64509a5305623984a098231aec1364c0388e6127a5d9c62b0cb51b6638486d8976306a41ae4ba38e46152a5c7c52d0a312dfe384848496eb18ac5704b67852a0d1a5acc6970ca92d160d380be967704341674b2f8b6e196a348cee10d212c5603f807915c92b9e08682d095cb113c1f64ae3821a127a570c5cd0cb52b7e14a834a95b7016c37586e903e21a0400581f695a701fc210867c8ed3020406a80be836703740d947678326064465c46e181ba3c7a1a0cef50dc20d0239cc51f03011b7e02080a08db703b429c46b58ba6103a359c0f302b519e60f481eb056e0b32335c25b037619aa18ec0510cf1054e14481bd063a0b6c0a946a581d203ac2c2c5850c391a7e2908e908d3b148c32d469986e21872346c1170a4605f20a9c15304a11a2615a82ca8bbf05dc32d43ff8b961712174c0171c790b9e03080be8367155c0d940c38a42196a01ec113023203a416540398bbe02fa01ac4a7024d000e0018d5f19f63634573805b051201ec01a8b7f1e6605140a58135027e34446e28cbd18da038c77c80e5183a0b4c78581270186377c6e384bd03e206341ff8dbe806b357c01e8d5f006a030401c8d11027a1d646364039818236341448e9f007100d66af8d8d037a01ec1448e9f183a00d46888183027a05240998c6d1b8a32f40728f0b024e371c25e8dbf08461d6a01acd5f051200d471f408f81ca04a201ec20b041e3bbc69f403b824e00b41ce4039983a031c6e18f251b6e00f475e8e3d18da011469f8261011d00d6021804518da34fc0b2803a8007000c01c805b050600d45728cf900f608541748b750192052c09a813f1b4e32d46348ef901ca0b4c17382df024e3c2c25e8da91b4206342118ef503e207d40dc83a51a66367402784990cf7068c1c542e9842a33e403d828305d234340668183027a05240998c691b4e32d407281270a723c2c25e82d31b52368421181f885d33c6c60a80d9042a19ec65a82e901b20b4c33fc539003238f233dc12f1d7a31a2229c675063d03861b4839c811b0b9c16f861c806b) (q (ReplayFast.packedGroup 6 0x564134826d0b9a149c03d807f066205c40b686f682e31af42e6874900fe01e41f7817106fe1f3a136c2690c4a1124134874900f201fc3e6417180fe01e43a483ed087e0fbc1bb8b150fa6173432c807b00fa1f642b484a502321b540b88bfb0b762fd20b6c7190a321f420acc26902b21d24312807f00f21734136866702da30aa136c32b06621f2a0b6c44d0e91056613481590fa61d2458a86fd0dee1c642e6826d066205b2136c07b00fe2e3c3e8416d8c4a199a0b4c625064a199a0acc2690e92196437d85610ac6065406e81a908fe05b403f80790e9210fc1f687010d7e1a5c1f0865900f601f42e680a502b203dc0b4878b0ef20cc40e9826c82b301ec03f8079093e12940ac8e2517f511fe1f0826908fe04542e680a501fe01fc03c807d179e16ec5ec46fb8e921f640b684d500fe01e4226837907da1bec3848f308d7b17343ea416d8e92196403d807f00f201f42e687cf109e0cc40e9826d0d7a1a5437f83ed087e15940ca81a902da1e123ecc4d50e9201fc03c850509fe1f9c2e68599089a0dec1f686fb0ea21be42b885790c0e074c32487d88fcf01fc03c886d10aa11342d1863107da19243a886fa8fa71d2403f807900fa17343e9885f04d70cc40e9826d04d61af23e6c44d07d91f060d48ec28e931d242e588448efb03fc67947498e9217342e587cc8e93189403c807d03a60cc4608426984d2172c3f542698b9a1f042e487fd04d21fe41bd807f00f211341f686fb0df21bfc31085990af2098c3b2426984d217243fe426b8dfe0dec1f742698ff209a42ca85971ad62012134c5cb0fd61fe41bd85cd0f8201e403e874904d60cd43be832d0fce172c3f587f904d2196403f83ef0df61bfc3a886f90e8e15c42fb8607087e113c3fb86b9035220142b484d50c911d262e587eb0ff21afc3a48f89100a165c22685f69f1309a435cc5b11ad509a63ca85cd0b9609a43e087f90fd61ae40e7859b0df23e1e1bd857884d301e403e85cd0f821fe40e782689f0b00ac00c81ec9a1b34342e04f838c360bba347c25b0d1d3e061998335130d3dfe28d849e9efb050c5824f1b87563d623a5ccab0e951cde6558bb90e6e2efa655cf1b19553dee2d385a312dd3de62bc8e6d0be93dde0dc828d03e91b7e06986de9eeb07040f54e138c5e384c32f4f7389da3a2a1e8c36507c60f4207ac0f51d2905c60b881589ee3036403a4f6f8b960f6c2df4f6d809a027a7b5cb19026a30fa7b4c4dd09c63d9e2748aa89ecb011c71e4f6380ea01cc059801d07393d8629281809ea701847a983a50756334a7afc52109453d761cf8bb69eb71c8c2a84ccf8372333a3afc75f0aa115662ac865a9eb33d641db83bd1bf53d666f383c31bd90aae057852505553d5e14181f89eab1444287852108e6128a5a3cb41168e0e7c5a14f5380c2017c5958f51873e2cc25c3c3a9170d3d3e2fe85b48ce719cc3244bf997f20f1a7a6c61b0c32134a7a5c3a519a93d261d683b917293d1e7a38de9078a37b27a3c3bb077a37fa79ec3a507620ebc6fa4f1b875e0eac1d88e029d9f06f43ad4d2385123b3a579c0bb015e0ff4579846499d71a6c3614ce397560e845cf4ccf841a3c2a5d6c4991e6d21365d683e7160120fe691883f06f62132655ccab07820f0c6ff4cab9bee0f146fd4b8787462e625b7cb8716dd30063158e2097f31bcc3ab4bc38c823cf259ccb3919d605946004b3982ce05845fc4b138c5e197a583c5d3013a1042579c023002a173c1c44af195e22c245768163160d2bc65788af302ca2ce2578c16702c22bc2588c1d30af121967a488128aeb0b142ba4817861e1e623bacce300ca018402f801f002a205c7a08775022e3cdc42e813f10ca0e7c0978b2c90cb018402f812f16552176032885d07560edc63a485d80ca017c428cb13073e2c42425c06100be3c6a3bac77519c602ec280854319ba018402f83ab073e2cd45ce812f09322c6a40bc77519c60194030884b102e0eac1db813f026a30ec24c8cce902f1dd442585011786338c428845110ca21742d6881690bb047c42e48658b5a215a42ec7750a0202ec030805f0a862cd2428c81305fe16c43d7484b9786018402f8023002a32ac7a3838b10a2204c4258f4d10b92146011801519c60e2c7a5806100be114442885b30f321e8c7a687b290a3018402f8851102e21947a6c37d05b22caa7a5c5ad05fe3d2622888169e8f338c1db8023002a0e2c09a806500c23d161d58cce9957338c03180611e8a0edc09a8f3719553d16031805f00ca2d9479b839f16c53cde011801507152f0e671805f0c9a3cdc66e83ab07522f0a66ec06500c2017c5d4813519b93d0e31e864c9e6303fc24447758eea338c032805f1e622ef41d58dfc8eeb338c7988e7500c20194265863f0eea0f04799477590220e9c3ba4f418c7e3c4279fc63d1e7b01940308473099d3cde05d863d0a853cd60d78c589e670194030805f177a2cd42548ba899c7338c7154f31817630b42a14d7982722c82671cd7919c53c6e3438f1b027a3cbe0998b049e370184343805f18672c840978b088d0f051409f8135186504860fd8687024135e605d854099c735e431380bb015e338c23180c31c8f02ec05784670b9e118a671c06100be338a6bcc05f0c4e0184284863d0c9a35e467180af0176119c2318745080535e6284863d0c9a) (ReplayFast.packedGroup 6 0x148c7048031020a127a7b4cf67060e3da2706c09d1c193fce7f98a4c9ed33da453d84eb15153da62788f689a270d3c1a88d129a2b34541a783571a3d34566d883511a2940de81b86bd06122512828d05105f60c3c4935051947e0bfc4a24a5d94ba0cfc5194d25867a0cec517421d9a4a08cc117821d16c1413e7ed88ff05f6240a826c63f2089412e28f8140a09303a4823c0eb0c39411615e82ea8d6b149435a504188964102821c09302f91e2e5a280bf01261e2a820c37909d637ba81fd03f14f529ce27a8a72954b13cc552503f89ba2a0a814c025205126ae27884e5135529ce2728a72a07b19042c64aa589ce2a927a2c9ad09ba26ca669ccd31e8a2caa81dc30d1f5d40e628f865aa06f1af44f7503581620d22819c6191ce940c612282f1048139be29b8e6ea05f18bc6ce502da0320b2a815c303147939be2388e6ea053005c08b8fdc9ef31cbc2bc475d86fa3de228bc5170eb9409e059854488bb117422a80bea04b148c24f502386060c344e4502186261f9280fc303124140761c084a2a037014c1c48717805e07aa257c717095d3ebe1898fae9fcf3f5c7f34a85950a286280cc1db03c600c280bc6550d9e03fc16350158736164a809c47919d940461828a0685e70bcc50f500f81a217bc1438eda9ec30c4c519409981323d82806c539099d39762d08069200e3972639cc730cc53f162928fc49e0b13bc7824ba383421c8c5d14f798b323de2558c52d0a622ac24d7c52d135d402e2d882469fb70c147ed4f0f824e0bba736ce6d0bed3c162288f0e94cf0df475c806908a2402238ec4510b323ae45334639823e18e423885291e0a1c7425750098dda0f32803c7310de60f3253bca77061e2552802c1a3071130466088578a007133426784370a81400622683ea9fff0a6c77e4ffd862224627fdcff90a951d0e1a88ed88e330a8c3a145178e32145a7fcc7270e8d05ee0bd804d809a05fa7fbc2a3054224fa734c1bf0b2119ce31886731cd136fe07f8dbe82f705ec0bf80d501453fd61508c469fe713ac5294ff19df238b27b4c4f714e93d9e7b38a1f09d6281a7b3c4f709e22802524c4f11491364e0408087015a02dc6c944d989b213ac27d8f69154913667b384f109b13d9e7b38aa29fdf0e742c744d989b22ae27f6c12702593fae02f806304891c6e78285290e353fa618189c69fcf273417d89ee9fcb14c42968a089fc7240c19688e89fc313ec2748a0a9fbf143c24e4fdd810602040bf4fdb85ea0c2448b4fd98c6618c451a41b5836a05f27ebc305061a0bd451f4fd582f605fc06a81b49fa70bd440d4fd185ea294a7e7c5951ad53e6e27c8f9a9f9b0bcc17b830714713f2e21c839c9f9316c43294fc789ee168c3ec470588de1c12747c5310a95341e15181991a0d37e62988e8e8e3b1c5438e4df1850e3a8a5dbcdf11bf20e945db4fc58b9e0502557c52d155d3f0e0e981d111ed2a161828a849f831b2c30682c685e70bcc5454fbf8a6e14b455c4fbd8c82143a615c30d18553ede30b8fb691270ccc19888929f77112c2a54fb99c3619227dbc2050b253ed61df83b9075a379a55ac53715693ece17a8a449f63190430e4faf860626fa7d6c5d10c0111a62348eba9c2f385c3984fab83a607444774fa989d60df42414fa786d6217a7d2c46f185d3e8e1bf8c229f43022c0b74b878c462e1a7cfcccf17993e7626a8c1a954f13dc5534f9b83421d7a7ccc64305dd30be3118c2e8efb188c3b2870d0ef93e5e31f8f8e9f2b190c7274f938c3219327c8c3730c393e3e2d9864c9f1303dc7c446978caa022c34b816e87df022c3b286ff07dd3e3602580a085e70bcc5294f8b8ae2386c75d4f898e1a12227a3cc230fad3aae2888eaa90ab10a442a4f3f9cbe198279ec46d16fd23762988e7e89b7136c46e4f318a5a3b6278dc63b0b253c3632085929df7021c704849d093e0dac08280309dcf18d429b8ed89d870c145464eb183362332557c531155d3aa630f862114452e8e22885508e371c6c5d14e1f803a07b26d1ce9502fd367e23c8030971f2e3c4f44cf1805a007408b4cb98c0e1922615c31313d5306e32084c898231c343984c078b4619225fdc0dd08cd2e3e17e89c690cf219c75d4b8789ea1f625bbcb5902dd2c1e228875e94cf1cfc2f949dd8c76162a45fc64d0ca618f4284474b88f6187239bc74b0e6d1c167548705090521b607282ee90cf0df4611874e90bf014c1c547218e321c8242ac4350c01213e19d8a66908b0cec53647fd86fa39a23fcc39d0b251fde26a8e7488a70ac422947ef8c3e188c50347e7864a0ccc460419d833a1d7a3ecc66f0faf1d3c75d47d591520ca44ee47d38e9e19223e5c7cb139e0ca444e47d1864a0ccc45f47cf864a0ccc19588ba8f9b276c19488a68f970cbc191889a8f17147c3f7409183c602420a6c0e502991d8606287608f0b0a147864779850a3bea3a9cc1b180d1d260688cb88e03033475840ab843202aa002c0c500091bee06d87588def10fc78d416b865205aa363c3b1170d1afe79e8f468d7b0c4c77346af8c523b1a145c46d19e1092e145824a8a330334363447f80ba1d4a1e8c41507a111262928b0687db147470f426d8a023cfa135c2930d5d09a66d18d9f074a2dda0acc5c902b2219c134874900f201fc03e85cd04d61f5a0b8c297017d05b6227854a82b3)))) (q (q (ReplayFast.packedGroup 6 0x2cb201bc0c9050206ec01b825b04460a9c67581d4962719640be46638a5a2c4a257c635095e198a069c65904f1010602080d2a173300c28d84ff216f014424e50b58a46128a859c5dd0b7d42c604282971dd933a614c820897ff080c1204bf78ac203742b1484f909e2a020b3c16702ca05845ff416797ee059c6744c45988a2f5a857cc4302c63142622cc5302c63112856d0ad12de16644b850ad8b4e168456850ab90de1f6c0e98806a15304cc0a281491665429e3148c64a14b00ac08850a180520e2284fc1c904ad3e4e12e8281054d3e2e0e48cfc98770eac61d4f8780323e1a190c02d0032172c1c442b385660c82797c13d032a1a1c7974bf580fa01ec5fa4ea1850e3a843a44f87805a0e227a2c07d0502096c7514f3f81b601d275fc5cd2095386e0e28293041103b607681269b1707a47948011856a013c166400d801a00443ad49ab8a6206840cd88c891cb109c20d854a91c73a7c11f465f8ba209da2ebc5d70a66197a469c05303dd23067c982ca916b0e642c847898b2e1dce3108e8b0c0e39223b8c10d1d05133630d861909991b5e4d58f448c1b18ac6c545ff8b96050218fc8830bfe1dc4465831f0b5e0d6c75f8240863f220c46585ff0d72172c46985cd1122239447188e10b2e18bc1bd844d0ee617dc1ad83370f1219247c5874f0c1a1cac36b857904b6098c18f88c08f131ae427e88e48ee7165c3a0875109fa19223b8d09f11c2167427e88e103963aec3a7872b0b9615e41bd88d28bff232c44190a70ee622942ff877111c60d7c29586008ee3220c47081cb03b6078c35c88e50c5e18ac3c487af0ede235c70483031b1622d23b7c59706fa13c42bc8e1b180d1986101812c8bff175447081cb21421ae4472862f0bfe1dc447145ff8d722394317835b0b5e178c19b87890f5e18142ff842f0baa02fc330845f0ede234c39590a11f0d1dce85490a48ee33cfc3b787710ee61cac3a886710af219241d985f2a1531ae444150a791061ae447290a7114a1a2418188b4a14f1ae4852c30d11c9428e2ea8e9697f32fe432450a18b3a427e35c88e4a0c3014c60b502183360ca43af4eb58106037475a4fd3837e082278fc0db00be3c7a799c085052602fa746c0db0aa64182672c06300be005401081ef047d030e2e780c299bb0bd4182880899630bd4408485390a61dd25b6c85316da1dd42874b6d90a61dd45b688530176150c3d780611e66138c09a8ce496db1fcc186885890270c3481044ab879e16fa16bc2d7061a32c216bc7af10261fcc05d85430a6233743d788130fe614c405d854319621384031806100be12ac5b683b10ed60cdc16b812d0fb912ae316806100be190c3ee8e8d09562cd41d887dd05ae1daa746c2d71d1a0b642574cb190261ebc65888030fe614c43ba4ccb874a37ca429c7af0a6214b44294cb1902602ec2a187af1962216429886430172018c030881b05ae0d2c6654cb18f5e1dd431f82f50a62204216bc06300c20b5c16a8cb09027191431e881310c33f4c40148138c8a0c3418187dc8feb191478847af8f5e2184181830d10263ddc3fa509d8b623c5a3d7d09d0d721eba84ed09d05fe204a84ec31510c23d0418487f49b033604324509b8ba217fa7bbc6431e21195e32b80e28e930a1c3a446518c7a1942699c5c91a651ad604e86b49d5318947544d2d81ca049a205c02f1a591026205865908113b2616a8f769abf357c7648ee4a133077c12350978c4219ba84ac0fd16fd0e1e0288387022519462818650a127077c165509185720b32776c0dd1dd9423e0e5857889cb1394745508d865219ba349c46f01fa1214349816a8ed71dac75d5075861a0c544834093812609f221ec43d1e1a14fa836c5c104d6164a69bc083010234da7f3c081010e103a7ebc6bf173641d45df4fcd9c7a091a6fece051bfa0ec45de4dafa0c641b241ec83d060a201a069c0d30145344e6898daf06ae34725c7cfcd171d3ebe7f38fd71f5d422e21484629fe7190c2c84a4994923fca7dfc1a506bd2b160c0817d01ce3402559cfbf15662b12844c0af0176118a81bc47906e91af635e9036a0f314c474246bd8d7a41e2841c3151b1f0c0c48b4d31830205f40818d309b170ad46764d438bc2180269fc32312e9079e02781e69a6717742e0474b8c821d2a698c0830061304e13590889813302469f825d1a651d4e3a98d8b182609946984d37815a06d260fce9502f9305e0439082981b30346c78c1f04c2350a606cc0d04b6099460b4c0d981a097469b4989867a2622844c58f207a1a9a7f7d03d1fdd421e2ea83371d2d421617f830913993dae7b5813f025e2cca841c36b0061264e19883251325111e1928446a1030dcc1ef507f80c203c46cf8128a0fb128c83dc61b0599292627b8a488fdf18943f75079861a0c5448150778a622842762c13119cd370615a8ec49b732e046dc83a51b8141d61d18ba6a0bb190c831861c9a4b349482e505f86d2419a48ad05f122a245a839c2ef20e303c430e506f81620d1a836c6450e9541ae2e285e104ad41a60818030a0cf0adc15c8030a0c70aec8315065897e12d430e505989fa4162831c2bd006141862168462a0bf0cf419f8928a0bb298419f8a3ea0b7112c2a84ab38a622aca82cc4f309f22aa282bc4630c0140fe22583cc94e729cc81f50558c8a11ec15e861ca0a7) (q (ReplayFast.packedGroup 6 0x4d4576428981b21524178807517be19745f1857d049b161c12041f5887203640b8c05f010a05c2068c0d900e22f2c1058ec91dc61b143508ed317a20d3c14681b9041a2f8c0688bcf052e021406c805f21622f6c11280be81a3083406c80711796165456a825b1e060aa4153831901a236b2007c05f01b233ec5e7807117963dc45e882890372082c0f9800f03ea1a84769824c824304840fdc58317990486218842b086e104c2be8be317a20a3c06c8071179606e40f9805b17b201fc5ef8bdb042a03442f7868317aa346400781f50d421aa477186f50e061a041e8852f1c85003e16980d9179a0b6433f8bc480172f8c2f7841b01a209fc05e84a7199e2f1402c818f00122f341498bcf1ae61c7c2ed4009831e016416d80090d021a14771800f03f50026004800b0241333e1cc90d680fb01f40de8ccf1e162f2c1058217028e2bb2713c13715d906160c281871acf2f141718bd299eb03bc8384cbd8a722f120e3c4a7095a071a375c1331789159e1d583af17b6154c5ee41a3834633d22a4c68317aa15542a48bd701b23ce42b3839f17b5159e7468e331f8a3d522a4c4b71ec612ee35c850e8953033c1d384a917ba2f7c5e884bb030a060c5e28bc7097203b2260c2e3179912ee20a807f1cce2f2c26084bb17ad13062c18f9e8977399c5e5841500fe12ec78090e2897708ec7cf44a9a1d22f240c4807f073e2f541d48be117a2011c067841700e6399c105823b17962f340dc8f0a844b02cc1cf8f6517a9071e0948bc4838b06fc5e58cbd15ae006c01781c7095207140e580b301b2036c5e88275038a2f3c12d8bdd17b62f242a4802f15ae0e7426085830ace2f8411288f6895312ec1ce80b300d90d8e106857f17c508365e880d9041a389c03690db17b5083606c8f6517aa12a40228bcb03e22f3411d807483e308341b186eb03e23c1a254c4a70952359c5e244a9895a12a45ef842d17a243ac5ed4d6781b2049c00c8e2700da2f6c86d8bd08953129c25484ad17ba359c5ef50ed8d064392875c3a917c2436c7b850e987560e7c576868317a9436e86d90e787562bb2872c3a317a9438e1cf8bd49d9f01f476750e185b207e272dce5b1dc91d6e06681890eb5437e106825b1da93b6e1f98bd48ef33b6c5e787791a453b6e21b805f19f603645e4818502ba2f123adc5ed04320a0c3ad800b03ee1de635486e30bb51d6e141805b0eb63b6c0db81bd04b233f45e746e1886e01942be8be10b3e1de437080bf17b603641e18aeca1bb04d45e247798afa2f842c38bcd04320a7414b85e317a62f3c6918ee30d8a1ac45ed85f10ef1436e14385ef0416034411d823d179a2f2c783839f1dc62f54362868321b30ab41ab8bc8a1af3c641ce50c78cba2f4a7e6c5ed17a10d8e1b1842507293c66263865d17bd3a4e78c84d28af715ec30e4d799af22e6c1d58dee9af30e7c1d28bb499470b2c7418c9b809e044a4f0c9e1061a0c1453849e193c20c4c4fd4be98ba2431a52fcf2f064e0cb44e74845908a2a32516ca2d14760cfc52f4a2d867a0cec51644bb897612cc30e49899312262c19f898e898313042628e9296932fa45a4813519352fa60a58d7897cb2f94130825b17d12f965f2825d19453cbe1958331064a263a649c145026a324a641cd1918f10f9e7978c8307ce2f6a797c3e907c62f62756c04700d90676197819c986717742c6421f86f63ab2109c2130342066c43e4213927e066444142118422084c10f8c330422084c10f8b528457240c7d5894084270844112822b04262d82619c219169d1a1e3438f2f186539961d5839f173d2d661be89c896a30ed46fb47e388e63ec23e3c10d16a11f0e3e387e3064e1f0a5a8c5231fb921a622785508fff11bc07e84848b3f21a42cf8b510ffe0c345a847ff8ffe165c3fd47c7864a0cc43e34869802e009c2cf8da903de2d442ca88690b5216743da4869815a005c7e647e986260c343f4459f8b3e2d44434859d106521a61898b508b3f37842cf8689002e009c0f580ad0b2a080c81845a596b205aa2cfcb511b5239942cf87b50b4a21a22cfc59f16a1202e189880a9f9f049c1764b519f9e2d4286ac26104ba31725a8d0cd16a1434e2e68e789c43174c71050d1810e02142e350cf8c32162a866c0851a653d661018244988b16541d88f58967302dc28285010a79087e10f8231045634aa57cc081002e021401381ed04e92bde59c8c4495eb2bdc8668af504b62be2866c25d04c22d4a730c6190b2131a6634864c85d302b41744b71979615bc5ea4b51a19a21ba57bcaf716a209945b8481f9cc2207a866c59910e5432e0998b42a19317440a050c783be09da862c3350cdd3f0e2c986a70b7d26de4db8a069eb73ae47ad42e788720b9a4dbc37f13f50fe64868a1b039e26020e6cfc3136e07344b340d787f2035c21484648ac706a42b150c3955613ac5664aa789e22a9a860c8db01fe22aa309c6110c26018403284cea17f178c7764ea181a23a8281ec5b5207942f629085fe8d3b18a434e50bb8b2636bc16e861c9e8f0a6474d8209038e0b2a736c4b70d4d36be14c8efc9ac741240184d2f8c520bbc83986af024d308e61187d286c3006c1b04ceb9b5e00c25b7c227045a0a06736857884470de42ce8f46842308445b78b5e8423088c10b82111a8d088e69782231ac5075602b805900ba) (ReplayFast.packedGroup 6 0x3202cc03317b610b40078aed074a159c76d84628077003c576803b17b6075c2c1803b17b6003c1448aec807700ec1498bcf05362f8c5e8822f001e2bb402c8be1046217b4038866b179501c602c8be1037e003c576803b016a018c07783bd17aa014c01883690885016602c858317ad016601d829b052602f40078aed00b22f6403880ab9a66017202cc3cf0b8d00ee031803b17b63adc5ec80ab00b22f5a055c03b17b6018c21580bf0b3e160c5f0405980762f6c03183cf00b22f7c2168f33017e02ac216800f15da159c23340ab8b3e04845f085fd0b85016601d8bdb17a2003c57680ef076204845f18059050e0d9c20e807f045e003c576805701de1a04374847f072a2f1426081c680b306ec0c88cbc8077016401d4071874a2f5202ec3f308c901660078aed07822f7486e80ef1e1100ee5eb8033a1ce003e0ff803317c201645f18bd1001e036c5ed859f00be03bc2c38bcd0506086401d86c51dc607dc0db81b917960114018836907a100ee02c8be317a200cc5f08587179a0864141800f01b62f6c2f881f0801f01645f18bd1087201740198be10b3e003c5e4805f017e09fc14d8297053a2f345e78bd3043206f40fb8ee30d8a1a3c01d405980e22f6c0198be100b2033c5eb407180b22f5c019807080b301740198be100b202cc2158bdb1d5a0f4202cc03317c208345e8805d01562f340e2800f179208a45ef805917a6061c1a9818517b6106c0c1418580ba3cfa0c1c03317c217b42ea805d17b6180c3dc87b71d4101660198be10bda175402e859f001e2f2414c8f1f04122f6c301818500b2106c0c1422980662f842f6859f0baa01740078bc900be109c0c4865d17a60a6405f820901b601645ed860303071ee41ab8ea0815702ac5ef90c7084e00cc5f0800f17921d6c5e840ab80662f84114800f179202ac054818703062f4c5e38fcd0ef102ae0198be104522f4411785ed03e2016c0198be10b3e017c07786c50d823b8c56981f71e0e2f640db8bcb06de0114018405d97a201745ed80db05e200cc5f0828517c6167c02f805d17b6036c0ff842b017e082c5e580ab04022f32055c03317c217b413f822f001e2f240dc81f701563b8c12d86c5179e146414a8bd2850b00cc5f0859f00be01745ed80db03fe10ac05f829b0482017418c41ff80ba2f6c5eb803317c2033e79290e480bb003c5e486eb001e00cc5f080cf00b907c6117800f21b101761d48bd6806700cc2ca81c9094e01745ed868b02422f2c5f181ff17ba12f479f8f2517ae2f4411d8bd503e22f320ffc00f03fd01760078bc901de01740c1842480bb01745e841c981de049a02ec00f00ba2f5c067cbc901de049c25e814917b901760078bc909522f64077839f17aa017c0238c17082e01740678ad706ae0e9c5ee8e671e02049c5e5820b097e12d47a281c9179d06ee0c881931acd05c61e08bdc82432f8421f81211a06036c0dd8aec82432f44217812117ba0d3c14280bf010a2f3c0b8857f17990a1602f80611c4d05c610a8bdd1a4605c41ab8285179105c610a8283045e05c21a7c22f04fe0a7414b829b17a62f3c5e682d5069e08546ef81719dc61b14153825b17961a2c12541218bf610bc2338bd10aa6157c5ef8bc9024206242bf8bcd045e01f40a28bcf02e22bb2297c4650a3a119a260c2e3218d110e1d88bd6884b3a545e34363824e2f12006cadb001a0e52077c36315da003c5e480ef0dd510565e98cfb179d0f4e16c8bcc86c703bc86e43199e462f6a078cbc921d2340a077c0ef0c82190c09540ef81e203bc56b861c85cf162430e42a9979204c4576428d85763edc676405980b2016c2608bc485130f0c5f04285801e092e0a58aec84530a1c5e840cf8196033c114412188462f5c2138120845f033406482299792003c5764225978a00cc146420d845e2f420ffc149179107ee28d84a283eb1094213842117ae2f7c7368bd881c303845ea403380662f120ebc3ab17ad06ee0a28bc8828f0edc5ea40d1882a0d941e9407187522f82019c00f02662f22007c68317aa003c0688bd6801f00cc105800f17c20364114803b828e2f2a019cbd101b2003c5f0859f006600ec0388be30d0614bc5e985ed03ae3dc41a781ba83af2f845ea842b063106ee0198237179614bc5e98285001e2f842cf80d900be02fc79981ff179e1b6c12d81bb178e0aa4221824a80e30a6c173403b978a00cc297807117a500ce0078be101b22f347b8820b00761a0c0fd8bd703ea38fc1788bcf00662f2c5b881bd1a461a8434d81d704b62f420fdc68317aa034600783a317c100ee341800f17c22f5401d83b917b900ee5f1803b17aa003c5f08bcd1ee2082c06c839317962dc478383a3076a1aa45eb8bdb0e6a10ac2af85ab08c6191c7aa403b97aa003c5f085e90bd62f6c1dc8bdd0abe1adc2a4400f80762f5c00780d117a500ee0fd803b024315f45f1403b82422f4c01d8bc500e30a2409c8bdc807703640388bcb1ee2082c0908bd31d923b8c3628bd1069e1d245ed842b1e3200ea068c363179a03447b8400f841a2f8c2978bcd001e10bc1128bda8a5f036433f806d04762f8429790ed17ad19fe33f8be10b0615fc5eb820d17c519fe0238bd50a5e15261d18bd68a5f017c06c859f053202fc2158bdb0d060f461da8bd4824304840074319876a2f6a144c289051b))) (q (q (ReplayFast.packedGroup 6 0xc14488468589121c3c1584683861e0c14487468193d60c244a0467d985619f233fc30d143519f65468305144519ae3ea832506662312308c33306522752307c7e7114a1f9c19489d88c070c9433740c38c52030a2f7c5a317f101be06e806e8bdb0ea473245eb8c521f8a2f4c0c51f2503461f180d0838b14740e241838c82060a2f1c25914bd1786290901c8bb7190445a45c38ba209f2050c173014116ae2e490b280f301e45fa45a588e642e2205c029081515a615e90728acf1724835441b8836403a2b1c63b0ff115261478d5e8a3318d473745178a463bea0a6c019029914563158dc0898f17246a144c18fd220f225fc4fd154912e615d8cec896f0da41b884a28953013c73d447f805a14e2222c51d0ad10ebe30b8f8281c303846bc83af074e0e845cc40e181c211141dd83b3174911166f383c1172903860708de888870dfc2768c228873187c3b18e8b0df2181c760442589ee3eec39187250e561d4465c8ec0884719c40db41578a62055a20fc5d10d39107629886351cd5105e2968156882b3a2473f441386ee401a200c6231af90fce0a7851687df174c34e43e58c4642521f0c51f0ac50f5630f87d887a70cd43b1422389e2088a070c0e11bed0f465fb84650ac10ec632084ce830f06240c3876a84df0cd404586bb04dd0e5627c84f309ce2a8a1b3c52109390a1624c828484c309845f28be68673133c072900c85630ac419282c682d7053c1948199067205ac34882b286c740cc16543578a0a194a1a9c1b10d0d0d3e31284ef01fe0d3c3129016869f183c5bf41818a46060218cc37d06f62a4a179c29d068d0b6e26f85291d090ab627b84450a6611a2154c2a9111a0c8c44542a9865a0c9c45d4295866a0ca44cb429380ca417a144cb9907ca2e5a118cbeb19a108a6114823112990a160288cf1071509860448be519420994659425b8d320e72128c01b0056044a125c0b1035908c61bc8946845f014433d422986fa251a112c42907bd0866027804b02fd085e0758d9e841b17340a041ff86521692050c0d5009202820fbc2b9025107d62c985910baa165470941f1971e0bca0ebc54d0e4214520e4c45108962a5a0e3ca3d14721cb451841c58c2238da01dc03b0b3a3ee20dec02f04ae0a5c7b741bb8802100a0dcc02b003207aa0dbc44f0be5064e2e78e14831f174430240398bc200e20c2c3831ebd0046008868883070e642c541718ba609f20a8c51b0ad1051e2268dac826f00b400e81108263021c21980be8017002c6108c0f04b63062090c9610612284208ec11d187a04fc598411d825e04d458b40f195622b0a077c0ef193a04d45a540ef828a04cc59a40e19af20edc5d340cf8ba2174c23240aba1522d22054c33507dd01f62ea8cf680e30ddc847405d8a463f7a02cc32713b100ee2ce8578806b079408782ce8067174c706400f9ed604e40a58f7c801b0a7405f400b801636441308d468017099412e8d38801308940e4800900e22f5a004cbd100162f340e484a700122f7c25c805c80130a0c0078aed042e0024211800d031203c2006c00901820032005c009001e2bb40058bd7028a03c2005c0ef0a720b840e48ad709860b9a004c0ef00662f5c0058009086e2f7c0c88bc5006a049a004c03500122f6c0198bd7001e2bb41db80e0806b002c0048bdb00662f5c0078aed006a2f140c88bdf096e05c201ac00917b600cc5eb800f15da12f40b8400b80122f6c0078aed028e00cc5eb8369006a2f3c042800917b600cc5eb806517a200ec67d80bf073a2f4c14b800a8077003c576805717a208bc01d8bcd050600cc5eb843117b2085c21b8bdf0cfa1b040048bdb08722f8c2f782ad069a00d45e7805916ce2f4a02ccbd100762f34141822f001e2bb402b803317ae10c45ec843717be19f4360800917b610e45f185ef0f0900d601a8bd100762f34141800f15da085c1178ece801300d40198bd700ca2f4401d8bcd0506003c5768217045e10ac00481210b3e02fc14b8bcf1d9e00240198bd700ca10ac090859f017e0a7402c400980122f645f1803317ae10ac032807d00b233ec5e7803b179a06f401a8bd10506003c576821701de348c35086a91da61bd437182510bb617a423283e107aa0544212407d80122f6403f803317ae10ac01a806517a200ec5e68283001e2bb410b822f1d9e105401a8bd100762f34141800f15da085c11780ef03f20b4c16d8cbc80b32f4c215818f0326061c5e28bdf1792131c2ab8542801301645e9803317ae1a9c01a8bd1045e00ec5e68283094e00245e28071897a01765ee800f049501660198bd706de10ac01a8065001e2bb45e8803b179a08bc67d8bcf0dba02ac03e8bd507762f7425e8e6d178a06445ef4035801e2bb401a8137006a2f14209803317ae01940078aed03ea2f8c02c8bdf0832107c5ed8bd91d6e04c42f18f3b179101660fa8be3006a2f140198bd717a208bc00786e1055100d60198bd7001e2bb40778127097a131c5ee8bdf0832109c5ed8be3078a0482019c0ef006602a401a403381de00cc1698cbd006600ec1e9403380b200cc5ed800f15da2f4401d8bcd0506085c1d8812117c60e945ea8ee50d521b8c0388d5f17b210a4793805c80e303bc253811d06c501660778035844a00d4038841d08462f6402c8bde80e32f4401d8bcd0506003c5768217045e) (ReplayFast.packedGroup 6 0x8421f8adb0f7a0ec43d78e47211213dc34f835f0f461eac0ca846f0aa21c8c3838fa90f650ec656d80210f7a0ec4155862b1e9e38bc1af43b1855618ac032805f06be38bc2af8af309fa3f5a14ac5cb0a3a2eca010cadb0556018c02f8b3b0042146c1d886310f7a3b44122823f0f1a16540e5879910120b3443582950c36128c1bb8e4a8f33146c314806300c221843e083af094518c6601805f0a3618a403180610c621e64181823f0f82128c1d7830d0fb91f06011801507123c5432d479989fa018c02f8e83176608fc0e584928c631e4c1818e830f310ec601082ab15b6007c00a83b10f7a3b4408883031eee1e621d8cb3b00420ec427f8bc287630ec415580211da2005400f8b3b0222216431884990cca047c7bb881a8ccb0194030805f1ea6334c4178cd88c63216459d805f0c6201940308f771036047c66d8b3307563382318c4d509ce2f0c42c43b189fa2cec010851b0556007c00a8ad503960ec43e08561022213fc5d98f7709270c0c318881500760dec2e5880c8763008456a81cb16760aac032806100be007c00a8ed102220d7c2aa80e106ee124c7bb83b10c620c0c01d881480432cec56d806300be19943e487f508e6200c3c9823f109602bc0118015004206bc85a88d307de0e223c9c30d0f25200e4248023002a200c1c44849855602bc3cf8e5090073a0c030805f0a42047418185cf10c91fd6332806100be143c00747c98cca2cec3d7806100be0474228844b10e2030c424466596762b6c15580af00c6017c5b387bd047e072c3328b5110c1199607b86651eee2db2332c06300c204b4413833700ca1f243fa852710060ac43648e11130a19925b3c7af16762b6c032806300c2017c5b3847309ee2dc416b84d30a4e0c0c18687930fba09140968595066e1daa5b8c2ab015e2d425b3cb3b055602bc5b68b51821a39425a0c2ab003e00545a84b3b96820aac00f801516762d467688112969743143a74b498a4e1f225a0cb4100c2017c5a1c511001d2d06032805f16823cdc0704b4185563b445a0877b1e6e21725a0c2ab00ca0184166835f0c361864749850c9677019402f8f37166b1444070485d80ca017c42e8c7f18f20e9458b4adb862a2b6c1848f7710052b6e17f8ada9657043459d861b093d2c8603280611e990fce19483f28b9f173c5d94adb862a206a4c2c5d51e1920e60ba835e906b1dd429382d716da3e3c418c7c91e252026031805f101120be1db8b2c905b0d7c155481783520442409c61b1efd073608681cc82e302740b8480983be08fa3e4c06500c601841d78c1c8f3f043483d90b48f13188c79e42ab8f3e3ddc3c482ab06260bec40d479f8f121e7c40988028f131e246b582ab0b621f223f2c50504da2db23e4c2fb102d0aae15587e50f3f33743c4c0b900c601841a3812c85570aac3cf8f7705fe20223c0c21516a50aae057806100be20c456d82ab015606b4086882f1e6e13cc1be8cd5026a2e6a155cad515b620b44c280af03be1f2441881cb0c5602ec032805f00460c741558b0f06fa20bc0868781066a1e2441a813516860e7c64c84670b96156241ac06500c2017c59083a519291e2626a8985106a066c3d785050f1220e2587c06100be324c5958aed82662d02155c02315aa2b6c18e882d03be3b7c36a82ab0b96104256dc82d015e212c0d68ad78b96300256ac06300be08fa416c831130a20d405d80af00ca018402f8023002a20b4232838906f6113471a8cd2958717445d94985930a2b0c56a89851e22204a56ac9850176018c011864310120c043cf85af0bba3fba569c50f01552b0e1818808930b20e431d8e4f1071229e0d29042809b014402648939126260c19a88a6912b225419989848c6318c43198810954b196414b43f987f22ee46658dfa9547014c33c4a978c32186c2c88fff219d2a4e11c8592852f16fc2e28297213d1bde05e834a8bdb0dec01d43f98dee17b45d541cd8a4612920b2c1cd07f105860b0816502c6315a0b0c00902c23012547c59914dd284e501837913ed1f667f287d91425297e31484d915d5291e06c835e93230c944c84a0ba15a16747bd85a912d90e8e1d18b5093db37d46ff839f1c0508de11b8eee899f1914267861b128d27ae31086231555276670484a2928f404c6754311865e0ca45138f2112510be64a382f9115e0c0446842f985f20c4445c494790f2221c17e887c918b0dcc306423197d608c45f683e919bd22ee50f82b114d522d6194832511552276189830d13d9222e5478305144920f61868a208ff304d40978b0e8fd330dc09f8b288fcf077c16847e39a6a302c12e8d408fb314dc50547d580be010c6b147b9864a222a3dbc00918d6097463847859d060d123bcc77909ba13d45274779948e13a4526475ba1aa00223a8c98d05ea261a3a4c61b08ea11dc80c8b3a880f10347b684068e6b13e42798a008e4b16bc6e347219cee30a2354c6a90e9d1c7e22785f68e1f070c0f644398b3a10e2381c01721411bae04082748d370c4c34d46e98b3a2502371c5e70b7d1b063608f1c8cdb19b477a46e183b2078401846c186760cfc45746b79c521ada35dc47302311ade2398e2c8d531c1c3c346a1a18203f407d8a068d370c144ef468f860a287a341c68311560c4c44e4683861a0c1446846818d061a02345c68b12860c244f6468b861e)) (q (ReplayFast.packedGroup 6 0x7aa438c47309a521b655a8ac090af286c18589668fa725741858a0c8b5321c4198832511d912be25785a910ae251c3e9886d095e190c2d48857128e238c3e9c59f0b2a426c3e9835e928f16542578857031e251c436c86d0c86165431582b50d12362c177858d1fe621742c2494790ae12bc2ca8643031e238e43688d9856a1a246c580e48fb30c343ec487192020c9c474486d8b3a017e323831500bd21ae31487750fb90b8630d82e109a5102e00e840a81cb0bbc15a812701ca0b32236c10f08d9219619782a88b53215c18985a88d77169435d46e9a16e127a2d4c5a90dd11aee1c486ba90bb130c7f9485790ca217410186430b2a215a432c59517fe3d64430c39306bd21762ce8c2a90af0ad4175906f206112be2ce84ae896311c429b83f282370e4408d84b0895f168c25786450c8e167c2ca8a0b0406176c1018857107912be2d18abb09d2190c3238a0b04060c3451082b5095e2b1a236c10700610f9623683e4895f14dc23882eb05de0cdc08d84ae90b70c4c4a04015820a005242bc2b51d0621b442b48598ad23c3a42bc7990d11116e22d817100663e9c22448539ece0bdc524484d88f23ec2425c1ab06bd0dfe292837e90931d2424f48439d3a06ba41ac473106920fe27f86ba906b300c27f8ff0901b0cd484b476d864e425a33ac8e304f90f8e406809d07c5053e0a786750ed920c628e88d8905f17942f380be905b179477f84310b7d209e24b82cc903718846d3481780a61dd231cc14f0c7120560e982b0902304d40978b1c87d302cc0d643e38a46127c23b8da284632bd409a8260803f08c409a801f109a0f8c1f48afe901b148c24f84a508ee11d474a880c901f2efc09a8ce6901b01341c446db8db63f52404c10d20f5005600a89d8899f00542674803802a251a254c01509511d2600a87488dc30054370406f802a01ba098c0150261085e00a82168073005401c47ff802a3ada0d1c01503451fd600a9060801b005400647dd802a41723e9c015217d1f2600a90b08f83005477647bd802a305a3d7c0151a611eae00a90528f4f0054833445d802a11723d1c01520c51e2e00a878a8f33005480c4517802a145a205c01508151e4e00a8cfa8ed300543b4477b802a2d12048c015012102fe00a80be806300540184775802a382236cc0151c1d199663a8c7b095a30e2309c4f50565155e2848e80892718ac62a437f802a027465a84490d6a3ad40bf42d78b2e0dfc16b82b2888708b45b143e18ba605021aec37f08860b5e30386091c2e15c2159cfa30fa50aae27a83e48513053c3ff86d9056509ee36582b084db174c04e827a8487077c168824701773af41af40b9802a40b2057c5511ff2381a032c38106cd018e00a810920d1018660385a31a222fba02fc96f061a243a011ccf5024d00862e685c704d63c6a00fc28915f500560108065015e005416883630a0a2d0200ac0af0042007c00a802300be14142aa81171095017e05782ab00c2017c00f8015001e205c0554023815e008c00a801f0556018c1f081110925018e010863f00ca018c02f864b04863c4a011c0af0042007c00a8e750a0a045c4258015015e008400f8505022e0aac01181a90abe1dec1c5885c815f008415580bb01723d04057834b06b902be01080bb00ca0b2c3ba852716420d8c16880af175a14243cf81ae8177008416b864d004202ec0578023003e00542ab85b308ce2db4136811707161f222abc0210eea149c4188b6c80cb00843e0855700ca388c40882ff0d721e9a032c7bd0aae1f043c9802100ca018400f80150f5e1dd429387dd0b2a184c79b87ab0c7a134c590846b059a03dc08987990cca1fd441f87a3090a04cc40147a38042203c17f86b90f45200e3c981cb0e161c1c39787230af2416c42147f58f7a007c3e085570c26005401087750a4e1eac59082cd02261fce29285fe8f33008405d80af08ce3f1484446138fba1ebc01080af00c2017c136879910220bfc30987a7035e16cc08688570fcb114408e47dd804202bc45f864d0f3218643ee82cc8f7b1f042ab87bd0042388c1368015003e045c79b80bb015e20d423387c88f7b32c43f9455780423a047a0863f0fca1fd43de85568feb00847a0877516922db23e0c0210f8238aa3eec10d0fe91f063e080210a0a1f743cc80af10060434291879f059a2ecc0c580f302fd200e05787f5835e184a3eec7c1094e0aac010801f002a2db43f28e75105a185c0d481111efd1f063e084a70f551f063e08f3700420aac73a835f1682157c3e4c85d025e19923e0c63b00411ef676882aa8aaf008479b8e75002a007c08b877b0aae21723d9c3a51add1eae42980208f2700843c6c4d51c5518c659b8145193d184e030805f0156212c24c8b0f00ca017c64c8665073e0edc86543b1826a04cc5a6402180420aac1d886131da21e64288461380420ec42abc82d015e157c0d743b187622b6c2ab87930f79155e2ab83b100420aac7688b6d2112184c7108ce48aaf0ec4030805f003e0054088800e8927018402f800e87630084155806100be18c41af855f07622d0400743b1804218c415583b106be157c2ab8d0b0c5638bc2ae81951da2017c031823f03962bcc2528f7701ee124c435878d10b6209c31081fe892713f424947999c8e1a7c8444631876200847f580bb015e16bc23343b18556) (ReplayFast.packedGroup 6 0x15241228589130a003a2a4c57d085b171c67e835a85ab18045b28de10d7212fc2868b6915fa0a54425838508ca20bc21684290856082c7eb823905aa30845d38b33175e2f045de8c19095a152257ecbdd06bd2ab63538fcb0b8d2a8610080bf0dee0d6a46cc3850f7a0ffa3ffc465085e1ffc2e3460197da1802352ca9d15422ab48208ace8c032364300835f098f1a242e4862b098d18061af88d90b9218ac3008e83098f0d6c29584c7069518061af88d90b9218ac0278113004a00b429586010d4a00e40d5850917050fd62e485dd0b560fd430048d995fa23646114afd8b6a236646c86890c560d8c46082cb05a2192c284861b007a005c00e835f035620bc57e4ba9a1760d6a5cecb9d1eba2ea2521cbad1485236646c8d6b184712fc2868a0b184523662da862b1c620d7c1ad85090ab606ac10688d897373af416843c39bea37bc1e18b9a80a301441c54be5870a03825c1c38b01c114ae717852a80df36a403743f587ea422a5b5c04f04e52c06580821504362e0a580cb6b045a358216acbe516d509e613c82d905aa332213ccc971ad106ee2e88da90f26003413c845f03763eb2318c55f07f10ec61d886308f671ecc5804b7b96f60d6263cce9b06b531d630c8043130931ae694813319cd315e1b487368e2f014c1c2838b10621c5a622c02d003a044a61dc03d05a130e65df8df5076e380c5ee812b1d8a34a2611cb69101d2f966b883a51aed2df605881ae96f71bdc74e846696d32dfc15a8bde81cb0ad432180e484b7160434c8e4d04b52d963158be496c708b4113821b1a552d6e2af835e96af2d5c5ad839f16a92c065808b68853b0a741a54afd86b636bc5b148d98c7623645b682c915f92d8e37b856296032d8c1cf8b6495fb3a6c33c8de1003a1bdc00685628f671ecc1db83ab1ad91ece3d98d7495f72bec580839f15f91b1e5bd839f16f90fe636383f8984304d47a58cda983304e416c8b6a982f04d46088cd295db2bb46694c11876e0e9466c4c0f827e04d461d4c0b80a2014c1684c05827e04d461d811c8bd309a46dc85e916012f862288be095971afc67144e789ce258236cc6170db12afe55f8599157a14dc5644abf957e14dc5654bf985e238f408782d08947146c04084771de2128a5fbc49913630e044d84ab989f2139c55c43678a4211dc1b3849f0702041c5fac66f01712fb67748eef05a12fae23080e097cf2f9c1ad4ab19cae0d7a078cab101e12f9e421835e97cb3a0c470864320912f8e2258aa0956f2fec1af40f1956e14dc0784be19ff617da5efc2cb059a013c71d47fd86fa30443fe431d80a20c74016811297bb395c5fd4bc5978a0b425edc6230cce1cbc1be85710c1630ba5ecc4510c421d7a5ebc45120412f567b8835e925324a44814bd3810209e2243c5710c16121a276c4ed0aa12f461808936979f41fc26549b18cde0b32038c07115cd0a7e14f89b0979b0e645e5c51120192676150899c9793186428889da978f114422689f4889311243de803295472b9c0868aa30f3d2dbe034903e84573eac11581cf12ed2bce320847309fe2bca54dc4511535233646681991d622a1a337c61b0cdd0b8630c82e086bb13b41ae44258b3a109256ac32715a92cae2918b2a8e931f1c3a449eb8c3e27aa2f0c4750bc1238615a8ca2846708cc5b748d58c3e3f1a466c8cd0342238226dc4db09da138446a4bc580a200f25bfc08f212204a2548cb7f0d1120260868809204929061be837b1482047c5484ba58c822e943d34bc38c5600d48024ac186b616bc5604bad86fa2902038c0710f3d2eae05a8346974b0e642c94b7f856a190c10182ef0c56048c8098798958f13f41ea48498f8e04344244a4b88da1e6416848b78732276a458c451015d19be15b846d030a1e9a319cac71d150aae30f87630df219bc3a786490c0e182431982ab1ec238745bf80fd11610aae319860914960aac45b44778c3611dc5cbc47501712b1e1898fd892672444192893293232b1c43d833511d925d67f18331065623ba44dc89b12f60c9c4e9489b86622642444c97511120c9c44d4b5196a225ca0a7c329029d2b6e2cb9022955f066c2a8486d811e02aa3e7caaf10d91f2e3e787ca952f185454b487d95b621f41968874972b2e54199833110e92e5643b833511d12e3e4ca81e303b62dc24edc61b057240324cac2cb05a204243d34983932a276c193898296e31e9c03182cc8bc73cbc2f18d3f12ed2db616582cd0372326a36cce690db125d619a832912e92d9e19b8e0a96a30cc419a889888bf117c13b4b4d81aa09e25a4cc03026e1aea5a2c5d30d3d2d06813856496770c0c18689ca8d8f31143638b95076a2e92590c3131b1d2bfe1818afe961f1e9c23682cc95ff0c3447f4af398061aec55ac399067127664ec859d15692766257859513b2251e560835a915304540044895912a251c19a88a895b70cd419788ee95ab0cd4198889a958f0ca41938874956b12bc1818ab495830d2c55dc0b1040240c255ac313147529261818a54932b0c94198899493b30c5418184af0b3a248a4c2d049022524a6192892884f709ec3b14947857e0cc444a48d7862a2412432c30d0626278a26dc4db11ad117e7c68278831f0d7c2cf859500df426c0c7806f06b5115e22f8457017d216e18a885a85530aa44328329066a263a471c02f003a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4c55540c387ce030c1d283b71bb10f9e6e88b8b0756373a1e0c4f312b10ef623083bc86db2bdc57883a502ce00241b6816318850ef61c2835687771d2c4268030875b0edc1d58db487130f9c6418c7686db31441d28c52806f2bd41b683b7075636d46cd80371aa10db657a8db904d200dc3f1428991ea23c443a88eb13220a24476427f86ae09fc1dd83b3177109fe5cf83c11be5073627e84f31359062e27e84f912d502ee1c98b9a80f302ec03c886105a102ee05d807980f207340c5827f1da2142213fc7c717ee1e7a0c5c0791da201e40e685090a4604343cf8ae71f0e2ecc1af81a50316368a0e6ce2b00f207341d683c3077a014c1c5836d0c1a09fa172cd2d101d09fe1de81cd00f20eb41e18ed115722dfc029838b06d20e2413f880f0a7e37f417285a301e10f0e3e3810d13610ef60e68c0b00f22cac1c483ad07160da439b83fd18010eb60e6807906430c841c2870306c204345958817093d0e2603c8ad700f2073413f83210b6a21241c241cd80f23b4403c81cd097e0e241ab827f00f2073425f83891fae10ac55b438980f20e24600827f0b6a03945bf8de1171e0eb407086a70812003c0b980aa875b16d455b83f7085610bc30b861b15260b2a1c4c0791da201e40e684bf04fe11841ab827f08c201e42da80e51bc22e3c1c481df06be0d6c0d280e1005e1a9c1cb852a871309fc5e085b486af0f0c1ab83b5076e2efa1abcbb5077a380a190c5230a4a0e1213fc27f09250b5620180e084ff01e4291851f0a1209fc7418b7f001d09fe41c8078844b177483640c3971a0e7c5c84079844a01e45238bf880f308941ab80790b92030c1af90a71cae1a8c72c407986ae01e4123827f06ae08940ed82d51bc21c0c74182950b962d9216ac35700f2089413f81db048a302c58782d5128d0b9655f8dfd075a052c09c8b2c85b3203c0a58139166d0b56016862b056a0b540d1427f86ae01e413f824685ab0b941ad427f86ae01e412281db03c642641128f591576378423b8b0f03f21a9c1ee83db05aa0fe20fcc62b06ea16242c3909f0b8d031e2e5860080f30d5c03c86891bc208fc1ad835f018e210a03cc22506ae01e41c481f9181618ac0ef81db178a3784587847706d609fc166849f0c322a9213fc07918160d5c0ef822507122f146f081db161e0dac23b862b059215ec21641f98a1e126424a82951766212c1688e830fce1c0c19081db0fea0d6c37b852a80f30d5c112838900f21a241658de10c3607e41b38119093a118432c80e10d4e15f42df41f98d12378428780c7047d06461ba85b70b25031e4258aa080f30e241ab82250c56078c0ed8bc51bc22c3c23b802d00f212841b381190592118412d80e080f308941ab81db03c63784587802d08ee2dfc11c81df04160d34315850f16b6146c5d9884b09460d7c1ad907d1e720b244178c5f04b60dd42dd834b00f209fc59887b305b2305c57d8b9d0bd2064420c80c703f10e2635c835686c72cc4602812f10a204721abc3570d120b2c30d861906c62eec2e485dd1f850d8e112835705a20b2c30c861b0d122dfc1b188c114160e2424c8bbb0422139c407438986ae1a241b188c114160b2c30d822507120464599438986ae1a246f0836311820b2c30c861b0a1e2eec2c6835f035620ba1b1c5b5044a0b4408782cb056e186430d86890c560d8c5dd85050932125c10681411bc22c3c1c486a70afa171c12b8f8b174d0e2630d83750b6e3c6a1abc2250c560d5c62a838909360b3415c82b70fea16aa037c06f06bd124632688270ca50e261ab82250b92429c3158c5517ba143c2508491071119b67ba8d3287131724853860d17cd0d5e1128c1906ae0e2433680530cf2406c50588e31eea0a542e585c5155a2ae471286d88713089460c83570cda014c31585cd03ba0e246328b6914162e0c1668ab90e06118414986d999562efa336c64d0ca6186424c82cc86af3064112866d16fe0d5c5058c2111c6308c28d907d021e3dd4556851b0db2304424e4c2391c6143c55c84a1177e043c35f8f751559308631585cd18ca2da455c880e86af306411283570c9a194c85e84610c320b340878497041a3dd44718aad07f130662da8bdd8cda0894715850517cd0e2611284990c5617340ee8c6514162d9455c846107122efc1b48caa8cdb2f743364c1196b60fe25eec2b500223a0c112862b03ba434c205886a8bf317e42c94bbb8c5636bc1ad4baf85b22cc66698c11175d2c7e0c68191163d039610180e48cdb362c07245e995f62eec5c085e91662109c062866c978b16d411c80e48c7326d44c68997137226cc31c8896978303845a3c583047d2bb65a38aed02662ebe7a88b2c87ef118455b83f708560dd25d6c58101c119e602984990cf12e9e5be835889cf13f42734b838a420e046c98b0e96d3143c3268141104f18644134b6589360e046c9846c966730e455cc4fd1571128683d84a08c03148420742258c56089430082cb18ea0b42300c861044914ae67e800d0b8d08963158601044a0d7c2e4852b1cb10b56230884b08c9089630086b90a1a0b545e282cb05a2091c11f8619007a160c2bf801d0092038457e826b20da171c2e5822495fb173413e42d58c02078c0ed81df05aa15261c2838b06d6172c1ff86e304ad0b5616a860103be076c0f186b90a1a2da431580e10d4e) (q (ReplayFast.packedGroup 6 0x2c13086671a2a15bc08f86fd038d027e30c839910e100de168810f013e2fe416582b708da000c0d88037039a2fe416880030362023c25d80aa839b000c1cc834505961864168862b13b6140424b84990cb6172c2308d25018500de5fc82d10c8e00dc287886c806f000c5fc82cb056e0b4423683450c32186c31582bf06ce276c24b84990cb60dd42e585bb08c2030c4c48313006d064e0ba87a682f310c42e341778f6e04bc5f88cc104ba32da0bac3db07fd054e3ba8984812336246d58ce71a0a054c6f2407985e238f402182d08007000c05d835e8007064c768819301223a0c00181750d12004403c8027067207aa0bac839158501e600180911d0601e432282b500221a243158175185a3e3c7948b6b096a0bba0bac09100f219140018011056a18ac741868902ea05dc7948b6b10ba0bba0bbc339012105d603c80910c8a000c0c98e83056a0044344862b02ea3ca45b582ef098617e441c8bb282eb064c04887710a22004415a80790c8a18ac33d80031d062e3c1af869902ea0b52001c00321a6024415a8079032618ac00180d1a026090a001c09100f219140c98771056a004434482d3069a18ac15f867b02ee020c0138085010e02b405b81eb08ce082c0e686471e2e08e40bc80030f660c5c36986d10dea3abc6ef826901a22dcc1d58d9a839b191433d80ad016e119c28880e1051205e632282390cd20bba0bbc09100220ad403c864503261dc4315867b1d061a240bc8b6b1e520bbc83284c31d0205da0bcc091152201e20bbc511039a0fda048c1931da2064c048817915860d7c1ad817715be034a0bccde1032601e40bc8d7f012218ac71083850c7a090c10e847907322ea481b843506be0694006835a82f337840c98091048608740bc835e848726540ee81e516e105e60c9809100f200bc016801d02f239f422487c91edd05e62da8179021a10b4166421d832601e45c781df2126090c016847915ce186410e417b805a19045e64091812239c40c98091077a05ec5a18ac1154505ee0c9835f02ea124a048c19302f60b34084810d00f202447a1851105120d7c5fd86b10856100a144c3b904fd02460c9817b059a040c1658de100f218ac0e6863d185a0d6c7798091095231e4259829d1e19073631581cd0b6905ee30c861b1bc2064c03c862b02f60d7c1ad81a51f163d1c37b800d174a0074686417b82f60ae430c861b1bc2064c03c8b8f0d722f3210ec6b9047e160c5e5417b8572064c291810d0f3e0f0c74a817a839b21345c741bb86f60df44d3419385c601e40c98e83002206ec32282b5106212845e1883e8377064c34480790c8a0ad417181bb05de080c6c541bb80f21a2432282b50c56048c5ef8473107e070c0d182950e05064e171862b039a0d6c1af81ab032601bc37b81ba83270b8c1af81ab0c5607340c9828906b608741de8de100f2406c41f8b6d0c36186415b8e930dee0ff4295428986be131c0e6421d95820732108cc1715d9073617180791c4607341ab883103be31e42da8a0b06be08741de8211070a0a22108c4ff0d6e084439b4357839a0b8c03c8de106b60d7c1de8357059a186c30c82b91d260fd463c81ab1c461bdc006903c87eb01e41cc879886af0b8c1af83bd1bc2073403c82c906ae388c31585b516da11cc27f88350d6e1874262873686af013c1af83bd00f2076c10b864106ad0f1629c8686839b0b8c16881cd10620d7c0508afc851308a466b8135173d084627f883f06d21aea0e6c3f505960adc30c861b05a20b8c03c8e231bc20d6c1af8bbb066e33f477c86d51d260f1441f85b51416084400581cd05110fd617180791bc20b2c30c861b05a20d7c77c8357897a3a4a171c0790c560b8c31e864f17ce3a0c0088984869700a41c5834a85c70b8c03c80111d060d5c251434b81020d2c6c943879cf20eea1abc2e3077e01e21a5c087015a02dc2978408867316bc7ac42e385c60ce41ad85cf069602c41fa43399bc20ce41ab807907360e6423b82d1059a0ae41e287990b6a132c1c3447780f20ce41cd8357097a126c027824f156e12f423b449b80f20e6c24d84cb97f62dea25ec62b093e013c16481db0775127e5a3824689370b2c1e284778b6a0e1a19ccde100f20d5c23b82cd0596013c128833888ef2f2403c43398c82085c19c435785c601e41ab8de1073219bc2f54367873211da1abc2e306ae14842e780790b6a2a5c2f5435785c637841b38bf700f211cc23b83db06e90b8e03c862b17ce3a0c008864505c6193c4c242e380f20b8c2308be70d123a0c00883570936127c251c645094318ac4c2449f856a1914315869908e6041c25487030b6a0b9c7cc84bd04fd0d5e24f8be71d060b8c23085b506ad127e5f3849b856a01e41018f990bd62f7a24acef909a50d5e1fc83570e6d11de2f582b9056e292a217c38507f10ce6288833882f3144482c8178874b0e946aa442d87322a5a171ce7105c5100e77c851109950ff6840836f1a66394c7c543c598160a4a171c07905c614445f383bf856a1aba171c35b06be06bc05680790c562f9c3448e8300220ad432283bf1c760b8c69743bf8c8a0bbc0df84cf042e0b9a1decef9212214e21dccc5707150e1e288827e82f316d41de40f381e605e21abc499070d09fe13f8357078a0ee41df8b9887ef3f5c35f8f4915950f9e4738ac914da) (ReplayFast.packedGroup 6 0x2ebc3d94151945a34940b5817b0b3a0df4244870b0e1a1cbc3ab86490c0e15c20a6c14d02a22aaa0bdcd2509e205aa0bbc7ff085d05ae52e833b067a28aa0a8c37906fa2a7a0a6c37b06fa2a52087c14d0251041e539833d0ef1031e19a832d11a102e60cd81991515029e6cc8db304ba309a002c003000a029c03c8e9f017601ac81a80db0172054461d81df047a08dc06384450709031e3298c3b02f60aa4063816b021e28b469284bf020d043e61d817b021e031c27e8d2482a3001405380bb00f2036c0a880b9814e01e403580b91876077c0538079000601ac05c8c3b046e08f406d90351d3e02ec00286b902ed06b61cf8dd482ef143426a810f987605ec087816b0bb60e2a0b5c5cb1c71043e1548385021e031e0bb81c7076a330c0998d168173029c03c80db000a02ec27f851b1681029e0538003015a06b46c680ab014e00a405b8017004a000c05681ad04c2044c00284ff073a126428d8d8d010e02042498211018e1192053c0a7052a02e416882cd03c61e9c149800f0572087409440e781c20e64094800e8173029c62280510006029c6228293000a18ac0b580e707d215741de81b301ba196c05c86dd07ee17f40928464817318ac266874b017105ae053829304fe038407383bd02d5039e14980e682d7000c36a862b0b0205ac0f189848527029c149829583be1f9c01e804915f90a4e0538003000a0a5414b82d1059a076c0f182b900621ae41de855b0c3618ac30c855f0a1a3a4c149812509aa0aa41a2810f0732030a14bc6b9000a0a542ad862b024a001414a80a70abe0e14001850d068a0aa426a810f097a030a14ac295059a0ae41e242958d72029c18e80a70a1a0a5477c80050c56172c2ac84bd04210a560538ef909aa000c15483450122043e5168d25020f167415540a7814e001428d8b74814f0014053810710260b32083c0a7000a146c001862b020e0a5c24e810f052a0fa45798545057d0b561a28d25053b0a74664813517250afe62a83d0853b04e40a58b28852f186c5cb4295814e039a087c38117e9029e002851b000618ac26a84ff0a0a029c16882cd20fa072c0f182b90f4e0ddc1b481290d0e157c62a82a9068a043c692821f8ff204746078b28821f18bc01d8a490b4618ca053c0050a0a13fc26a8107021e123c24c80a70abe18ac36a8003068a023c154816b03b60b2430e862d04d2030c5168d9d1a4905ae1a28247047e09ac2c180c31312305c57a40a7800a146c2498107014e1e6416481db0006001428284ff011e1264247810f01ee1354315861d0c5a09a41088375087e0f6c154834501221b044c48a2d0c42367410f816a84d30b9c12d8244814f0014165810f056e1e9c00184ff011e126428d8141014e09a414480b104ae0d14048823113110a2623280bd04ae1ffa134c211072e15142b24005800600140568bab00f2363405b81b10a8202440778da510462092130cd8d0d0d087630c88b68327036c03c416b94c6291454c816b14e105de66381331a35027e31d8fbc806f2e9411d8182800b000c0d8800503be1f9c0218037013e039e77c80aa813f1ae42884091812205140998b288123324409a8b3e806f0014849861b056e1f9c0878b0f03be18640218003057206c401b8ab5025202aa021ce9f15f900de00287e70b9a125c5d9400582ee00140f18043028200dc0ed862b03263f2401b8003000a076c0f1804302820b345ef811301ce06c404f809115a5064e1dd850882831e9c0de81928087010c0a08fc8839b33240998d1c8283001402181e3006e076c315850902f607340a041f98c4239220e6c00303c600b40898353047a22fa0bdc14d0a71010e02181778b5e34cc2d585dd1825010e00181b1000a00dc0f180a703b61524230804302c6044c07385110c56027c4c28091175a0a22048c1db0006082c03c823d046e02c481a82570121058e82c85110f0a0b3430c861b0c561a1c03c82370162344c13c909f02ee262a04fc62b013e05063d383ba813f11e40bd404397be053430d86190f4e2f340944037800a010c2e4803700f208f406d8604806f010c2e48141000a076c0f18b0f005a000c0d88037013d05060a085b3092103a62e485670b7d010e00281db03c62c3c3ba80370085027e0948ad2808700b409481db000606c4105834502b6010c03c823d046e02c412b86b901232ae42878d1304f2024451f8a3d0b2e28ea021c02d025206c4343802d025206c431582c90c3a18ec5694037800600140ed81e3161e06c401b82cd00861a1c03c80b30a82027a021c47f161d00de31582c90775001600282d1007a010c00181b1006e023c28480aa806f0014168803d00860b2c30c861b01d214e4801900b0a21001616582d1056e11b430c861b0c5600142e4829707b61344112400585960b4407482b708da056c08786190c3600dc05880b304ae14e42a08193013e043c053825700060d140028e75055206c455c8c0d1a26266431c84391341001612b810f08da15042878499014e118400183450362082c2d8824103f20f3c3538005039a03c40b18d4b1a9e0ea46a441cd994e04cc684400588c20d140d8800502c6071c0e685991199073668785f11a35071e66681331a41058e51689890b32002a002c34501e2071c67f8c251a3e365c6d88d1502c600120e3c2a9068a213c51689890c42))) (q (q (ReplayFast.packedGroup 6 0x1600280410a3e18ac62a800a806f31ac09c8149193d003e3fc87e88017000c02086b9006e00141a2800b21260b34086800f00862e3c04280810b3e0fb403c8d25014e1f6a03cc59f010202141a28079014e1f1203cc62f0b3e36940b58a2d020e0acc4104043801e001400582cd021a040c01b90930596043c0f181db0d72000c315804306e209a425f850d00f1010e007800500160b340868103006e424c16581e303b61ae402182370b1e179c12b850d11b21bec0cc4043801e001400582cd021a040c16581e303b6424c021824504d623641fb4043800a002c166810d0d7200dc286400f800a002c166810d006e424c165810f00060d1435c823d047212fc286827905aa003c4058b8e801f00a40028041001600dc84982cb021e08f435c82cd021a143405581a70c56078c08181db04b620bc7b7828917c9002e04f80410d7200dc002851f0006003c5c7808301021f1c7ee817d0592002c12690d08017167c0408017010a0d1486983ed071a002c0d689890dae157c6f2400f857200dc094809f00821ae4002851f0006010c05184b7097e14340078079817601e2051c043013e010401b800505a2398411b90cf053600a415c81290bca028a021c029057200dc094809f00821ae40028003021a0b240218397097e143412082010ef601e2021c09f219e398414d82c9000a043400e8029057200dc15b80410d7217943bd804280f30d14689834518d607346928a2d0b2e40aa021c1290a1a02ac021807901b609ac46c8198813f00dc00280410b62027c5c78017015a02dc3e38079073a14341c580e107da119204fc5b105720adc30c8037000a027c10f83690b0615f43cf850d1f863dbc2e380c30b9a356c164823d01620a2407340c3856e18647e185c70b9a095c0588079093d027e01b86190082001404f82d1047a2a4c15c8129005217942f380a38ef61a1a04fc2b9000616c430c80050082147c07b810d0186164c11d8f6f070a027c05180d708523cb460f40c38afe00142d88595006e0104001820b057204a408682c901ee147c3158125068a143425f89eb070a028c0a885bd1ad236546ed8dd31992353476a839f029a290412f90df188e292201bc041000a2b8c31580370596076c0f180c301d22e3c0568177028240c20bbc0b5015a0214320859107da08dc0bb40e980520eea061c005006e0b3416581e303b601045718003018602140148087015a02d41c580e90afa4342074ce23047a03dc2e285cb0ffe027a061c62b077500de00280410c8200dc0618b8f01d202b403c82450283161c86840c3800a010401b821d01860074014862b0282172c1ed85590065030e1cc818315c6147c3158385165e028a01bc0c3000a00dc8688b8e806f030c0018041000a2b8c30d8641005200741cc821d006e2a4c1688f6f01ee388c1c2809f0aa6125204fc345013d030e3208041000a15f42bf80e90572186c3208ae30c56030c0c88e9318023a54589840507f60dd20c8c2b90a7103a615b861b0a3e2e3c00b80811b1a3a4c3d740c3870a186c320851f0322196a04fc151018501ae05e834880830014001806b171e02140208d370cb21702035c0e900d601042e4809f0b7e424c1b790ce81d316bc035409f805e3dbc2e480e90b820f7412b80b120ad01ae03580411edd01ae0358005043e0104001809e82c72e2c09a8cc2813f0074016802f013d028e30d837480d70074016802f00820014001806b013f16fc2e386590b9a095c05880a31d2a06d2035c06b008216c44ee406b808200141b5879f013e01ac2c5409f88c21e7c035859304762cd2035c6190c820b2c283809e8083000c002806b043e01042928d37171e0da40de4041800a01ac10f8003008207d45c740418d72097403585870082077c120404184ba001403583690f3e161c1b880030c560904122804108fe02ec0b182c90b0909762be806a843f021c1b78b8e8423199c1c78c2f0e5e12020dec5cb0a4a3f9c35a8b8f032706f40ba406b800a2b5c0358005032608441c2810d18d108463cf88be832716c4035409f88c20c8413f406b8bba01ac0ef809f000a010c404838517d501ae0018005013e0d14035821110120e141fb819303310846404862b0bf641641c280e104fe01e416882cb016202cc081861b0c32427c29c825c80d701ac002809f101211841c2819880d7001404f8809042211845f2823d00f20b4416580ad016201ac081861b056e2e3c12b88d906e907d60428d370cb2171204fc09f042216aa04fc003068a0014288809f0a1e11840868ae70a461d242f586db09a6149c0fa8e61046e087c5168d25180a16744088b3683eb13541a28e670472087c0fa8d2484231ae41088005010e2e3c2de8be906d6077c3cf851100862faa108c005010e2e3c1b5879f086a000c1a285bd042204ac2848260842318ac0028087171e08443208f9084ff038411e8198842300140438b8f0c3208444ed812b0b7a0dac3cf843500060d14130c39504bb097423084630bf6036c1fb425d800603840cc8e9f017608ec11e8d1304f230344c54211800a021c5c7836b0f3e084428441ad868a002c4c48de3035a3772108c619000a021c5c7836b0f3e0dcc01686b91795071e55390c283670cbc44b419983663ed40cc8df3074e37b20d9c9ed074637bc1d48de883330ecc1d08dfa82f7) (ReplayFast.packedGroup 6 0xc3417183b083f31d8c7e081f8801b02e40a6835f0a4a40a40d2800d06b502660858098836f10240b98f5e82db06942e9809d04fa39f412980bf07b21ad401987c11ede217a066c4a9005f00bc70f40078dca3e8c0b68b150e3e06dc43487ed084e097a000c16d10d21c7c58a81b70a5a14d40668287054e3a8c3618001000e1bd43b083d715c9098618389f4829b1674130814d2076098617c80b904c20dca17bc881065224b2134c4f110cd09860028647063e214c00286211d761d3c13082f70aee09a2130c62f04c23a2a18fc2f9062337841ad884b001b1bdc006879319ed0bf62288aae84c3098418f42f98692001417c800305f90be62ce8647069200140b381cb07660be41888ecc85fb0ed417e8bd0876b3ff451843b380060d26186834907630c0c4e043658b5e01ba1a4c62f02ce072c0fac37b09fa00ea0b3c34903ea30ac0b3868906c90eb64f2833311910d960fa87cb06920d921d4c313062a24da1b2c1f50c8e0d944f0425b93e2096c4f943a78d523aea1d1c30d13d10d9627e843886931a240b3c1f502ce07d4323823b800a3eba0fac31503e90896450832913a507d60fa822504760cec34488770652240219ec9f50616252a112c23b044a07d4344833d095e13dc1ea433d862a0c3448641f5847607d41b7431f937a0ca444c4273861a3fa211dc273095e08ec002902284e708ec002824d86422b1a11dc30d049a0e5411d84fb000a089450e860f000a187c3b286ff04e60b5e0448afc849b0c341ca82250476001412684fb000a089430f87650dfe082c1a689f5063e260450e808b04e727d41bd827285ab05240a1816e84772764817823b06660c9445e822504160d34817823b06660c7c75d87570e4e1d54378874f0dca0b8a11dcebb0e9e001430f833d05ae3aec3ab87270e9a38443aa86710e9e1b94317902f000a082c112834d0c3e08ec12c82d515fa183c1a4808910d205b438f844f0bae176457283f1019a14b4153836507ae1bd4361423b9d761d5c39387550de21d3c372800504160b8c11d42d7844a0b5c817800505250e562e48724865f19c437e837b0b9a0aa215fc005095e0afa16bc65f065e170a16ac0050cd50afe317825d8c3e19243a782691f460cf212dc37d057d089618682d50d1208941ca825d00be0b9412d425d861a017c257825b06e2187c18a839711d221dc5a58eba84b741d418a84f512220b5c482422585aa0dd418682d50d120a4c16a8689095e089430f876507aa1a542748149028627cc4518fa112f9089616a84af0d120dc41128893061a2e1c501422585aa1a241b883950746225412d825d05ae08921d1c0c705a90e8614980c6872f0c542748908844b0c34112439585aa0e34257868905262b1a1c6cda900730d7c1ad81ab068602fc22c80391f590dd61ba8203047d0dd636f8afc86e313fc5a442d580060dc416a8adb16750dc61b8837380060dba1b8c37306e20014172837486e70dc41728005071a0f521b8c3710b9a0e521b8c0050c5e0dcc1b8432186421f321cac35b109609dc37b8792871b187c1818149061a050c44c89730d2e27021bac303061a2d421b9c303061a13d44e14371a0460f5412d8303061a0acc4e042d586e2276416a43718b8601bc1af80a105a216bc1b742d583ea0b541b7c31515fd0b56002902309fa001475d874f05aa0dae314851b18a90b5616a83d480b3264c02c4367800a2fb2032c47500c90d7654985b486af13741f24021804216fa1a9c62714bd055e31a8156847708ec18f43498e9e1d54211833c86030c044fc433d913e42344e8433b86660c9443d432f86be0d6c72b80d50f250c86199832511850b9631482e4863b21ac2df83dd017d0c1e3098a00860328741ae8a0485cf0de45b742e58b9a3192171c4f71f76112c1bd852d0a620fac37383c685ab15dc12d42bf89e219ca155c645024611ec80142a997de40042ea84aa853729f41838fe0852f191c7b440e59fc20c2c07242958a4600640858da28527222456a83330f710a261dd80310c360e64269427f89ea41d213cc979064e274202cc059130109ce22683f084d3228484689d284c30ccc19288ac84bf0a1c06681891d45097627a825b84b60ccc198888e84b725ec19a88a0844b089444f424d89ee08ec4488331114908ee19a83331301089619a833312f1087e7c58358843b1b9439641f5800605320f1c5c90449077e2718df88347040c15a862b03ba018c0d188c50d69076e1028f0e839b021469b865917a506f62928124836b17341c341b3a0ca0bba0d6c0850dd5069e002862b04e506665e784c882ef03944b084e312d505ae82881678626420a0a0c141062a248a0a0c301028105462288ff4829b0c540028b2082830c0c4914035806a0b2c0ee8b0e82330c5480f40e589f613a44ad4005800a0ad410180e50c820bac0018bab1521043e2cc8bda81cb039400241078a0a3a02074cdb901cf0eb436340db89f22f5a03cc38508c24164288807881af113454d400982ce42bc00440c789fa12bc1ea40c3897e143417240bb846e0ec205cc5cb0d3d02ae06389a5018e06ca053c0b911a1028e28d81190dd2110204fc32d0e31014624c805080f31a940a68dee80a331140284043808604f40998c368087313c0978c9080830a742af80908017002c19f833d14b5002e514833b1461)) (q (ReplayFast.packedGroup 6 0x9f404980970972094c417831c808b11cc31486431f0a12e406681ed00a642d201bc00700b60392003c0150136016c037834d04b212bc1058203006e01142e98006808b00dc5ff8f59008a09640ce803b0406082c1a684af0c8e0b4c26c850b15d637346c482831dca3b8c36282a70e02031469485df186100de5ff8f59006e02b417840378a462ffc7ac8045040612bc323903100760e4c28788a701da00da04dc015095e026c72a817520ea09fc433417580b62ffc7ac80450076080c04d8643095e191c1a584d906e6095204dc5cd00b600540fe8af9049e05d40b3827d013611cc314905504e21f720bac4730c52190c257802f0e7605d426a84b903da20b40c283df06b6421c2df424f80b600540fe80e5895e039432387d90a7e143c70241fd9eb20766720835e833b02145e941758c52305423980530e1d02761be8956802b005432384c10d7a016c101803b03c2090201dc2030bb609043d1809d0dc1005632386bd00b612bc10184fd002a2194286837d1bea09040f0824f1fe5005602d84fd0c8e1af4101819d0982146c12081cb04da07644f085d30c5e00ec1bb81750029076602d86470d7a080c12081cb09fa18bc2f6419d8c8e1af402d84af0c4207f414d8643040630cc44e850f06a6114470184611c420672069c0970529016e02d862b03b2034c2e8903900b63a0c05180d303b217448534261856a00945d58fce81d7190c15a862b11c22f7c0758f9905da15fc2c190ba84bf173446285be80b7016c32386bd03b20e34069425d8c5e0c3412e41d984be076415a82cb03ba3a0c027862b01a617441c3425f83b2000c323805b01a607646d4825f09b20ad416581cb1d0618bc32180a3034617b41d4425f83b208e615a82cb1d06013c0ee8b0f0ee218ac20541d981a6016c25786471b521af41af835b0686065419b862f0472097c83a827f05663aec74b87570baa1c9c7d6843f08ae076212fc337095e11cc12f8fad01ba107c0d7425f8baa15f47758f9d1d2d08e632386bd06b60cdc07282238fb21daa0ecc4ed0679034e02d86470b69018613f8ebb0e9e1c1c39590750c5e0acc0308e8b0582235a051c2b50c56190c82388e080c341d419e8f730ae6182c24282c311ad0176013801703d9016e2d7805b00ba12bc101806110960d6c19b83430146174c28e90a701a602fc22e853b0736158478684d52145028e1ad83431da2212c002837106ea0e1408a81cb1f1a028c04380b70efe11941c4862f10821dbc42340a3840602fc1cd882f1e19018602d805d000a12bc44e8061014609a443240a38c8e130427f85a500ca1e8c2f5409d82463e62030c0050c8e130425789e100c2059c111886509fe20fc23985a5014617341b08f870f7a306c371853b0f150186002864713c20dec22681cb03b207842bc872f0e561d5439f85f30baa3aec11184d510ca2d242e685170b7d016e2d78061069a0174002820b04b212bc32382030472001c2e9825f0cea016c09186e108f20e647558eeb1e19016e0ec82030c8a3e6430a809c800f191c288905908c20c34180862f1d7609843a787550e9a1d5c22886711c221c9c2348dc91b06001c2f985d70aa214d4143805b0fd63aca138c1110bc108e612d90d30471096e10182708473017403084730c8e0874314808d06b508760ec8629040619147cc809d857a0784370828907323bac1ae4061800a018414b81fd10ca16bc00284af113a3ae43eb40618172001432381fd13c216bc00284af00ba129c030889c81333a441e6406186f6109422584f70c5e3aec29685ef0e9e1b9c10e405d84720184768806100ba08e404c845b0132001402e8239113a00144328171039618bc3b740998b5e001432384fd095e08e4030805d0ba63aec3aa86710982027444e864304063f0c2ea85e70bca17cc3bd843f060e0262030c23900ba02742e980050c8e143c030827d1cfa07640f0808504e605b2030c23900ba174c00281fd07de21942d78005113a190c101871d0baa3f0a02ec23900ba3b44002864713c216bc00284fd113a190c101862f00c217542e68fc280bb0014257805d0b5e13f418683011d76096c197875480bb08e4323850f09fa12bc10183e31a5a0ebc02e83771d761d3c3958579039609c62e68674847312bc32382710472190c101834906960dce2e98647097e421c7e1434b8406190c3309045024d0d2617282bf8a42174c101867506ca143c6c980650c86041410181e10eea1e8c21d823d9a5a3e6211cc2710c8e0b4c0b38239047a190c15f84bf04aa212c18fc5cd21a620bc7e1425582ce072c2578254857f00141a6820b04b20b9432384fd0a1e1f6429f8d871b962ef414180c91cb60a9a12ac2550ee509c6002826d89fa12bc3e583d4833b001432384fd0d0612bc0fe8451033a235423485310759097e00b834a81a7021400b80290102021c0698dc282eb14840ba838107b609c42074255800a12bc12a82bf0fa20b0c12f42558c1e136c270861083fb0c4c1d1410580560aec0fe8f0e81330194002868d196a026408287ab0dc2095413643078a4a1044142873885f3172c34e401583b2078400a86e085c7000c006c59d001905b604e85cb04fa14940b68ac484e701943d5425f8c5e3aec7458d810e9e0b043058c8c801b0534768800d09fa09cc75d874f0eaa1d5c37286f10e4e) (ReplayFast.packedGroup 6 0x1435c8013000e00c45128a1f002a033406484f908a218a40ab8a1108e6096c04681e1043a00ea018c6b900260c9400a800714de0d6c19b82030c8629ac2e680e50cea13e42288d2f03c2055c16f87a314d208742ed401580261ae40028007018d004e03281f500ca005476886b9002a0014003801300620b943504031800e019435c801306b60d7c0ca8337000a188401888ab13be07fc50c403180f6072c018862104f501ee2e6862115fa09dc044824900f62ddc463407b8c42114a01fc5cd007e0ac40e5827d04ee0224124816f0d22111a01fc6c90d9a3b8434a844702de0924044813a80271ae40038065002a0d34002820b0c420b4c03d80f70d42300c31487630c86080c37c810510b2186c0fd837711a609042ca814310360b1401f856b0ada2014400831711561b4c07c801280f71ae40ad8007000a18843b186cb00f613cc085415b8d72001c00a80050c42016c3b186cb02b622ac4ef8a11096228620adc2030c52016c3218859055e188416381d3136a225c4cb84b11365050e32182031a5e186c314856900b60414002857906ee07ec09b84a90faa08fa04ac13d02862c1a03dca0714ca20544d64015872a005400386b900f2019403d8015037a1ae4002816d0a4a172c0c9851102b60aac74a8095105e00bc3c983d90b7d056e10186450cc20bac0ae87a31d96086411f407b802a001408a81bd000e1ae4350807b20b214440498461190d01ee00286a1022a01ec82c851118b207b4085c37d071d01ee2e580050d42045472b820320b214445fd8add190e415403d867507261b8458c83990756320203dcadd20aa056c625807b0406319c72b8bfb190e0654002820b0c421d8c365810b1cfe063420c82d3035e31c40608f5683db2aa40cd88da837b005400382250a7e155c26c850b15662ba40de81ec844b155c28584d9000a0454350853f156632220fecc63027e2d720fccc17003e2bd44d789a8830b11840c280f0802b1ae400a41f586b6080c2d783391d3240c200ac0b90029042e50f89b903a622ea00ac10b00ca001c0fa862903da11cc10180150bd60234230809306be06bc06c823f198a04720fac35b00c907b600a819c82170be4032800706b618a42918c55009b18a432182030ad234bc74a861b05760b7c230819d009a0a242a084331dd610dc21e404d8a46042c02690b4833b14fc559846101262ae42878e00830f41347f6405b800a016a0c2c11d08a2303c2268af5135102ce2e580b307b2115420341478a7e2acc702412d8c7e189c30d8858823713cc04cc4510131019684e806481bf137c7434065800e00140328185000e00141be8a8509e63e92032c1870a3618a462a8007000a222c06f81870b4a11cc27f86290c42080c3ee806507323c342cc89e10baa051a06fc007000a067431a82030c86188454287630a6e11c4773871501be0cdc2ea812d0236164a0d5c69b14c1067650883051505062603287ab0706042c2524187802a0014003888b030e001410580070c4211440c48f9b13dd062627c84510b3218841828837107629843018dad188e2c1c39188e5050e067c0cb813d00de3a8a0c3c68f151506168088a7a82eb18847258763058a1be4384848682cf113414041498fa20892076c8b513be0ccc46340e5800a001c35c80c701920d94066c005018e096410580cd064a201450f8057144903365378a6b1052015a064ca07064a299202bc37d00ad031e0638987064e277a063c331064a265a062c4510a963fe42f940158c86080c00a40c38c6a14c43a188dc813718841c782c50421015e2cc84511e0a3ae438e84eb0dda1c8c39f88e5079a15442fb805701920d540c48df0812f35446a983ab16ad024e54e8be3159d00c65478060800f001c0188017004e025c0f58689012600c204bc031000a024e00387c3018d00c60188003012e026c04980311da218841868149028613d445089ff03fe274a04dc0310126001c314809709aa3b4404d81e902ce019406184730b4a1f72061c30d072d026e0498031012e3b44310805b061a05240a184e9114628240ff89d4812f024c0188007095e3b4404b40938062000c049409785260f52049c4fd0062001c25780931d761d5c393830d130225fc7448c2881270c342578ebb0eae1c9c3a68e110e9e00c41a6800705a60f543b6805913ae1f7c3f0866318522394296819f030e1dac148834080df074c030c62103f100c600384af006200140308313062a21f40378b87127101be01882b50c563b1c00383130062001418a806110fa18bc25784e5127501860188005095e1dc474180f706260c5449c893d09ea0e9a02dc6450b4a300c08882bd02463a9a018c4fd000e12bc75d80310e9d01163958707090612243058574806f15dc4cd40318bc6425a017c82f19ed00562d78c32800f001c001802f010a00542e98bd2805f00bc003868903ba3a0c02782b50c56016c25783671006191c061402f8472001a00ac0070d12001431781cb03ea0ea2003c015000e3b4401784af006201142e98036808b00bc018805b002a001c257835f06b62be40d58343017e00dc0e2882c806f41d427a825c80630b94003402f802a0d7c02d8f5907262ffa003c4af0136001c57c803700c205c473e8f85005e0704680803104a6014c1bf40378b9a026c314800715f200dc239804504ee)))) (q (q (ReplayFast.packedGroup 6 0xdf40348bdb0cd615dc37683cd05ce10fc4fc8033079e1c1450b408d9e2e165474084d5011a1144533814900d2030c1bd87f313e1030e1e686ed0de617343f986e50e8e0aa44f8409d86fa3ae437682330799026e04d890d12a624bc07f837d064a0e3a04dc2590136241c48880578f2a015c087409b8186255c04e89330135030e12c808d064a24ac3cd8056812b025400a8627056a00d423a863f0c3902567ca8094815f0c3c4f240958c7e1fdc00a80550026033434580950c9e004c34580cd015e0c3c184845113ca273c0ab831b0e36279a057c0130d1603343108309061e27942289078812b18fc3fb80130c42193c04a89031212240419180c2812b02541958928812b1d94393830512761144747405580263c5c740859509aa025402a80af01930c2450e40af80aa004c78b85951d02135432780950c420c2450780af01f219aa02ac0131e2e165474084d5012a0154085811b1c960c241bd80c8821718840e882210216046e07c860e8217311c22680c9a17a27d202ac63f0c9e004c78b85951d02135404a83090c4e114485e820d01921184245853f1fca085430e80551b0903267f28be0812b193c310809512d2257c49980ae812b0254064890d125e0c94725837b217a252a064c64f0c4203244848901015e0ca443b80f98a460832064c5cd011a1a7419d40af8a6218d446e8cad1db1025604a890d125e05a437e86710b9a42f44a5837b05510256327808d05822424480890b08a2055c18d871a811b3a245ec4037856a1a24741810902063ca478740159f2a023404a8015002603240578037061e18fc4cf8a8914ea3fdc2cd806909e60df42bc87310e661bcc35683c9046a0e440f98ef70eb900de187803714f2168427c837d0af21cc47c48e82806f0ad431f859b09f211440348037054217dc39f87410e7a1cac35586ef1c2215cc11a83cb0c0e07cc1c882eb16ce164a01bc99b006e0df480440af8192025400a8013015e25a44a988f7127e166427980f8815f03d431084f9015e23ec04e8957065a0842057c4f90342166422880af08a23d6c47840f9865a2f6a07ac93912860df475c859901e31bb4391811a8193004c00a8095011a03243b8863f01e20c3c15a899f1512232c7fb859900d2188407a83d281e3004c064830f0ee20ad431f862109f201a407880f90e52233c0cd88dd0c9e2a0207cc5a108a20a842fb874101eb1aac11a81f31a5d03c631089a3111a036c4c740c98ee2084c43e81b10c4203d40648969110623dc2cc82a31a0e3bbc59e8c47076e392a064c7710c9e21f427c8213212e1c8c064854d08a203c207ac213127e250c27c8b06811b18fc727808c81cb0c3c1848976811b004c00a809501ca023418780f4811b03344ba80f9011a04161828734811b1884182808d120d03e6481834f1271039600a80950c9e039418780e5002603d634580cd03d21144345830900d225dc1508d411e7e2d4a072c013019a25d427c80130d160334072909717450396310893b08a20b6c49e40cd819a0c3c18489e8819b2434182893e819315444d5854a812b3e540e580150d12004c11581650d160c140d0830f11d2166427c88b0811b0df4108401580060052044c165039e088411381d112fe14b45c2407b827e04bc59140659a8a08b45ae4051804215fc2c190bb00a21dd202ccc5d045a2c2a02ac2dd06b50146247848d00a900567388014807734f41168b54805b08841138b0c802b004c74084d51e2e165400a85a905261fcc016864f113615dc3918e8900b2416c1848278805b0d7c00980150b520a4c0f48f7100f600860168050802b18fc00a808900420d7c1ad81a5068620bc80a80be80433c5c2c1857f00420f3c31f906d04d6081c044864f0c4e3a0400a87f308c2004c0f484d50b2a0d7c1ad81a51ee200ec85d813108d603d4032808d0cae0474725822906320c245e3408d870a08c40dd809680cb05640ca81e902ca023432b8065023a14b40e4408d83aa0e1411881bb01d2305c5d0822117322e7458f841a8113189c00a863f011204b40c38f8b06863efc41780bf02f2164a044c01500f71fcc78b85830afe18fc31380231d021424230801306be0d6c7b890bb091e12341b1406582ca04740eb81c880a32d8c3c08b4e805b0884107822716c100ae3108165003e00ac0e781d112f100ae46e8948802b3a0431f8627002a00ac15d8205036500ae00a86271d02004c78b863f06b633f4015802d0bca15f401d83af0a82307201dc4b5011900b62c98cf90b8d00ae78b863f0c4e00aa00ac6271d02005431f802d0576076a016ce810a12189c00981e909aa3c5c31f835b068633f4011853f00562ac41af90bd17f606547b88769007615f403d813700a20f7c0fc8065005901ee29f81e9030a07f4032c6211cfe059201dcfc30ac6164c32c8031826e12da016cb5d026a329a015c57f0b0633dc2e390bb1562420200ac02b003200b482a886b0a11004e00380050026005c01286b9100e130400a8d3b0f1e044407d90d30102005c042802721561f6c0f7875b18b5005600380130d7220ac43190d3000a201c8558015219a21ca00ac3250b3e188404a8060802700140038013002a3e5c0188f97000a0d940634015802600140038015213a00c60d58323064a27ba00ac013000a001c00a86b91da203b200ac35b066e) (q (ReplayFast.packedGroup 6 0x541b5895901fe23f4063806e80570c2400980150d7a0d7c0ca802b000e25ac4ac84ef12ca1c846df402b8026005435e8025000e00ac0c783090c5223f402b81d30c4203ec19886550d9e0ac449a402b8026005435e8025000e00ac1af835b0612107c49a8325066e065444380fb007d00ae0128013002a001c184862911fa00ac02bc887008b148c62a402b81f600a6198806e804b004c00a86bd000e00a40128caf00563b440228a07022a1a842da84f31915011601582e5005600940148007002a28940098913130e0a840e786bd018e3b444558caf0c4209bc4fd82a1039e146c3108c471c9610fc1bb80b30ac220fc2a2402b800e00540128a250026244c65780450056281c2778a668057001c00a80250026244c0228caf005200ac110822d0b6a13e46ac8eef177d015629683f28057001c00a80250026244c0228a25005632bc2da84f900ae41dc5f0402b800e00540128a250026244c0228caf130e073c1508055140e13bc063802a80ab18a40038015004a28940098913130e0a840e78caf00520174291805508e612e424e818906ee024c1404055804a001c00a80131226261c65781cf03d200a402a405d9226261c022862111560cd40a840258612009202ac5b515723562012c013002a1af4003862100aa00947688887066601744ac837d141605d202eced100ba2d141b8405d910e258449a84b112c9009600a8013000e25ac4b8818b0049015600a8013000e00a435e81e911fa074c198805512b203fc1a7896b1da204541e08c6080ab004c003801500521af402a8ed100ba300c2d280730222282c2da812305b1017647e81e91416074c2da84e71ab1015600a8013000e23f40e981e9005200540098a0b0b6a062c6ac40298026005435e80070052017402a859b00f601b450385b506fa01a476881150d4231f47808b1c80f70174003801500aa004c01485b500da0b942cd81e9130e073c1508d4680db0c2402ec4d500260054003891300ba256407f8a0b06fa25943c38fa50e160b047bc405d802a004c01486290a36282c5708013002a1af40038ed1018e244c47e888701f601ba014c01500521442015ca070c42084484b8267136e1cfc03e402989aa004c00a8007141616d42878029008a01540158057802a001c184845108e618a43108a190a5a031474285d503061f7406980ec80ab0c24512402b800e004c00a85b5141600a401580458612287a015c1e9061228944c3806908a2073c5af8f3f1aad00a600a801309aa001c489897112d600964b284510c4214b474283251269005600a80b5004a18fc0098029056a000c0158e23024e00ee1a382ec805700ac0128017004e1a240f58e830226000c0e6402b8c9e000c31f8260805300540098017005218fc022802b1cea14141c5805500ae0df402e80ad002e01b40d680e51b8a00ea02bc02b01760112015c01521a60054015801700ae02b405b8f1700263a040128117008a017403686270042160c2a0808905c20164832807a80af3a04015850880ab0c243f8402b8c9e004c00a802b0146011405b863f0a7a393c02e8087010202140d6868b01ca37145f982a11812144c6a2402b9e2e16b43278015016e00a4740839d015a02d476e8b3909aa0114009805d002e01b40438081010a020c23380570a4605f40bf8195050a123c0db80550f8607e4015806480af02dc05680b51dba009400b8111035e1a1a022c015015a004c00b806d016e0204014802501061e5c18287a11d02011471181271a7614143d48777022a1dfc1ce838b0f4a0db41be85550cc9011600a80130f2e1e741928e8109aa167c31087b100ae1e9407f837d008a1a1437687231b8a02643c88da90f75015e3d88e8109aa02b400b806d016e02d459c864f0f5a1ea476e852901de065446e4015802a004c02b80af0192005402b80af011a18fc73a864d0b2a13540618ebf0f962f6a061c01500ae02ee057863f1cea08342ad835e811b005431f8e750a0a388c310808d1da2030a057c63f1cea004c2828e23015e0ad405d40af8c7e19342ca8e750a0a13547118013019a3b4407280a3039e023423787fd06fa02bc70b8b1080fb092403e85f4811b0c2404640cd8c7e39d432685950a0a135471182930c422f6c061c0c3061227fa061c3091142274c25889fc80af00540098057018603267418ebf0c7e39d428280eb0c99030e31f8e75056a141471180bb806e2db202bc01500ae3afc00a863f0c9a165473a850509aa388c0098621017618845ed833b05ee242443b84b11201015e31f864d0b2a39d428284d50026030c768805712ea2f6a061c0130c7e39d432685950a0a13547118b950c422f6c05dc95110fe253c258892a8147028c184830f13cd028e49e83051215015e02b8906813731b41a884d6812b114472f815680671a2415a81b117be02ec17740159f2a0054019809501363a0c34481e503ba085c28a409b86ce1a2474182b50c7e189c28480a3034608bc12184610d32038202bc305127100ce31f8e4f012a005412c80130066033434580570b42026c184873481370c24533808d861e278a02bc68b019a03d4082830500ae241a019c095002a004c78b8e810b2a135404d803301920c24500837d0aee01a4376810f079a183c22687f313e900ce0098e8109aa026c1848e8109aa3c5c2ca808d140a) (ReplayFast.packedGroup 6 0x13600383211d021e0c02e84d50802011650a830912c500ce0198001007f001c327803780be0112019c001000e00cc42b8059083a1f4a019c033000e2af40038acd0a62239c511833315a23aa406f403592ba0c2450640338002001c3408001000e3a0426a8321002e00d41848a21012a2832000c0011f2e008c00383650cf900960268c28800300040198ed1004a388c0284033806612bc003824c80670094000805b1c4603b43f7800700ae288a000c037000e20f40038065004612bc10582590c8e00cc01f862f0cfa0d3427e8c0700da0ab43a787550eae057c37286710e4e0002036c32111a9019601180070c8e19f403280b902d901960038647006618bc27e84511cd6301c29687570e4e15440cd88de806f00dc84e8051800e19f2026ce770f0d00de01b86b900f2001c01b86b915a22b3454f844f14463aa4028800714da0c940038ad1159a13e45838195009a0d62028cea91446239c19987650e4e066c2a78ac8806f001c01186b9159a288c05c8aab006e05c40e5834f064a29b201bc0b9000e2b34473819b21860f9a012c0251f2e001c33e802506ca008a012c007004a427433e4025804a008c425864304060c7a019ca1b061a2b32012c007213a2ae4012834b066e00cc257822280672b3455e809302ad0096003909d004619f428780250a4a39f40b881c1031205b2012c025000e00cc01b88cd09c6001c01b8635006614c46158c73213a2112012c025000e0144257824c80a31ae40ce4025804a008c12c855709b20454285834d0416001c169878318e2080c63382831dca3b8c36282a70e02030479a402580461ae415f4023804a001c615802500463b441d0402580a2008c00380251c460112012c0510072001c02280231da2008c003810700ba260c0f48783022a01941af8f71004901964ae8357110901764aa8309140501460038051213a01745114051800e008c0288e2314463aa40638ed100af388c00388e700b62aac08087650e1a13cc3c38ac880a3014435c80c680a3001c02886b91445014600380510d722af43be8aaa80a3008c76881071d52001c08388e7157a29b42588ac8808b015c4b74023808a014401140458046011401184f700c900fe01f89f680cb001c2578ebb0eae1c9c1af830d032a30a450a405992da0c2c51040238046001c5668023000e016451140638e221e1a02cc059004601760038ec280b3008c00389bb15920cc427c852d0c4a105202bc30914450146003867e808b001c615403f861a2a7a01cc0070d01008e0038023213a1a0201bca0d060a29fa019ca1b060a2a1a011c35f1ce2001c01180131d02260c35c801709aa0654019875f061211445104033960e25b2011c6b90066008c7748dd71ee20602011ce810a02189c31f8033004639c478b87f308c2001c35c8017130600d40f4835f00420d6c0d282050b0601440b98d7b06c500d6487896d12ba189422882db12c500ce35c8bd5000e3a0426a8e710a021ae43e78ab10a86005c01981e9004d00ce487893112da22143128bd6805700ac3d9402d8c4a243a015c20f04362d5a013c065044e08845c24025805a016200bca1b0612259a009c6230c4a280a008c7bd0819001e0098025000e009c00b868921a607aa003c025056a18ac009800700221a247418109005607740da402b9d06042408186890c860ad431588e303d63ca47cc82eb0006190c25484c305e60a32008c007004a00441df868903ca128c74140118072001e3218007004a0ad4315801310b2081c10280111d0600dc031825f0bca1e2a008c025056a190c3158859040a18ac15a861d0022054c741401582662c9a003c025056a001c01980350ba21a240f2862b03ba0e1a003c015000e009401a8e830d12077401f850b056a08f411b84d9002600ac07b80450a7e2acc0348bbc807f1dc401f40358066009400980350d123a0c084866c806b00ac01a8039804a0ad400985eb16d900d60128013007200d2022c96b128a256404d8960806b005400980070c4202ac01a80ab042618844b5817711ba258201ac30f15162a0c05384e311b900ce0158025056a0054009803500661a24741804f008a0ad431580d0808b3ca432282eb05e640f2019c0150026282c01a8645004a00ac0098e83077e00ca01ac0150026282c01a403f856a18ac205846c806b009415a80150026001c01a87711d06142c26c8039048608f40a3857f04bd00e63218036806b009401c8e8300560ad40098035047900ce0758032806b190c74182b50c5600fc2058035006500fe34481dd1d0603ac2bf825f08d900e601c8643002606e401282b51e1e3ca40278e83004900e634480248057000c012c0150026001c01287bf0612201a012c0150026001c01589130b4200fc00980150d7a009401c802b004a011400a8007140e004c489864303c60e44279837d00d215dc37683c8808b00fc28d862918aa009201fc007002a004c01589130b42005400986bd004a00fc1af835b068601140d280bf0ba221542d54045835e03742ee8fac807f00540158007143e00fc50384ef018e2f6a01fc02b004a18a40228015000e22ac7c086290026287c35e90970e46077c09086431a6611cc10f8b7d213d00ae0128013002a1af4015818f0b2a190c699826b186500ae01580250026005435e80390056009418480070026))) (q (q (ReplayFast.packedGroup 6 0x1884016405b810a016c02a401380260a8408f898a8147118408e409f811201fe17f830f147901b6036821504362c9a036cb25045a32a2035c21508850056715854700da01ac00a8e2300fe04fc09a8c6f1a5a32fa03fce230abe00040a2813f026a31340478c8e802b01ac711800517022d4c2af8b3d000206e4094801480d7388c001800501ce15f4000807f16a62e242c188e30ac619dc0358b850cba2de203fc3b7019634f42be8dbd0d4e36dc210807f0002000c002858311c606e46ae85630cee04a4147821b00d636ec65d876721c1026e2cc837b02cd026617d8936810b000404240938002413a042c647010900e60008038811b00047ed408b89f20b9a033c067182d0226044894305f6022a044c08901170004492408985ea000c48840878112287c35c8001010d02263238a1b00020b8c0f84087921a0bfc4e34035806a00ba01fcfdb209e00fc17f89be806f00dc4c6408585c600ea040c647009901563238055007501f658d84ad160900fe187904e806f00dc52b402f807600bc01f404d807600fe001804c805f00145118001000a273401f89df018e0cfc310863700fa000400289cd13be00bc310803b176201ec0a78a18805f0014000803f0ea2031c1ca8a251d3a02042ea86f70c42201c01d8793005e171c04283cf06f63a940548a1f01073b4403d4081800a277c000803f139a031c31b833f0c42368203eca1f1e62286201fc03b00fa02041af8ed100020c442e6803e810300ec1ad800115bd01f600289df000a287c01d8001139a18dc19f8365144a13e42288417143101be02c80471ad60bd418182ff143e00144b5406d800a016402382fb05fe000c49f4059808e000402c806d1ad6294a036c001061a046400289c680cb0004519830f123501666b5800100760164171805b00a9016601d800300b20d7c01d40598002295c4e68621032a28bc3018723000213e46148a5080ab00041719022808f01bc0368651000201f440f806d0ca201bc03e803b1096019400080830eb238f460180470d420164040808715b20df402a408180da1944037807d0076212c3ac8c0300ca3a7c04082f100f60004042808b15fa1d42041c06d0ca201bc03e803b009a212c03280010112020c1af8245048e06fc10081e10c8202fc29d839b106a06641c28630811301b4328806f00760134425800101120d7c0e28e19048a080405f845d0a760e6c41a8e9307f23cac29c408990960d6c1228247053206fc05f845d11a60e6c1fc40878a3a0492041c0010ea201ec0528085011602040418c030272052c77c8aee810b00047d989fa810700040408c0309fe3be4581813517e1020635088a8809b00041b7908500020dbc026406f80da1944001803a80db01b4001807d00ca35ac036800100de0bd417f8a111226047c040898706be0d940958a2505ca281c350811509ba30d461f8c410be2157c61e408180de01f46b582f51422019403d8081140e0a2c50885371431020605c8d6b00fa01bc17a806500f627ec0458a231d520cd4508880d0eca1c4c34a82d50a322862037c07d00ca35ac03d8001139a03ec18489270102295c00089cd05ca1d44037839514b101be199859900dd0206000807d1ad62734032807b0666293c3be8a4c80fb01f4181830d00ca00040a689c880fb000c036407b80f60bd418182ff11560014443407b800222e418683151132001443c4079800223ac184897280eb03f407d89c280db35ac01d40659ad63b4401d405594ae0bd4511403b80aa00ea02dc00500b5017e715804a80bb1b5405087451dad016e000814080b3281c00082f51499015e6938b9a80ab0014025401b80364292006ca59001a2952028c53700a1013649382f51225012e000816a803300040ca80191dd2010a00cc073003214e2022cd6504362e2a01dc0011f5d00e611d9050806f074c0e789cd000a249a01ac0011fa100ce025815503d5004e009899d1501008e47582fb11dd005e0028ee91bae01d416780d901e5004e152829e800f245c08f893a8003000400380131066005c00187fa802f0c34184886f0d721ed2009c305061e1fec00287b4800300d400082b50c5600cc011804f002607741dd4013800e00040028013006a0ad401185eb14ee188c019804f002e3e54322862b034e3ca47cc906510ba130c2ca8f0d1dd2175401b84f3160100de4a088f9013e25b201ac6430002004c74182b5047a081c696803a80671a2400040239d06000200bc85b12de0c3c5464013800600060098001000e005c7118036802f000400380370c86004c0008e75000e041c01a84d500723b4402e878306421e22009c001000e1a0402680330002008c0038037000e005c740864f00ba1354738805500ae035c02c80130a5a0112009c0130a963914391870706b60d7c19b819518e6182424184850586284a02cc94d061227da02bc52507c101360008007009a1a0202ac96d06122882004c00915ee0e7c0b08cef02c22ff46244051976e2e741d583b71bd500fe5a6845e806700040038681000e008c0008033009a00fc009801706420d7c0ca818f00aa071c0284055800e3a043c1805d008a1354012404d86b6001c19b835f032a000401b80071d02135400b8c85006900ce0038001002e00cc003804d1416071c0038013064201461ea8ac914da239c555846f00a9) (ReplayFast.packedGroup 6 0x324200dc0310022000c14e800f012206c40868508802f000c1a240118062000c000834500020042009c12b003d004601380131c46001400882cd03ee007a008c027002e004c0ee8e23000a023c015850506ce0244020883101420044004801a802f009c0098e23000a06e40948017003f003c6938042802f004c0028e73002e00aa00dc22902c5005e0138e230026009c00285050372238c023864b08fa0082009c0050006000400b80271c4600040118003068a0d9c00280090036010400780130d4e00bc1b48029003e102404c8918805f000c1ce80b7132a0fa2011c129011e0ae41674013804e0014001800106ce0d1431d8e750a0a002400d800f0026094401e804915fa008a009c02706ce00040018345000a18ec73a85050012003c07b801b0026388c825817315fa00542c985b90ea600ba009c027000a000c0008367068a18ec73a85050012388c70d812b0036003c07b801304ea1d4c00a802f800a23cc478802f11d5008e1258005068a095c3a980228063000c0008005002d00be26e80630a3100b632780268057001402f402981aa0172013c05b00520032008c38500a63cac28e85d30021004e00980e28043004c0e1401d8012248417d893e8037245404840178012245200ac00d000600040028009127a0bec48f40138c560032005c2fb001a001449c800985fe0034105804d0016006c7118003041600046eb8f7105d23c040398ee91dde3d8c79f801d002e00ac004830f115d002e01380210036009c105802f0a0a1c5c00581cb1c46082c0008e71002606e4094400b800600040178e7100fe072c013820b0036141403283450e2e20c400a804500d628b404d800a802b0de452140138006000403f8e23002a01b41528012804f000c00d8e23006a082c017850500b2192c31580010b0600c4013861b045e0b2c7e9804f016202f44c28f290a8a412c01680cf00a1009e105801b005e000c0008e2300b2192c01880350c563bf430e80bd059200b42a28537004d00c602c8e230c9614142c180010256000c315907b059a0adc77e82d10e2e00c428f80330e72157c1b1403184961a1a017c0030416017a00dc01b005e00c410580011ce2027a01ac001061e28d2017c20b0612020401740318036082c025878d0b4e082c000803508a200341878069147618840188065144e036c457807108261e7a01ac001061e28e2016c01b005900c622885a709d60272016c001061e0bfc51b402b859e26543594029800600e200dc003001b003417a8303005e1ae40148547001a0bd4181802f0036000471584d5005600d40448451006214244848523023e04ac016890f0b3214c42ff820d120a118447481e91c8a32941318be08063006c01480350112003417a8303005e18f4327864d120e165401b890e8057003417a8303005e39c400d800d05ea243c00d800d05ea00a4044845100560c0c01780311c56151c0008599006e241c3278521092e076409580a2806b003417a83031ce200ba015c01b001a0bd443b8303005e189c10688e918aa006c0448029010a1c8c00d802d218900a600682f5060600bc00d80871c4600a44848e2b09aa00ac3898519121500ae00682f5003600a4181802f121e021c7158505120e1354711890900de16543838fa31cc624143f98876805301bc00682f5060616c4017400d801a00ac01a80291c56135402c85950036000401d89211ce2022449180371236193c04a891c807700342d88058806f3ae41be80f08053003402c85b100360034015800100b238ac282802901fe388c3128595123a33cc49187090ffa0b043b1403580b216c404640298b62246a006c02b061a01642ca80010076295c006803f1da201ec07d803706be065431280610eca072c34a82d702dd0036015830d0002013402c8a57007616bc006881d1032165400d803509f211440148325145d00a618286250ebe3a146d68c47033e065c09e8533050e00a4751403780b2000452b8595006e018201fc03b0666020a015c01b000223fc35c8055005d006e105803117aa0c2410580310036024c0d48087009a38ac26a82ff000200fc28485230056019c4e089c906f63974106807880cf082c00d820b0fe6013201fc309041600c400d80930352021c0268e2b09aa0bfc02c80010a02270c01f87f3138100fe2ca808b0dda3e8c4e4402b88a2112c4e58fc51381006e17f8309009a38ac0008899003600ac3438069025614042818075010e066c584402b80360bfc02c8309009a38ac0008069007e395c043802b0a0201d40338bfb1396114458b406785fe01342d68058807f22642ca84d50a0614142aa812b138a270c03a8e6300fa1c2c3788b59079100ae17f8059009a000409585ad0612021c17f800117f61f944e5401b809a38ac000801b022a024c282802b16fa079c10480208063000401f402b822a125c026850500022df472b801b04121cec86483e108c21404018849900ee00ac02681150a02125c2828e570062126403b80011df20f8486484610e76025c03380a48127024c000830f06120bfc1af89be81270d7c04940a58126006c28280a519d22e9c10440a5892e083404985010a0a023c24b84991dd20d7c72b86d5035e00c406e817b01d22bec1328078812f025c5ab83b70749021627c82fc80eb01d445980ff113100c6018839c805b)) (q (ReplayFast.packedGroup 2 0xd9c59f813f0025003e002801100060074003802d001613bc1a2803106ce003c07b81030a7202440ca8013804a0052007c36700060d1401882cd0322003a005c00b00c9001e00b80070062001404780130045001e001800900620044002801d003204cc09c800705f6321448e40198062001400d801900ae) (ReplayFast.packedGroup 0 0x340008003068a001c016800900620044002800b003a13bc00782130362))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25518 : (runProg 6 (evenMask 217) (s25518,get4 s25518 0) p25518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h76 h79 h88 h93 h94 h100 h109 h114 h115 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u51 := (R u115 Z2613 115)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u115 Z2544 115) 117) 121)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25518 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4305,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u115 Z950 115),Z5375,(R u115 Z950 115),(R u115 Z950 115)⟩,⟨Z1965,Z6939,Z1965,Z1965⟩,⟨(R (R Z2928 u88 88) u128 128),Z7843,(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4913 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),Z5622,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2145,Z7154,Z2145,Z2145⟩,Z3385⟩,⟨⟨Z459,(R Z5074 u93 93),Z459,Z459⟩,⟨(R u28 Z1403 28),Z6726,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2271,Z7384,Z2271,Z2271⟩,Z3679⟩,⟨⟨(R Z704 u94 94),Z5201,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1743,(R Z6834 u88 88),Z1743,Z1743⟩,⟨(R u115 Z2647 115),Z7621,(R u115 Z2647 115),(R u115 Z2647 115)⟩,Z4070⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4380 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z981 28),(R Z5405 u114 114),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1993 7),(R Z6990 u88 88),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z295,Z4942,Z295,Z295⟩,⟨Z1195,Z5750,Z1195,Z1195⟩,⟨Z2186,Z7203,Z2186,Z2186⟩,Z3500⟩,⟨⟨Z519,Z5095,Z519,Z519⟩,⟨(R Z1470 u61 61),Z6749,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 Z2391 126),Z7459,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3758⟩,⟨⟨(R u12 Z777 12),(R Z5241 u114 114),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u36 Z1820 36),Z6862,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u36 Z2682 36),Z7667,(R u36 Z2682 36),(R u36 Z2682 36)⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4516,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1018 u88 88) u92 92),Z5454,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u36 Z2031 36),Z7051,(R u36 Z2031 36),(R u36 Z2031 36)⟩,(R u121 (R u115 Z3058 115) 121)⟩,⟨⟨Z334,(R Z4972 u93 93),Z334,Z334⟩,⟨(R u28 Z1299 28),(R (R Z5817 u109 109) u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2226,(R Z7244 u88 88),Z2226,Z2226⟩,Z3545⟩,⟨⟨(R u12 Z561 12),(R Z5121 u114 114),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1574,Z6785,Z1574,Z1574⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z7517 u88 88),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3828⟩,⟨⟨(R u65 Z843 65),Z5316,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1836 36),Z6880,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R u117 (R Z2767 u113 113) 117) u125 125),(R Z7713 u88 88),(R (R u117 (R Z2767 u113 113) 117) u125 125),(R (R u117 (R Z2767 u113 113) 117) u125 125)⟩,Z4191⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4666,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R Z5519 u93 93),Z1082,Z1082⟩,⟨(R Z2077 u100 100),Z7091,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z5036 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1381,Z6426,Z1381,Z1381⟩,⟨Z2248,Z7283,Z2248,Z2248⟩,Z3611⟩,⟨⟨Z653,Z5163,Z653,Z653⟩,⟨Z1659,(R Z6807 u88 88),Z1659,Z1659⟩,⟨(R Z2501 u128 128),(R Z7584 u88 88),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3875⟩,⟨⟨Z902,Z5341,Z902,Z902⟩,⟨Z1924,Z6899,Z1924,Z1924⟩,⟨(R u117 Z2855 117),Z7784,(R u117 Z2855 117),(R u117 Z2855 117)⟩,(R Z4259 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4318,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z964,(R Z5382 u109 109),Z964,Z964⟩,⟨Z1972,Z6953,Z1972,Z1972⟩,(R u57 Z2940 57)⟩,⟨⟨Z247,Z4921,Z247,Z247⟩,⟨(R u7 Z1141 7),Z5635,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2162 u46 46),Z7167,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3428⟩,⟨⟨Z483,Z5079,Z483,Z483⟩,⟨(R u28 (R u12 Z1408 12) 28),Z6733,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R (R Z2290 u76 76) u100 100),Z7408,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3710⟩,⟨⟨(R u7 Z714 7),(R Z5208 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z6838 u88 88),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u115 Z2659 115),Z7628,(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z4096⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4415 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 Z985 28),(R Z5420 u93 93),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u71 Z2007 71),Z7016,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z315 7),Z4949,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1204,Z5772,Z1204,Z1204⟩,⟨Z2198,(R Z7216 u88 88),Z2198,Z2198⟩,Z3506⟩,⟨⟨(R Z543 u76 76),(R Z5102 u93 93),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u62 Z1510 62),Z6755,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2402,Z7484,Z2402,Z2402⟩,Z3763⟩,⟨⟨Z800,Z5261,Z800,Z800⟩,⟨(R u36 Z1824 36),Z6866,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2686 36),Z7675,(R u36 Z2686 36),(R u36 Z2686 36)⟩,Z4156⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4546,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,Z5466,Z1023,Z1023⟩,⟨Z2038,Z7063,Z2038,Z2038⟩,(R Z3092 u64 64)⟩,⟨⟨(R u7 Z340 7),Z4982,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1322,(R (R Z5826 u109 109) u114 114),Z1322,Z1322⟩,⟨Z2236,Z7261,Z2236,Z2236⟩,Z3563⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z5139,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R (R Z1604 u79 79) u127 127),Z6789,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2472,Z7532,Z2472,Z2472⟩,Z3832⟩,⟨⟨(R u65 Z854 65),(R Z5321 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1842 36),Z6886,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7723 u88 88),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z4202⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R Z4684 u114 114),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨(R Z1099 u54 54),(R Z5557 u93 93),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R Z2082 u100 100),Z7112,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3322⟩,⟨⟨(R u65 Z421 65),Z5057,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1388 u92 92),Z6690,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u12 Z2252 12),Z7299,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3645⟩,⟨⟨(R Z674 u46 46),Z5175,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u65 Z1689 65),Z6813,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2506 u128 128),Z7601,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3879⟩,⟨⟨(R Z912 u114 114),Z5345,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1937,(R Z6906 u88 88),Z1937,Z1937⟩,⟨Z2878,Z7799,Z2878,Z2878⟩,Z4264⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4334,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z973,Z5388,Z973,Z973⟩,⟨Z1976,Z6965,Z1976,Z1976⟩,(R u121 Z2949 121)⟩,⟨⟨Z270,Z4930,Z270,Z270⟩,⟨(R u7 Z1149 7),Z5708,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2169,Z7193,Z2169,Z2169⟩,Z3451⟩,⟨⟨(R Z487 u76 76),Z5085,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 Z1412 28),Z6740,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z7438 u88 88),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3716⟩,⟨⟨(R u7 Z723 7),(R Z5225 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,Z6851,Z1765,Z1765⟩,⟨(R u115 (R Z2663 u113 113) 115),(R Z7641 u88 88),(R u115 (R Z2663 u113 113) 115),(R u115 (R Z2663 u113 113) 115)⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4446 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z989,Z5432,Z989,Z989⟩,⟨(R u71 Z2016 71),Z7032,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z321 71),Z4955,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1242 57),(R Z5793 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2215,Z7224,Z2215,Z2215⟩,Z3519⟩,⟨⟨(R u12 Z551 12),(R (R Z5109 u93 93) u114 114),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u62 Z1518 62),Z6759,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u63 Z2407 63),Z7503,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3782⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z5282,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u36 Z1828 36),Z6871,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u115 Z2701 115),(R Z7702 u88 88),(R u115 Z2701 115),(R u115 Z2701 115)⟩,Z4164⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4578,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1049 u53 53),(R Z5486 u109 109),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u36 Z2047 36),Z7074,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R Z3121 u92 92)⟩,⟨⟨(R u7 Z344 7),Z4989,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5860 u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2240,Z7266,Z2240,Z2240⟩,Z3581⟩,⟨⟨Z615,(R Z5149 u109 109),Z615,Z615⟩,⟨(R u28 Z1612 28),Z6794,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7539,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3860⟩,⟨⟨Z879,(R Z5329 u93 93),Z879,Z879⟩,⟨Z1893,(R Z6890 u88 88),Z1893,Z1893⟩,⟨(R u126 Z2813 126),Z7771,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4223 u109 109)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4722,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1108,Z5606,Z1108,Z1108⟩,⟨(R u57 Z2095 57),(R Z7124 u88 88),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3335⟩,⟨⟨(R u65 Z428 65),Z5063,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1392 u92 92),Z6715,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u36 Z2256 36),Z7308,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3656⟩,⟨⟨Z679,Z5190,Z679,Z679⟩,⟨(R u65 Z1700 65),(R Z6818 u88 88),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2581 u54 54),Z7608,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3883⟩,⟨⟨(R Z916 u114 114),Z5363,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6913,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2897,Z7809,Z2897,Z2897⟩,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4361,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z977,(R Z5395 u109 109),Z977,Z977⟩,⟨(R u7 Z1986 7),Z6980,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2957 121)⟩,⟨⟨Z291,Z4937,Z291,Z291⟩,⟨(R u71 Z1172 71),(R Z5730 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2177,Z7197,Z2177,Z2177⟩,Z3472⟩,⟨⟨(R Z492 u76 76),Z5091,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1449,Z6744,Z1449,Z1449⟩,⟨(R (R Z2319 u46 46) u61 61),Z7455,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3733⟩,⟨⟨(R u12 Z770 12),Z5236,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u115 Z1805 115),Z6858,(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R u36 Z2678 36),Z7658,(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4462,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1000,Z5436,Z1000,Z1000⟩,⟨(R u71 Z2022 71),Z7045,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z328 71),Z4964,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1271 121),Z5800,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,(R Z7239 u88 88),Z2222,Z2222⟩,Z3530⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z5117,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨Z1554,Z6764,Z1554,Z1554⟩,⟨(R u63 Z2415 63),Z7510,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3824⟩,⟨⟨(R u1 Z814 1),Z5296,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1832 36),Z6876,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u117 Z2749 117),(R Z7707 u88 88),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z4179⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4614,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,Z5506,Z1076,Z1076⟩,⟨Z2064,Z7078,Z2064,Z2064⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z365 71),(R Z5015 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z1349 28),Z6138,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u36 Z2244 36),Z7273,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3593⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z5155,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),Z6800,(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨Z2491,Z7562,Z2491,Z2491⟩,Z3866⟩,⟨⟨Z891,(R Z5333 u93 93),Z891,Z891⟩,⟨(R u117 Z1900 117),Z6895,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u63 Z2834 63),Z7777,(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z4247⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4906,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5614,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u121 Z2123 121),Z7147,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3373⟩,⟨⟨(R u12 Z441 12),(R Z5067 u114 114),(R u12 Z441 12),(R u12 Z441 12)⟩,⟨(R u28 Z1399 28),(R Z6720 u88 88),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u36 (R u12 Z2260 12) 36),Z7337,(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,Z3672⟩,⟨⟨(R Z699 u94 94),Z5197,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u36 Z1723 36),(R Z6830 u88 88),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2586 u54 54),Z7615,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z4055⟩,⟨⟨(R Z942 u51 51),Z5370,(R Z942 u51 51),(R Z942 u51 51)⟩,⟨Z1954,Z6925,Z1954,Z1954⟩,⟨Z2905,Z7824,Z2905,Z2905⟩,(R Z4291 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4306,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u115 Z952 115),(R Z5376 u114 114),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨Z1966,Z6940,Z1966,Z1966⟩,⟨(R (R Z2929 u88 88) u128 128),Z7844,(R (R Z2929 u88 88) u128 128),(R (R Z2929 u88 88) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4914,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),Z5623,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2157 u46 46),Z7158,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3388⟩,⟨⟨Z472,Z5075,Z472,Z472⟩,⟨(R u28 (R u12 Z1404 12) 28),Z6727,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨Z2274,Z7385,Z2274,Z2274⟩,Z3696⟩,⟨⟨(R u7 Z707 7),(R Z5202 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1756,(R Z6835 u88 88),Z1756,Z1756⟩,⟨(R u115 Z2649 115),Z7623,(R u115 Z2649 115),(R u115 Z2649 115)⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4392 u93 93) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,(R Z5406 u114 114),Z982,Z982⟩,⟨(R u7 Z1995 7),Z7003,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z296,Z4943,Z296,Z296⟩,⟨Z1197,Z5754,Z1197,Z1197⟩,⟨Z2187,(R Z7204 u88 88),Z2187,Z2187⟩,Z3501⟩,⟨⟨Z535,(R Z5096 u114 114),Z535,Z535⟩,⟨(R u62 Z1504 62),Z6750,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2393 126),Z7468,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3759⟩,⟨⟨Z782,Z5244,Z782,Z782⟩,⟨(R u36 Z1821 36),Z6863,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u36 Z2683 36),Z7668,(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z4150⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4530 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1020 u92 92),(R Z5458 u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2033,Z7060,Z2033,Z2033⟩,(R u121 (R u115 Z3059 115) 121)⟩,⟨⟨(R u7 Z335 7),(R (R Z4973 u93 93) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1300 28),(R Z5820 u109 109),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2230,Z7257,Z2230,Z2230⟩,Z3546⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z5124,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨Z1584,Z6786,Z1584,Z1584⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z7518 u88 88),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3829⟩,⟨⟨(R u65 Z845 65),Z5317,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1837 36),Z6881,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7718 u88 88),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z4192⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4668,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1087,(R Z5540 u93 93),Z1087,Z1087⟩,⟨(R Z2078 u100 100),Z7092,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z398 1),Z5039,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1384,Z6469,Z1384,Z1384⟩,⟨(R u12 Z2249 12),Z7284,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3613⟩,⟨⟨Z654,(R (R Z5166 u109 109) u114 114),Z654,Z654⟩,⟨(R u1 Z1663 1),Z6810,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2503 u128 128),(R Z7586 u88 88),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3876⟩,⟨⟨Z904,Z5342,Z904,Z904⟩,⟨Z1925,Z6900,Z1925,Z1925⟩,⟨(R u115 Z2858 115),Z7789,(R u115 Z2858 115),(R u115 Z2858 115)⟩,(R Z4260 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4320,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z970,Z5383,Z970,Z970⟩,⟨Z1973,Z6954,Z1973,Z1973⟩,(R u57 Z2945 57)⟩,⟨⟨Z267,(R Z4923 u93 93),Z267,Z267⟩,⟨(R u7 Z1143 7),Z5636,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2163,Z7168,Z2163,Z2163⟩,Z3443⟩,⟨⟨Z484,(R Z5080 u109 109),Z484,Z484⟩,⟨(R u28 Z1409 28),Z6734,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2291 u76 76),Z7417,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3712⟩,⟨⟨(R u7 Z719 7),Z5209,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6848,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u115 (R Z2660 u113 113) 115),(R Z7634 u88 88),(R u115 (R Z2660 u113 113) 115),(R u115 (R Z2660 u113 113) 115)⟩,(R Z4099 u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4416 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z986,(R Z5421 u93 93),Z986,Z986⟩,⟨(R u71 Z2010 71),Z7022,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z317 7),Z4950,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1205,(R Z5777 u114 114),Z1205,Z1205⟩,⟨Z2204,Z7219,Z2204,Z2204⟩,Z3510⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z5105 u93 93),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u62 Z1513 62),Z6756,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2403,(R Z7490 u88 88),Z2403,Z2403⟩,Z3776⟩,⟨⟨Z804,Z5268,Z804,Z804⟩,⟨(R u36 Z1825 36),Z6867,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2688 u51 51),Z7683,(R Z2688 u51 51),(R Z2688 u51 51)⟩,(R Z4158 u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4562,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1044,(R Z5467 u114 114),Z1044,Z1044⟩,⟨(R u36 Z2041 36),Z7064,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3105⟩,⟨⟨(R u7 Z341 7),Z4984,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5835 u109 109),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2237,Z7262,Z2237,Z2237⟩,Z3566⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z5141,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z6790,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7534,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3854⟩,⟨⟨Z864,Z5324,Z864,Z864⟩,⟨(R u36 Z1843 36),Z6887,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7727 u88 88),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z4203⟩⟩,⟨⟨⟨Z179,(R Z4686 u114 114),Z179,Z179⟩,⟨(R Z1100 u54 54),(R Z5570 u93 93),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2083,Z7114,Z2083,Z2083⟩,Z3325⟩,⟨⟨(R u65 Z422 65),Z5058,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1389 u92 92),Z6694,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u36 Z2253 36),Z7300,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3649⟩,⟨⟨(R Z675 u46 46),Z5176,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u65 Z1692 65),Z6814,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2515 57),Z7602,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3880⟩,⟨⟨(R Z913 u114 114),(R Z5346 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6909,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2884,Z7800,Z2884,Z2884⟩,Z4271⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4342,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z974,(R Z5390 u109 109),Z974,Z974⟩,⟨Z1977,Z6973,Z1977,Z1977⟩,(R u121 Z2952 121)⟩,⟨⟨Z287,(R Z4931 u114 114),Z287,Z287⟩,⟨(R u71 Z1167 71),Z5714,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2171,Z7194,Z2171,Z2171⟩,Z3454⟩,⟨⟨(R Z488 u76 76),Z5086,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z6741,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2310,(R Z7440 u88 88),Z2310,Z2310⟩,Z3718⟩,⟨⟨(R u7 Z725 7),(R Z5228 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1776,Z6852,Z1776,Z1776⟩,⟨(R u115 (R Z2665 u113 113) 115),Z7654,(R u115 (R Z2665 u113 113) 115),(R u115 (R Z2665 u113 113) 115)⟩,Z4126⟩⟩,⟨⟨⟨Z35,(R Z4448 u114 114),Z35,Z35⟩,⟨(R u28 Z990 28),Z5433,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2018 71),Z7038,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z322 71),Z4956,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),(R Z5794 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2217,(R Z7227 u88 88),Z2217,Z2217⟩,Z3521⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R Z5112 u93 93),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u62 Z1519 62),Z6760,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u63 Z2409 63),Z7506,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3783⟩,⟨⟨(R Z808 u79 79),Z5283,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u36 Z1829 36),Z6873,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2710,(R Z7703 u88 88),Z2710,Z2710⟩,(R Z4166 u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4590 u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u117 Z1053 117),Z5492,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2054,Z7075,Z2054,Z2054⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u71 Z361 71),Z5005,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1341,Z6006,Z1341,Z1341⟩,⟨Z2241,Z7267,Z2241,Z2241⟩,Z3582⟩,⟨⟨Z620,Z5150,Z620,Z620⟩,⟨Z1614,(R Z6795 u88 88),Z1614,Z1614⟩,⟨Z2485,Z7541,Z2485,Z2485⟩,Z3861⟩,⟨⟨Z882,(R Z5330 u93 93),Z882,Z882⟩,⟨(R Z1894 u53 53),Z6892,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u126 Z2818 126),Z7772,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4227⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4724,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1121,Z5608,Z1121,Z1121⟩,⟨(R u121 Z2112 121),Z7139,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3337⟩,⟨⟨(R u65 Z430 65),Z5064,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1395 28),Z6716,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u36 (R u12 Z2257 12) 36),(R Z7309 u88 88),(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,Z3658⟩,⟨⟨Z689,Z5193,Z689,Z689⟩,⟨(R u65 Z1703 65),Z6821,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2582 u54 54),Z7612,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3884⟩,⟨⟨Z917,Z5364,Z917,Z917⟩,⟨Z1951,Z6918,Z1951,Z1951⟩,⟨(R (R Z2899 u54 54) u64 64),Z7810,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4362,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z978 28),(R Z5397 u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1987 7),(R Z6983 u88 88),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2963 121)⟩,⟨⟨Z292,(R Z4938 u93 93),Z292,Z292⟩,⟨(R u71 Z1174 71),(R Z5732 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2180,Z7198,Z2180,Z2180⟩,Z3489⟩,⟨⟨Z493,Z5092,Z493,Z493⟩,⟨Z1450,Z6745,Z1450,Z1450⟩,⟨(R u126 Z2386 126),Z7456,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3735⟩,⟨⟨(R u12 Z771 12),Z5237,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u115 Z1808 115),Z6859,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨Z2679,Z7660,Z2679,Z2679⟩,(R Z4135 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4463,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1006,(R Z5437 u114 114),Z1006,Z1006⟩,⟨(R u71 Z2023 71),Z7046,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 (R u115 Z3046 115) 121)⟩,⟨⟨(R u71 Z329 71),(R Z4966 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1276 121),(R Z5804 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2223,(R Z7240 u88 88),Z2223,Z2223⟩,Z3531⟩,⟨⟨(R u12 Z557 12),Z5118,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u63 Z1557 63),Z6773,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2432,(R Z7513 u88 88),Z2432,Z2432⟩,Z3825⟩,⟨⟨(R u1 Z817 1),(R Z5301 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1833 36),Z6877,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u117 Z2755 117),(R Z7709 u88 88),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z4180⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4642 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R Z5510 u93 93),Z1077,Z1077⟩,⟨Z2070,Z7083,Z2070,Z2070⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z367 71),Z5019,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1358,Z6146,Z1358,Z1358⟩,⟨Z2245,Z7274,Z2245,Z2245⟩,Z3608⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z5158,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),Z6801,(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2493,Z7572,Z2493,Z2493⟩,Z3868⟩,⟨⟨Z892,(R (R Z5334 u93 93) u114 114),Z892,Z892⟩,⟨(R u117 Z1903 117),Z6896,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2848 u51 51) u53 53),Z7778,(R (R Z2848 u51 51) u53 53),(R (R Z2848 u51 51) u53 53)⟩,Z4248⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4907 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u94 94),Z5615,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2125 121),Z7149,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3378⟩,⟨⟨(R u12 Z452 12),Z5070,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u28 (R u12 Z1400 12) 28),Z6723,(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨(R u12 Z2261 12),(R Z7347 u88 88),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3674⟩,⟨⟨(R Z701 u94 94),Z5198,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u36 Z1724 36),(R Z6831 u88 88),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u115 Z2644 115),Z7618,(R u115 Z2644 115),(R u115 Z2644 115)⟩,Z4058⟩,⟨⟨(R Z943 u51 51),Z5371,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1960,Z6926,Z1960,Z1960⟩,⟨Z2910,Z7825,Z2910,Z2910⟩,(R Z4292 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4307,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u115 Z958 115),Z5379,(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z1969,Z6941,Z1969,Z1969⟩,⟨(R (R Z2930 u88 88) u128 128),Z7849,(R (R Z2930 u88 88) u128 128),(R (R Z2930 u88 88) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4915 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5630 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2159 u46 46),Z7159,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3425⟩,⟨⟨Z473,Z5077,Z473,Z473⟩,⟨(R u28 (R u12 Z1406 12) 28),Z6731,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨Z2280,Z7393,Z2280,Z2280⟩,Z3707⟩,⟨⟨(R u7 Z710 7),Z5205,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z6836 u88 88),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u115 Z2656 115),Z7624,(R u115 Z2656 115),(R u115 Z2656 115)⟩,Z4083⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4396 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z983,Z5415,Z983,Z983⟩,⟨(R u7 Z1996 7),Z7006,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z297,Z4945,Z297,Z297⟩,⟨Z1200,Z5759,Z1200,Z1200⟩,⟨Z2188,Z7210,Z2188,Z2188⟩,Z3503⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z5099,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u62 Z1507 62),Z6751,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 Z2394 126),Z7475,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3760⟩,⟨⟨Z798,Z5245,Z798,Z798⟩,⟨(R u36 Z1822 36),Z6864,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2684,Z7673,Z2684,Z2684⟩,Z4152⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4531 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5462,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u36 Z2035 36),Z7061,(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z337 7),(R Z4976 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1302 28),(R Z5821 u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2232,Z7259,Z2232,Z2232⟩,Z3547⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z5125,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z6787,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R Z7519 u88 88),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3830⟩,⟨⟨(R u65 Z849 65),Z5318,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1838 36),Z6884,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R (R u117 (R Z2770 u113 113) 117) u125 125),(R Z7719 u88 88),(R (R u117 (R Z2770 u113 113) 117) u125 125),(R (R u117 (R Z2770 u113 113) 117) u125 125)⟩,Z4196⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4682 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,(R Z5549 u93 93),Z1088,Z1088⟩,⟨(R Z2079 u100 100),Z7101,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z415 65),Z5040,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1385,Z6470,Z1385,Z1385⟩,⟨(R u36 Z2250 36),Z7287,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3620⟩,⟨⟨Z657,(R Z5170 u109 109),Z657,Z657⟩,⟨(R u1 Z1666 1),Z6811,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2504 u128 128),Z7597,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3877⟩,⟨⟨Z907,Z5343,Z907,Z907⟩,⟨Z1928,Z6903,Z1928,Z1928⟩,⟨(R u117 (R u115 Z2863 115) 117),Z7792,(R u117 (R u115 Z2863 115) 117),(R u117 (R u115 Z2863 115) 117)⟩,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4326,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z971,(R Z5384 u114 114),Z971,Z971⟩,⟨Z1974,Z6955,Z1974,Z1974⟩,(R u57 Z2946 57)⟩,⟨⟨Z268,Z4924,Z268,Z268⟩,⟨(R u7 Z1146 7),(R Z5641 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2164,Z7182,Z2164,Z2164⟩,Z3446⟩,⟨⟨Z485,Z5081,Z485,Z485⟩,⟨(R u28 (R u12 Z1410 12) 28),(R Z6737 u88 88),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R (R Z2292 u76 76) u100 100),Z7428,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3713⟩,⟨⟨(R u7 Z720 7),Z5220,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1763 u114 114),Z6849,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u115 (R Z2661 u113 113) 115),(R Z7637 u88 88),(R u115 (R Z2661 u113 113) 115),(R u115 (R Z2661 u113 113) 115)⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4426,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z987 28),(R (R Z5425 u93 93) u114 114),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2012 71),Z7023,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3018⟩,⟨⟨(R u71 Z318 71),(R Z4952 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1207,Z5786,Z1207,Z1207⟩,⟨Z2207,Z7221,Z2207,Z2207⟩,Z3515⟩,⟨⟨(R u12 Z548 12),(R (R Z5107 u93 93) u109 109),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u62 Z1515 62),Z6757,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u63 Z2404 63),Z7495,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3778⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z5275,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u36 Z1826 36),Z6869,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u115 Z2697 115),(R Z7699 u88 88),(R u115 Z2697 115),(R u115 Z2697 115)⟩,(R Z4160 u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4566 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1046 u53 53),Z5471,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u36 Z2042 36),(R Z7071 u88 88),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨(R u7 Z342 7),(R Z4985 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5841 u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2238,Z7263,Z2238,Z2238⟩,Z3569⟩,⟨⟨Z602,(R Z5142 u114 114),Z602,Z602⟩,⟨Z1606,Z6791,Z1606,Z1606⟩,⟨(R (R Z2477 u46 46) u64 64),Z7535,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3858⟩,⟨⟨Z875,Z5325,Z875,Z875⟩,⟨(R u36 Z1844 36),Z6888,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7728 u88 88),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z4211⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4687 u114 114),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1101 u54 54),(R (R Z5575 u93 93) u114 114),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u57 Z2086 57),(R Z7122 u88 88),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3326⟩,⟨⟨(R u65 Z424 65),(R Z5059 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1390 u92 92),Z6713,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2254,Z7301,Z2254,Z2254⟩,Z3653⟩,⟨⟨(R Z676 u46 46),(R Z5180 u114 114),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u65 Z1694 65),Z6815,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2516 57),Z7605,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3881⟩,⟨⟨(R Z914 u114 114),Z5349,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6911,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2885,Z7801,Z2885,Z2885⟩,Z4273⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4346 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z975 28),(R (R Z5391 u109 109) u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1981 7),Z6976,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2953 121)⟩,⟨⟨Z288,Z4934,Z288,Z288⟩,⟨(R u71 Z1169 71),Z5715,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2173,Z7195,Z2173,Z2173⟩,Z3456⟩,⟨⟨(R Z489 u76 76),(R Z5088 u93 93),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 (R u12 Z1414 12) 28),Z6742,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7441 u88 88),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3719⟩,⟨⟨Z758,(R (R Z5229 u93 93) u114 114),Z758,Z758⟩,⟨(R Z1791 u51 51),Z6856,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨Z2666,Z7656,Z2666,Z2666⟩,Z4127⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4458,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z993,Z5434,Z993,Z993⟩,⟨(R u71 Z2019 71),(R Z7042 u88 88),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u71 Z325 71),Z4959,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1265 121),(R Z5796 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2219,Z7232,Z2219,Z2219⟩,Z3522⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z5113 u93 93),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u62 Z1520 62),Z6761,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2411 63),Z7507,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3800⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z5290 u109 109),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u36 Z1830 36),Z6874,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R Z2718 u100 100) u114 114),(R Z7705 u88 88),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,(R Z4168 u114 114)⟩⟩,⟨⟨⟨Z87,(R Z4599 u114 114),Z87,Z87⟩,⟨(R u117 Z1056 117),(R Z5496 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2058,Z7076,Z2058,Z2058⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z362 71),Z5012,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z1346 28),Z6029,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2242,Z7268,Z2242,Z2242⟩,Z3589⟩,⟨⟨Z621,(R Z5151 u114 114),Z621,Z621⟩,⟨(R u28 Z1618 28),Z6798,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2487,Z7547,Z2487,Z2487⟩,Z3862⟩,⟨⟨Z885,(R Z5331 u93 93),Z885,Z885⟩,⟨(R Z1895 u53 53),Z6893,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2825,Z7774,Z2825,Z2825⟩,(R Z4231 u114 114)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4904,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5610,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u121 Z2117 121),Z7145,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3341⟩,⟨⟨(R u65 Z431 65),(R Z5065 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 (R u12 Z1397 12) 28),Z6717,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R u12 Z2258 12),Z7314,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3663⟩,⟨⟨Z691,(R Z5194 u93 93),Z691,Z691⟩,⟨(R Z1706 u113 113),Z6823,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2584,Z7613,Z2584,Z2584⟩,Z3885⟩,⟨⟨Z938,Z5366,Z938,Z938⟩,⟨Z1952,Z6920,Z1952,Z1952⟩,⟨(R (R Z2900 u54 54) u64 64),Z7813,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4363,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z979 28),Z5400,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1990 7),(R Z6986 u88 88),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u121 (R Z2964 u113 113) 121) u125 125)⟩,⟨⟨Z293,Z4939,Z293,Z293⟩,⟨(R u71 Z1175 71),Z5736,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2183,Z7199,Z2183,Z2183⟩,Z3491⟩,⟨⟨(R u12 Z500 12),Z5093,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1461,Z6746,Z1461,Z1461⟩,⟨(R u126 Z2388 126),Z7457,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3737⟩,⟨⟨Z774,Z5238,Z774,Z774⟩,⟨(R Z1813 u100 100),Z6860,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2680 36),Z7661,(R u36 Z2680 36),(R u36 Z2680 36)⟩,(R Z4136 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4464,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1012,Z5440,Z1012,Z1012⟩,⟨Z2024,Z7048,Z2024,Z2024⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z332 71),(R Z4968 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R Z5805 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2224,(R Z7242 u88 88),Z2224,Z2224⟩,Z3533⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R Z5119 u109 109),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u63 Z1560 63),(R Z6782 u88 88),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z7514 u88 88),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3826⟩,⟨⟨(R u1 Z823 1),(R Z5313 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1834 36),Z6878,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u117 Z2761 117),(R Z7711 u88 88),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4182⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4650 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R Z5511 u93 93),Z1079,Z1079⟩,⟨Z2071,(R Z7084 u88 88),Z2071,Z2071⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z369 71),Z5022,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1378,Z6154,Z1378,Z1378⟩,⟨(R u12 Z2246 12),Z7275,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3609⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z5159 u114 114),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6803,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2495,(R Z7580 u88 88),Z2495,Z2495⟩,Z3873⟩,⟨⟨Z895,(R Z5337 u93 93),Z895,Z895⟩,⟨(R u117 Z1909 117),Z6897,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 (R u115 Z2852 115) 117),Z7780,(R u117 (R u115 Z2852 115) 117),(R u117 (R u115 Z2852 115) 117)⟩,Z4254⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4908,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5618,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R Z2131 u109 109),Z7150,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3382⟩,⟨⟨(R u12 Z453 12),Z5071,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u28 Z1401 28),Z6724,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u36 (R u12 Z2262 12) 36),Z7364,(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,Z3675⟩,⟨⟨(R Z702 u94 94),Z5199,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u36 Z1726 36),(R Z6832 u88 88),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u115 Z2645 115),Z7619,(R u115 Z2645 115),(R u115 Z2645 115)⟩,Z4059⟩,⟨⟨Z945,Z5373,Z945,Z945⟩,⟨Z1962,Z6927,Z1962,Z1962⟩,⟨Z2916,Z7827,Z2916,Z2916⟩,Z4303⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4308,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u115 Z961 115),Z5380,(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z1971,Z6950,Z1971,Z1971⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4919,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5632 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2161 u46 46),Z7163,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3427⟩,⟨⟨Z476,Z5078,Z476,Z476⟩,⟨(R u28 Z1407 28),Z6732,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2289 u100 100),(R Z7400 u88 88),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3708⟩,⟨⟨(R u7 Z713 7),Z5206,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1760 u100 100),(R Z6837 u88 88),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u115 Z2658 115),Z7627,(R u115 Z2658 115),(R u115 Z2658 115)⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4414 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z984 28),(R Z5418 u93 93),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1997 7),Z7007,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z298,(R Z4946 u114 114),Z298,Z298⟩,⟨Z1203,(R Z5768 u114 114),Z1203,Z1203⟩,⟨Z2189,Z7212,Z2189,Z2189⟩,Z3505⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z5100,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u62 Z1509 62),(R Z6753 u88 88),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2401,Z7476,Z2401,Z2401⟩,Z3762⟩,⟨⟨Z799,Z5258,Z799,Z799⟩,⟨(R u36 Z1823 36),Z6865,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u36 Z2685 36),Z7674,(R u36 Z2685 36),(R u36 Z2685 36)⟩,Z4154⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4544,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1022 u88 88) u92 92),Z5464,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u36 Z2036 36),Z7062,(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z3071⟩,⟨⟨(R u7 Z338 7),(R Z4977 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1313,(R (R Z5825 u109 109) u114 114),Z1313,Z1313⟩,⟨Z2233,Z7260,Z2233,Z2233⟩,Z3550⟩,⟨⟨(R u12 Z564 12),Z5138,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z6788,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2454,(R Z7520 u88 88),Z2454,Z2454⟩,Z3831⟩,⟨⟨(R u65 Z851 65),Z5320,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1839 36),Z6885,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z7720 u88 88),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨Z141,(R Z4683 u114 114),Z141,Z141⟩,⟨(R Z1098 u54 54),(R Z5556 u93 93),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R Z2081 u100 100),Z7103,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3319⟩,⟨⟨(R u65 Z418 65),(R Z5045 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1386,(R Z6510 u88 88),Z1386,Z1386⟩,⟨(R u36 (R u12 Z2251 12) 36),Z7288,(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,Z3644⟩,⟨⟨Z663,(R Z5172 u114 114),Z663,Z663⟩,⟨(R u1 Z1672 1),Z6812,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2505 u128 128),Z7599,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3878⟩,⟨⟨Z911,(R Z5344 u109 109),Z911,Z911⟩,⟨Z1931,Z6905,Z1931,Z1931⟩,⟨(R u117 (R u115 Z2864 115) 117),Z7798,(R u117 (R u115 Z2864 115) 117),(R u117 (R u115 Z2864 115) 117)⟩,Z4263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4330,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z972 28),Z5387,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1975,Z6957,Z1975,Z1975⟩,(R u57 Z2947 57)⟩,⟨⟨Z269,Z4927,Z269,Z269⟩,⟨(R u7 Z1148 7),Z5650,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2166,(R Z7191 u88 88),Z2166,Z2166⟩,Z3447⟩,⟨⟨Z486,(R Z5082 u114 114),Z486,Z486⟩,⟨(R u28 (R u12 Z1411 12) 28),Z6739,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z7435 u88 88),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3715⟩,⟨⟨(R u7 Z722 7),(R Z5222 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6850,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u115 (R Z2662 u113 113) 115),(R Z7639 u88 88),(R u115 (R Z2662 u113 113) 115),(R u115 (R Z2662 u113 113) 115)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4430,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z988 28),(R Z5429 u93 93),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u71 Z2013 71),Z7024,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z319 71),Z4953,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1235,(R (R Z5790 u109 109) u114 114),Z1235,Z1235⟩,⟨Z2212,Z7223,Z2212,Z2212⟩,Z3517⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z5108 u93 93),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u62 Z1516 62),Z6758,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2405,Z7499,Z2405,Z2405⟩,Z3780⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z5277 u109 109),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u36 Z1827 36),Z6870,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u115 Z2699 115),(R Z7701 u88 88),(R u115 Z2699 115),(R u115 Z2699 115)⟩,Z4162⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4567 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1047 u53 53),Z5479,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z2044,Z7073,Z2044,Z2044⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R u7 Z343 7),Z4988,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1339 u94 94),Z5850,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2239,Z7265,Z2239,Z2239⟩,Z3570⟩,⟨⟨Z609,Z5148,Z609,Z609⟩,⟨(R u28 Z1611 28),Z6793,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7537,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3859⟩,⟨⟨Z877,(R Z5327 u93 93),Z877,Z877⟩,⟨Z1871,Z6889,Z1871,Z1871⟩,⟨(R u126 Z2812 126),Z7769,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4215⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4688 u114 114),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1102 u54 54),(R Z5584 u93 93),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u57 Z2089 57),(R Z7123 u88 88),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3331⟩,⟨⟨(R u65 Z427 65),Z5060,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1391 u92 92),Z6714,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u12 Z2255 12),Z7302,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3654⟩,⟨⟨(R Z678 u46 46),(R Z5181 u114 114),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u65 Z1698 65),Z6816,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z7607,Z2576,Z2576⟩,Z3882⟩,⟨⟨(R Z915 u114 114),Z5350,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6912,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2888,Z7808,Z2888,Z2888⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4358,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z976,(R Z5394 u109 109),Z976,Z976⟩,⟨(R u7 Z1984 7),Z6978,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2956 121)⟩,⟨⟨Z290,Z4935,Z290,Z290⟩,⟨(R u71 Z1171 71),(R Z5729 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2175,Z7196,Z2175,Z2175⟩,Z3458⟩,⟨⟨(R Z490 u76 76),Z5089,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 Z1416 28),Z6743,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7453,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3722⟩,⟨⟨(R u12 Z765 12),(R Z5233 u93 93),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u115 Z1803 115),Z6857,(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨Z2677,Z7657,Z2677,Z2677⟩,Z4128⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4461,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z999,(R Z5435 u109 109),Z999,Z999⟩,⟨(R u71 Z2021 71),Z7044,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u71 Z326 71),(R Z4960 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1270 121),Z5799,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,Z7234,Z2220,Z2220⟩,Z3524⟩,⟨⟨(R u12 Z555 12),Z5116,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1553,Z6762,Z1553,Z1553⟩,⟨(R u63 Z2413 63),Z7508,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3823⟩,⟨⟨Z811,(R Z5292 u114 114),Z811,Z811⟩,⟨(R u36 Z1831 36),Z6875,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u117 Z2748 117),(R Z7706 u88 88),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z4177⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4610,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1070 u93 93),(R Z5497 u114 114),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2059,Z7077,Z2059,Z2059⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z364 71),Z5014,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1347 28),Z6030,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2243,Z7270,Z2243,Z2243⟩,Z3591⟩,⟨⟨Z625,Z5154,Z625,Z625⟩,⟨(R u28 Z1623 28),Z6799,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2489,Z7559,Z2489,Z2489⟩,Z3863⟩,⟨⟨Z887,(R (R Z5332 u93 93) u109 109),Z887,Z887⟩,⟨(R Z1897 u53 53),Z6894,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u63 Z2833 63),Z7776,(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z4243⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4905,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5611 u114 114),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u121 Z2119 121),Z7146,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3372⟩,⟨⟨Z440,Z5066,Z440,Z440⟩,⟨(R u28 Z1398 28),Z6719,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u36 Z2259 36),Z7326,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3671⟩,⟨⟨Z693,Z5195,Z693,Z693⟩,⟨Z1712,Z6824,Z1712,Z1712⟩,⟨(R Z2585 u54 54),Z7614,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z4052⟩,⟨⟨(R Z940 u51 51),(R Z5367 u114 114),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨Z1953,Z6924,Z1953,Z1953⟩,⟨(R (R Z2904 u54 54) u64 64),Z7823,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,Z4287⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4364,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,Z5401,Z980,Z980⟩,⟨(R u7 Z1992 7),(R Z6988 u88 88),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z294,Z4941,Z294,Z294⟩,⟨Z1193,(R Z5741 u114 114),Z1193,Z1193⟩,⟨Z2185,Z7200,Z2185,Z2185⟩,Z3498⟩,⟨⟨(R u12 Z503 12),(R Z5094 u109 109),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1469 u61 61),Z6748,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u126 Z2390 126),Z7458,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3756⟩,⟨⟨(R u12 Z776 12),Z5240,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u36 Z1819 36),Z6861,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2681,Z7662,Z2681,Z2681⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4514,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1017 u88 88) u92 92),Z5441,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2030,Z7049,Z2030,Z2030⟩,(R u121 Z3048 121)⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4969 u93 93),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1288,Z5814,Z1288,Z1288⟩,⟨Z2225,(R Z7243 u88 88),Z2225,Z2225⟩,Z3534⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z5120,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u63 Z1566 63),Z6784,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z7516 u88 88),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3827⟩,⟨⟨(R u65 Z840 65),Z5314,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1835 36),Z6879,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R (R u117 (R Z2766 u113 113) 117) u125 125),(R Z7712 u88 88),(R (R u117 (R Z2766 u113 113) 117) u125 125),(R (R u117 (R Z2766 u113 113) 117) u125 125)⟩,Z4184⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4651 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1081,(R (R Z5515 u93 93) u114 114),Z1081,Z1081⟩,⟨Z2072,Z7089,Z2072,Z2072⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z387,(R (R Z5030 u109 109) u114 114),Z387,Z387⟩,⟨Z1379,Z6270,Z1379,Z1379⟩,⟨(R u36 Z2247 36),Z7278,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3610⟩,⟨⟨Z652,Z5162,Z652,Z652⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),Z6804,(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2498,(R Z7582 u88 88),Z2498,Z2498⟩,Z3874⟩,⟨⟨Z901,(R Z5338 u93 93),Z901,Z901⟩,⟨(R Z1919 u109 109),Z6898,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2854 117),Z7783,(R u117 Z2854 117),(R u117 Z2854 117)⟩,(R Z4257 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4911,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R Z5619 u114 114),Z1129,Z1129⟩,⟨Z2136,Z7153,Z2136,Z2136⟩,Z3384⟩,⟨⟨(R u12 Z456 12),Z5073,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u28 (R u12 Z1402 12) 28),Z6725,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨Z2269,Z7367,Z2269,Z2269⟩,Z3677⟩,⟨⟨(R Z703 u94 94),(R Z5200 u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1729,(R Z6833 u88 88),Z1729,Z1729⟩,⟨(R u115 Z2646 115),Z7620,(R u115 Z2646 115),(R u115 Z2646 115)⟩,Z4060⟩,⟨⟨Z948,(R Z5374 u109 109),Z948,Z948⟩,⟨Z1963,Z6938,Z1963,Z1963⟩,⟨(R (R Z2926 u88 88) u128 128),Z7828,(R (R Z2926 u88 88) u128 128),(R (R Z2926 u88 88) u128 128)⟩,Z4304⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25518 ok25518)
