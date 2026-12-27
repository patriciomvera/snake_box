import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s32320 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539285) (lf 8560289140584953397286) (lf 90117)) (node (lf 2886000675) (lf 136348770959446) (lf 2886000675) (lf 2886000675)) (node (lf 128107132035271) (lf 82471626653704) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040681643) (lf 8191020978444014092300) (lf 16040681643) (lf 16040681643))) (node (node (lf 42334217805837) (lf 3539327) (lf 8560199085085080240196) (lf 42334217805837)) (node (lf 1433647) (lf 119857237147676) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 134702523793446) (lf 14027448519) (lf 14027448519)) (node (lf 2040053) (lf 8560289126291302236172) (lf 2040053) (lf 2040053))) (node (node (lf 1220629) (lf 102263641554996) (lf 1220629) (lf 1220629)) (node (lf 32439015923739) (lf 139646433148980) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245066907) (lf 720657306387382280) (lf 122610245066907) (lf 122610245066907)) (node (lf 1148553160883421374) (lf 999917874599149590) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 121506840682651) (lf 900825483422728203) (lf 121506840682651) (lf 121506840682651)) (node (lf 9445602264933595480224) (lf 126456722931776) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9445746397715736690848) (lf 792726996127137800) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3244331) (lf 6272640672762163413028) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335431) (lf 3375457) (lf 8560145030894435418160) (lf 1335431)) (node (lf 3020201989) (lf 1117015860944044043) (lf 3020201989) (lf 3020201989)) (node (lf 120410416455883) (lf 14496522248) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523735087) (lf 7674539165976971395084) (lf 8523735087) (lf 8523735087))) (node (node (lf 81605370723245044590002182) (lf 837755301658050588) (lf 1071975472529522768) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 105558888153132) (lf 12819226795) (lf 12819226795)) (node (lf 114912858317001) (lf 1103509463866605616) (lf 114912858317001) (lf 114912858317001)) (node (lf 2039929) (lf 7305703368091958116372) (lf 2039929) (lf 2039929))) (node (node (lf 10256777044238822162438) (lf 119852807651339) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 855786745484361882) (lf 109956934729782) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690034775) (lf 891795194289242120) (lf 53332690034775) (lf 53332690034775)) (node (lf 3514795) (lf 7674611231267590848538) (lf 3514795) (lf 3514795))) (node (node (lf 2214846491) (lf 981894675969933323) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 9150566955237920948296) (lf 14161600707) (lf 14161600707)) (node (lf 56631493189671) (lf 111063023042568) (lf 56631493189671) (lf 56631493189671)) (node (lf 3522871) (lf 855785095276511268) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483200005) (lf 3457393) (lf 118760007991358) (lf 2483200005)) (node (lf 126455045701766) (lf 10469343260) (lf 126455045701766) (lf 126455045701766)) (node (lf 12249124497688531386380) (lf 747678910258659348) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315726385) (lf 8781397853597086302220) (lf 7315726385) (lf 7315726385))) (node (node (lf 1187857) (lf 10469212171) (lf 1187857) (lf 1187857)) (node (lf 105564995960976) (lf 15435874348) (lf 105564995960976) (lf 105564995960976)) (node (lf 5839151171) (lf 1103509465208782916) (lf 5839151171) (lf 5839151171)) (node (lf 9445854496202495295672) (lf 5903651740395191353366) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 118759605059732) (lf 112159246352438) (lf 118759605059732) (lf 118759605059732)) (node (lf 106115691405487) (lf 1117012562409111606) (lf 106115691405487) (lf 106115691405487)) (node (lf 140202833862815) (lf 765699900402040840) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260687) (lf 972891879056736282) (lf 3260687) (lf 3260687))) (node (node (lf 14966579355) (lf 1008918476045942860) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 126450683002964) (lf 1630279) (lf 1630279)) (node (lf 135805726941383) (lf 118760409694216) (lf 135805726941383) (lf 135805726941383)) (node (lf 3522881) (lf 6494019617145101828134) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1630343) (lf 3539321) (lf 1044949475108126800) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 105563585773596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707800064226900869260) (lf 936836691275677728) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 679987) (lf 936849886958714892) (lf 679987) (lf 679987))) (node (node (lf 14027202705) (lf 9328820268) (lf 14027202705) (lf 14027202705)) (node (lf 1387172460461703188) (lf 981890277923356724) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12618104419007622332438) (lf 127557845344360) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1153055660864929980) (lf 8191120063133374562326) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 120409073868947) (lf 139646432886795) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926223028256) (lf 1035930175722389562) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025212121) (lf 909817289648668680) (lf 123710025212121) (lf 123710025212121)) (node (lf 3391773) (lf 972874287273082912) (lf 3391773) (lf 3391773))) (node (node (lf 15100813471) (lf 688139) (lf 15100813471) (lf 15100813471)) (node (lf 1646665) (lf 123159932829786) (lf 1646665) (lf 1646665)) (node (lf 991337) (lf 1044957166320730120) (lf 991337) (lf 991337)) (node (lf 3342667) (lf 972881984257245222) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286731) (lf 3490135) (lf 8191210146121038413866) (lf 286731)) (node (lf 11476967587) (lf 1008926172627337306) (lf 11476967587) (lf 11476967587)) (node (lf 128107668906181) (lf 91267719806984) (lf 128107668906181) (lf 128107668906181)) (node (lf 130857723052202) (lf 828744804203675660) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 112710479126669) (lf 102263641554955) (lf 1044953873959944260) (lf 112710479126669)) (node (lf 7449485359) (lf 126454307012636) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 999890384996515878) (lf 14966972619) (lf 14966972619)) (node (lf 8121147479) (lf 7674539170375017906196) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801122309) (lf 109960223064116) (lf 46732801122309) (lf 46732801122309)) (node (lf 11585104749883086422042) (lf 15435874356) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 999920078253867162) (lf 101165002031112) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 17249018081) (lf 6493992588950267789338) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506572230797) (lf 105558888153099) (lf 121506572230797) (lf 121506572230797)) (node (lf 4765294659) (lf 112163608428616) (lf 4765294659) (lf 4765294659)) (node (lf 6913024035) (lf 101166881308680) (lf 6913024035) (lf 6913024035)) (node (lf 3457325) (lf 7674593222366639472676) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3514795) (lf 972886382974910512) (lf 1597579)) (node (lf 11074289796) (lf 15436144742) (lf 11074289796) (lf 11074289796)) (node (lf 14698537163) (lf 134706147213320) (lf 14698537163) (lf 14698537163)) (node (lf 16040911023) (lf 8781343810401557757964) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433745) (lf 918820094950866972) (lf 1071984269159415912) (lf 1433745)) (node (lf 16040583343) (lf 1116998268757737516) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556881) (lf 108864000188486) (lf 123709085556881) (lf 123709085556881)) (node (lf 206716307144808) (lf 7305793440084505690132) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 12416376981) (lf 1138740) (lf 12416376981) (lf 12416376981)) (node (lf 1564735) (lf 13690830902) (lf 1564735) (lf 1564735)) (node (lf 53332690001951) (lf 1044917583901540360) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211529) (lf 7453277323980437848090) (lf 3211529) (lf 3211529))) (node (node (lf 2080595991) (lf 13422878792) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 136352864600136) (lf 1613893) (lf 1613893)) (node (lf 131407277777123) (lf 127555697704968) (lf 131407277777123) (lf 131407277777123)) (node (lf 3473723) (lf 936849888569327652) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074117765) (lf 3359091) (lf 936856486981271620) (lf 11074117765)) (node (lf 2617548809) (lf 10469408796) (lf 2617548809) (lf 2617548809)) (node (lf 114912724082829) (lf 1103509461987557396) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657385143260479536) (lf 7674611223571009454092) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 5435957261) (lf 1144000076588236828) (lf 5435957261) (lf 5435957261)) (node (lf 105564995960976) (lf 105557411676212) (lf 105564995960976) (lf 105564995960976)) (node (lf 119860928987282) (lf 999907976779907142) (lf 119860928987282) (lf 119860928987282)) (node (lf 1007725) (lf 7231844335302459260950) (lf 1007725) (lf 1007725))) (node (node (lf 50031738724379) (lf 9060401206) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200686117023) (lf 16643981366) (lf 140200686117023) (lf 140200686117023)) (node (lf 1008928926708908190) (lf 882793492458504200) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227925) (lf 8781650062872800903194) (lf 3227925) (lf 3227925))) (node (node (lf 1318945) (lf 13691347020) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 15435874388) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 936857579513495560) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227973) (lf 7674638259462424887334) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1138699) (lf 3391869) (lf 130856380727406) (lf 1138699)) (node (lf 12550791339) (lf 8043681221830785957916) (lf 12550791339) (lf 12550791339)) (node (lf 1695823) (lf 1103478676735262756) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 7674701295563557027852) (lf 2007251) (lf 2007251))) (node (node (lf 1812111379) (lf 123151745122315) (lf 1812111379) (lf 1812111379)) (node (lf 30239992635415) (lf 109956800512052) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885001) (lf 693631310173929480) (lf 16711885001) (lf 16711885001)) (node (lf 14093884496544902529086) (lf 882806692101259286) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8043618172539877081226) (lf 102260219002891) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691389105) (lf 9371954898024021098554) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025179297) (lf 765703198936973320) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178785) (lf 891813892027105312) (lf 3178785) (lf 3178785))) (node (node (lf 15100813469) (lf 136347495596043) (lf 15100813469) (lf 15100813469)) (node (lf 57729796874311) (lf 139652607492186) (lf 57729796874311) (lf 57729796874311)) (node (lf 136355080093896) (lf 5903624713299868942348) (lf 136355080093896) (lf 136355080093896)) (node (lf 3490125) (lf 8191237165519779430438) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 882806693846089776) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 1117012563415990362) (lf 12013854883) (lf 12013854883)) (node (lf 1044953874296258756) (lf 134703328296968) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 893005) (lf 8559964867118130970636) (lf 893005) (lf 893005))) (node (node (lf 918813498284261508) (lf 136348502523915) (lf 8781587036667273412678) (lf 918813498284261508)) (node (lf 4228243495) (lf 105557411659820) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 101166881923120) (lf 16040845519) (lf 16040845519)) (node (lf 8523800631) (lf 6493992585651732906004) (lf 8523800631) (lf 8523800631))) (node (node (lf 10537312389) (lf 112155286732811) (lf 10537312389) (lf 10537312389)) (node (lf 105015911276715) (lf 918836583665713206) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305051) (lf 118757188075528) (lf 15101305051) (lf 15101305051)) (node (lf 3195139) (lf 828753601236353050) (lf 3195139) (lf 3195139))) (node (node (lf 103914386137229) (lf 12885426187) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033746499) (lf 981894675970031688) (lf 5033746499) (lf 5033746499)) (node (lf 1859779) (lf 909823886718533640) (lf 1859779) (lf 1859779)) (node (lf 3391797) (lf 7010528450110397169700) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 8191291214212866113584) (lf 7158066364012550996100)) (node (lf 3691307043) (lf 16643981323) (lf 3691307043) (lf 3691307043)) (node (lf 44535388921925) (lf 1103490769752735756) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773452463) (lf 6272631652368769122316) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1695883) (lf 85767544340491) (lf 1695883) (lf 1695883)) (node (lf 4362477615) (lf 13422362668) (lf 4362477615) (lf 4362477615)) (node (lf 941365585509941392) (lf 134705745166440) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303956185305) (lf 8560172037099036901396) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14564139159) (lf 139647037456436) (lf 14564139159) (lf 14564139159)) (node (lf 35738356211759) (lf 126450682986550) (lf 35738356211759) (lf 35738356211759)) (node (lf 105784551419033653416149022) (lf 882790193923571720) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178765) (lf 936849887898239002) (lf 3178765) (lf 3178765))) (node (node (lf 6375596055) (lf 1144024265575612488) (lf 6375596055) (lf 6375596055)) (node (lf 11953832472922519257092) (lf 1035940071327039564) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407277777095) (lf 909831583300042760) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244351) (lf 972881984123027492) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221798021) (lf 3506547) (lf 936857586492899398) (lf 13221798021)) (node (lf 7046750217) (lf 981870486713974812) (lf 7046750217) (lf 7046750217)) (node (lf 121510062301381) (lf 936831193717538838) (lf 121510062301381) (lf 121510062301381)) (node (lf 958547) (lf 7453277316283856453644) (lf 958547) (lf 958547))) (node (node (lf 3288604689) (lf 3624239115) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 442420) (lf 3959857203) (lf 3959857203)) (node (lf 1531287650685190164) (lf 1103509465611436106) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2105565) (lf 6272631657866327261206) (lf 2105565) (lf 2105565))) (node (node (lf 85232590957989897410068490) (lf 119856096297014) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1144019871287689390) (lf 8265006138411358617658) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1144036915530023070) (lf 999887084514967560) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3277079) (lf 828752502127362080) (lf 3277079) (lf 3277079))) (node (node (lf 53330676293649) (lf 9060401236) (lf 53330676293649) (lf 53330676293649)) (node (lf 113812943986883) (lf 1008926169741606998) (lf 113812943986883) (lf 113812943986883)) (node (lf 9076870068535266164902) (lf 936859778536783880) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260743) (lf 882806693175001126) (lf 3260743) (lf 3260743)))) (node (node (node (lf 614411) (lf 3506557) (lf 972891881472655422) (lf 614411)) (node (lf 26941055131661) (lf 8486421093999130017820) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 1103496268921569316) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 8560181039900245147660) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 360459) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 13422362676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 765688905285599240) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204310388959) (lf 7674728322658879438870) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 15944730714125) (lf 1008908580172857402) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557171377) (lf 109964048269376) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709890896033) (lf 882796790993436680) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326241) (lf 8560172043696106668064) (lf 3326241) (lf 3326241))) (node (node (lf 12953329809) (lf 119852807929867) (lf 12953329809) (lf 12953329809)) (node (lf 44535120437257) (lf 139653412798566) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355080093896) (lf 6493920523659648335884) (lf 136355080093896) (lf 136355080093896)) (node (lf 3244369) (lf 8560181054193896308774) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 3244383) (lf 999900284157935664) (lf 1335429)) (node (lf 8338730055520019054755) (lf 1144034161448697946) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 134703730999304) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 6493947545257412608012) (lf 1957999) (lf 1957999))) (node (node (lf 385041) (lf 85770967089180) (lf 8781650087062056714310) (lf 385041)) (node (lf 11879702695) (lf 112155286749228) (lf 11879702695) (lf 11879702695)) (node (lf 5436448841) (lf 936845487771353136) (lf 5436448841) (lf 5436448841)) (node (lf 17114800375) (lf 7305658332095684329492) (lf 17114800375) (lf 17114800375))) (node (node (lf 47832446984211) (lf 9328820276) (lf 47832446984211) (lf 47832446984211)) (node (lf 855787295844221098) (lf 981890277923356726) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101304989) (lf 765694402843820040) (lf 15101304989) (lf 15101304989)) (node (lf 3318163) (lf 828755800259641370) (lf 3318163) (lf 3318163))) (node (node (lf 8117414157133615939724) (lf 1144019866924613643) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13624713411) (lf 1144024264971305032) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616135) (lf 1044931877552914440) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522869) (lf 7305703376888051138596) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630585349) (lf 3342703) (lf 1071975470382039088) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 1117019160485757030) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928820162629) (lf 999876090942701580) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449944145) (lf 7305658327697637818380) (lf 7449944145) (lf 7449944145))) (node (node (lf 1433759) (lf 981870489734168604) (lf 1433759) (lf 1433759)) (node (lf 401453) (lf 688172) (lf 401453) (lf 401453)) (node (lf 1728595) (lf 118760007491646) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812360920) (lf 7674755343157132083220) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14564139169) (lf 102263909990454) (lf 14564139169) (lf 14564139169)) (node (lf 69823216705591) (lf 126450683002934) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025195727) (lf 118757590777864) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326221) (lf 8560172040397571784730) (lf 3326221) (lf 3326221))) (node (node (lf 12819112095) (lf 981896878013235276) (lf 12819112095) (lf 12819112095)) (node (lf 918844288368394372) (lf 123158993305676) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608413863) (lf 1044939574134423560) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408193) (lf 972891879727824932) (lf 3408193) (lf 3408193)))) (node (node (node (lf 319495) (lf 3424633) (lf 1071965575314260038) (lf 319495)) (node (lf 7046832137) (lf 1144000075715231772) (lf 7046832137) (lf 7046832137)) (node (lf 121509793800333) (lf 909811795379175450) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007699) (lf 8560081960708442816524) (lf 1007699) (lf 1007699))) (node (node (lf 11879456909) (lf 105557411594251) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 900822184887795764) (lf 12550824083) (lf 12550824083)) (node (lf 65427317907479) (lf 1071971068376105040) (lf 65427317907479) (lf 65427317907479)) (node (lf 2007229) (lf 7674593214670058078230) (lf 2007229) (lf 2007229))) (node (node (lf 120407060603027) (lf 126452897726518) (lf 120407060603027) (lf 120407060603027)) (node (lf 1144019321196232862) (lf 8265042167208377647162) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 193520556818464) (lf 101166075904008) (lf 193520556818464) (lf 193520556818464)) (node (lf 3195163) (lf 7674593220167616217120) (lf 3195163) (lf 3195163))) (node (node (lf 10625756967207516225552) (lf 119856096297044) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8486430125394151096454) (lf 15435874390) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274569) (lf 999913472794427400) (lf 7047274569) (lf 7047274569)) (node (lf 3162443) (lf 118759605190694) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1663115) (lf 3408255) (lf 7674737355146901635140) (lf 1663115)) (node (lf 11068262641749675245580) (lf 10469687324) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6375989319) (lf 1044925281758674980) (lf 6375989319) (lf 6375989319)) (node (lf 1108019663920054450) (lf 972891878117212172) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14161207443) (lf 136347495268363) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 126450682986548) (lf 16711688377) (lf 16711688377)) (node (lf 12765696388194831515674) (lf 909804095508938760) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1153061708850118878) (lf 8191246163922941165590) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1279038238836817932) (lf 1035930177937129530) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 141300197630113) (lf 119859653066816) (lf 141300197630113) (lf 141300197630113)) (node (lf 9445746397716005191888) (lf 118758396182536) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3309863) (lf 8781587015776552484896) (lf 3309863) (lf 3309863))) (node (node (lf 8265006124671624773776) (lf 704523) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 114912455614661) (lf 134705744666728) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040960171) (lf 7305577262904345001996) (lf 16040960171) (lf 16040960171)) (node (lf 3391829) (lf 8781587019075087368230) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 8781650069469870669862) (lf 155653)) (node (lf 3422871587) (lf 139647037456470) (lf 3422871587) (lf 3422871587)) (node (lf 128107668906183) (lf 134700912082952) (lf 128107668906183) (lf 128107668906183)) (node (lf 15235375275) (lf 8559955859918876213260) (lf 15235375275) (lf 15235375275))) (node (node (lf 80999653353768227677749252) (lf 85770966892555) (lf 972891881875308612) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 9150566931048665137180) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 101166210834470) (lf 14966989007) (lf 14966989007)) (node (lf 2023543) (lf 8781650055176219508748) (lf 2023543) (lf 2023543))) (node (node (lf 46731190509587) (lf 102258474123275) (lf 46731190509587) (lf 46731190509587)) (node (lf 11585104751532957909034) (lf 14630469684) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610245001371) (lf 738671705165299720) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249067257) (lf 6272613645666841002010) (lf 17249067257) (lf 17249067257))) (node (node (lf 86322065875085) (lf 918839882200645643) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602264933327044768) (lf 136352327729216) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9445746396616225063072) (lf 101166478606344) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3309867) (lf 6494001601647080685604) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597575) (lf 3408225) (lf 7674728336952530599984) (lf 1597575)) (node (lf 3557072901) (lf 1144037459715145824) (lf 3557072901) (lf 3557072901)) (node (lf 13893214411) (lf 122053643190280) (lf 13893214411) (lf 13893214411)) (node (lf 13503584176538181550126) (lf 972862191302819852) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1187979) (lf 837755296490422283) (lf 8560289163674697580624) (lf 1187979)) (node (lf 16040452267) (lf 1008911876090232876) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573325) (lf 1103512762401538096) (lf 123709085573325) (lf 123709085573325)) (node (lf 1693419988264583272) (lf 972874286467776532) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 84023517546408279781031942) (lf 119856096297012) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559227) (lf 981894675969933366) (lf 12953559227) (lf 12953559227)) (node (lf 69825498701915) (lf 936831191234035720) (lf 69825498701915) (lf 69825498701915)) (node (lf 3547567) (lf 972870988335497242) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 981894679258415176) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 123158724870216) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 114361557975048) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359035) (lf 882806693040783396) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 999903583229689918) (lf 4630683653)) (node (lf 126455515504774) (lf 85765531271196) (lf 126455515504774) (lf 126455515504774)) (node (lf 114912724082885) (lf 101165002874900) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315529777) (lf 6494019602851450667020) (lf 7315529777) (lf 7315529777))) (node (node (lf 1140957193) (lf 1116978478555529244) (lf 1140957193) (lf 1140957193)) (node (lf 12886352046) (lf 16643981356) (lf 12886352046) (lf 12886352046)) (node (lf 5839151123) (lf 936857581996605510) (lf 5839151123) (lf 5839151123)) (node (lf 1040507) (lf 7010456384819777716246) (lf 1040507) (lf 1040507))) (node (node (lf 118759605141654) (lf 112155286749195) (lf 118759605141654) (lf 118759605141654)) (node (lf 106115691405471) (lf 15033172022) (lf 106115691405471) (lf 106115691405471)) (node (lf 140202699612367) (lf 792721498568917000) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293455) (lf 8191291202118238208026) (lf 3293455) (lf 3293455))) (node (node (lf 12819095703) (lf 13690830855) (lf 12819095703) (lf 12819095703)) (node (lf 47834058006599) (lf 14630469716) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805726941351) (lf 999906875724562440) (lf 135805726941351) (lf 135805726941351)) (node (lf 3547567) (lf 828755801064947750) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4899020805) (lf 3187075) (lf 1071971072872398928) (lf 4899020805)) (node (lf 10994466657705893576714) (lf 8486367050803601473564) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8707854109071898132620) (lf 999887086058979360) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 111830139851395718072385586) (lf 999900281742016524) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 936845490254913676) (lf 5771722763) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 11363716796102272647188) (lf 12885426228) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136904298930377) (lf 130856380227694) (lf 136904298930377) (lf 136904298930377)) (node (lf 2089087) (lf 972874286601994262) (lf 2089087) (lf 2089087))) (node (node (lf 6862900449933387776138) (lf 864793387331960843) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926222913568) (lf 12482953274) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025212113) (lf 936838887815544840) (lf 123710025212113) (lf 123710025212113)) (node (lf 3440925) (lf 8560081971703559094304) (lf 3440925) (lf 3440925))) (node (node (lf 123708011454623) (lf 1138772) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120453701) (lf 9150593986731289870426) (lf 44535120453701) (lf 44535120453701)) (node (lf 860233) (lf 1071978764487606280) (lf 860233) (lf 860233)) (node (lf 3391821) (lf 8191210143922015158310) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548875) (lf 3359067) (lf 7674755355251759988778) (lf 548875)) (node (lf 12013838499) (lf 14630469643) (lf 12013838499) (lf 12013838499)) (node (lf 128107668971721) (lf 134701985955848) (lf 128107668971721) (lf 128107668971721)) (node (lf 129757540335786) (lf 7010438364923710062604) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 112710479093893) (lf 112159246352395) (lf 8560289157077627813956) (lf 112710479093893)) (node (lf 3154468903) (lf 136349911810076) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 1044926381270302758) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 7674566191972782178324) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182836931262867980292) (lf 109955995041803) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105016045559979) (lf 16643981364) (lf 105016045559979) (lf 105016045559979)) (node (lf 999920078253801626) (lf 882786895388639240) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 17249018049) (lf 7453223280784909303834) (lf 17249018049) (lf 17249018049))) (node (node (lf 88521223348365) (lf 981890277923356683) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 8486421118188385828936) (lf 5033730115) (lf 5033730115)) (node (lf 1594330349826490402) (lf 855780690384781320) (lf 1594330349826490402) (lf 1594330349826490402)) (node (lf 3506477) (lf 972868789983297572) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335443) (lf 3195235) (lf 8560181059691454447664) (lf 1335443)) (node (lf 11074289796) (lf 15435874315) (lf 11074289796) (lf 11074289796)) (node (lf 14698504387) (lf 1103463281961631756) (lf 14698504387) (lf 14698504387)) (node (lf 17114718415) (lf 6493974566855176880140) (lf 17114718415) (lf 17114718415))) (node (node (lf 1695889) (lf 918820090991050763) (lf 8781695136252470034526) (lf 1695889)) (node (lf 1450033) (lf 1144019866924613676) (lf 1450033) (lf 1450033)) (node (lf 123709085524113) (lf 114361558327376) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303956299993) (lf 7674728321559367811092) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14563860629) (lf 126452897726516) (lf 14563860629) (lf 14563860629)) (node (lf 35738356244535) (lf 1117004865827602486) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701903) (lf 720660604922314760) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227913) (lf 7674638252865355120666) (lf 3227913) (lf 3227913))) (node (node (lf 4228112411) (lf 13422362635) (lf 4228112411) (lf 4228112411)) (node (lf 46734143692867) (lf 139651399532616) (lf 46734143692867) (lf 46734143692867)) (node (lf 128108608643271) (lf 130854232637448) (lf 128108608643271) (lf 128108608643271)) (node (lf 3506491) (lf 118759605174308) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 3391859) (lf 118760410644548) (lf 13221601413)) (node (lf 7046750245) (lf 1035913683047710748) (lf 7046750245) (lf 7046750245)) (node (lf 112713566560397) (lf 747680009770287126) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657385143260282928) (lf 8560054939110678544396) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 2214731785) (lf 9060122668) (lf 2214731785) (lf 2214731785)) (node (lf 12886352016) (lf 5637586996) (lf 12886352016) (lf 12886352016)) (node (lf 1531287650685304900) (lf 1103509465343000646) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 208915397509228) (lf 7674566193072293806102) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 85231410240267290920763402) (lf 5771804683) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200551866543) (lf 17046683702) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144037465621479582) (lf 891800691847462920) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3162391) (lf 6125057710773940551712) (lf 3162391) (lf 3162391))) (node (node (lf 53328528793629) (lf 1035940073810214988) (lf 53328528793629) (lf 53328528793629)) (node (lf 98531217785703672605851654) (lf 16643981396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 118760543928328) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162439) (lf 972874287675736102) (lf 3162439) (lf 3162439)))) (node (node (node (lf 106507) (lf 3416479) (lf 1071984267011932264) (lf 106507)) (node (lf 12550758563) (lf 109961632350236) (lf 12550758563) (lf 12550758563)) (node (lf 5436465227) (lf 792723702625468452) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 8191210129628363997196) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 123154631229484) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 109956934729780) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354476007624) (lf 720652908340805640) (lf 136354476007624) (lf 136354476007624)) (node (lf 14093884496544902398014) (lf 891813891356016662) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1286173) (lf 102263641784378) (lf 1286173) (lf 1286173)) (node (lf 106115691389089) (lf 126456320278586) (lf 106115691389089) (lf 106115691389089)) (node (lf 141302345490641) (lf 792724797103849480) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211553) (lf 936849888300892192) (lf 3211553) (lf 3211553))) (node (node (lf 106113677893777) (lf 139647037456468) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535120453641) (lf 126458870415456) (lf 44535120453641) (lf 44535120453641)) (node (lf 16644907238) (lf 6051198665889813790732) (lf 16644907238) (lf 16644907238)) (node (lf 3539277) (lf 8560172046994641551398) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1106053) (lf 3539291) (lf 891813893100847152) (lf 1106053)) (node (lf 15235080355) (lf 1117012562409111563) (lf 15235080355) (lf 15235080355)) (node (lf 1044953874766045382) (lf 108859503460360) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 892973) (lf 6051225687487578062860) (lf 892973) (lf 892973))) (node (node (lf 918820095555379338) (lf 85770967023644) (lf 999917877820375110) (lf 918820095555379338)) (node (lf 7449468967) (lf 5771788332) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 1103489672657010736) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 7674584206371291693076) (lf 7986798679) (lf 7986798679))) (node (node (lf 85771907383428) (lf 112159514787892) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015911276699) (lf 1008908577555300406) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853197) (lf 999880487445102600) (lf 14832853197) (lf 14832853197)) (node (lf 3227907) (lf 7453232287984164061210) (lf 3227907) (lf 3227907))) (node (node (lf 6936696433977169445004) (lf 12886040640) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5570617411) (lf 13422461000) (lf 5570617411) (lf 5570617411)) (node (lf 1859747) (lf 936845484885409800) (lf 1859747) (lf 1859747)) (node (lf 3424565) (lf 828759099465662500) (lf 3424565) (lf 3424565)))) (node (node (node (lf 872488965) (lf 3244399) (lf 8560226095687728234544) (lf 872488965)) (node (lf 3691372583) (lf 16644137080) (lf 3691372583) (lf 3691372583)) (node (lf 44535388921869) (lf 909804098797781004) (lf 44535388921869) (lf 44535388921869)) (node (lf 1144045712428351662) (lf 6272640659568023879692) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1302663) (lf 85771235786780) (lf 1302663) (lf 1302663)) (node (lf 401455) (lf 1117002666804314156) (lf 401455) (lf 401455)) (node (lf 1008921229322190992) (lf 127555697860712) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303956185273) (lf 7674737328758622568468) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12416458901) (lf 139646432870411) (lf 12416458901) (lf 12416458901)) (node (lf 69823350956087) (lf 139646433132598) (lf 69823350956087) (lf 69823350956087)) (node (lf 105785658228184424664121374) (lf 891797393312530440) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195149) (lf 999900282681540634) (lf 3195149) (lf 3195149))) (node (node (lf 6375858207) (lf 112155823800331) (lf 6375858207) (lf 6375858207)) (node (lf 112713432342661) (lf 13690912844) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407277777063) (lf 936853181466918920) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277119) (lf 8560145024297365651492) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1105927) (lf 3252619) (lf 118760544862278) (lf 1105927)) (node (lf 3288637449) (lf 1008892084880850972) (lf 3288637449) (lf 3288637449)) (node (lf 130306155323589) (lf 118757323137046) (lf 130306155323589) (lf 130306155323589)) (node (lf 1007735) (lf 7674638245168773726220) (lf 1007735) (lf 1007735))) (node (node (lf 5436088337) (lf 9328574508) (lf 5436088337) (lf 5436088337)) (node (lf 3959873587) (lf 126450682740788) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470535) (lf 118761215451216) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105533) (lf 7231862349700968775702) (lf 2105533) (lf 2105533))) (node (node (lf 102815008792731) (lf 123151745204235) (lf 102815008792731) (lf 102815008792731)) (node (lf 1144019871287689374) (lf 105565599039546) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1843297) (lf 747687700647411720) (lf 1843297) (lf 1843297)) (node (lf 3293463) (lf 6494001599448057430048) (lf 3293463) (lf 3293463))) (node (node (lf 10625612834976808796176) (lf 5772050443) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 127007083520195) (lf 14630469718) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870067985174806694) (lf 118760812396552) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342663) (lf 891813892429758502) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1155211) (lf 3539325) (lf 8560226103384309628990) (lf 1155211)) (node (lf 24741897609229) (lf 85767679016988) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 936838890701586468) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 8781541968785162420236) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 1138732) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 13690830900) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12765696389844703002698) (lf 792710503452475400) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 140204310388927) (lf 972885281718435862) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 18143888187405) (lf 12483354682) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557171361) (lf 112163071557696) (lf 106115557171361) (lf 106115557171361)) (node (lf 141302345441489) (lf 891803990382395400) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211559) (lf 8191246169420499304480) (lf 3211559) (lf 3211559))) (node (node (lf 15100813457) (lf 123154362794070) (lf 15100813457) (lf 15100813457)) (node (lf 57729259970569) (lf 139654620758136) (lf 57729259970569) (lf 57729259970569)) (node (lf 16644907208) (lf 828743704692031500) (lf 16644907208) (lf 16644907208)) (node (lf 3260753) (lf 972891879862042662) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1597573) (lf 3277151) (lf 1044936280431722544) (lf 1597573)) (node (lf 1351717) (lf 15033491552) (lf 1351717) (lf 1351717)) (node (lf 12175202411205714526218) (lf 134704133701640) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8523735143) (lf 828747003226963980) (lf 8523735143) (lf 8523735143))) (node (node (lf 647185) (lf 85770967105564) (lf 8560226109981379395658) (lf 647185)) (node (lf 12819243183) (lf 123151745204268) (lf 12819243183) (lf 12819243183)) (node (lf 6510223437) (lf 134704671359024) (lf 6510223437) (lf 6510223437)) (node (lf 16712130791) (lf 7674593213570546450452) (lf 16712130791) (lf 16712130791))) (node (node (lf 47832447049751) (lf 9060401204) (lf 47832447049751) (lf 47832447049751)) (node (lf 855787295844221082) (lf 1008911876090232886) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832738461) (lf 792716001010696200) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 7010528444612839030810) (lf 3350935) (lf 3350935))) (node (node (lf 8117414155484147122316) (lf 918844280247222283) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14161584323) (lf 8265123239698251857992) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616103) (lf 104465953177608) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359031) (lf 7674638258362913259556) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3375473) (lf 882809992917844030) (lf 1409392645)) (node (lf 127005338427555) (lf 1117019160754192486) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535388872717) (lf 1103509461450686476) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449944113) (lf 7453232280287582666764) (lf 7449944113) (lf 7449944113))) (node (node (lf 1695903) (lf 1008892084880637963) (lf 1695903) (lf 1695903)) (node (lf 4362477613) (lf 704556) (lf 4362477613) (lf 4362477613)) (node (lf 5839167571) (lf 1103509464806129726) (lf 5839167571) (lf 5839167571)) (node (lf 9445854497302812360888) (lf 972891878654083092) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101165808402580) (lf 105562176487478) (lf 101165808402580) (lf 101165808402580)) (node (lf 69823216705567) (lf 139646433148982) (lf 69823216705567) (lf 69823216705567)) (node (lf 140202833862875) (lf 1044919782924828680) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162383) (lf 7453376403172240179226) (lf 3162383) (lf 3162383))) (node (node (lf 14966595743) (lf 981896874993221643) (lf 14966595743) (lf 14966595743)) (node (lf 109964384813188) (lf 126457528238156) (lf 109964384813188) (lf 109964384813188)) (node (lf 131407143526599) (lf 891820483057057800) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440961) (lf 8560226089090658467876) (lf 3440961) (lf 3440961)))) (node (node (node (lf 581639) (lf 3449251) (lf 936859785516154954) (lf 581639)) (node (lf 1333122667527847972) (lf 7379535384781250838556) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 130305886822541) (lf 936833392740794394) (lf 130305886822541) (lf 130305886822541)) (node (lf 1007667) (lf 8781442889593360089100) (lf 1007667) (lf 1007667))) (node (node (lf 14026940557) (lf 112155286667275) (lf 14026940557) (lf 14026940557)) (node (lf 102266595197074) (lf 12482723892) (lf 102266595197074) (lf 102266595197074)) (node (lf 65426780905495) (lf 122060287156318) (lf 65426780905495) (lf 65426780905495)) (node (lf 1941725) (lf 972868789043773462) (lf 1941725) (lf 1941725))) (node (node (lf 120409073885339) (lf 136348502523958) (lf 120409073885339) (lf 120409073885339)) (node (lf 1581121) (lf 109963645616186) (lf 1581121) (lf 1581121)) (node (lf 1585320401457250336) (lf 855774093314916360) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244315) (lf 972868789714862112) (lf 3244315) (lf 3244315))) (node (node (lf 10805829789) (lf 123154362794068) (lf 10805829789) (lf 10805829789)) (node (lf 1035937878814244998) (lf 16643981398) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 860263) (lf 1044949469739221000) (lf 860263) (lf 860263)) (node (lf 3195211) (lf 999900283486847014) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1155085) (lf 3441023) (lf 972886384317087812) (lf 1155085)) (node (lf 11068532859376786292772) (lf 1035913683047989276) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449731143) (lf 1103512761596231716) (lf 7449731143) (lf 7449731143)) (node (lf 991349) (lf 8191291194421656813580) (lf 991349) (lf 991349))) (node (node (lf 12013756563) (lf 139646432804875) (lf 12013756563) (lf 12013756563)) (node (lf 16644571321) (lf 136347495596084) (lf 16644571321) (lf 16644571321)) (node (lf 122610379350171) (lf 118756651139080) (lf 122610379350171) (lf 122610379350171)) (node (lf 1153061708850118846) (lf 972891878788300822) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 88521223397525) (lf 1116994971229945914) (lf 88521223397525) (lf 88521223397525)) (node (lf 7121298999747529801888) (lf 9150566950839874437184) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8302034753247350751392) (lf 999890383049900040) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3457321) (lf 1044953871544025120) (lf 3457321) (lf 3457321))) (node (node (lf 1335331) (lf 1138774) (lf 1335331) (lf 1335331)) (node (lf 119310502125765) (lf 134699569741832) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906463915) (lf 7453151215494289850380) (lf 15906463915) (lf 15906463915)) (node (lf 3424597) (lf 999917875672891430) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 548869) (lf 3408215) (lf 999900283755282474) (lf 548869)) (node (lf 6644097059) (lf 139646433148939) (lf 6644097059) (lf 6644097059)) (node (lf 119311039013061) (lf 134701180551176) (lf 119311039013061) (lf 119311039013061)) (node (lf 130857723248842) (lf 8781316788803793485836) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 81000833945388945089052676) (lf 9060122635) (lf 8191291225207982391364) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 123155772080156) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 134704671277094) (lf 16040730831) (lf 16040730831)) (node (lf 8523817079) (lf 8781695091172493295628) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801122323) (lf 102263909990452) (lf 46732801122323) (lf 46732801122323)) (node (lf 11585104751532957909018) (lf 1117012562409111604) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 120410684874907) (lf 747678904554258440) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249067233) (lf 7674566195271317061658) (lf 17249067233) (lf 17249067233))) (node (node (lf 103914386186389) (lf 105558753935371) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445602263833815416992) (lf 139650862661696) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1859683) (lf 855777391849848840) (lf 1859683) (lf 1859683)) (node (lf 3375405) (lf 828753601907441700) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204363) (lf 3440993) (lf 972885283463266352) (lf 1204363)) (node (lf 11074289796) (lf 1144037459110920203) (lf 11074289796) (lf 11074289796)) (node (lf 13758980291) (lf 134705073340424) (lf 13758980291) (lf 13758980291)) (node (lf 17114718439) (lf 8191048000041778364428) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187975) (lf 900805692213133323) (lf 8781695128555888640080) (lf 1187975)) (node (lf 12819226791) (lf 12885426220) (lf 12819226791) (lf 12819226791)) (node (lf 123709085573321) (lf 107764488511556) (lf 123709085573321) (lf 123709085573321)) (node (lf 1693419988264583272) (lf 8191147083631627206676) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 86871553228934) (lf 1105972) (lf 86871553228934) (lf 86871553228934)) (node (lf 12685107357) (lf 1008916274136809526) (lf 12685107357) (lf 12685107357)) (node (lf 53332690001999) (lf 118757322309640) (lf 53332690001999) (lf 53332690001999)) (node (lf 3383707) (lf 8191120065332397817882) (lf 3383707) (lf 3383707))) (node (node (lf 4228128799) (lf 1008916274136809483) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 9150593976835685220424) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 14497021960) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391803) (lf 891813892295540772) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3506545) (lf 891820490707484740) (lf 4630814725)) (node (lf 1035923583015338118) (lf 85767544537116) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301387) (lf 1103490770289606676) (lf 121510062301387) (lf 121510062301387)) (node (lf 7047094321) (lf 7305676342096147333132) (lf 7047094321) (lf 7047094321))) (node (node (lf 2214731789) (lf 1144000076319801372) (lf 2214731789) (lf 2214731789)) (node (lf 11879694480) (lf 17046683692) (lf 11879694480) (lf 11879694480)) (node (lf 14698569923) (lf 1103496271203270726) (lf 14698569923) (lf 14698569923)) (node (lf 1007707) (lf 8191048005539336503318) (lf 1007707) (lf 1007707))) (node (node (lf 118759605141652) (lf 9060384822) (lf 118759605141652) (lf 118759605141652)) (node (lf 140200686117051) (lf 1144037459110920246) (lf 140200686117051) (lf 140200686117051)) (node (lf 140202699612319) (lf 101165807435784) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326223) (lf 8560226083593100328986) (lf 3326223) (lf 3326223))) (node (node (lf 14966579351) (lf 13691314252) (lf 14966579351) (lf 14966579351)) (node (lf 56630687899719) (lf 1117012562409111636) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 1044942872669356040) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178821) (lf 828759099599880230) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4899086345) (lf 3219847) (lf 122060287705182) (lf 4899086345)) (node (lf 10994520702000933650442) (lf 900805693018800156) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8707854107422429315212) (lf 1103509462792863776) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023669) (lf 7305766414088694906892) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 119852807585803) (lf 1204243) (lf 1204243)) (node (lf 1387172460461588500) (lf 1035933474257109044) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101272265) (lf 1103509466953613406) (lf 15101272265) (lf 15101272265)) (node (lf 69826438225983) (lf 8191147084731138834454) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 8043492070650799079562) (lf 918836587625283642) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691421881) (lf 119859250413626) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025179345) (lf 118758261948424) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490077) (lf 8781442900588476366880) (lf 3490077) (lf 3490077))) (node (node (lf 10805813393) (lf 126452897726548) (lf 10805813393) (lf 10805813393)) (node (lf 57729259987013) (lf 126458467762266) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032777) (lf 5534689831825006821388) (lf 8121032777) (lf 8121032777)) (node (lf 3440973) (lf 7674728331454972461094) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 972891880130478122) (lf 286739)) (node (lf 15235063971) (lf 14630871130) (lf 15235063971) (lf 15235063971)) (node (lf 972891882211819716) (lf 16443179016) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 130857051963562) (lf 7231799293808627335180) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 702640716170477700) (lf 9060384779) (lf 972891882009526342) (lf 702640716170477700)) (node (lf 4228243499) (lf 139648446742556) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 909820591472197674) (lf 14966972615) (lf 14966972615)) (node (lf 8523800679) (lf 8191075026037589147668) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182981046450943836164) (lf 109960491499572) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105016045559963) (lf 17046683700) (lf 105016045559963) (lf 105016045559963)) (node (lf 990912328639266970) (lf 891794094777597960) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17248821441) (lf 7674584209669826576410) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914654638221) (lf 1008911876090232843) (lf 103914654638221) (lf 103914654638221)) (node (lf 5570601027) (lf 9150503904843137646664) (lf 5570601027) (lf 5570601027)) (node (lf 1892579) (lf 882802288551657480) (lf 1892579) (lf 1892579)) (node (lf 3522861) (lf 8560036937906308562980) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597587) (lf 3309923) (lf 8781541988576371720240) (lf 1597587)) (node (lf 1351812) (lf 15436177510) (lf 1351812) (lf 1351812)) (node (lf 8043708269824413548682) (lf 1103472078054785036) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114718383) (lf 7674566187574735667212) (lf 17114718383) (lf 17114718383))) (node (node (lf 1302667) (lf 918820095219302428) (lf 1302667) (lf 1302667)) (node (lf 3288719405) (lf 918844280247222316) (lf 3288719405) (lf 3288719405)) (node (lf 1008921229322191048) (lf 14497022075) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 136905775456473) (lf 972885281584218132) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12416458903) (lf 136348502523956) (lf 12416458903) (lf 12416458903)) (node (lf 35738356244527) (lf 119852807913526) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825498701855) (lf 747682203089190920) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260681) (lf 8191147086930162090010) (lf 3260681) (lf 3260681))) (node (node (lf 6375596059) (lf 1117002667811340360) (lf 6375596059) (lf 6375596059)) (node (lf 46734412161093) (lf 9150620998433449492552) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608643239) (lf 882809985133166600) (lf 128108608643239) (lf 128108608643239)) (node (lf 3522875) (lf 999900283352629284) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 3424627) (lf 999906881764573252) (lf 11074183301)) (node (lf 3288653833) (lf 85767544553500) (lf 3288653833) (lf 3288653833)) (node (lf 121509793849485) (lf 101165137092630) (lf 121509793849485) (lf 121509793849485)) (node (lf 1657385142991847472) (lf 8781415867995595816972) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 3288473609) (lf 3490021387) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 5771804724) (lf 1466419) (lf 1466419)) (node (lf 1531287650685304852) (lf 936859781019861066) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2105589) (lf 8191075027137100775446) (lf 2105589) (lf 2105589))) (node (node (lf 85232590831888008332066826) (lf 119855827861558) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200551866527) (lf 1144040757645852726) (lf 140200551866527) (lf 140200551866527)) (node (lf 9371954918371161129118) (lf 909815090625380360) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211543) (lf 6272631663363885400096) (lf 3211543) (lf 3211543))) (node (node (lf 53328528777233) (lf 1117004866834595916) (lf 53328528777233) (lf 53328528777233)) (node (lf 98531217821735768226848774) (lf 17046683732) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8781695141208057757862) (lf 999907975236206600) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211591) (lf 8560081975002093977638) (lf 3211591) (lf 3211591)))) (node (node (node (lf 221195) (lf 3441021) (lf 8191237178713918963774) (lf 221195)) (node (lf 837765199679471754) (lf 9150485866255372320796) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436465223) (lf 101166076616740) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 7453376395475658784780) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 360455) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 981894675969933364) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 738667307118723080) (lf 1794139) (lf 1794139)) (node (lf 141304358887647) (lf 999900282413105174) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 18143888236565) (lf 102260353220619) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691323553) (lf 136351925076026) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025113761) (lf 101166210138120) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244321) (lf 972881983854592032) (lf 3244321) (lf 3244321))) (node (node (lf 123705863938193) (lf 139646433132555) (lf 123705863938193) (lf 123705863938193)) (node (lf 57729259986953) (lf 136354475212896) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638249672) (lf 6124985642184786214924) (lf 15638249672) (lf 15638249672)) (node (lf 3178833) (lf 972886382303821862) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138821) (lf 3162463) (lf 936849889374634032) (lf 1138821)) (node (lf 12013887651) (lf 1144034161180262490) (lf 12013887651) (lf 12013887651)) (node (lf 1044953874766045380) (lf 134703462531080) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 7315497005) (lf 6125012663782550487052) (lf 7315497005) (lf 7315497005))) (node (node (lf 918820095354028164) (lf 85764859985931) (lf 1044953874094161990) (lf 918820095354028164)) (node (lf 7449600047) (lf 426028) (lf 7449600047) (lf 7449600047)) (node (lf 6510223439) (lf 1103490772168654896) (lf 6510223439) (lf 6510223439)) (node (lf 7986798647) (lf 6494001592850987663380) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 9060384820) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 12482723894) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853149) (lf 738672804676943880) (lf 14832853149) (lf 14832853149)) (node (lf 3260675) (lf 8191102050933888303130) (lf 3260675) (lf 3260675))) (node (node (lf 8117288054694580748428) (lf 1116998269764829248) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 6644359235) (lf 13422477384) (lf 6644359235) (lf 6644359235)) (node (lf 1892455) (lf 118759067353096) (lf 1892455) (lf 1892455)) (node (lf 3473717) (lf 7010555471708161441828) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 999917876343980080) (lf 1409359877)) (node (lf 6912663591) (lf 17046757502) (lf 6912663591) (lf 6912663591)) (node (lf 59928551710789) (lf 936825696159399948) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976937) (lf 828753600296828940) (lf 7449976937) (lf 7449976937))) (node (node (lf 1433735) (lf 85770967367708) (lf 1433735) (lf 1433735)) (node (lf 4362477615) (lf 13690830892) (lf 4362477615) (lf 4362477615)) (node (lf 1008921229322158224) (lf 130854232744046) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303956054201) (lf 972886381095862292) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14563942549) (lf 102263641554998) (lf 14563942549) (lf 14563942549)) (node (lf 69823350956063) (lf 119852807929910) (lf 69823350956063) (lf 69823350956063)) (node (lf 105785658228184424395685918) (lf 909811792090447880) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244301) (lf 8191210137324945391642) (lf 3244301) (lf 3244301))) (node (node (lf 10805829787) (lf 112159514853452) (lf 10805829787) (lf 10805829787)) (node (lf 112163609419970) (lf 1117004865827684428) (lf 112163609419970) (lf 112163609419970)) (node (lf 135805324288199) (lf 118760006991880) (lf 135805324288199) (lf 135805324288199)) (node (lf 3350935) (lf 7674728330355460833316) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73735) (lf 3375481) (lf 999907981276201030) (lf 73735)) (node (lf 7046832165) (lf 10469425180) (lf 7046832165) (lf 7046832165)) (node (lf 114912724033677) (lf 765696607303057434) (lf 114912724033677) (lf 114912724033677)) (node (lf 974931) (lf 972874285930905612) (lf 974931) (lf 974931))) (node (node (lf 5436219409) (lf 102258474057739) (lf 5436219409) (lf 5436219409)) (node (lf 3691405347) (lf 139646432886836) (lf 3691405347) (lf 3691405347)) (node (lf 47834326425623) (lf 999913474338046032) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007277) (lf 828753600967917590) (lf 2007277) (lf 2007277))) (node (node (lf 120407194837147) (lf 1105974) (lf 120407194837147) (lf 120407194837147)) (node (lf 9371810785588751483038) (lf 900822185827434554) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 53332689952801) (lf 765702099425329160) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326231) (lf 828753601639006240) (lf 3326231) (lf 3326231))) (node (node (lf 10625756950164884652048) (lf 119855827861588) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 127007486189767) (lf 1117012562409111638) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908841) (lf 1044946171204288520) (lf 1908841) (lf 1908841)) (node (lf 3424585) (lf 909828290939273254) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1269899) (lf 3359103) (lf 999917877283504190) (lf 1269899)) (node (lf 59926403964965) (lf 10469670940) (lf 59926403964965) (lf 59926403964965)) (node (lf 6375989323) (lf 134704671260708) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 8191264172823892541452) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 126453166161964) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 5772050484) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765696389844703002650) (lf 101164465094664) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 140204310257855) (lf 8191237156723686408214) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1279039888305635348) (lf 12482723851) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115288670369) (lf 12885590080) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709622460577) (lf 909818389160312840) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227943) (lf 972891879459389472) (lf 3227943) (lf 3227943))) (node (node (lf 15101075617) (lf 123151745466379) (lf 15101075617) (lf 15101075617)) (node (lf 57729796874249) (lf 134701181263908) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960227) (lf 7010429357724455305228) (lf 16040960227) (lf 16040960227)) (node (lf 3342673) (lf 8191291208715307974694) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 7453340386469849055280) (lf 1138823)) (node (lf 3557072931) (lf 15033171979) (lf 3557072931) (lf 3557072931)) (node (lf 12175256455500821782538) (lf 14496473096) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 7449927727) (lf 7010456379322219577356) (lf 7449927727) (lf 7449927727))) (node (node (lf 647199) (lf 85765531074571) (lf 999917878491463760) (lf 647199)) (node (lf 16040468655) (lf 442412) (lf 16040468655) (lf 16040468655)) (node (lf 6510223433) (lf 118759067967536) (lf 6510223433) (lf 6510223433)) (node (lf 17114783975) (lf 8191102047635353419796) (lf 17114783975) (lf 17114783975))) (node (node (lf 10256632915856606773254) (lf 5771788299) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 855787295844155546) (lf 12885426230) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1008927827197264028) (lf 101165136265224) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3449251) (lf 7305676349792728727578) (lf 3449251) (lf 3449251))) (node (node (lf 8117414157133615890572) (lf 109956800512011) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15235326147) (lf 119860189937736) (lf 15235326147) (lf 15235326147)) (node (lf 57731273252903) (lf 107764488110088) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408183) (lf 972874287541518372) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483134469) (lf 3408241) (lf 891817192172601406) (lf 2483134469)) (node (lf 95668720124038) (lf 1144040758250029158) (lf 95668720124038) (lf 95668720124038)) (node (lf 59928820162573) (lf 1071933684980760588) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449747505) (lf 8191102043237306908684) (lf 7449747505) (lf 7449747505))) (node (node (lf 1695919) (lf 1008892087766876188) (lf 1695919) (lf 1695919)) (node (lf 532529) (lf 14630469676) (lf 532529) (lf 532529)) (node (lf 6107603027) (lf 1103490773510832196) (lf 6107603027) (lf 6107603027)) (node (lf 9445854497302812229816) (lf 8191291198819703324692) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 118757994446996) (lf 105557411676171) (lf 118757994446996) (lf 118757994446996)) (node (lf 96114251527134608588390430) (lf 1008926169741606966) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025195679) (lf 738678302235164680) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211535) (lf 7674755346455666966554) (lf 3211535) (lf 3211535))) (node (node (lf 10671579287) (lf 981896878281670732) (lf 10671579287) (lf 10671579287)) (node (lf 112163408068740) (lf 136353133035596) (lf 112163408068740) (lf 112163408068740)) (node (lf 131407143526567) (lf 909834881834975240) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473729) (lf 999917875538673700) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1237127) (lf 3473785) (lf 118761215950928) (lf 1237127)) (node (lf 1333122666856742920) (lf 102265050841116) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 8707854109071898132676) (lf 1103509462390210586) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811091) (lf 882806691430170636) (lf 811091) (lf 811091))) (node (node (lf 11879587985) (lf 9060384812) (lf 11879587985) (lf 11879587985)) (node (lf 29140480991253) (lf 1035930175722176564) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856248672326) (lf 122060287205470) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1941693) (lf 8191102048734865047574) (lf 1941693) (lf 1941693))) (node (node (lf 120407194820755) (lf 136347495350283) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738356162593) (lf 112162668904506) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457250336) (lf 882795691481792520) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277083) (lf 8191102054232423186464) (lf 3277083) (lf 3277083))) (node (node (lf 106113677910173) (lf 123154631229524) (lf 106113677910173) (lf 106113677910173)) (node (lf 1035941177416278150) (lf 17046683734) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8121032807) (lf 122060286967816) (lf 8121032807) (lf 8121032807)) (node (lf 3244363) (lf 1044936279760633894) (lf 3244363) (lf 3244363)))) (node (node (node (lf 42333143965709) (lf 3473791) (lf 8560181070686570725444) (lf 42333143965709)) (node (lf 11068532859376786292748) (lf 1144000075715493916) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449862223) (lf 1103478676869480486) (lf 7449862223) (lf 7449862223)) (node (lf 958549) (lf 8781587004781436207116) (lf 958549) (lf 958549))) (node (node (lf 14161240211) (lf 9060139060) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 704564) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 999876089398525960) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153061708849987774) (lf 8191291199919214952470) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 88521223397517) (lf 1144016568994218042) (lf 88521223397517) (lf 88521223397517)) (node (lf 9445602264933595545776) (lf 123158187999296) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9445746397716005191840) (lf 1044926379994693640) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3162411) (lf 1071975469308297248) (lf 3162411) (lf 3162411))) (node (node (lf 2617548835) (lf 126452897726550) (lf 2617548835) (lf 2617548835)) (node (lf 128106595147973) (lf 134700106678280) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040878283) (lf 7674512144379207122956) (lf 16040878283) (lf 16040878283)) (node (lf 3473749) (lf 1044953871946678310) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 155659) (lf 3424599) (lf 7453340383171314171946) (lf 155659)) (node (lf 11208532131) (lf 1008926169741606923) (lf 11208532131) (lf 11208532131)) (node (lf 128107132035269) (lf 134701314785288) (lf 128107132035269) (lf 128107132035269)) (node (lf 130857723248810) (lf 5682272791614206427148) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 81000834017446539126980612) (lf 9060139019) (lf 8560226106682844512324) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 8486511165991677591580) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 118758396878886) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 7231799298206673846292) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801187861) (lf 105557411659787) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751532957843482) (lf 15033172020) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 999920078253867210) (lf 792714901499052040) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 17249067201) (lf 6272631660065350516762) (lf 17249067201) (lf 17249067201))) (node (node (lf 103914386186381) (lf 105562176667712) (lf 103914386186381) (lf 103914386186381)) (node (lf 1597507) (lf 8043699260418551283784) (lf 1597507) (lf 1597507)) (node (lf 6913024067) (lf 909820588183601160) (lf 6913024067) (lf 6913024067)) (node (lf 3391789) (lf 7305658340891777351716) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335435) (lf 3490145) (lf 8191237171017337569328) (lf 1335435)) (node (lf 1351842) (lf 1144037459983581280) (lf 1351842) (lf 1351842)) (node (lf 14698520779) (lf 134705744510984) (lf 14698520779) (lf 14698520779)) (node (lf 16040911055) (lf 8559982881516640485388) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302673) (lf 900805696709787676) (lf 1071978771601277022) (lf 1302673)) (node (lf 16040452263) (lf 1035933474257109036) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556937) (lf 107764488560708) (lf 123709085556937) (lf 123709085556937)) (node (lf 206716307161204) (lf 936849887495585812) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10805764245) (lf 425995) (lf 10805764245) (lf 10805764245)) (node (lf 12953559197) (lf 13422362678) (lf 12953559197) (lf 12953559197)) (node (lf 69825498701911) (lf 999881586956746760) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178761) (lf 8781415875692177211418) (lf 3178761) (lf 3178761))) (node (node (lf 6375612447) (lf 1008916277022687304) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 126457259802696) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118569510) (lf 122058139484168) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3440955) (lf 909828290805055524) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3539313) (lf 909834889216999492) (lf 10000375941)) (node (lf 3288653861) (lf 85767678754844) (lf 3288653861) (lf 3288653861)) (node (lf 130306155323595) (lf 936830094205911060) (lf 130306155323595) (lf 130306155323595)) (node (lf 1657385143260479568) (lf 7453250294686092181516) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 3288473613) (lf 1144000075715018763) (lf 3288473613) (lf 3288473613)) (node (lf 105564995960976) (lf 102258474139700) (lf 105564995960976) (lf 105564995960976)) (node (lf 14698569875) (lf 118760544362566) (lf 14698569875) (lf 14698569875)) (node (lf 1007675) (lf 7010483406417541988374) (lf 1007675) (lf 1007675))) (node (node (lf 1269787) (lf 5637586955) (lf 1269787) (lf 1269787)) (node (lf 140200686117039) (lf 15435874358) (lf 140200686117039) (lf 140200686117039)) (node (lf 1144037465621479630) (lf 855771894291628040) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3195157) (lf 8781587012478017601562) (lf 3195157) (lf 3195157))) (node (node (lf 14966841503) (lf 13690830859) (lf 14966841503) (lf 14966841503)) (node (lf 56630687883331) (lf 15033172052) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805189808295) (lf 909835981346619400) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195205) (lf 7305703377987562766374) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740205138888510980100) (lf 3375485) (lf 127557845844072) (lf 9740205138888510980100)) (node (lf 11745452195) (lf 900805693153017884) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898083468) (lf 1103473179177041956) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007267) (lf 7453340366678639755276) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 119856096297004) (lf 1543675923) (lf 1543675923)) (node (lf 34638307680279) (lf 918844280247222324) (lf 34638307680279) (lf 34638307680279)) (node (lf 16711950553) (lf 666609712007053320) (lf 16711950553) (lf 16711950553)) (node (lf 14093884496544902529118) (lf 855785094336987158) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8043618172539944263818) (lf 102263641767994) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691421873) (lf 123157785346106) (lf 106115691421873) (lf 106115691421873)) (node (lf 141302345490649) (lf 1044925280483049480) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522845) (lf 882806692772347936) (lf 3522845) (lf 3522845))) (node (node (lf 12953329821) (lf 136348502523988) (lf 12953329821) (lf 12953329821)) (node (lf 40136939708425) (lf 136354072559706) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915977) (lf 5682263784414951669772) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457357) (lf 972885282792177702) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 8191291210914331230250) (lf 548883)) (node (lf 11476983971) (lf 1035947770123173978) (lf 11476983971) (lf 11476983971)) (node (lf 1044949476249747652) (lf 134702925594632) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941613) (lf 7453160222693544607756) (lf 1941613) (lf 1941613))) (node (node (lf 7526974222789667537028) (lf 9060401163) (lf 8560226107782356140102) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 9371981903129110954012) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 101166881873968) (lf 16040714439) (lf 16040714439)) (node (lf 8523800663) (lf 6125057704176870785044) (lf 8523800663) (lf 8523800663))) (node (node (lf 10537312403) (lf 112159246352436) (lf 10537312403) (lf 10537312403)) (node (lf 103916399583387) (lf 1144040757645852724) (lf 103916399583387) (lf 103916399583387)) (node (lf 999919527894007962) (lf 936830091722391560) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162371) (lf 6272640667264605274138) (lf 3162371) (lf 3162371))) (node (node (lf 121506840682637) (lf 12886007872) (lf 121506840682637) (lf 121506840682637)) (node (lf 6644342851) (lf 109956934828104) (lf 6644342851) (lf 6644342851)) (node (lf 15504007331) (lf 891809487940616200) (lf 15504007331) (lf 15504007331)) (node (lf 3375413) (lf 6494019616045590200356) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597603) (lf 3424615) (lf 972891880533131312) (lf 1597603)) (node (lf 1368103) (lf 16644104312) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 1103478675124649996) (lf 1679437) (lf 1679437)) (node (lf 140203773452495) (lf 8781370831999322030092) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1433739) (lf 85770967351324) (lf 1433739) (lf 1433739)) (node (lf 35737416622125) (lf 1008916274136809516) (lf 35737416622125) (lf 35737416622125)) (node (lf 8265082710607389065360) (lf 122058139721822) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 136905775456441) (lf 8191237155624174780436) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14563942551) (lf 136347495333899) (lf 14563942551) (lf 14563942551)) (node (lf 69823350956091) (lf 688182) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451415) (lf 101165404733448) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326217) (lf 882806692369694746) (lf 3326217) (lf 3326217))) (node (node (lf 4228112407) (lf 1117002668079775816) (lf 4228112407) (lf 4228112407)) (node (lf 97926090784102505085681668) (lf 13690896460) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726957799) (lf 891817184522125320) (lf 135805726957799) (lf 135805726957799)) (node (lf 3162431) (lf 1044936279626416164) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13221666949) (lf 3473779) (lf 1071964475802632260) (lf 13221666949)) (node (lf 7046832167) (lf 85767678771228) (lf 7046832167) (lf 7046832167)) (node (lf 130305886871693) (lf 1103489670912180246) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657384043480219696) (lf 7231916387398939181068) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 5435957257) (lf 9328558124) (lf 5435957257) (lf 5435957257)) (node (lf 3691421747) (lf 119852807667764) (lf 3691421747) (lf 3691421747)) (node (lf 12544308434414017740820) (lf 999910175803162698) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105581) (lf 8560009908611962896406) (lf 2105581) (lf 2105581))) (node (node (lf 85232590957989897477251082) (lf 119852807667723) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864796144299262110) (lf 7527136375461634375738) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1144037465621381278) (lf 118757993480200) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3227927) (lf 6493992592248802672672) (lf 3227927) (lf 3227927))) (node (node (lf 53330676293661) (lf 1144026463994478603) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217821735768159698950) (lf 1144040757645852756) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076843046387410583718) (lf 1044943972181000200) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227975) (lf 855785095410728998) (lf 3227975) (lf 3227975)))) (node (node (node (lf 352267) (lf 3473789) (lf 972886383914434622) (lf 352267)) (node (lf 26941055131685) (lf 112160655638556) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 1103490771363348516) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 8191246158425383026700) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 1105964) (lf 10403094675) (lf 10403094675)) (node (lf 11437260579116744491030) (lf 1008916274136809524) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232909905947) (lf 747674506507681800) (lf 52232909905947) (lf 52232909905947)) (node (lf 141304358756543) (lf 8191210135125922136086) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 18143888236557) (lf 981886982408585274) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197744817) (lf 139650460008506) (lf 141300197744817) (lf 141300197744817)) (node (lf 123709890961617) (lf 855775192826560520) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277089) (lf 8781505950983259668512) (lf 3277089) (lf 3277089))) (node (node (lf 123708011454621) (lf 119855827861590) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729796874309) (lf 136354877866086) (lf 57729796874309) (lf 57729796874309)) (node (lf 136355080093896) (lf 6272559594774731063308) (lf 136355080093896) (lf 136355080093896)) (node (lf 3211601) (lf 8191246172719034187814) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204357) (lf 3211615) (lf 118759605272624) (lf 1204357)) (node (lf 15235113123) (lf 1144034160575987723) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 108859906113544) (lf 1663051) (lf 1663051)) (node (lf 1941709) (lf 6272586616372495335436) (lf 1941709) (lf 1941709))) (node (node (lf 253969) (lf 85771235459100) (lf 8560289158177139441734) (lf 253969)) (node (lf 11879702699) (lf 105557411676204) (lf 11879702699) (lf 11879702699)) (node (lf 53331750395977) (lf 1103496269726875696) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986667575) (lf 828753600833699860) (lf 7986667575) (lf 7986667575))) (node (node (lf 47830836371475) (lf 5637570571) (lf 47830836371475) (lf 47830836371475)) (node (lf 102816351084699) (lf 918839882200645686) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305037) (lf 747680004065902600) (lf 15101305037) (lf 15101305037)) (node (lf 3293443) (lf 6494019610548032061466) (lf 3293443) (lf 3293443))) (node (node (lf 8117414157133615939732) (lf 1144019867529101376) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13356277955) (lf 1117002666804428872) (lf 13356277955) (lf 13356277955)) (node (lf 57731273482311) (lf 999895880608120840) (lf 57731273482311) (lf 57731273482311)) (node (lf 3506485) (lf 7231916400593078714404) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483101701) (lf 3309935) (lf 1044953872617766960) (lf 2483101701)) (node (lf 30239724199971) (lf 17046683659) (lf 30239724199971) (lf 30239724199971)) (node (lf 42336231399437) (lf 936825696562053132) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976913) (lf 7231871351402665394188) (lf 7449976913) (lf 7449976913))) (node (node (lf 1695879) (lf 85767678558219) (lf 1695879) (lf 1695879)) (node (lf 4362477613) (lf 5772050476) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229187940496) (lf 936853183950094398) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 136904835801273) (lf 8191246162823429537812) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14564139157) (lf 102258474139659) (lf 14564139157) (lf 14564139157)) (node (lf 34638576148527) (lf 704566) (lf 34638576148527) (lf 34638576148527)) (node (lf 105785658223678075989245982) (lf 936833390257324040) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260685) (lf 7674728324857902694426) (lf 3260685) (lf 3260685))) (node (node (lf 10805829783) (lf 112155958018059) (lf 10805829783) (lf 10805829783)) (node (lf 918844288368394372) (lf 119860458373196) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805324288167) (lf 999903577189629960) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375425) (lf 972886382169604132) (lf 3375425) (lf 3375425)))) (node (node (node (lf 188423) (lf 3408249) (lf 1044943977549987910) (lf 188423)) (node (lf 7046733833) (lf 1035913683047727132) (lf 7046733833) (lf 7046733833)) (node (lf 130306155323533) (lf 101165405528090) (lf 130306155323533) (lf 130306155323533)) (node (lf 974899) (lf 8191147079233580695564) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 102263909990444) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 864793387331960884) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 1103509466014089296) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007261) (lf 7305658333195195957270) (lf 2007261) (lf 2007261))) (node (node (lf 102814874558611) (lf 1138742) (lf 102814874558611) (lf 102814874558611)) (node (lf 1144019871287591070) (lf 8043681238323460374586) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 193520556818512) (lf 792723697592205320) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162395) (lf 7305658338692754096160) (lf 3162395) (lf 3162395))) (node (node (lf 87046201075363972919820304) (lf 119852807913483) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 927851487757353094) (lf 15033172054) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8121032807) (lf 118761215098888) (lf 8121032807) (lf 8121032807)) (node (lf 3457353) (lf 936849888703545382) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1400971) (lf 3383707) (lf 1044953873557291070) (lf 1400971)) (node (lf 26941055082509) (lf 1035913683047972892) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 1103509463061299236) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 8560199054298754662412) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 136348502523948) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503480342) (lf 688180) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12765696389844702937114) (lf 891789696731021320) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 140203773386943) (lf 8560172038198548529174) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1279039888305635340) (lf 12483387450) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 141300197695665) (lf 12885606464) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345375905) (lf 936839987327189000) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260711) (lf 8560226086891635212320) (lf 3260711) (lf 3260711))) (node (node (lf 123708011454609) (lf 1106006) (lf 123708011454609) (lf 123708011454609)) (node (lf 12101532530700077023240) (lf 16443179131) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040960203) (lf 7231790286609372577804) (lf 16040960203) (lf 16040960203)) (node (lf 3375445) (lf 8560226090190170095654) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204359) (lf 3342687) (lf 972881984928333872) (lf 1204359)) (node (lf 3557138469) (lf 1117015861950873696) (lf 3557138469) (lf 3557138469)) (node (lf 12175256455500754599946) (lf 16443441160) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8523735119) (lf 7453178237092054122508) (lf 8523735119) (lf 8523735119))) (node (node (lf 647215) (lf 85771235541020) (lf 1044953874765250640) (lf 647215)) (node (lf 11745452199) (lf 12482723884) (lf 11745452199) (lf 11745452199)) (node (lf 101553310987325458780586000) (lf 999895882152001584) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 139654621749478) (lf 8781397857995132813332) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 10256777031044682629126) (lf 119855827861556) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 846779546229620890) (lf 918844280247222326) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1826911) (lf 882787994900283400) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 7453250302382673575962) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 109960223178824) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 8486484168583169130568) (lf 13624729795) (lf 13624729795)) (node (lf 61029808365639) (lf 108863999754248) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424567) (lf 8560081973902582349860) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3441009) (lf 936853188446388286) (lf 4630618117)) (node (lf 1035923583015338118) (lf 1144050653854679160) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124497688531386436) (lf 1071933685383413772) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315726417) (lf 8560036924712169029644) (lf 7315726417) (lf 7315726417))) (node (node (lf 7600842271574581133446) (lf 10470088732) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362477585) (lf 15033172012) (lf 4362477585) (lf 4362477585)) (node (lf 6107619411) (lf 118760410144836) (lf 6107619411) (lf 6107619411)) (node (lf 9187586568371679461560) (lf 999917874464931860) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 972878685320429716) (lf 109960223064118) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 96114251522628260181950494) (lf 14630469686) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202833862863) (lf 747685501624123400) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244303) (lf 8781559990880253329434) (lf 3244303) (lf 3244303))) (node (node (lf 12819095707) (lf 1008918473160097803) (lf 12819095707) (lf 12819095707)) (node (lf 112163609419908) (lf 704596) (lf 112163609419908) (lf 112163609419908)) (node (lf 127008828350631) (lf 936856480001851400) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506497) (lf 1044953871812460580) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1368199) (lf 3506553) (lf 999913478834339920) (lf 1368199)) (node (lf 1400875) (lf 8043645193033766928412) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 101165808181280) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811059) (lf 909828289194442764) (lf 811059) (lf 811059))) (node (node (lf 14027071633) (lf 5637505035) (lf 14027071633) (lf 14027071633)) (node (lf 1387172460461703204) (lf 105558753935412) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12618104422856248672278) (lf 134705745428584) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1810621) (lf 8560036930209727168534) (lf 1810621) (lf 1810621))) (node (node (lf 120409073901723) (lf 139647037456438) (lf 120409073901723) (lf 120409073901723)) (node (lf 175926223028272) (lf 12482936890) (lf 175926223028272) (lf 175926223028272)) (node (lf 193520556703776) (lf 891802890870751240) (lf 193520556703776) (lf 193520556703776)) (node (lf 3326235) (lf 7674638256163890004000) (lf 3326235) (lf 3326235))) (node (node (lf 123705863954589) (lf 1106004) (lf 123705863954589) (lf 123705863954589)) (node (lf 1035941177349128326) (lf 1144040757645852758) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032777) (lf 127557845188616) (lf 8121032777) (lf 8121032777)) (node (lf 3293515) (lf 1071957877524906022) (lf 3293515) (lf 3293515)))) (node (node (node (lf 42334217707533) (lf 3506559) (lf 7674755369545411149892) (lf 42334217707533)) (node (lf 11068532859376786243596) (lf 8265123215508996046876) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027448523) (lf 101166210785318) (lf 14027448523) (lf 14027448523)) (node (lf 958517) (lf 1071975467966119948) (lf 958517) (lf 958517))) (node (node (lf 7748434236364146507923) (lf 3624304651) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 126450683002932) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066955) (lf 675621309442588680) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153061708313116862) (lf 8560226081394077073430) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 103914654638235) (lf 1144016568389681163) (lf 103914654638235) (lf 103914654638235)) (node (lf 9445602264933595545760) (lf 9371954901322555981888) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9445746397716005126304) (lf 1071947978161569800) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3195179) (lf 8781695102167609573408) (lf 3195179) (lf 3195179))) (node (node (lf 2885984291) (lf 136348502523990) (lf 2885984291) (lf 2885984291)) (node (lf 119311039013063) (lf 134700240912392) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040878251) (lf 972858892767887372) (lf 16040878251) (lf 16040878251)) (node (lf 3490133) (lf 1071975469710950438) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p32320 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf4041423d80be00ac11e522781ce0472912c02d0779488e03a81c12431210602f8840a44306dc05f521f840e08aa3a0c0a701561542050c741014148762728582a437038424080bea433038490bc483017d485601580210249465e8cb8086a4270a74164521186ba074a907c06f234148363e587268e370154038871b23e1211e42387c30f820d8a905c7590f99482602f84010b720f72903c42f096148161c8841ea40703843e751878f9a1f6e43287da8f9f01dc14b80be8e7f02848c3811e8e77028439d873f10c6214c39387cf00ce00141e4520180be0a6405f51ff87e2127a8fcc1ab00da47e28fec0ab23f702f416251f981d60bac8d0424380be090a8fbc033010d47d605582c8a3e311ac02a839123e147ce02a91f187d60f2a8f7c57509691d163a280a0a3db015408f51eb814e02e416251e98e561fc28f3c73b0141212e435884b0cc547961ff84b4a3c7015401c83f300cd1ece41a87b2a2e702848b981d8a3c31d3c3ad5179802202848bc87108f0720743c151df817a12d23e4c8530f911f4e3da87d2a32f465c05051dd8092476e10482248e7b1cf4050517b85fe02848bd814a8e8f00d402a80cb02da019c3a3810aa38b47141b151d9a346074a8ebc0550186020c03391d58e561cd28e9c4bf0a4213d28dec05f23791dde05c877684c301bc13051b98cf646e28e8c2b706c5473e43c87a590d61e928e6c0dd0591472e3fa87b50e710f5e0308481072e0f5a8e4c0d90581471e14c82c8a33701cc06c919aa38b21643dd51c3853208f2352c6a523831b2c42b886b10d146fe3ca877b90861dea8b3c0a122ce019a390c7210ffd46f614c8840a37712dc2ac51b98d0a1a928dbc879101b21ac40651b5880212c28d9c2bd06bd216642d88588e871d0c05051b1901220a443f47f990d61fe28a5c67f05a20b823d1c35f22961e8a8d7c1ef07011bae34785270dd546b616882dea3570b4c19c830490eb21dc43a91568e8f1d1c4328728a353121405f477d90c61df28d3c0bb017a0d628d2c2010b4608e23bac8530ee9468e3b6872b90a61caa8d0c0570142461c091519f90ee1e8a399c8650e65430e33186cb218621228cec7250dd5466e024808c8eff21943bf519983de0e128cbc73b10c61cc238dc7d301421c6c3a251958e7e02828c9c0a107961cfc8c8c8530f9d463e1c884d7079d4636075874aa31701e48c4c47f017d1d2e3a580a08e9f214c3a751878e9e214c39f474b8e82442408e422390c61d2a110c22104462a528c2c0a122cf459c3935183854a460602f823c8ebb20d43ae517f8f961da28bec1a902391d6643287588f97218c3e5517b8eb245e6432873ca2ef1da40ea517581a2074c0509173a2ce1da20b3c07502cd45c61ac829b07091dde05382c08ea31d4441a8776a2df1d2c4318726a2db1dac3bcc8650e8d1c6638c8778a2d70a6c8b4c0d9058908b63bc80a10e321d0a113c227003208b20b4c07501ea05a28b3c8630e7545960548358a2c7017c1528841840e08f238fc71f1081458634286e922bf42f4351515d8036456e0178224a23f1ba4392c8750e4a219e43386ca86a701d40b4435186a602e41a847a1893a177c88f47238e461e8289ed13d0f45084e10882130cf1449e193851b224d456611a8eda8e431c8442f51578d0a1e4a898d1310f45455642b879190d61e428a9c67d097613328a8c1c706aa453e05e854ea2871b2c2ad914310d145361068030a2971c943db51498d221baa8a3c7b70f3721dc3cd51458aae1fe48a1c86b104545060e783608f271b0c375471d8f260d8438e87baa27f21d489ec8770f1d44ee17090ff8d9643fc3c946a78cf61a9a89cc2cf046a0bc2426c84d0cc544de3b187fb90b61fea89ac6990df544ce3fb880b90ee202a898c87710a944be0f78582a25b198c407885b109944ae26e87f7100721dc401512990b61e4a893c1eb01120662865c6672195449619386e0a2470a8413651218c2e144c213845c90771b0c373864710ea21dc41d511f8d4644762ab84b790b2216c41244ad895a02ac25b511b8e061aea88cc69106660bc288bc67d0976132a88ac017005a0eda889c3450635434e1cf90d2a223375c1f48dca8d831c24360510f814e02ac2a447af90c61eba886c06107ad442e3e89109906a1d42883c3d9220b16ac2da8678a20707140925101816202dc01850ff90b621b2106c20b041a19e287ec061090e0f5a87dc0610d721a6c1ef50f9892202fa87bc51708c543d624190f383761522878c70b0d811afe34d86bea1df00b408950ed8a46156a40ac863102943ae28b8466a1d3029405981f8a1cf1a0436050e58d021a6435e50e38ada438624184b4a1bf0b2486ec0b903f1436e06e83750591436624f87cb10c61fb286bc6990d3a17a286ac29d0c65434e03c8487085915de2bb85710dc143462b585630dc1152e03c839921a1151e2a580bb0a8d4346221847f0859433e365835f10d221ac3dc50cd8cd2432e19390c98a361b82863c4f3218b1b2c40590c390ee219a860c20f04d909ee13d90bf8d961e24421886e894b129425580bea17b215485dc87710e942e633d86890d4d42de339866f0b9e1724153823ca16b19ec34586a6a167184c15d864ea1631b1c169832b06050916107829f048942be3628521097e13ca856c2bb0c2609ea351c67b0d45) (ReplayFast.packedGroup 6 0x4bee0838178a5f3109c28352f7826e065a97ac7630ece21648cfc6cb0ca61a9a184c86705a2467c18452f385a20c22977c07100d64bba978d1c10d4d4bbe24d8440a5db1bd418d52eb80da01ac974c1cf02ed4b9e8e992e3101d4b960e4837ea5c7216435352e1897a13e296fc07301ae02fa96ec51b224e0c9c05f807303314b6e289850ca5b30e5c1fd910c905b1694415882ca5af012c0474f3585fe0cfa761cec303524b5a761d2d91d8606c479a52d9835e06ac0d98ec4a5af06b40d58eeea42f06ec06f9216a5ab015c26b88732216048a969c17301054b462c68604a59f031c21b803f010d4b3628c819ca59700e41f383cb2593483403352c787ce4092962c0750a7e14ec05f801f02c91606272857b8b021b442bd52c3835e0bac08e52c1819200fc21d808682cf058c0b380fd0a0d4afe16280bd09614af607082c4a46b164c91a52bb89da152295cc4830a9d170601680f101e60f7c2ddc5bb0b8219e295bc51b01210e8e1d183a10cf145ee037828d22f54ad62ba84aca5670a6c1b492aea56312041ec52af81c20b22956c3fd07b14aae0b781d2a55311bc3ec51f9809a47e442652a786e21b82952c03307e210ec03392a3a3aa0212950c6170c154a7e31586f8a2ef088c8bb529d853a0b12910c05d24414a6e05e84aea533071c1a7529785fe0a343ab877d252e0034132529785fe06ac0a5529586d24a4e14d82c8a5230d0c05f528f8536071c90c50f9838e43e238ac76f0e294a36319928b8b1a182a944c38907914a1e0768124a477070c02e923aa50b075404287330ed54a0e8f683baa4bb124492e5281891a0f7a87cc2a921f149fe24683dca4fb1d2439a527b8b1a173a93cc48d2219497637b925c86070b4418152778876021293ac0a9014e0d3a73bce6d0b3a39da939c481221949c616f87910f720d7a937c3fd221949b62d883dea4d71d4411c5269a2121c52933c6b70be549962ca85f0a4c70e5c886526189ae048a92fc7d922ed49761548632a4b7159425a525982d6044a92bc1c70a91492e925834ea4ab0e5c1ef525380420892928c2fd069d493e2ca83dea49b0bf40a5524b85521be2924c3890795491e05e834ea48b115c04852438a360c9c0cb5241872e0ff41dd523f8c2e1b82913c6f705520d5a90dc4dd1012198a902c55309d547fe1ad82faa3f300ac08951f7872e0eea8f9c6cb0f820d828f6c39d073619e28f3c04908b602428ebc1ad0fb1439638190e48e4b1c9437351ab90d246964138556a33b037c25751978fd221a28c7c6b70be143be00d90eea2c301ac8cb51498d864672883c061220d1c6e239871aa207033c8ff50fb80e2481286fc29123f121de02d91a490e711d48c7474781d21d1a438c06b23ad21be34090fa90db037486f486b8346489a432c0612435218e0d191ec90b711b48f9485380d647da428c6c723552136026822490871b0c8b048398d86452241bc05d2205019e02a806689ef1b1427b44f38d8a13ca0a5c06d0295021e035808684c701bc131414d80da05320a8c06d02a10f2e02d83ca810701ac041441b80e2106a1e4c05b07910f3e02d83ce879b016c1e6414f80da053a11cc0590471048e02b8122823f015c08f412180ae048208ec057023910660388418883b01c420e408580d60212171c67f05c50b8633f82e085cb19fc17244d18cfa1342267c67d099d133633e84cc85bf19fc16f426580de099220fc071083d1b9e36186e686071b1c18144f98d8a13e227ac6c509e90c263638308860f1b1c18343058d8e0c12354c67b0d51132e33e84ca8dd31b0c374483190b62132417c85b105d201e42d88068fab216c3ea479f90b61e7a414c86b10a11f8e43587e28f0f21ac3c3476190d61d82389c8530e251d2642987488fb3218c8f3470f90c61c3a3e1c8630fb11f063e187c08f5b1f0c3d647998f861e623c6c7c30f191d9e3e18766904f20a4413481190522042404c82910111ffe41487fe8fd320a43f4476590521d92415c84310611f9e42187e68faf210c3eb481f90ee20aa3dac7b5107120763da881e8feb1ed43fa458b903a162a41ac81d106d206e41a881a8edf20d43b7471790ca1c5a388c8650e211f1e43287c68d9721cc365486990e21b2a428c8690d95213e43786ca909321b4365466390a2198a416c84f0cc520ae42486628b1720b42c547179056162a008c71700211c5638a80108e271c4c00847118e220042387c70f002145f6075805722f948de0d09236a413120490451c380be470a8d6c67f2359474e36291d28dd71b0c375512380ee448a88dc68122351b0634086c08d7f1a0435f50f18d0243c2871c0df21c510b603c842c812b01cc04a409180e60242120c05f048108fe02f823e84db01dc13650c180ee430235cc6810d710f6603083d8824b0174092408f80e6023a046c0730119024e03980928d771a0435d46bd8d021af20b2c07502c9058e03a816287b701841ed43dd80c20f7287ec39f21f9091602f8244a47b1c14370523b855246a291cc76d03a548de03680e902da052a91ac591006148ce22a84b0a4631e543c4c8430f110656333860a8327065436f8192a1eb15b487a43df80c20f7a3d8c74f0f6148be2b4922d8376153a1c1c6d10dbe0df21bdc3830da60dea3f0c7b50fc148ae398875790c61d5a116c22d047148a603580c704ee)) (q (ReplayFast.packedGroup 6 0x1c2c05780ad06b24f4a44bc957045202c405780ad00ea229c2a488970d320d644598f3320860ce44a88149119122ce4598a090a4e2862459c5210a5e289a456c39122f1225e11480b1015a229c2a48075112e22cc4ee88ad13b1225e1148957114e225c4d3870b0d76239c05880ad0a920b4c03c8073097623ac49c88bd141205242978a2712261bf44948329121a1b6c18284610f4e0ea499049398cfa175405880ad0a921b1c29085271346286437c86190c2612749f0490d8162028c25a48eb8d2e0b4c9f180731cc624344758fda921b12ec33e86c7014601e403b84df1dc22014138884b1dca161494e860c91d702bc05680a300ee0bac802904304e20d6480c929d0df1239e05788e1804e460244bc0b1015a152403a88eb112e239c456c1490a423cca453c229115a2434479870b0d761af44f1893911c21b1c45349a78e1613a435e493980f201cc494840b0812117a494c0b1014601e40398029002a12d41dd845e9227269c33e86c711c227041d693c6921b255c47986db115a1a5c169807900ee2434339860a914f19f499988a6921b1b1c4f1851311c21a0401280270cfa12ec861858505b619e2456c0b1015a01e403a866f0d32153c28748a78976454c26584e9121a041c45683ad114d243648983ad121924169be8558827f07d409f46638cc61ffc26548e18c2a272246bc6330c19234e479867b0d8e255c34586a710ae184c41448cf8a223d32114c2f9146608a446b88d3120a0b4c34588e1112e233c491c10712333e04170490591a61a2c19388e10d4e215c3fc81e700e601d40cc81930a2a04049f688e691af08a446b458b859e0b82114c2f9146608a42c58938913f0c9c03980751245162e3458905043e0b3c7c082de84530be451993e3123208a40138015044a162c768807500ee3c1c057802723020da486d8e308b1702bc0139181014601dc2c5889f1ad2094c1628fc0913f02bc039807704924f2468c8cf106d2436c6c28d4105d605bc44f458b815e028c039807700ea4b7470b4229815e028c1628228877f381c70a82eb1c390c061df86ca84530be45198027002a08a418089290d8e19ec2c58857216a255a2c5c79110520b7c2c542299f2208a470953c98492091c6c050ff843e3e3e87f91ac9da301dc15c8f8e9c633b44718889ea5bb09dc1628f169f2301cc03a827304de38627c0c79910c21a9a494c21f12513d3603c80750a76142a718c07300ee38c40b78f4c937b1b1c4dac67b25e1248e28c81ef0331246619380b1015e02b400e807300ea079c0c9819925ba040428a891922961e5c3cc87ff124626d49f689bc92471b1c33d93ee92331b1c33d89131232248c30a93c89da33e4476882eb1f014fbe30a86caa7db12f426653eb8f2e1ffc26653e98f2e1ffc8a953e7899a0b84784c7991001384e039807700ea384c78382711e114f960f38198a7c702b401281248b5316a433c4f6f839e3dba9f0c84f0e3e191a4a8ca19067225429ebd3d70d454f7e427871f0c954f7636388288b17184c46740118b1600429ecc68b27b14f6e3088868a7871e649e153d985e61a9c9ebc72310c14f5629184f4a3ab00cc03391d510a54f4e0f3837ea7a31c8426653cf82e605b471053cd815e028c16253cb8e3e213a9e4c4bd261b4c3442453c7a666132a9e2c6df07094f0e43086a2a783012c04853bf8d9a4ef610a82170cf14eee03782830e854ee6103823ea76f153c05384b2a76b461c20f53b381c212ca956c39725594ec6075873ea75f01c423a87d8a75b09647ee53ab818e034467553a9808e0b2a9d3c1bf062a058a9d2c0dd274706e405f53a186ea0b0a9cfc0dd273b06ec05f539b891e0f729ccc29705894e5e24084b0a72b0824136487590ea21529c9c4bd09e94e464e283ad13514e3e21984311bed4e3615d90cea71719249c4c71f10b94b2696483c8a70f46dc27a42f78c1a185c21642ef85de195c17b5385806610cc042538389e210629c0c5c5047d4dfe3ae87370109052e0d480eb02954df64138868a6f701dc15080bea6f3434c9bbc6170c0d4dd607380eb1bcd4dce07d83528e7f015c39f53718352052c8f0811ea6df0144115536d8e0a1be2131c28303fe09bc131536b837a4da607a8124a67b121c99e5367837e0c54150834ea6cb0c5489153638652097c18c42cb81b20242161c2cb01520b0a9b0d1290f754d7e2be857f09ca12c29aec5e116154d5e9ab8384a6b742bc2188556a6b30ca49725357a51e160a9a8c4bb26a14d56375855926a7209c43f53518dd613343fd887aa69f139c28c857ca69b1c2c370534b86520dfa9a4c2a106ad4d1e2c28604a68b1244319534381b612ca9a0c70b267f0be435e533d873e0f621dfc76702f10ed61da801b077d4cee427871f0c9d4ce606d8090a66f0e641db5335859e1e6416f53338ffe21a2998c1c90af94cbe2918558a65b12ec3fc84caa6570ea48905329865e0c1a993c06b00de4bf2992c61125dd4c8e167833305e54c863fd84caa63f1e9c894914aa6234c44266531d83de0dfa97cc51325f14c5e28a9316a6371fe429393199046155a98bc15b0a114c5631c86e6a627148c27b53118ffe4c3e42f86a6a61b1fec266530b8d0a1a9a984c8570d4d4c1e15e864ea60b126c981c61108814c06035806f057209f297fc1ed03be02fa97ec2bb04f9) (ReplayFast.packedGroup 6 0x51261238d9486e30dc495754478d321ae2a22c2471af1510e9e1858aa85b189437d511188a612c2836c5d11d2641b48888565026e369a888ce9320da4444a16813707c650446ce5437816a0294162542da0da50b47495391a722277aa16c1371b4544468368e9300c204dc6cf506d8ba23a4c888906ca84702dc0528447096144461f383f107520184a1185652221508e0308137285541b62e88e9307c201848368565026e505ca0090489f033e048a55111826e4152836c3e12221409e83692b3204d4446a0b813720991746a1185d0943f0f8427549db84923ea22e8c5d107c202dc052944313b637041f1943693b750b47dd8a1f13b6510c02e8d250ba20f8403083a909fa444435488570ff2133c26a89f2a88717441f0941707ce0fac1f080b7014a12d484145d187c202dc05280612822508c6e5907b07e21742a20c3e10be550fe32b82e0a87b215c3c8858a9f6f21341248fb69d57018402f8fec9d273a4c0308eab1d66342ca08c3e1282d3aae0308e931d6e3a6c2b28eb49d370f8427e4e93a8220f8475584fd07d63a6c9128e929d37017c1248e9a9d570f84a0883e707d650f47558565282e3ab2a1ed4171d5d50e605b80a50961080e1028203103d0e4e2d18293232a46441e7800f072a0e4c8d082ed05d21a8c40f8854a8233424a088d0102723442a08cd1300ba0f840118013039204f4a1185652822343aa16c3e1016e02942a9849d285a50e425a8d0ea873154ca1c543b87ca36faa1cc49d285a0f8405b80a5287212d46d15439826e50b405b80a507c21274a1bc4b51bad50ce00f80130a36044a96ed2dd1af950be46181cf132950b6a179433026e50b2a1ac7db0ee550cea17849d07c202dc052805f004212d4a18cff3109a09247dc45d1896a42322e6c5d10cda1732a17c49d07c202dc0528061285e12d4759542f893a0f841f384fd1d57505c755542d893a0f8405b80a5284612d482e542ba0a250a61f39048a4fb05cc93e54278d0a1b9aa12c4270c09508e1f08fbb09d550861c88418a76306a49d8541f822604eaa0ec8570f220b7a695c2eb0e9533aea0e8ceb02e234aaa0ec17302da33a293ec08524fa0432a0dd4011b3d5066030805d1a520fa4690511b8d32446aa0bc02300260eeaa0ac54925170c9494554138072019c84cc3b10f8e1ca27ddcfbb2132286c274849d135150461dd8d0b80c2342c1f583f11d51342e0308d0d07c6342aa00c3eb07e241129ffc5e31b9d4fde1238d64a1334fdc84c82f9016a029402f8013004208aca008d791aca091c9ff540f857a3f2aa00c0b5014a017c00980210456503c7c582532801503e05a80a5049209341648f9ca4e30b3c938540b8592363a965c2bd06c53f261c492ca9f8f018402f8d731f0f3e1c1298fc69f13017c6bb8f8904a63f22a02c955046a28a29f7c23512553eee7dd93ef016a02940098021059208aca059405281b091c1248d94a34b4694422540b8026008411580a5016a0b2402f93fd9af24ff47c554059aca3ee41269404a8133fcca03c24d205d501605a801300424abca01c22b1f3950061648fcaa7ff0b246ca53ef85f24fba9fec2531f954fee4f2823512894fe61248f9ca7ef017c00980211f7b37747fd824904563ef29fad2af20694fce4a4891b049a092417582e924e13f8e1998fe2a7e3093481a53ef9f76426483250ab93fa08d44a45099816e02cc84c87030a9d426605b80b30d7a1a642a7509784721d440914db780ba349c1758db6a007425c8008fef0b32400a84bd0ab212e166c84c50ab8b3a168c85553e5a7921e4a9f1c61b0dcd4f268d2887ea7730ccc41c937d86be4c863e08880a5bb091c6cc528b8a2a056c0cb5253816a029416449fb868a23be1918380919727ec465821f11dd48ae28a86e09fef09341248f929f7713a491584e9016e02d4052805f0d6e0be47dd84b5059235dc7fb82591f913eee05b80b5014a004c010822b096a0b249298fbb1f3609646b15253849609246ed522b816e029491584b51b4602d4052824d058a40527d2c0611b3e09247d2522b816e029402f84b51fad48960099252a35f155c401882089fb02dc05284b4888b02dc011844509fa10b2864c72d0fa20fac1e4800500cd410e30086030b913c1e06481ad02e213c493b922b1e0d406628a819ca00b1f243ee43d9a2020f627e0c48f07b13e462c6860c9f1f16e49dc4f4d88963cce1cc842c9e0f03a40b8814c9dc30a2406391949da314041a9421384264602731c08d012238c619290c89c3b13c40a84e15835203ac0914e138a06434a703c28b0471361607c81249a331fec3dd4a27a5fe270250cc1470609282602e81f5027927ee10f892493c7017c11f8027017d277619186e093b31a7437c49c98caa195c9f349c18a3215fa4d3c6dd0d9e46ba4d1c1b926f525de36e86db0332065c023809092af109c23249518a4613ca49cc017244924a61998360922701e403b928a921b19fc7c748eb9ada3f441f38fd291a71a6c464c70b0d7522f628f855a912f225c4bb48b39006137a44bc229112e1c3445988bd09ce1af245ec0b1015e01e403b866d0d361a6446b48b391a628ca44bc8d31466225c4fd48a780f201d428a850a912f225c19382290e1602c405680a3114e1a6445985490df2079c94e838491670c9c03980750a2a4f92453c3270452))) (q (q (ReplayFast.packedGroup 6 0x342610283e7016a029402f94111fa2093416290109a03110c2584cff8362135c08f4cf799ee0fc41f9908e99ef41e41fa907c831b06343704cbd87e632f2653c51308c5305e34484dd10124c3a47bc2bf0202017409d48b9814a004c1d5c18701190ba628d88b8840b081405a80a500c2004c01082c5044a0ba21b8c56f1d510ba684e85d11f8d081603082bf07c202d4052805d182a367c69080e7040a372c1d58d4b0346047c3a7876d06e20ba46e4856f11ee03140688cf71b1e3a84609c377058123de2b7855300c2017469081a3182a075465381731d5233da174c55300c2017469081a301ce047c3a7876d014a004c06982e903a913660b984d88ac301bc100871089b3031404243ab80c204e46e5420580c208146e54393821a0bb63a4875a840b01841c98dc906e2367c15f83e1016e02cc0528023003e004c273813905da08142b085110a2e14646e68165076e10b40478d331b76371c67b80431e0d0bb60308d9f06e204e46a5805d1a42139c2b38dcd09b20dc4382870d00c20e4c6e48c17182602d4052940b0c8618f49788829132a28fc43c835d0dd1081615f806106e2352c1c983e1014a004c2bf851f11ee505c2ea8dbb040a0ba60b58173011a33da102c2bf008601841c98dc901a6017469081a306e2154c073805f1ae6305c609805303aa1db43a4874f021a21ac25d83ab05d20bb426e88051012212c42f82050d5222443894ca780c2017469081a301ce017c6b980b50166329c0ea876d0ed61d3c3ac92c31b5e0d941a782fd061a48dc6994ca780c205cc67b80a5002630760b5808c981b05cc9424393872623de03093fe872701841b883931b951f5e01d80c524f90e4e2ea80610926367c1f083f70fae217435480610d6e15cc05280b70962145c02e8d2100be35cc60a895b05d636bc9598d8f0726329c370439386ca436c47b437187c202dc05284b500c2367c6e583e10046004c1b886b7077619321b8c061143e372a15fc3e1016e029415f84b50726504403083711b3e36741f18da286e350441c983708c9b01843268dbb1b920fbc6e7464d9a5237141f18dda86e3307468542bf8726504415f83710c9a3a1c2ba81371a0119361b8839328220afc0308d9f1b3a35141f185751b450dc632685530726504415f837107c201840d38cff181a34246cf8d9d08f20f8c1c48da30ade34346c18cf51d5206449fa4d838e7202dc0528053003e01ac062803f0e8a0a4414584b11b36360c217808502d605bc9d38d2e9a1b01846cf805d1a3a135c23c80b7016a1f4c40e83cf0a6a16542d186e30c6636aa67fc393057e018467f81371a193aa62b98ea10dc1329e05b80a5194d3a8605b80a508ae12c267fc3710726017460e8cff09ae27da652c28519493a1e09b8d0a9a3f017468f83e31a4534a61f4943a9a230f849c84d0b9a16343a652c28b1b0131161f0805d1a3e0f949338d288c9b0e4c15f805f1ada04dc6824393857e018402f83930c9a3f4c09b8e988c9b0e4c15f8ca50c9a34446228013004208947d24c458ade02d403081371d4231141bb8e869d434abc743c24d1d41344674d864d8c9a0fc41c982bf00c2414409b8eb2994b329432683f128220f8405b80a500c250ac653c6170961329632683f30726344405a80a500c20934162902a911f09dc043464da8220e4c03082bf208a04dc754439387da0fac1f3837128220afc1f080b7014a01847438eab285612d402f8fd1194e329426b81b108f2014c2ba8f6709ce032c447824d13fe0e4c35493890c993aae1f082bf28220f9c1f6813724ce3ac2743c05d1dd204dc7434e938fb6106a6a7c24d1be10dde1bb92a69a230afc610c6b72881307609b82be90871e6417242bf857e0f84011801f0026210c28b8519076e044c610484390860afc1f080b7014a12bc2288c1d184301846888eb507ce3ab260ec2bf07c2210c05b80a5286612ba4f9c1cf0abd210e1b8806100424b1c9fc884320da3edc75548438a3e210c099805f004227cc1f59430908704cc2bd42bf80be0084a1b82bf27f2210c6ca8d79109a4fda421d40900c23aac1269028857f210c1f09437057e0f9c60e83e1282e3a4a60ec05f282e3f9a421c06100be3fb4a1b80612052093415f45778d4645541704373849a405a15fcda51d363444a1b83710a3e0f8405b80a500c20174a248d951b96349423c81b109ae513c2588617183e17544478c1d00be35e4610805d1a4a01846e580530dc20dcc2bb86b30e0a261c6a789ff14060afc1ae83931085513e02f8d79286e36541278ddea8931b4c099857c86e71c3437083730af94fe60308d111d6a0fac75d52c780c2369482983eb20b927ce02e8d4f1bae34942aa84d713e541b60308dca86e350dc1b84e93849a4b1a1b8ce9320da0dc402f802128923f2c42693f8a8933a4c836837100be0084a24884d04a63e2aa24c24d06e150e61f09438a8130fac02f9408a22302dc0529110a7eb007c0098112a1b70aec4ca509d855609347e345d184923e622b5d3f521390dc683685d11d2601841b88dcb1b4a0f8405a805f004235e46eb83e31b8215ac4268d65289e160c86d9448a89f017c6bc870d24a65122a26c2471b25512e43a91b88ad7008c0098517076d0dc68368da507c202dc05284b10ba241b46ee8c1f244a15ac2b1923f1aca017c6bc80b506e2) (ReplayFast.packedGroup 6 0x9026a3c2f70c0d350632793890d5134e60e4855c9a6b45bc0334d2ba50e0512692c2011c0d347e38286fc9a3701340894b6b8bae2daa688c0e101ba15ea685c5d90bbe2fba67ec3eb19ed2eb62f085db175933e65788b93020e29aa674c10726a1313e2f185e11751311607e8ed0984b1a148af86e698430e2c218841898330d641ab8323063d304e2d88fc08a0b03f42828352981b06fc9b445d19f0e09342e84a1f8b66090a022c04507de0ec247bc4890a061532212c6170b22109430248b99482087c524488d83860d5a417c61b0dd221ec3cf882f05e2197c2d2488b83ce0c9c383837e8ae747840a843658096023215fc06d01d606a48bc4205814a004c95b808c8137017415f809b040a0d941f083e7282e3bca1b2c05d1a490afe15f805d013623dc10283e106ca0fac1f684fd24ce3bfa1b8c51b03390d9604d805d057e23dc1f08e9b1a46499ca0c430d8f86106a15fc09b11ee081415f83e1111622341f3830d06ca00d42b785650ae615d42a9805d016e0294370837122223b2477a8e0d0196069c9038c0c86cb0174a0b8c4e861b15942ba80b50166017445c8365034206940d38ec5061a3bba1b2c05d016a02cc76681ad03663b04763830d861a0d941a748b987da15d402e83e11172499c76748b987da0f9c1f0805d1172287c9338ef6943f017468592671c2122e606580350aa630342179438911b026c445820511ee22342b7809b00ba017c68b8bff11ee02d405292251a2a091c6098d1a911b0f848888c4491170f84102809b282e017468f83e707d63bc22b5c4bd099514d637390bd0d4d111601d8c0c861f0af40ec42378aca4aea04dd411013507f62818164813715ac29a88f7057e0814a1b8c2103fa3a6c09c830f1116039c2a98565111a0e240219439034610bc2248237013611e46068cfc846f017c02984451ad608dc67944458346039c02f80d1181a33bc2228cfc911b068c02f8d711b1a370c14280d109ae11e439f488b81ce0f8402f80131a7e350c14284fd0aca35440d8847909ae1cfc9d584492671158625a83c38ade22e20fec2050a6a15ac610830f286e23dc09c82bf01ce017c02983c3111611cc1c881fd1ae235246c68dad050a068c0688d2a83fb039c02f80530086223469f8d431a8e0a140d792c305d61d2c3a693ab0e2215840fe8d4123ba34f2446c04301ce017c02981a3111a362c6b592c305d60a443a6874b0e22158406281fd1b0233cc8ee8d56911b068c1f280e707c2017c02980d1111a35f46b786b706ba0a1c50f920503b1223606881a301ce02dc0528053050a1d2c60184d724b636da445c3e100be014c6a68d751b2236c40d180d1050a0d7450f81d90aa613f21e1c2050a6a15ac610830f286e23dc09c82bf01ce02d402f80530042222c6a68d751b7a36440d183890086034414283c30eb215846c3936504da34d417e816d0295222e47b82050a6a15ac6109437057e02d4059847311160d94446834f0db21b4c36e80a50026398a446c6df0dba0c3c09c80e707c202dc052805f08ca12bc2b2888d1ae236346e1828509ae3524601c1a301a21cfa446c6dd0dbe2232445c20511ee14d42b58c21061e50dc09c82bf07c2222c27e856f0ae6300c37086172871300e36a8c11111b1194688488b88e6039c1f0805f1d3615941b88c251806301c60584458362135c06882850e7d0c3e222830f00e20f8405b80a51116112460c83710969222e18783e1016e0294257888b06e222341d68c10888b0c3c036807100d60f8405b80a517f633a467c8445284612d445cc5730dc10c3e036806b00de02d401088b919d233c4187826c917301b4038801311724ce42248d3487871d341e1873c984315ac29a88f71842193250fc76d0ed21d3c3ec83c38786047a2b5c56b040a0fb41f3853511ee04e41f0941124ce3dc22b5c56b040a0f9c15f853511ee0f8405b80a5143e093425a80cb01ce02d42a985651a96505c0d180e71a721d3c3b681d503b205cc1ad92af1c9d352e2a981a3019602940098d0b1a721d3c60ec76d183a075269cccff2586409a50fc1a3019615ac10283ed07ce0afc29a80e707c2017c27e856509ce287c69c8cff1a163fa269cc5530196029402f80130e9e1db40ea816b011e11542f98fea943f14d42b2855303460afc073820500be504471b8fe902e645dc67f456b840a14d42b583e1282e14d447b820507ce0fac1f690870d6e287a2b5c4e707c20f9c1f583ed0ad533ee48d83c5125515ae2f99417210d14d615f82050202017c67d83eb1a7214d47f98a0924a6501a29ac2bf0202017409e82bf020234e4504856d0aa6081467d80e70a6a08141f580b500be3fec126856a8a6b02d4059805f036211e426b8cff130e1d5440e89490a6a1b8c199835727e63f8269cc3e1016e029425a820519f60fac1f39411210534ce08389d099f70afc080805d027a081467d8dd707c650446e04cfb840a0afc1f080b7014a33ec25a4d2186c6157c684c8270f7d33ee07380b3014a007c00985530ada37740d8847909ae33fc3aa81e9103a22d429884ed02ca34e40b884f119f6374c224808e91ef34241f088f71b4608141f194171b3934362c685d291ef0f8405b80a511ee12d211bc03b00d6039c0d184d9018a1cd4398874f0e261f6411b811c91ef23dc68485751b49342e05b80a52465)) (q (ReplayFast.packedGroup 6 0x4c9e33e93c6a4ef49dc85a52f5864a056c97a53198d321be2988c2cf05bd267628a83251339210e42186caa61f0c8c7f552f58a124bbe33486e0a5ab4cd436552d3820e43ea95bc2cf256d4b1e23f8578a1f7272487d52c589d63f6295bc21b05bd058626381610a114a9e3388c8c899f1e5c3cc87ff0d9619642674ec1820e3b0426752a58cfe4bc26dbcdb70df949f617d813aa4ef0b3ca0e4e5b9cfa396c3228e84a4b744dc8a952458f22489a919c69b0ba5489e8a582e1059e2c52903c0bb06ad195632a8792896f156425b86a2a40b149c5e951e18e063b428eec09b1361471633d867f12590d5615081bf06a947064069318a2f700ac1a951778d021c24370516fa38a1a9a8afc69106661ba28aac1db017d44f638289d8a26b1c1c37c5133a18a4b82889c69d0ba544460de80f502c943ee3538ec590ae1e443fc8ec4a1b7198426650c981be12d2770c3451dc14306414884910ae44a4a1f86a2a13b1a349f150798d361722813c107204d41b626584dd07c6155a822c4bd25c244cc2655027839e162c9b083629e7f12ec79f500b8cca1b8279dc4bb1e7534ae69581429dc31c1c7704feb8d024d327e0d2f3227a46b243ac8750d4d3ede293832f039e4d527d2c10722a53e1e2e985cb0bce44327b8c4a709c615e279fc1071e753cf62f385ca9e771a249884f35a87a42d2783c8010f32162a57dc67b0cfa2bea77fc1b5017d3bde2ce8c249deb1b0c414885723713bce04d89089de31b0c34289b49ddf0af499d4175839e05d2770c6010dfd3b4634c86fc9d9f03bc0894ec9836a07e2763cc6519ca155466b4ec5899a3b0633082e086131b1c18443018cfa041c1804eb5a3821aa2759c52718493ac634492f09d5b01441de4eab835645ea222c0c508893aa606790c89d4301ac7704e9b89064eda743c1b125a9398e1468f349c9f070496245c1891e170238dc0cf0e35352e06e8d4a99fb124c67e488f807a223a694c3ed1a5138760d68e1c92af144c4ab4e4d83d24d3a724c0c924ed390e07093969c6f0a6c9d24e1181d64dc2706c03b25a5381e06492a49ba711cc87d4877851e21da439c05b10e521c60198870935714544d54dc780a2476a610c46b184136be14c8a1e91ef070447b4dad838207f226cc03b09b1363615393809b0f0ccc41c4d83838e489a6bec0db248921ae02b886a90a7030c4294c8d8646444a622c1c118893166381944698ab1c0c89a4c33853e43024d5c15b0a1526760ad85090cee0c7a4bbc06d00de4bca3f5c491054602fa27bc48d25b10bde24d8556812726743628a0b124e0bdc4ce89770d8e1b0c27b8d83085e1b74367807100d601bc28189ab191a30cc3f580931b0e035c06c8315070126ae6c1860f02b631546c392ef14392676493867f0c1e465c3f5c60f0d9e1b6c4938d8305ee13dc035807125de28742208493093207d42c189ab09ca267227bc67f0c1e264427b86cb0f1a316227bc60f1b06264427b87eb0d861b146be8a368fd74bbc3f587670f1a4bac993889489ef264430784f718b34c9c47844f78a3e360c33f860f00da01c43c2878b0f1a1e2440587e90d96381c27b92ef0d8628744bb8a0b18ab14ec0ad897e92ef01b4038806f18b217ec62a47e58d86213a17bc9271b5e1f9417b899112ee361e3f38dd292ef360c36d86cf0c1e01c403592ef088228742498579135625a446f8e070f124c9a3f2cd830cfe1b6c367860f00da01c403589770fca110424984990afe15e40e489ab1b1a22c44f492f502ed1f9633f86cf0c1e01c403787e50fd61f9c42c878d1322213c70693271b5a1be42fb85f9191925de6c1842f0d9e183c035806f143a126c97787e50fd61f9c42c878d1c1a393c6e386f885ef1b7436d82f702b6142428586770bf60c7a17bcd83085e19fc307807100d6384450e82f713f2213c4bb8d8693f31b0c3628a1692ef287436d86cf092627e42bc42f78db61b3c036807100d601bc17b84930afe25dc2fb85f91c8e05f478f49778db61b3c17b84930afe07b436e806b00de1be437f86710cda0d2c1638977063e398c726863d1c8525de0368071062a17ec79f863d1e510bde367806d00e201ac71b86f913b21bfc338866d14560d2c17b83150bf6091470f8f131e7a3cfc2d1933901b63cec00989770902268a17bca2b0dba01ac037860d063e4de47318e491c9a391423f85a305ee38cc017823e9cc7183436d86cf02fa15fc23f933900360bda71bc06900da01c4035806f0bee17e4316862b2016391c78f933901b6054c00980be9c23360c21786cf0c1e154c24d92ef0fca1fac3f388590f1a384471b86f91c9f17e4038806b00de17dc315900b2686391a71bc60f00d601bc6e3cdad04fa0aec4c84daf924e360c3078daf143a4bbc3f38dc69c23183c706c67f109e1b0c51b4e078cfe1b1c4274dd38cfe183c42786c712e9371e33f86dd0d9e183c42786c30d8e25d451b83450dfe1bf42fc8db78ce20c626d8c2ab070136be36d86cf13f207d42be49f99b06183c4d589e08e431c8485c49ab80e201ac27289ab09320eb422087e50ff6445c4fc4dad8d061a7434c8a2b11f2175c3514dab90b21a8a6c8c1ef138135f66be8a1c9b1b138c4d54d878fce11026c1c617138d35f629d8a0a9a9b0a64121473b8056005c115400b8e76000400592c89a970dd40fc4d49840e) (q (ReplayFast.packedGroup 6 0x135c51e82351fd954a64cf85271361549e24d89ccaa4b28fc29389feaa4702cc00f89dd0dc20c9c0b155219292149c4af551f83ce044a8afd15f299e4462a8ec06100be3f4c26b8fdaa7a34f44351551b85a60cac17855198712504aa60c3a90926103a7b8c5171ee1398e0d58e62a87f1c1ca1f54b58a2a52d26c8c70d1b21223e063888e92af185c4ab4e4d8e123932721c4011c8538360628e0c9da31c0c768474b8a2a5302230c0570e95117e23086db08bd4b260d194ee9d530fc401c806690c73aa41f5910910c6003c00192c8aa171c14288950a9da31a6437c82a91da1545e3a287b50c4518c634e86310df54e269c486a6aa2b041c8a543b7809e0edaa89c1f72a1952fe2eb94beaa230df4a87c29d273d54361a48347017d269e38283470df60a744d3550b8a7615faa1fc323287d54262918838aa0f181c61985d2aa0b01d403c850caa0711d42789420aa0319bc33880fea9f3029c0f294f8a9ff1d6439445c38b8619e2a7ec32703de4b32a7dc03102ae51227fecfbf1bbe09247fe54e78a4e46aa998c51f26620d828cbc21f29cd1ff603a8077063d10fe24b87fd087e19648cb517ba2f609b2a7cc353033153de0e3831aa9830564a6054f5852e0a7430354f3852e09b2a41c0a729050b6616c8f609c9300fc72454f1837e0d4a9f8cddd27e23fea77ac67b1de953be073811e874b0e94216471d8e3a0b7a277c7a5109613bc1824afb8cfe2beaa76c2a5047d53ae0be818302894c8e3489322a763135c9d854e9865e0d82a73d45926c246b2a72c1550a11534e01a80669f83087c7e04ff7a9a635647fb8f8484b7087c12d54e3843e46b281fd03f20bd53861f483f51b3d53660e28142a9a75364a6954df890612baa6ec2a7047d1ba634286e88a6b1a1429a54db865e1e4c8e78306a07f418c372903ea9b3094c1238d6c944705540ed8196942b288c50a85211405535e6d4901b049a3f72184c67f0611535635786ad024a0502a69cfc51fee3622a68c2db23d9002e02d800aa99f1e7c43d54cd8a3245daa65c4e90d7145560f29154a97b52f47e282511b11532628a850692e325c4293896aa98f0af49dc54c58d6e4122a61c6110d9553062638508a97f184435254bd849e09646b64ad795920ce456b4b87893a126c5c352918a3e36da1a0c341252152ee009802300c20ef420854b9853a1beaa5bc48d082552d60ad850ca967405c82e863d20d152c605480a706ad52be2bc85830a7e4bfaa56c29b06ad52ae80f8db5049a3f82a3dd47b10cd46c634791b10dcd52a634d870909c6529e2f386b8a70f1a3c29784bf270e1b9a99fc70909ce4cfa88fc68f223d4876253921c956f12f455b44a98952128c05f54a5843e49da758c67b1d61518e5a4810128c54d8e9b1835ea947056c18d51b1a362137a43ac68510e922ce4598854a8cb147ca324b358d121a2c59a54a18f0e1ee2a4fc52327aa46dc41c549da396127aa4dc7c30e614c263459308a93351ec3c754978d1e12fc29793870f25022e045837090630b3c34b8830a92b051c0cb513f9b0e44fc9884847908e193aa42c2bb216652141af549385764e349aac829065220f49aa8c54a92308d42d2548f8e0631542488ed0a91b12242a4548ba2525022a44c5210ab1521e1d183dea17b0a9c10946e98d4e42f437454858e3e1ef2973c68925cd520e05d84aea90312442a452e385764b8aa3fc69d0df54b8e9ef90cf0c320ca462a483fa5c620fc3235389a712193a9a6d34d0d9551f615c86489a83126c2f082b91a814f7e15d93dea8f7202c27a531ba636445a878c4e905f243c2a3cc527213921164138844a8ef126c65554758a420bdaa39d4510a194d2618f9349063551c6015802f0991517633f945ca5ef04e497b546f856e1922a36c2b9057a2a8aa35c2b7277151a6055854ea8cf0eb488b54658c321be2a31c2cf2275518638787c58f8a0ec2a2fc51f0df95176167884928b744a4a0e47fd875a125c265843f0fce1ff288ed11d0d4d43168629392a5e3065c0cd80d70121195e8cf879905be196c32b92f0a7ab12f49ea482f8d2220ba117c22f059e1a2c1785459856e0d7aa2bc54720c9515616b831886e73f641b98da4a8a712242459318a8a312242a7544f8372065a75ac67b1d69512618d831d00ee0b5aa23c07500ee0c7216cc555205d0b5e16b82d90061510603a8073033544ee33f913aa54f4a9ca19543f868a0dfa8cfc861233d50f606d84b4a8771b3c37d54398bfe19e28b6c10d22da0752a19c707068a1bf2a18c521238242ba8c6c057231950ae29393c9284d508e0f58380859b0b3416f537da6fa1ba28dcd38b2371507610f82dea833123c8865411a2be0ccc9be540b89d21afaa04c21f2621501e34592a4a6d31b149b453ff90521ee41b153558c321922220c49b0102110298cc70326313b861918ee10e0e4d529fcc04701194fde25f84f2a40b148c90253f386661baa9f5c58f0cf14f8e7eb824d1b451a9633d86a4a37746ec35353c78202162a9dbd0fd0b994eae0e78928a5ab19fc96a53a58666433a55bc4bf156d4e5e88e91b8a4e30ccc93853918cfa43129b8c1c90af54da625e9326a6130b3c4259308a6cb199433385c8a6ab0d146db534f8a4e1b9a836c2cf0d2a207a404c82710121ffc34784bb0a4e41b29a6c7c123a14cd625d93eb0b15) (ReplayFast.packedGroup 6 0x169c11a8e991fd9169e11a951c8b4b1c1c34e868312920b3c353885710ba21543fc882b0f36274404d894913fa06c428f90ab0bba0bc419486ff0c32169c2d284790cba0e5426683c9221653ba38bc2d10609138626981b105de13f450a84e114061c5c4b882d109da1a0c353891910ae039ca778d330f4a1d343ac814d10a2252238bca1b09c2285428f82ef09fa1a0c3379317116a54841678d331231138638b8a1a89a7286c26984e10e2f149c51a465f8d8e3ac22cbc05d13d6454c08081070276079c46244e189fa0bbc26989491406285428f86830cde0b3c35393d910ae0ce43c88971262e22d4699858a89a70bbc27e86830d3a134c4a489fd059e42ac2ee93d705e9134e34e82ef143613f433d86830a4a134c4ac82cf2172215c42a87910f360bd427084bb13c913862cb880301361384101881f072a0f2c38b87cc8b2f017432f44d39436148427e851f05de1a0c26986a710aa1e6c2cb82cf046a0bd22cbc6830d4e215440184e1078a215c3fc87910cf6017c02e894d127e193445985971db522ce34188b28b2f017c02e8c4b103e165c76f840b0812448476c890989362502459c05d0b42207c32fcc0104920b7a326c66f05a224d498b889b1f4a2512269c69d00c2017c02e84bb09a64fec76b42ef9236242432684fd0a3e1c1c34186a710ba2154415879b135a22cc47e869d12561a0c17a82ef0cbe0ca437f86190bba16924d6c6830d3a24ac47e851f09ae08d435388550f36217441589ad06520d1448082d305e126b638386ff0c3217742d3490989fa246c34189092172215448a880312a312ec26e490989fa193445988fd0d3a24ac48d867b0d06017c35388550f36200c4a884df121230246bd86f10dea35fc6b7859f05ce207a4a8c66109aa0bd2484c68309fa286c48d864d0d3a24ac47e8cfb0d4e217c413885510060f1c4598707110a19c4052805f00a6137c08c8915121215643638c890392240437a832306324e641c049098cf6215c42a885f0ff2209c88b85590072032c03387270e1e0b542c4881e916723f434e93ee8c9b13f450d891b016e02cc2a789310a4e193402f80611fde017477c887505d623f2326ca1b123624c429380b70166153c27e86a100be01744598ffb1af63b743269001184a11ec02f8d7b1de6102c2048ff51fd21a7c06785951f91193648d84d50d4217541f68909123624c4293864d122922ce34188fd0e2a12ec48a48318c3214d23fbc5a31ded1c5643a82eb116642e2331c05d05d63bb227eca1b09fa24b448d8fbb0d32149c49844fd943613f44ff895122b21c5428f86f10dea41d434e8a39078a26b44ad82cf0e0e279c25d867f0d06018402f805d1d3e31046438fff0b3e20c440f8663104a1fdc1d49153081a04042498d390279310633f8683016a029402f81370272310408388c3064e459e1628380988312ec62091529d3f279c25d867f00be007c0098f571116454c0898c418fee3a7c620859f103d456627e895112b61a7451c89ff13ce0d6c030805f00ba08d47f68ed709d6046c1f08e991fa53d5e02e8101020e04ec0f388c29d33018402f8d73026e04e474c8f57214f041c0848eaf8196074c8d180668e2b13f44ff8a1b0e2a1484508895112b61a7451c89e70d06017c02e84d7078a26b47579075214e165c76f840b08124484a938ed8a14f017c02e8c4b059e12ec33f884b0f3a0bd283ac69d147208d44ad4eaf9472017c02e91588e2b13f44a8895b0d3a28e44ff89e709761a0c02f8715100a137c26e8eaf1ff60bac2d190750de6429a757c4fd13fe286c4a884eb07c2256c4f384bb0d061a7451c8715100a137c08d8823059e155c2ac80d31d5e20043cc82e106b6017c083810903a61db4395823500ce35ea757c0d309760d6c02f84cb22a6041c0e9876d0e5608d4689cea91af51c5616784bb112219fc1ad806100be017402987f922a6041c08481051186079c11a8fef1af63b746448f5d078e046c42580cb03a6162438a495189fa27fc4f384bb143622441ad8683016e02cc02f8053003e004c2a78a3f2a4a3abc50894c109d60f84326840b081254ac3c986e7052a344c41188250ff22034403915327aa254426f84dd021206a423994171af63fd40679166aa5712ec02e887910fe1fe440688270996454c9ea89510aae15640808107028e10c40e488c3139a04ec193851b25ed530625d806100be01747fd8f01282e21e443f87f9104e20242658557135a43c61d4849308193abe50d84fd147e549405b80b30a9e279c4ff866f00be01747578ffb1e0243c4a0bc6830f260bac4ad4eaf943613f451f9525016e02cc2a789ff13ce12ec448835b0d0619bc029801f002613ac326840921e21e4c3738d1310461fe48a9810711864c5c4bd833912b5344e14a85570ab211c406981a501421f643b7872703a605ac08381131a263aa475750f190f221fc3d287f9104e454c2ac8101020e072446183270a2a4c5c0cb895b12f61ab60a388508c9b0184326887910fe1fe441384cb2982155a326c68300c2017c37386190b9a1a7a27eca1b1f761a6487886ad09d2286c030952909fa505c3268cf719fa34a4a8fc3e7210d285650d8a150a4e148c4f750f18d3243c4a6ac09b2a5143c6059801f002643c417c8d2b2a3e535251ec05f00ba149ca959159147954ae030805f0a4e))))) (q (q (q (ReplayFast.packedGroup 6 0xbcc2928a1b001602dc059854f1236157450a89d10136267c98588610f82217c41388570ff2018402e813d0392157c87d84931a66103445a83a903ce132c4c384b929d2197a2aec09b00c2017c02e90931ff63c0475f853510ea1fdc23d83cd01ce06bc3e89109023d0bce292800b016e02cc2a781750aba27fc05a80b3014a017c9a082c906ae0bcca55455d9436018402f805d00a6149c7dd8ddd21263fec7808ebf19b6224401a80e7027a07244f3852d89aa1a3c29386c30ab2208c41087f92176080c88b86eb071249a49614525801605d405a80a500c20174501813d0392149451f8fbb2682265c16482bd1dc6135c8144525813626c45018a1b00c242e442b885f0ff2209c29289ea8017002c5018931020205d400f801313d6044c8a988010ffe1e6442f8a03016e02cc2a780b5229625f419290b9147e3eec9a08a1506ae4c5c0ad86770635002e05b80b30a9e286c02f80130042002c2938fbc8017286c0808175123627442ae852d0a5643ec00595248b4b08ac1648ff680174d0405a80b300c2017c2d28133013625241ab82f31eda41bc7f08db50466032c00545a5816a02cc1ab82f3208115767dd90fb13fd13f63318fda83374c84a74417582ea066c7dd8a2e89c319c4337815b262e0c9497641d1947e02d4059805f12b60d5c7f1419b833605d40e88a1b016a02cc030805f09c227fc34c869b06ae54844fe8a030666026ca9484e9208241bc7f086af0b3a41da270c4fd02ea286ca92819b0d3a28e433782fb12b6286c2908a110a3e02d4059806100be01742ae8eeb1fa60bac270834f262e50bc8748f688abb017c02e84d7046a3b5227eca1b0a4e1a6434d895f013654a42748a3c877f414c2ce8fd883a3286c4ca8fbb0d32265c293898682eb066c4c783bf143605d429089f682eb07440ba86830d4e21843e088570f221a840cd894d059e4c4448c821b02020bec27e4525a22e43c42af44fd80be017409d81c906c607fe1558ff683a3066c0e8851521d21a8400f8013022613f20e8ca1b077e05d4341819b0cde147c28481470b4a069c0e881cf03fe0b3c48c810103921a8427ec05d24f907fe50d866f0a3e1a0c35388570ec21e942ae87910cf6014c4a485250a4e226c3269317126a251427e86c705a21c5c8d6832d25e612ec0828109232a07fc42585870e25197e45a931712d519364af869d12b1169634186a710c21f04965455da5d6197a0bac3bf0a3e286c341866f00a6221447e90b510ae217c43087610f4a209c3e0891b0a521484292891f0aba0ca4198832b12024c5c44c81cf0abe45bc06a873d0e6616940a392e902ea00ec326842f23a2021a326c49b121d1696338866f0a121b7c18d455d8aba4c5c28a89010a120b4c50c455da2822262270c06100ba3b9c26b903c89a721843e0885f104e07442ae80d506c5130e07384c309bd0efe50d86830d4e217c41384e110ae1fe40cd83bf122a1a8402e84d322a50efe50d868309c2066c353885f104e13f408086a100ba0efa27ec6a710ae1fe48a98919059e2512270ca1b03361a0c353885f104e1a8402e891b12920b3c48c84d382020efe2ac81c924f90bce4c3833312910bbe02f805d1ff60bac780419b8336134c1778a1b09fa0bcc4ef89f70d421a7c2ca835b0d061a9c15fc4bb10ae215442f87f92176200c413880922a6445c8ab942709ba155c2ac81070712069423d82be85e71a841ad8683140627ac25d869f23ba257c2ca83e10d4e46ec42b885510be1fe4401882722a6445c26f84dd0aae041c1c4811b08da0afe06981d322fe0f2a0cdc4d305de13f43328a1b016e02cc38382bf0a921bd40cd83bf09c21a0c33782f309f7109c96d42f38d4e217c41380a50026023c2ab855912120b3c48c82f3093622a2270c4fb2a450efe36e8707057e1bd450d868309fa1a9c42f882709a615640e485a68337199419387070a2a1b8437886830d4e215c3c8866d0ce219bc0cd94b5016a0084136860c8337145419380a50026140c6468973229604040cd844f01210afe34184fd14360bbc35388570f4a1c1c26986650cde138415f83bf0a2a53242849523028e17dc37f83290e2e25ca1dfc2bf0d061a9c42b87f9077e2524326889b124625121dfc2cf24ee246410f88dd020e224a181c14923a50bce02f805d02da05cc1df42bf8d061a74353885f104e21543cd88570b4a0ca437985570ab2034c44482bf101a1e943368949126a42bc181841704be183215fc6c510061e6c40687a50f2219ec02982cf05e20bcc11a89fd12f212fc85791d3229646b418184dd04060e44239804105160afa459c0611b9a168c6f14889929a44e450745a7a86e0e022d2c0b3003e0d4c02e8ec30d061a74353885f104e215c3fc879106b6155c2ac80d3013616944448979126a259c11a91530212169a444c09b229646b402094050b4f017c6bd8f1500ce05b48ec45a58136018402f89d113de42ac2b5849b1af654647f744e18e0e134c27e868314360d1437f834506461c1c05286a710be209c2ac81c9253a0e02269c2ef143613f426984e10b4a1a742d38a289107041c2c545a78d061a9c42b84d70a421c1c0d8851f0b4e277a32ecee10a0d169e3fc9153020e169c32e465f910625dc98b88888cbb1994337894d1136145498b83270dc224d4307865e8b4f026c1ad806100be) (ReplayFast.packedGroup 6 0x345e2ce8a2c902f01d469680e901d634140958d168a6f009405680af004e08fc29b81251a2d14de0578027047e01e46ba839108e601cc67780751a5a01dc6b486e300b602c405680eb035214dc6bd86f71ade0bfc6bc88170a9213b40a88d718ebe28063f0841e902f15942b48d771a7e03240b78eaa8a6f01d469681a900f235d41c884730052005426b84f10a6e206440b91910fb60f2420c83e107ca10bc1dc8d7091af02bc013823f015a009446b869914760494500859d0b32345c6bf84d70de235ea46bc66d016202bc03c807711ad36060b781d491cf28cc2ea869b11ce49ea6aac07700ea0c8c18e487390e6482c70e4cf199e2355413b8d8098971a742c68c4a9ae702bc01391811ae60054125822b1abd3bb6017802d05b53bae34e93ea9dcf108c3024edf8bae2c2276ec0cf1f913b6633586d90ffa225a76bc50321e5048607381209d9b1a2c9e193109d87014475fd15b07753ade10f8abe9d3f1a042f94e9da41a0bca74cc1ef0af911160d384449d1b112c1de4e1788aa4b5a6f1c0cf1d51377636b86d922aa02fc06c819c9b9b1b5c36684ab1acf07cc2c14d518dae19a405895050a9134e634a949084b746fc12d4d33868a523c8f08c5506461c1ca88943e9a4f163431286069a271b1c8674d0d89324cea67dc34506f933a6a62908299b731042e94c898c324f82625c6250b9131061528212984b1b144244c098922543a600c625263128f621389aa94730704a7b4a358d3a18942e54a2994524b746b34a29945209341248f9e94533e341298fcc943311b4238902c83af15540eb4a1580aa033414180a0941f00bc013802100320c94a2a49fda6324a3c62a49f782e600ec06280830c2a13624f2c0e7034645b24d8c38b083626b680283b0933f445c25d912a8f4742c419587a2932f1c1ca8686fc932b4c8449449878af2037c2be497da4f618ca4bcc02d0249257e2f0895e92e7087c585497195a2087c54e495f8bb62fba4acc6132675238647080be927f00dc033484d8066020a08fc0eb023d0836106884c927703ac0a64931864e0662495d3bd04d9248e24485031e6524660df831502cd243e0d18eae92134ef489149018d4217ca46ec28722e523161fc83d691670e4423983ca915300cc03348998c262ac2448c2d306092226037806d1c2d21d6017802d29a120c63848582900b083c14f91809003121c1cf83de8fef0a748fa90d48e2b11f423885568e27015c02c82f48dcf144429d85088a57187c29586e68d3f0a9c12146638a724b1c283465f8cfe4c22326c4890859167e30b8fea8b2f10ac283455d88924d0a296c82310f24c542ab452580ba512407a803089fb13c478844d38b46166c82b431b864a0c6c33584cb8c2e38c20c7c1b500ea037c8c4418d831e06321cac03501d205b4065814d29fe019a19ac3df005e0902179c47307220f22177c0e90342053215fc26d042e1812119c0f51b5908b60d892608407036c23f8449011e006c21641ffa7d2452a0e8c32928bd002e0058a1b016e02cc2a781d113ee24c485c885521761bac2938535052a221442f88271006215c3fc868900be014c48a84bb22a6445c8dd855709be137426181a301a611b48ca84610e561c54689400b845a05d40e889f703fe286c005895f21721a8429385350c3247fc101400b845a05d400581d113ee07fc05b80b30a9e286c09b813912be149c418809b00be01742938535057e3b747ae8d7b04663a7215fc06100ba168c4598f731df23adc119c0cb10d600d469a422d82ea07444fb8a1b2172215485d86890cf602dc059854f00c201741678a350d86149c37593f30a6a1864101822d05d6168c77c422d80c2017c02e8fef1dba167c26a881e8407149c34482bf00c2017c68689e483ff286c85c88552176215c3fc80b70166153c0ff82030466165a101c1ff143642e442b87f9016e02cc2a7859700c2017c293853520aa3f6c30c87f71a1a25620ffca1b21722154344867b016e02cc2a7806100be017402981ff2a42221c4af893b195e14d443a8eed20aa3f6c269829508f60cd426a87f7040608b20ffca1b2172215485d88570f221a2402f805d059e08cc4cb93111232086c080813b039207fc8b7423380be149c27e86ea83a3074417989fe83a3002c05b80b30a9e286c0e882331f764714496895b026e04044f38a3f09964d441ca82eb2a3908ce0058a1b05de54920e8c00b016e02cc2a78a1b0a4a026c0e88fbb09d254a20e8c13900c2017c02e8053238a28fca928891125a279c2968233132a07444ad913f048e4ee20e8c1d1132908ce1ca88910136018402f805306b6256c08d823305d635ec8538e9c8467046416784bb19d24d440848232872b12ec347806100be017426f91b11a4e3b7477c880508f6168c06587f91f92445a119c11b1d5e37346bd811b0d1e1b0c175823304621bac9f2887901a611b4425839522f114b66a88e8d1eba3dcc7668035020a14b2292c0b70166153c50d805d0276072417991c52a4a24b44f384cb947e1a3c44880530976156441188250ff2201c88b915309be13740218f570986265429681d085e7002c50d8fbb05df13a4a6a400b801602dc059854f1436018402f805d0a4a1b0c179867b0d0a4c2c42a90bb0996149c37590931ff63c0475f82ef052213543fb80e7035e0474101926a8997)) (q (ReplayFast.packedGroup 6 0x18128b6c4031bfd456e20092729c2b0a4c26b85a31c294566238847b08ee37f46fc8dfb00f221928abceab18563aa46fb91ed00ce0f841f583f51bf2380c2dc83daa28311c414a9194a25701646f7806f0e4e1f646f990ab9bea06bc6f281a5025a37a2802c5b1100134d614e91a898333e0c6f847b39be2380c31d8e048e331c64692420f99ce083c8558dfd0f6637e405d83f1200a37fa107d0ab1bfa3aac3d98df9041e37b460c847108de11ac7028e011bf607140e381c1073e37946fa8de705d6339c8be82512212380c3968f5d1d5237da60ccce7215637f4755820f1bda30640368001000e379c0de81bf1bca37d469a92c29833083c6f6912b183144e63fa849ea2571ecc6fc912b1c0a16c46f98dff0806463a895d0ab1bfa3aac3d98df9041e37b402c819f01760a4c8ca872b1d5237dc86fc39724dd3aae0678ce69af735ec24f4c1984a2380a3d9d0ab1bfa083c6f68059033e02ec05c846d21be37940e181bd038a06dc6fa8de71c0237a4148806d0aaa034c8ca80a10fb246443d987ed19ce0fac24f912b1bfe44e470291410b2a16743198e030dc610246fb8eab0c0208d460c5141879609441c48e03081237da89cd0ab1bfa339c1f5820f1bda016486f8de5036e37a4069846d037a379c036819f038637d414891950e5646442d1913180ce00141e5512b841e37b46738dff04a237cc9338e02a2170f8c94450dfa15637f4236820f1bda067c86f8de901a6442c26b8e01038e07046fa8de726ea0a44175806d08c1442e8558dfd21be37a423680d321e3218c67350dfa15637f4236820f1bda06d40dd81b919ce379c7008df5019e135c86f50aba156339a874c24d1bd942c62058dfea157083c6f680b9049a4af46f85005a5b237da800c58d0c02172a066c0cd19cd3f8e23d8e049dd746046f64e6387fe43f260cce631bdd083e67380a7017221046f58253058a37c208bc20f1bde01bc1038deb1bca42ac15284d71c02071c0fd8595185640048028c191bf6045c6fe80e11fc53066055820f04220a940e3858f005e42c477587410a063062858c4ff1a8d40166f58de509ae38040fd8027004202fc24184891bfa37ec67381178722016c01b91f10e361f3408b8710a003081c6f59005041e37bc1038deb005e009c0108d731bf2135c7008dff092243e437b81c7200248bc7f580e2a157083c6f782071bd600bc0138021051e381485590f91c02135c6fc85c51ae542ae1478e05050637c48029000a14f070c0925097823a37fc0d181391bd1424e8de8deaa0eb0374910506f88d60e2c20d50418b2a41046fe829f1bde0a646f882a71c0a015c14093bb106a188c05e80b90dc61b94700854f20ab15946ff5041853237c41538fbca05b06bc02b82eb001246548d08775001a08e2004c0070012425a70ac2390ea23852802cce70b66095c701500181c237f48008ce7049237b4054902d1bf2401411f502d81ba37a467381a300de01540708dfd01820fac43184d7127e3804393872b0fb23fbc1478df524ba3812802c02f01560f7a800c46b08da37ec4008df89b070da46c14fff84b2380a29bc1c70dee180429b85509ff7069414387d89fdf01bc14691949fdb0a141458df1240637ba7f5c4850dee15942a74fe9a57630827f1c2531be13f861b48df29f9b04946f24fbd8c7a38127ddc63d1bf93e466f793671bcd3e3631d8e029f0709346734f699ed237ca7b9c2531bd53db60988dfe9ed304b46f481a126d6379a2d7d31f0e2d16a62d785a89ebb0ff46094f57a8b24d84a0e4f159e2a37041f590829e2b0f8c1f38dd69e032dd41978b5e9df32d2c5c2832b16dd3bde77b8b1d06722d4a77bc333065e2c525a8cb1b06722d42779c51529c93ae628d845c9d573aac75c84371bf93aae21d84311bf536362478d8d0b8a00bc1ef4e8d818647526bfc047022535d60258d749af73a4c3f74d79809e044a6bac3991d1935ce24783de9adf012c8fb400f801e0f226b5cd6b1f5e3f741248da89ad735ac128824b1ab135ae7c282571ad935a627386b89aa70e942168eed0cf134b60f0857c9a2f52f4a6b4b13865e0ccc5894a2981f6058a127ca291a2e239c1278a291a2e239c6ab4d179452095412b824b1ad5093e1278d5299ef2e5467c915299e70fac1f18dc499e30fbc8464cef89ce151a676c019005e0eea51dc49b0abd28ce03c807700ea0c7419086df0cee1432516c1072275265685a9131216123d628c923c803b178400e40b1932a361a00eca33003a02c401483df016200a400e88f52219272e8a9867d266523d62ea88f509d21a6c05880af00f201dc62c86b90d9e4a323fec3230ff923d603c80771f21225e33886750b910896309938c80ff17541f68cf6803b01fc519801d015a02c405180af11c2225c00a80270582089244bc897003a02b405880a3015e1754470801500ee009c03a8d55068a306433888c906d2089611288e784a2096412b8f82915b11cc45648d7897e13d2137ccf111ae33b41378cf291af09c41398d56902f02bc0568897069d14de2a785110a1901fe4738d7311ae14dc68b80af016218cc0578027047e01e46ba847300e633bc03a8d2d00ee35a402d80ad0baa35fc2cc8a3b0c12183436786170cea1ae447a89cb1832205c040807f1d5635ba29bc0af004e08fc29b8d171afe166451645378a6e) (ReplayFast.packedGroup 6 0x38142d1902d1ae237d2091c0bd023608f46f680091c0216ac6fc85c71bca039404b8eab019a37f46f89179053a0a5c0918e051bde1d4c2d1871882b3046c11e8ded0b8e379420e80e505520a8c6fa8def035e0bac907411b847a37b40048e010b5637e41078dff02363aac066822d1bfa37c405e856522f20a7414b85491c0a37bc2d18d25286a21ca08dc5ab1bf2171c6f28dff047a37b40048e0101fe379c072801f004a21940d181af023637a46fa85690ea2339c2de8e051bf6168c1c88159242e37f442d87d12212425c6f941598ad202a405e922f21e60d1c0ac8ec89ae30a6c60c4865847a37b46f988651bea3e0c6f88d4f86d20b0a432c5c71bca08f46f6841d01ca0bac4328e0502a21182432c8650b8e379420e80e508c216ac6fc823d1bda168c30c80091c0203fc6f3801f004a083c0378071145637bc6fd84890a0602fc3a086032225219611e8ded0012380407f8de70b5637e410780bd10ca01bc0388def1bf60a8c2818e050aa2180c2d19113145521962e388651bc908f611e8fff053237c406685c71bca0a946fa81af208121ce07f8de70b5637e427685031ba637ea3a8c4910dee48ba2dec4891dad08b600f8025041e030475580bf090637f2004c02b001237b48c18df5001237b48c48df1019a171c6f281b10056090482091808013171c6f2800905d61d446fa40099f0637c42d58df90b7a38142d1822d0b8e37940d884d7083a0394743800923411d463a88de91f0637c42d58df901fe379c2e38de5083a03946f9836926ce37bc03788730196339a439c1b109ae1cfa3a8cf831be216ac6fc85bd1c0a168c439822d8b5637e42e38de501ca0a5c14d8def1bea0bac3a8822c90e7171c6f288731d563a1c6fe82eb1eda37d2439c5ab1bf216f470285a31f0637c42e38de509ae10743b9d02d1bea37cc1b491cc8b7b3e0c6f885c71bca06c42d58df909ae1074072829d1ae21cfc0a8c06f00e221cc6f740ff8ee6054470280ff1bda171c6f281a900da16ac6fc841d01ca007c012820f053a35c42de80bf01c237f42368df32762118470082eb1b0637d22dec1511c0a171c6f281a900da16ac6fc8057083a11a42458491090a1d146fd8e011bfa1f4c1c884d70b7a0f22439c6011bf51dce6f880ff046f3e0c6f6415181fe37b42e38de510e605446f880cd1a9e339c17591a31be9054643980bd0b5637e407f8ded0b8e37940d480e5041e0a5c14d8def1bea080417f82eb1c2a21dc6a78e011bfe1dcc75587591bfa08dc0a848738b5637e407f8ded0b46171c6f280e5003e00941078fed01823aac0668e87017e37f46f882eb090611fc6fa8df31c0237ec1b4925110e53fb607f8ded1832171c6f280ff1bda353c6f982eb1bea16ac6fc847b0352107403680570e8620d42d1820f06d23fb41ab4d4f8b5637e423d8d4e9d0f16ac6fc85c71bca039400f8025041e030475580bf1bfa120c23f8e011d0e37ea07fc0ff1fff00ac12047b3890615942a440ff8056460c6fa80ff1c0616cc2d687b29a9f171c6f2806d03522196072841d08c11ece2d58df91c0a11ec2e38de5035201b402b841d01ca00b401591891be203348c088050e7a02f46f7875905fe05442768d4681ff171c2d581470baa03fc153823c81ff540444b85c90ce603fa2d5cce71ffe171c6f2801f004a1ecc6f682eb1bea16ac0d881a31c0237a42468e371a9d16ae2e38de51ffe1ecc6f68df305d637d4673918f220e165402b841d005a005c00f8025041e30ac8d18f831be221941b48dfd06ae0d3c75586e30d3a0b5c1288e030b5616c433c8e0501fa379c0369516a3470a6c6a747b3a20e00ac2e285b923861eca8c7cce708d2441c7ff85c71bca0094015820f231e02a48d18e0304b209446f892011bd9468e2dc85b11bda3814175824d08e237d46f88f6d1bf9463e10791811bda09441268e031be216c48ac8e04a2f3171c6f2801f004a083c8bc5107805a441c1ef5179a51e03846fa920105d637b2883c02d005602f411f8ded22f20f6a7ffcfff091a38042e38de508d206c42408dfd1d56039420e84871bf601c42304fff805a443467391791bda441c6f88dff08063ffa883c02b041e441c14c918ea2f3339c128916da2da380a883c5c71bca015c20e802d220e0a6414d82971bda37d46f781af00de45e48ca8eab1bfa44341ff8dfe8ea31d4469251078b8e379420e80e5005a007c012820f185602fc43280c101ba37f46738de903460474230910900da00043968de700ce03ec07e83e107ea441c701518fa2b24e047025189853208f28bcc775249e34927f6c6e30c4528061c88a010e893db69598df29c3b09446734d71803e009410780c11d5602fc2428dfc8b8f3db46f945c38b7e171c33c441d850200ac8c0841c8b7b0fac67345378b7a170a20ecded051637bc1488df522f20c546b882931c0a083c20e8e010dee14dc2638550883b37b41458def052638143008dfb052237d48bc83151bce0bf46b8801f1fda37f404f80e509e238743af87e1083e10741c8938f22ff37e496c8dfea2f337b41488df5051637bc01591229ae337b41488df50502083c8bc8359052638142458dfb091e37e41c884911c020a2c6f782911bea027c07282fd062a379c2788d711c3945e6149862b1c093fb61498e05041e12147f651738de650e28b7c6f90cda))) (q (q (ReplayFast.packedGroup 6 0x5923dac047011d1e0e6858bac8eeb14f477947738c2e50923a9c7530ee6350c1248f528ee7094c1238d3e8ea73d3c69e824d1e951d4601f80c502de4dfc0a64743862a3112323c49b0c8d1c660f985808b8f01e4244939c8b7b1b3c36e837c8b571b7c1bf44478382523220ec70d064e4c721efcf1507e2372a1ecc3270646058a14fc27924620b7a142c32505090a2e1999458850b4c5ca5a8a3928a109969b58192847b071c2a7423b884e4a8211cc465046f036c046422d8cfa4312114c46f03661f62108c2a92745083e068822c82a30c9c1c0413181a64aa208bc6330916182a072c0d92731005621180098c2e4b42003c2fb0d6e04f2001c003000e37b414282911be237d46a78df2800f000c04f80071bea0a1c0988df0800f000c04f80e4800700246f88ce7049a37b40048df10006339c0038f728013000c00a8df9001202ac054820f01c245646fe8e0508d6045c6fd8ded073e38749368e02822f00546fc846f08e2380470285c502a10056236847b08f237f470280151c01001e10380090152339c11f80071be209647018f8f0b663f8c6fc4007801202a410780e122b237f4702846d0b8a37e2001c007000637b4072c5c71bca002406080a919ce460412191631bd6094c12b8df11c06038406e85b91bfa37a46fc811710c5000e00385c71bca002406080ab19ce01541268e1d1be2380c6f980e101ba0da46fe8de9034608443ec91950e4e464475480e51bee00140018461046a216c86f8df8842301bc0368f9081cb002406080ab19ce3aa40338df707d645fa003c5c71bca002406080ab19ce01546fa81af01ca37c40708dfd042237b417582510492380c0038dea842303946f88df50263339c8de8deb006e00246a685c71bca03846fe81af0182015412b91c3100a380c1088def0b6e3fbc395915681cb339c129824d01ca37ac1038dec81cb00240548ce7049a3baa006c5690b79001e00387d9232a11843938775000600347548067047237dc1f58595255a37e2003c00901c237f42e38de50182339c03780071bde04746e391091bee1cb475440cd8aca4382004c009046e002407282a71c0a03347dd4123a3220562066c0e5054e38140048f8d019a48246fc40cd99ce03340048d491ee5033607282a71c0a0a7c6f7806f054a37d414080bd001208ec0918dfb07b237dc1c480cc824738146f7806f072203362ca847b019a339c02a82531bd637cc9b78df707ce0f2c6ff9191026246540d78de481cb00240728ce681fb10bc20d40099be20f7c701800901fa37b42dc8d4c81fb03f46fe8df1001201841078123045211c42358e051bf60a7403c80be8453048c6f98df100120184107823d1c0a0a7490980bf04520da46aa423d9be2107411e8def051603f46fe8eab19ce0154223806f232a1dd469287430f061d143da8201058a0a6c3118265067237d2223cdf31be24a548554123a3f637c207ecdf1041e0f7c70180090902048c6f680fd0585048e14c85b913c503f61ef8e030012120420081231c0a083c03087cf1bde0a3c07e8e43085e107410082c5053616ac6fa844708a637ec6fb84770716106c3ee87df0eea1e0c41a8d2504ca0ce43114009883a0f7c7018df923f600240918e05058642c425880fd0e3210bc23d8ce70b56111c2298dfb1bee0f9c20d918707951c661c883891bf637dc1ecc4071a0100268fd8df9083a083c6fe80091bf61d446f780770f9e48046f6877300ba379467383d90e360a4438c43d9834606bc1ec47519bf210746738dfd001237ec3a888651bda0a2c3a9871b1ed23792432d1fb041e017c14c88e08ea300246fd8df91bfa1d448e38dec8ea31074673828b0e3637cc94990aa801337e46fe846d19ce3aac8fd80550012083c03c92011bda1d443b98def0592484c6f9829b1c0a37d48558fef0eea21dc1758fcc8ee7083c92987ce8ea347ec1078079240237b46fc841d0ea2381414e80bf00ba37943a986011bdd1d4e2368ce71d5601546f983691bea42ac1758fef0eea34923a8c46d19ce0fac755841d00aa0a4c6f9837506d237a46fa81a5273237bc8958fef232244c238ccfe11be916ae61583771be50f661ec8df4883b10746f6859507be380c94e8e050b4637e42f683df22d910762ca8d4c87bf339c1288257212637b21ecc36d1bd108f69cc8df0845b0a248ca415988da0f8c92441519a9a12346f883df005e53747de41238246339c07f8df11c0643a40548a1e824703fc6f88e03090a083c11b82a70b66278a08dc3971eb903fe14e92bc81fb12c428b84b4804f069c9d7402581c234d200acce7002a03f4a1b8df0802b00541078025053a486200ac009004e00540148079003a37ec70184731bf216c420083d881fb017c874402599ce37c41268ded19ce0094072c8411ee5009615390e8801330ac2d58df901fe379c07d80fd001211ec23c847308da38147008dfb1bfa17f433c86f120aa23da004c1591c0a08f46f680091c02007c01280e51bd2302460c40e582460564702815100123804116811b0b8e379420e80e503461cfa0acc0091c02048c116811b01fe379c2d58df90b8e379400f81591be2488c6fe871921e237a238cc123001238040ac8df10236171c6f2823d1bda08b420e85ab1bf2168c3b94159847a08da091c11b047a37b42d58df90b8e379420e812302b2) (ReplayFast.packedGroup 6 0x28fe02f88cb180a319c1268c688b4f169438385a6806f1694193816b07c202d405280370652459a01bc5a506b6017c02e8c85147e3e2c76d8f5b006e243a642c5a51b6a35941b489a99352365251fc249049a3ec41b48f9c9413307c642824918e9280e2d2874900161c1c2d28327286e0e124f5c92d13ce27fc0ff897a931f017c4c789eb1a0a091c68349eb8492094c74a47498e9225524c7c05f1d1e340c1268e908ba3018402f85d11f8e363c1238d5e8e93169438681f51dae13944c787492411263e272898f0a3e16946f99202931f16942728a0903ea1c3400f801302260c9c4c7885710f242d42d28a3f10720ca42d3498f89ca28bc2d2870d03ea2824009801f022614642c181010d16124c2d283270e1a07d476b85e113d6512c19483810556263c9c449eb8ff227ac8a98a02a41317aca5d52038b4a007c0098113141147669f691d89353017c12994448b4b169404dc09b1351271616786c52275263e30889c48b4b263c2d280b5014a0b2417d84e900be004c0108d951f960924a01520189d227fa04bc09700cd263e15e898ea3ff1c14a3f51fb822604f2390c721222d47c69959116a37725248dd51dd834e07528ecd15313dd475e34d86bc8b4b02d4052805f002600842d251d580be3fda8e6c05f27e11d26030805f0b1a189488945878b0e1d2285ec679062e24aa1bec323068a511c1be49498d121a2c4a44cf399e6376ca8f908e912f19d433886770b9e42f444b4cfd8c0a182c151892a99e733f46798dcea3973e4c35b8f9c9d6f10cc4294e8b9d6e2c1a716ce2d02e205bc7454e2d800605b471650398c72191481c51c782920c2277fc0751dfd46fe5788af7075a2bca8d4c08100050d661a7913506b133c61f28cf0a12b422484a83e3213d387e03580711c3d4636036918ca34713fc24483a4a3431d343e383b096771a2459d519f88d610cc24f91cb010d464e02d847b232546268c485488c631c14318519d898e1314018518fa0d218f480b51898aa21c1437d5187837207e28bfd2af017a43c28bcc6110936192c30c93190a3e0bda8b7c67f0d8e4d54689516d8e0a347c2be8def0af1458e33f810710851fae03b87ea945301b48eb4313837e0c4c5145159814e02ec25a4b998a4614845cc5157868a45361918318a0d71b0c96a44d3a0d6134c7ee5147a14218ec81751318df6302437e512ba256064a897c193033a1454a78512ba03205a2885c051243d441e0378283232943c607084b49c8b01bc0358e44a1d31c1c1a28150a1bf118c1b2845ca18b2ef430a8ac2a183124ca8550b189163cca855c61110cd425e2138008a127287c2e94d3d9a7a0d82846d4f5255d41be24d864ea0ab19ec86050418c4a4b42816c51f039202c20a0c013003e050259acb350aed2cce0a494992295296652c810716653ffe02892408283044c0a04feda22a35e2563c333065e2b1a7bcc0c5010d3d960e794e89ebf3d947af863b1ef13d9632286391ec92b7e33e867f15bd3be677c8b0c9a4312746904feb960e29240e78ae29e130a441468fc285c73c241714ef9979a4b4c5464ef79dee3be27f1c0f7214d3f863128d469f9b12fc29784dc8dd70ce43754fbd867220e259dc68b0d0a2cea6c0c1a11b013eee309946e9ba716346e94def81be37ba1cac1a107293e460e38fea9f1b1a3c9a74cf387d233ca7c3c327284528560378a148cc714443314f83849a4eb27b9c47328413dc6218906e9be71c346f9471989561c627b6c46d22153da60709212946b163451a48a9818622a26a8c0ad1aa137362728dcc8abb11fc2ae42ef82da0bba7aec7091ee130663828c18911301ac4444169837a05a270bc0db1c2d13be36384ee887f19f421f4f53864a53ea32bc67f0cad3d2e33d919e9e2b184c9ef44cf8cfa133a775c69b1f0d35063098d409daf145c90e4a238a2a288a75cc51525e90f5e87e83d708c5111e28184469d5701348a64d81818a360208fc1a9023d2136138884c86cf0d9c1b786e087bf3c541ef907a9d53506c8284e99854a090a279c55709e6124c20b8eb89d0f1a1ca5f4d21839e3482721c52727c938062938e009c3b0af49ff4e159052127441193e128ca155a3a4c58928c1130e29193e4821712ec34486a72376215c42a885f0ff2200c4139153222e137c26185570086068c08580d30e9248e2702c41524aa104a701c5e711a538060e780b08c8f18443234dff8e1a14641939357083937f60a4947a9bf74e2c3514df98a3244ba6fbc4bd27da13d46fac101292937ce28c8e989be3184c4244def890a08421efc3df211937b62f3940a9bd7261c25885789bd337a436d86d122dd37a6285850702ce19bc33994330e024d9c3064de78a8618ac89a4de5810242fc13f4dd38c4a30cc3064dcb8cfa2e4a6c1c60b0c0a0a8c3194d718aea46726a7c04f077535261a2862518a90bfe7e182ff1f9d350e35886e09a7f19f49864d3da28e0bc269ac68b0d490df61a2837d286533ee383832319f5349636382d31095342e19786ea9a03102c256486388da218a673c1a303a930ae2d9869e98331a7429f862f0df10df6383837f06fa302437d4a1f874644324f1c2a525312776025928291ef1c344ee48e18d3a1bf2456d24b0df910d62188435235521de23a938290e70664023819690cb01c44564835814602b40fc47df81de)) (q (ReplayFast.packedGroup 6 0x9743cc8b25155e5024577425d8042147c02f834506461c1c32986c90d4612dc7a5885d10be07243cc871f104e0e0415580210a3e017c1a287070d92192417b86190df619b43b98ae7155a502458f417580be0d140ba82318e0e081634e942c82eb017c3c1810b80160d146aa82f91a6503562ed8ba68043017c1a2870711c2008406a80b7021503568f086c51742175c5cf402180be0d148f086c501aa124c08580b71b222e445d08a690042041c576410b80be0d1438391e10dfe23849cd92a726d60c8c6db824509d6337465c8c87198e314c26b82eb1641035602f83450e0e1bfc30c810b01aa50cc337834523c23b84283851309d612b466940d5a3c2194c36486c501a9042e02f83450e0e1bfc30c91e10ca61b2436280b701ab20fc5d040b7a86619bc288865c816b18944ec40b38a26109c30b92f90a1643342638162814b1a6499f409b8a761c142be40618abe2114859405f8d8e2d6a02ec58d0c4a181c36789d880a71b1486340378b1a183461992328017169400582f90679008e1c483ae8043194c32c93d0803f1c3419391988017002c04d40138a3e186489a400b806e002c28a801312b624b44f388c3020627fa009c9df124a4b4c45f400b8e92169450d835b001624b448a88fd123e42d442b885f0ff2209c9f6891b25ce1484a44816d0215002e3a480371436169402e801313ce2844005878f0f2e202c3ff8827003e040408388c30a36079c4e6813d240215ac290935a803f4fb44f3400b8b4a004c3a4800b02ea02dc059801f2296008c4bd401f802616944ad89e71106230c00f8823006e146c4e681e714221d2450d805d020204f4a3a9200803f004c01b851b139a16940f38a110d8a279c3a491c5143601743fc880d003e040409e92010ad642bc2908434803f1fe48a989fe8027471401b86d70da21d240298013004242d400f89d513724b4c1744021928a2504969851b1135007e3a480370da21b5c8e280530026002c0ba805f0042252400f405f8b4a02dc05980238a9250ca010c96712ca4b4c28d88a0803f215c3c88175003e008417e82d129c60b6c42a86c50046007c26486790b0a2adc40f4053801605d42d28023003e008428f86fd286613244a4832905b61a9c33c88570b0a017c362805305a213ba02fc94d13aa27bc4b784bb1a49004e2d280370e9210bc28e81e70016004c0ba86df0da202dc059801f0a921bf4a198369239a04dc102912e80a7259c49a896b0976197a009c0370e92002c00989ff12b624b402985a500ba04eca1f810113d5014e2d281e71186040c4f34013801605d450d89490d4e217c41380130b4a002c4a486a710ae1fe402e882f027650fc28a810123b224547c08966802716943688013004207242ac851f0dfa0db411591d4806f1d24059805f006e0184052805304b2094405a8d4b02723f2a05ac05f286e52f2029c7490ef602942d280b506d6014a05ad225014a16948ea836d00a71d2405280370392018450d83e102ea002c37e851f04de0ddc02989ff129212da052d22500c202d4052805f01aa0b1447340d58e92286c01b806110ca035409b81750016489411883e104de0ddc02989ff04ba2742029c05313ce256c4968103820e4cd2029c9df0d522154401879b10ba20ac42b87f90d1212dc0e580cf00a612ec969872122a6137444288fd00720e246f1810308da1c9c3958fc90e1e08d42c482d505e2450469c43778b4a0d6c46188af116a1a2435484bb2376215c42a87f91006454c26f8035121d09be13788c3116a1a2488e426f8aae208c41287f910b21aa44f389ff1f4a24b2118c5a50e0e0f841ad80b300be007c28f94330dfa058c1b4898f0ea6093c01a8555034e102c7578f8902da092478640d5806e03520a0cf511f5a15547d440618e9216942e892250b4e1d240a08037119604dc00589550462034c03094371125018602f8061131e09bc3708c0518160a461238c0684df169405a80b3014a007c009802107b20c8c13740618b4a018402f805d06ee0da46078bfd180e2ffc60a81af05220bac073846d110e1182449c6dd0b4a02d405980a5003e004c0108381131e0d140b1826f811a09b4675826f1125255605a80a500be0b143a948cb8b4e219601b882f80ba007c009941e8f6335146d385551b451dee2d285d18e0e002a2d3c14102720cf602f9225286e3fda0a0c749006e02cc02e80d5244a05046b28d4b13510976969891a846300dc3a480b7016608c42a781c9003e004c06a8113039202d4052805f00ba04ec912825d067a35da12ec6e3016a029402f825d067b102c162824e84bb16941ad805d1a1e348c6b181a301ce091c6c983691b660a4417592c30f620cf2118c1c9006e1d242d2805f00ba0354118813b02ea002c38386fd244a0da4127840b1aee51346b14231806e4fd206ac05d003e004c8fd409d846a176c41740378b4a079c5178a030b4a1d24005870702ea0274a198037016e02cc09b9414806f489401b409d8b4a1d240058707244a280c4a486a710ba1dec01b81370b4a0c9c0ce8707244a05ac1f080b5014a017c02e80530026008413680910b4e0da412787530ba2263c2ea8409081628fc370844f12aa17ac4658595013a09746ab8ca51ac634546b08d5d046203540d180e70086219204ec5a506b6017406580351d5e243c04e8fc91da5) (q (ReplayFast.packedGroup 6 0x2e4c5b883051b96008467c8597113221222cbc7fb22a62e5221ac1cf25950c1618285970d0200dc38184cb1b9600845d18b890c2221a44148827107a10d22cbc305006e0c94a66860f1b9614640108829107a139c0f48c5909261754983451da3a242cc0e490c089f314ec97c44f380161c14a5744c9972a1a24578802111324a920ffc10703fd118687e85d282c32e5467c8f3a806f2e4c44c80371b96008442487fb19ed00de182816108820c140b080371b9622640108b7115624b8c43484930ffe47c45ca416188c2058428f8dcb00422e245d184b7893618448d5416182c20c142308dcb17122e8c308849b2632186401082f9223617549f0446182c20294182416782ce142a0b0c305006e372c5b8802117121844414883d104605845d18435857a45e20b0c70309ce144429d81611bd619bc33141e989ce07a4418422d8a360224a7c40d58b1a541a01bcb9301aa0c1401b8dcb086a2e7444c8699267e12f40108b95174614846fe930d045a24145358101028e07249214441864e146c2cf443591321a640108b57097a2b6430b933f16aa2d64290886710d234fc9b4880b104e041c1d484f314b50e961948224860b313c5d482d3913211043448b9481ab372c5ad8b71164e00841958095844a2ac201bcb891726184401b84b7012a051c6e58b9d0042219c11693691016147c970931901aa11820bac3290609025634c86811802163462281c126e619e201bc1750cd219bc3398677096e1c0c1d28095180218946e9803707461234775409597122e4c0ba84b70e060e9404a8b5b1b962e7406a82d2812b12dc5ad809516e2035421a409582ea12dc38183a50a3a19a404a8c5528e2448a04ac62d0bf209b400c802b012912de26485f3074f312c51a90d31ba50e9633783a523464a7a0bac1750db60e9c27c858d2082434c25b44f997122e4c06a8175074e2d6c5ce84bd0c22372c1698417004242ac427805310161c7c28f84f92632052430c8a6b0c8e14645d142d3897a2e9c308843505a62dc22c2c2f922350b4e34c8021164e0b4c34a8585267e2e8a2c2c6db09364f848618619268d10d630882bd22de2bc21d3c1750dae1b4436d84c90d3a163431290410df6434c66d417582ea10d434c9453074d12de34086990c4a48cc6208c54812b2ac4370832714d633e4089809523510e9e21683a70d02354a21acb8902ea434c21a85f3189505d60ba84b7171214765ce86110d3213bc6e58b93156214745b8802110d2209c99f8b9528ea2e8a28ec0d500424b8c414883d10d21ffc25e8fbb0c324c6428f8b9500a610c488b44b782ea13bc01087830a3a2e345568b8b0c2612da28ec43509df1634312860c899310d45c4417582ea1324340869918aa4ef4316826c89932e240ba8435098f1a74312943b208112de34386a488c310c4644444180421a920bac25f02ea2e245ce861116b6471c5784435975200847438ba682eb0a840ba86d50dba24ac13686830d3a1a6400c8a6b25e204045ce8783172612f41bb43d9a11642042788f3886ef4f445d44175854209b415f82150dee18948b986810f0617a46688c5d19ca13c45ce4123a9ea4722010c0210d862eaa040c4910a9d017e192922a80432e4c0408175024614ec02f80210e061a042658515095a056c5d1805f064a2e2424d8cd325ee32aa1b6c513084e08ec48c850a82472e4c010805f02ea1c0c18580818cb619645358af1020e4f9a010c02109d605d4361836d0b2a1a742c686250ee6338c1da84ad197e334c23880810df632e4367829525a2188c87e88330246331a1b6c7830bd233821b5c00b233a165c018434d8a2214ec339866d0a0e17f41744021804205d4382853b016a0bec3c185e919650cf62fc86fe861726ac75c85fb13390976005923482c3002c29d88cf22da0ba2040c02105f60c2c02f834d065205d432986c9195a02047a586a70f821e6442b83610ff2072419e825d195e13ac288950b02c20494626836b09ae32a487e9273098a141a1b5cb2115d6299c4418b8e84bb0c2c19486c91e961f041af8bf702ea017c37786f70a7632d431e8cab04ba12b219ec05f0cb61964945810105c213345744081995a0c2c0ba805f135e0cf4040836b133a26ac275860105d10dae6578b9700be0d340ba8a6d06d6313426b8ca921fa37a4312939a86d74a1c9b5812f1886315c0b68c5e867b2fdc0ba805f0dde1bdc29d825d174a2e342569476861700845b840818016017c1a6834b065205d4364866f09c21bcc37a92f914da37a45c68ab3082e10a415d8081017e0d7c3dc87e308824c0c5d2849303e6542a174c53b26d909be289923e84bb144c21386170c120c2c37041758d8a2e72010c00b00be194c36486c50e0e0c8c1a28d55004205d429d85410a7e09745d0826f0df61864312862d173e02fc2eb8dfb03ee36c2137c02102ea14ec12e86c500be19c434e915716462e7c1228bad0be208d464541758d8a05d412e8ba11736008428f805f0ca609bc338866d0de232342238605223a185c5c3426f8d8a05d412e8ba10042017c1a283230e0e194c36486fb0c3218942488b9f0bae37ec15590f307010976362805f068a352462a8b9f0d3e2c8c11a85db0bda322a0bac02100be150c12e82f902e9097600583451aaa0df467d943f0ce24e7c134915682eb05d43648ba91e96) (ReplayFast.packedGroup 6 0x19cc376877297ef2fb454581cf17052eb6288853b0e0a542c09c857897570ae46fd4b97972e28d25d3c0a909692e96a5b8e04937326e401b4a1189322842432cbdb22a62f2a1b5c4e510c9086628a866f2a0a19b447a853b29920dac2fd8218974309b489180b9017a18b48c4870086db17e41b64b9f8a8a3bca5cdc4911b052e5e2c686250d3a30cc02e860713c650ea5a8c5d7168d286e3098a9e89f3184c55f436d92121bea1a6c53b069a13e41b68a1a867b1a745cb4319867a0c625a2c61315492c4e5a28b1316a11dd63ba80be972f16349bb8c330b952e463098ac284bb164c12e4b4f928a059a58bd4f5058d2c46a6c8d2a92df25bc19c8333169d25be588832f162d17d695c896e83f307e4864425d84ba17d403b8608971f049409d442b82b61454262842b0a192da605e9206968b2da45bf832b16892d5e05480ab0c6517d612e85ff0bea02bc5ab47258d861c925c6d09519e2420c1f4907a87a30e7c1e88d829717185c95082a30c092e1e30b90ea96df16cc3034b598d8a1b1c5b24b578b221824880863296ab51cc2844b398d8e2dba592c6130c222ad2591d1fd21e126e62f489b885a70ed41694b218b0615f40708b1f890612c2577c29904252bb62788dd495d700b41dd4ae9890212d2559cab315d20fbc1f88dde95d3375c1f9909e956f2adc6b64ae78e16475a56ccad90b36167482c4ad99fa616647ef4ab79fa60fac7eb42a3854609b2304c6070c1201e412e42d380fe0b4a559d08921060fd46e04ab1a7fa50346b2824d1f392abe7c28e3504e63f0a2dac5b5143d2ab68d3915922ca12d2001c0350066000a550c0cb03b101fe03f8cf294e7038495f49b9937229ca534cea914d250a46d14931926242a481b863d213d29ce6d4906107d6415a536d27f27364c62534d40107c63672327d1a50c9d299e06f84b294cb1a243524a5ba5a62cba38ac51f26e1026e288809a8c8f126c308864714760bdc32787150512069c8ba4a3f865646ca51cca7314ee0f1453249e7897e279a517c53b2279289e15c8aa0943719bc68f4a11893a2ee24e8ca3313a1238638288e091430d144504a038d1e3f32426c0c31099075e06981d690c7032c43149ff8e1a37e20f4c51903d127f60368e1e93df1c246b4443f875a10fa4f5c0d11ff504c60d3813093cf19fc83641d7834e075a292d4470a492436363890c8ef7511c3bd49df875a519c2b58bd286ef19bc1bb4931a072451a0aac1ef0a3253f407789308287029c0aa40ed828603b485349dd8bae2a224ecc70d03ea3b5a0a2c1f502892756344868b166d03b60a280ed028527360af89cd0a1619dc51c49cd82be143244bc66b112d1a1e34389cc93a30c9416b94a2939b1a243458b3880ff01fc6948dbb07de37224dcd4e11b460fb482849af86464d2a433c78f0f3644620aec86702ba4b6a4d5c453076926a609a813706fd268e29f80be933b35cc94086f890cb129429f8864932f1b14112498f8a321c34892497b815202f425941f9815602ec0fc496f928a437a4b5c5dd1701259e00b809092cb2f648a98bc892b72a549698ab882ab0774193851502aa255643980911261253615f860892930c9c80c4945814e51a24a0d32d10f124d61cb9418925b153c0e0850c924b149c55d491f88ba2774231491b838e02fa465c6151bc91296272870511c21294465453d8a22160c2be853d09491c663a0871890cb1c1443249198c223092279c7050a32139427988e1094914e629c84290a0d14b6293867b0a5a20a431f863528550b8e25d810705c6133229ac5270a6924563098ef0920b145c2c148fd82da2142374c70d03de0542169cba9164e2d6c4738af10672008416994070c6a1ba2473c037175520be0f7889f105e37ca314c6270c5202fa230c46125a123862a08d2c845f0ca411748cb9ace02fa432c8650df1230e3128425221a312a45fc0a921b922d63088b88915f22bc45a84330862397245ad0470876397a457ce6120b610dc82448a1902e1d4a44dc0391d5d221e1a9893090571a6443293188b4b3bb450f43778ce619dc84943059056169405f80db259905860df944e806f00dc182834502c2355417c883c82c32e4c5d48037060a0ddc443816091270d14383943329021bea443c34506461c1c26581e7111619ac1c0914d01ca17cc6278371026e337a1bbc3771b9600845ca8b8919f212ec308930c86ef0ddc25683b5006e0c141a2835b02d6079c2f98c4f09d641dc844909f1ef6034c0d281d30eda1cac6f18dde8fd719c48ab4377806e0c1405b834506461c1c5d48b95173a12ec34481f507021a9c627885706ee1fe4406810119f253f428c80e5252237da05bc53b016d13ce28c84f28017002c3f5488580163bfa433c00b23390df6005837c90cb002c8b6484580163aaa41fc00b226120f60058d329067002c6f7482f801637fa2e3c00b0b8d20ae0058a26903f002c8c5402580160092108c00b0421200e0058ddc8f9f002c4cb4783801627f23bdc00b28a91d4e005950c8e93002ca89418f8016063a377c00b18111b7e0058f528cc7002c8aa434180160d02254c00b09510b5e00582d68cbf002c4d1465d80161f3a324c00b273d188e005937a8ba3002c71b45a780164b7a2d2c00b25fd167e00590f8817f002c05f44a580161292018c00b0061165e00590b6860b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c6a2d5c6d10b551d4697c8773047613ec4a281c100151d2e30b92f9084e1bd211bc4272242255c5c58019046d128630b8427224212846c1867309f64be40e092b88e4718a49bb460d8f221e94306403d807a1c5e06292848e03185c87b86052542022400546f597361812211c4230ddb0c9436f86730101108e30b851b064a108c97786de8847056c37641578b1a108a087c157021e065a1e9d17106fd0f461e983d084d710949bb826b0061108e31484228117044404546df884e52d2211c61726ee181413484228103146c2138773147a273404046478aaa3a2a306d14b1bea1c5a2f7c85f104e217438f88570fc64c94323433d867a1b7a1a9c88712aa0d4a2efc22700b914b630b8c0f1dcd14760a493d489e738fc2d18e70894b349c4028a34867b09ac3bd42f78c4a0cf2171c2cf05c508be1178a6f19a62bca117c52d0a3a13cc252822f1e7e296c5e390b5039e32fa117c611094a13cc28e852d14aa18347a58723150a42e442f882710ba1c7c2ef85d513ba0bdc34e8a350c4a147c11787008bbf2a1483782bb148114b602e84a5160e3fac65f86f48a3b29e457e92d3177d13ce02e8a6115c64b4c5ba44a58bc212942ef87510e9613cc3088f3f165e34d43628bc3094a18442ef852d0bde2754351885d0e3e215c3c8851d195913ce33d8bdd0e0a13cc2eb8bd9016a24e455d853b0652265c5e944f38c2213cc3f5c107177d1d463a584a513aa184433d8ad1161a1c143a88edf016a24e454a853b0652265c58147519a6a1a8c2f786c510ba2c0c38f851d15291d2e3088ef08bbf129452a89d50c2219ec7788a8d0e0a177c4ee80b51272290429d8329132e2a022efcd350d4617bc362885d15021c7c28e8a40894b01743088ef1170a1c145bb89930e961d442ea896b0bbe02d449c8c4b18322dc429d834b21a6310c252475180ba298457189c916e91d2e3448b530d8e1a942ea8b9712d51bd685c8afc8ca708d4584462b8d862ce2306cef1151914b677a8bcd0a5a2c322f7c67b0f721eec5c688288aef091c88c45398d862122296c10709e74154329865b0aed13be3088af282bb005c0ae43818d1e14b20aec0ad02b90db60d4918c85d31a3c72142d38b1a3f8210cc1a10ea1050e33794c880bb017465786a10c4a17ac34f814304320da4127414380ba32bc0a186190bc21c1c5928bab0701099e19389ff135253f20a1ccaf0bc2099c02e86a10c4a050c2f58c8b06d20ba20a1c6250d3e1a842f5862d0c56050c19385e10e0e32949e68025058a03640f5894906fe04dc7028c4c84331a84174405d8d4232bc2f08267043213bc27986f505a60d141a487070a9247f4244853900ba0db229cc5eb191113ce65785e104ce086427791350d0632bc2f08345164a2d6435242d3868a205c1a3834902aa14e46c884f30be60e9c93f82d28a73036c99c8887002e53c2277c707194a1bec37f91eb23fa19942a487eb17fe05521b6d04109de1b541b642e98bd632aa10cccaf0bc2099c10c82e9068a0ca42f089bd13aa1a8c42b87910f4a489c0808515064e079c0cb81470e2e3022174c6a1195e178413382190e0e32948fe93b30e0e1bec34e85eb0cda1bfc0f3888b05d204dc5d2927f0bdd0ba628a83271292065c07284470c19086628a8143064e1c1c44f853b05d202d437f874b0cde19c43328e99068e14e410c81110609099e133867b14ba194c3458b2914aa2a744b882b911952eae341942d0d0d29764de8b250d4e317c42b8791195926f65928a9515e62c1c56882b91909099e6578cdd04ce2c9452e8cdb0d1626f452e4267995e0d1413389398c4a47fa133c0b7164a1a8434385eb070218641334381975626d43628abc84cf02dc1a283230e0e1bfc37d85410ce24534646826902ca07d4727802d12720e0494080e104cd33765928cdd15b61b1c352868b15a1337605b8afd16061a2436289b499b7295459781ff166d297652e89c916bd1dd644f85190a721dd2669d2d3175d331ea8a8bae997f217c4138a3a995f17846574cb9857241ba657ccaf196b2c345a594a5158932ce15c827e995f2c9477a4cad95722a545208883153932ae74c8d6a9917079c645824e99534d649974ca583ce0542645c80504821a7c74c801900560544367860899133a641274b2185520e024d3c32724551d063a08d1092cf02fc0f9813c8e3303248cf453da79a0b1429e871892ab259c0aa488783de1464193895482ab07bc28c8155110d1fae0f7898f164243a48fe889f03de146487484a5134e0a5c3f54b2183de14643868327068a43a459089a929fa039406c9157058a19c44d349c9820e272476286a29533184c3088a98990f18448374c858d161a8c42e871f20dd317e35188570f22507432d86a498af3eac6d28253202d2e860e080be971b194c6d542bf884e1dcc6c18b57090a437a133c07f081e00da02ec6730c4a0e9c02e85f318662e845fe911304ce1b3c86982be8bdf0ed42f78b8d006d017602e91a309dd314e24284830dfd11862c6846095530af45544423884602fa626c5ef1ff92eae3098baa98871b6c8204c0f8c5a18ac05f4c0996ba2d9c6a08a9e809301241654bfd8d3a189405a86fb17fa495a603c61117712ffe29f866d0dea1ba407282cb0036351a554c2b915512ff6312858d07aa12246e991128ddb109c28984fb0a16) (ReplayFast.packedGroup 6 0x38d47e880d91f8a0a246884d03818e3f5c7ed87b31c6a036406b8d6d1f8a340c31e864518263f7c7ee8fd502362e5c7e84d039ada3d540638fd704660304000c0550fe21fb439581310002019a609c0c71fae18f43228fdf200a3f723d9c0c71fae3f6c2378233018202ac0358c131daa015c0d887d90f65304e03580c71fae3f6c23780c1015602a40518c131eaa41d46b68fc500aa345451482291e22340c7e74d118c8a3f7c08d8fdc9a0703d46b680331f8a08cc0638fd701823e0c45487290e66340c31e8d109a2b08cc0638fd701821fb424f863d1f06344621d8fdf02363f42687cd6d006601547e2806b018e3f5c2378233018202a42198719093e09c43f68ff71f8628a411493951e220c547e74c1380d6031c7eb8fdb08de304c0988cbf80aa35b2609c233018e3f5c06080ab0f671fb420dc49f08763f441dcd2d91fb108ce1198fd8870f3a5c0fe8fd4846708cc055838725b23f421c3c0c71fae0abe1f88d6c84672adc063c0c101c2036c06f8fc51c6a3d546b6806b006601541198fdf018e094c0338f8507c2343c1578fd311d60ee46e387331f8632fc1418fd508e61cf2157c2331fbe03847e28d6d01b638d40638f830066030403383e11735031e1198fdf1ada037c7aa80db1c6a03847e2849301821c9c394872b0f861ccc3d983e11a1e0abc74b8d111fb6031c4628fd107e63f742d88c13267a0e1c7ea843708ea106a063c3e11ada015403588eb14ba013c4f580c71f9e3f0c8ed8f85111e48a4217816b02de44549d38f109a2335b47ec80330aca34447e988eb07da013c7ee8d01085e223c0438f8504e2476c7e14d119fb20f8427b8fd117360fcc7ee4d0f99f23f620fec16b02de3c4407781fc9a0f09c44fbc6011f851ece7ec82331fbe35b406f8f5501b638d40708fc50926030467c82af1d2e1ecc1ff8b9b1a2d0abe396876f0e521ccc393805518fe320c0b98e0d13ee07540e9884d055e3f0c30091ab004e3f5267cc1a7034a3f6c7c88fce8f673f4c396876f04663f7c6b6805501be3d5406d8e3501c23f1406087b308e629747ea85651f22111c7e78f1106ba4aaa3d9c72700d627ac7e78f911fb611f6007812b1da908ce6b680db1c6a00cc0608cf90f6623ac03387b31fa611ec23e8fdb01c23f141448d6d00aa036c71a806b01be3d54060872704661f640d08f108f673f6423e8fdb19f23f440708fc501b638d405580a707fe44343d990fd070e13b47ea8477086e10643f0873905724b3a23ec0df1eaa069c06d8e351ada11f40708fc519f20154750872b04b23f7467d88eb1fee45748ad4cfb915235b2119c7290e661c9c67c8fd101c23f141448d6d00aa036c71a803300d6037c7aa80c119f627ac3ec8fcf03463b5407a8d03086e3f54281823302d205ac4268d05862a3f0a681c087010a09c40b593a71f8533ee05380a9014611ec23b8fd31faa384c28184a9221d33e67ec88c51fa611ec0708fc5051235b402a80db1c6a01ac06f8f550182101467c873d0e663fdc1dcc05122ba0ee267cc0df1eaa06840d18cf79e2233ce9b58ed487730ee46a7842f09b23a5a624cc490dc133c6340870309951a5634a83330c364df2675c6670ee5338e35b902899c3089c1618f9e99bb196432d93e689bb184c26e4cb38c26502410f87950f1232ca3d3d45b0f4d336e36193a499a70be46f64cbf88860ed2657c0cb24bd244e4898628995b32b43848b9b0d721a6c9cd4cad8e1215e428b83b507be22d4465857b195a1c242bc8517076a0f7c2bd81f516e132b601081c91c3932ae29393c91f193236281864c990b00cc0618c8499170e2c21b8c8590ee526c0424c5f89da151a2bfc025092215fa626cb910e49312e113897318ed118e070846292e725cc5614c438c2651f260cc5271729302634882f1299e20e22edc2b7043e49c20cdc19b1a15096e2ed82b9046a096ca044bff8cfe4f725d5c3eb00052e9615e82b91549000e0018066947b38241758e34939b034c24f81d90c220ad4867487b80b601c4239919490d72b8c10f8aa4902f30ac4f147019572087c57b46df9b42369c2788d2e857f144c30b82be8d1b0c9428a8617084e1b7c51e89cd0cd219cc868870089bb087c48643c789761a342938f8d102e46c443c887b10fe1fe4403882722a613742ac804310d60f1c8d044cf8c22133a2d2c5a52219210e33f884282b310ec86c8158973716c49cd40c7818e441a5cbc46b0862440a23cc7c31841003e11187cb09ae11e40078cfe971b00e40338de301963d624cec1b9037647821d1c3a313392e265c48fb32042094c6dc4b899712362c12b8f94944f0af45134b8b8c4a11824f1cc5513c64c625c4c25504b2356a5b7c0bd23e92bae00b8aea96ab02a494d4b399d321a7c62a4a8da4c6414a319c4850c6529be28a8b5494cb1b449e24a5d9fa611e47ed4a5b9ebe3ddc7bf863d1ec508e611c84ac8df3152437c4a119c5a3c1471693cf1d1127fe291914527d918de3618a651d6618dc9cb49c99422126c5c449bd99c21a924d4c6c50a4212da4cbc4ff0a9125ae30985db0c3625aa4c9d15d07b525ae9e5947c92af149c4aac55726a642724a4c6c30d8a2fa24a0c58d18662dba49cca8d161a041c5e648cb8cfa19fc57b488b8586313c2f98f9e910f0c9c0f3808a902f25047c6477ba1fa0f5c2324497892e)) (q (ReplayFast.packedGroup 6 0x3f4411980c700a235b45c687270f8605647aa81171fae029c0b7811b1e223f5407d816509da30820acc1591e2205ac0718fd1022e01447aa822b0466031c7eb80c11ada2e3401c8e070e4e1cb47578e350eae1dbc06c81d51f8a154c1ae910f1f9e13b47f1814d01d63b520acc16b01c63f4408b80511eaa08ac33a86710cee08cc0638fd7018202a46408d6d00aa2e34703872b1c6a03640ac80891f8a42f47098fc31faa11ac883422b834a068c7e7820d9fc63b52071c0e31fb1046e0b9811a84170e5478840e380a23d5427b8fd301c6036402581171fee07f6105822a814703dc0924051841a3f4405180ab015219247e280a70b4e38d46b681170ce219dc11980c71fae320445487270efa07f421784331faa0e646468f1100a221c40b88e9701e2013c0188845042a3e141318fc280a3045c05480a304ee09c47c28fc30416014416b826c83fb08cc0fe420d814602ac05486491f8a029c2d38e351ada045c33886770466031c7eb8c81087614a47888e071d1a05c413b8e97041a3e12294c0a7015202ac2d38e35018e3f5c21d80a30c923f146b684ff10a61cc47ec87c30ad2443c223850189da140227fc1170cea19c433b80a9190209c427f450198423f5227fd0bd1f85117e6b68233115238d406c8d1687933dc47ea41fd9d1a09dc1388f851b8e3f0a0a7c46b1fa9046e0fe8e96822f045c7ec41198fbe3c4208bc3c91c6a04647e9811b046602ac05480a31ada038c7aa86491f8a045c294845f029e3f4222fc233071222a40199098829f102401b922e822f046c1e480a3015602a408c8fd301c63d543248fc5085e0f2471a80c71fae046c2198fd5234602a464086450c7a3f747ef85fd0c0216a42fb86790de2045a071ce351ada00cc0638fd708da08cc0608c8303922e5c07187350eb61db43ee87f1055622a439380231fa2053c24f8d81085e10cc1c3cf1112463f520a7c06b018e3f5c236805b018231fc2a9910f09da0e1c219843d1faa140c788816f0342074c0a787d9065a344a1c3c0c1014e13640428f73070d008e45487290f8e1c9c3e5803308764b047b684d90046184c4e543c98232046c06c8d6d1f8a05647e8804b1fee09647ee84091d7d0dde194835d13d60dec4c0415981ae3d5406c8fc51ada031c7eb8fd308da016c11980c100723f2403385950e4e1cac3e1863d1fbe49747e781a51fde3dc440c8fc28233046c0638fd7015632040ac8fdd023238d406c82198c8a3f1208ccc810156046c0ac8fdd09ee031c7eb83771f8a03747aa8d6d09fe18e47ef8119290e1bc486a41199fa2031c7eb843b00f63f7408d82330182029c64085bb07923f5422f846b093e154c4a2910f223613b428085e11e222ed46c28b2b0432046476a44ff972e1fc21e4c4ff23462e1c88743778236031c7eb8c8101560f240acc4030b6a49fa08dc0c71fae02ac6408fdb023615547aa8fd901ba3f140ac8fd30a52100c5cd83dd06ee4412294c0c71fae0f263228fdc82b3031c7eb8fdb093605647ea80a7015202ac0638fd70aaa3d542d38e3501ba3f141e4827110350f2605380a90156031c7eb85551eaa169c71a8d6d0066015406e8fc51fb211bc11980c110a61cd48c88f83056645842948f6d079a3f442ca84090bd905660638fd70aaa3d5406e8fc5014e02a405585a71c6a35b42378233072210cc15c8eb70e6a1cc48c887c305e6148420c411b818e3f5c7ed823302363f4c1e48e350e363d5406e8d6d1f8a00cc0ac8fd51a1e0ab438c41599ada03747e28159018e3f5c237823301821e0424f87ef0e66341c429478181ba3f146b680c71fae08cc217843b0c023f447e18c1316ae1e02609c39904c63ab47c24127824e3b5238dc06b00b6031c7eb846f0182069c38d919513ef2e5c6b6471b8e3635b240cc6011fa91c6e0d381590c32031c7eb846f046603040558c7f19062e5c3f88819093e10bc219843d08763f547e88f330c0213b47848533223e14c20acc0c71fae11bc11980c102b23f541c884331af505667ef871b1f8a037402d89f70e363f1406e8f55034e35b40638fd708de08cc06080ab0c3a18840ac8fd1172e1fc440c849f0a6610bc2768f32972f08cc5abc72b115127de7aa806b018e3f5c11981310e4e33ea38dc0c70c7a3f5a1e4c11b1fa63f6c0638fd701b23f141e4871b0c7a3f7a38dcfd51ada031c7eb8fdb12f21c6c7e84979972e1fbc3ed8f708e373f5406b8f55034e03647e28d6d018e3f5c11989791f860a0c38d85950c8a2d5c7ee8fd9081200da4bcc04b01b2476c7fb481b8c7a27da20dc6011fbd0f2606b8f55034e03647e2805b018e3f5c23782330182106c24f86450c7a10bc7ee8fdf0c023f0c883881b23220f2240dc3891fa23f640258409266d0f2611980c71fae03647e2863d1fbe11bc060849f085e035c7aa81a71ada02ac05383c910b6135c2ca8ed50c022d5c7e186e3142a206c29984ed12f210b220dc0d71eaa35b40638fd70466030400080d91a21046e7ed8d0302363f5420d8e3501b2304c7e2441b9fb6106c6b64d119f8a0a2414189f793ee3f7a20dc0c71fae11bc11980c10156344439787f50835344611988a88237031c7eb846f046634443f887ef0e561f6c08d8fc501b233ec71a411b85120aac68b8fdf018e3f5c08d8f711fa1344611980c71fae030424f84330862) (ReplayFast.packedGroup 6 0x68c0288c7f19060a0404f82291f9e27342aa8fdb091a246a114c0510662243c0b5816f00a74fe471a4023826a3d540958ed5034635b402a8fd701a6013c1f08c7f08da218c26b84d51fb6008c2048fdd003a08a4788806d000a1cd43ad919504663f141158e35006605bc042843d12764e14029423380a2083c1438fdf0b3e3f3a115cd6d00aa04d47aa812b1daa068c7eb80d3009e218c26b8fdb004610241148f1100da11b41f08005232a0a048b440059fba0f046b691910e5622a40338e35000a345c42d8ad9053a45a2114cfdd1ada013c1f0844703823f54114872b115238d468b8d6b0306466a114c01d00a221ec14080bf0922031a011c12b1daa04d47aa8fd71ada11b41e080d3009e0f840288c7f19063f4420780391bc60e247e485d50e4e1ca439582230e66008c71a82291e22060c9fc422990c6135426d81a300aa034c03680eb22fa1c4416a8589109620b43ce914105e107f6028842f08761ed471a404f9fb2013c0ebc1351ea9013e0eb80511fb235b4065804f1fa200e496290ef02563b540d181fd24e63f4c4758067172a1c9c26b87570f863f6ca6f842f006e4ae467781c109da3c4449d8f7302de3f542248e3483fb075c0288d6d009e3f4401c8fd7055e378c39387290f8e07f43da842f041a3f5487e8fd307120ec2106c7c31ee107f67e88fd71bc61ca439987270f86320c71a80231fa643f41e441d79ada013c7e8816b03ae3f5c0fe8e071c6907f6157816b03063c4403681a101a601446b680550072378c75787270e5a0d6c3b781d5092a1f6414082b505923f120ebc0511ada032c1068f1103fa075c39387c321c212b425a855d1fb612047ea8fd3085e540a0ebc04f1fa235b401c81d700cd07f60278fd11ada00e40b581fc841b013c7e88d6d007205ac0c181fd9c6a07f404287350e56075c45441fd80a210bc21b948316aa207c7ea41d7809e3f4402882af11d62ba47eb4113859e219c2c5404f9fb203cc7e983b503ae110c7ea839108aa38d42298451085e04ac76a8d6d09d62bac0278c8103fa3f6c26b8b9507da3f7435886e1022605ac0c28c851e2107f60eb805121c1075e1da81351eaa04ac76a8d6d09d603cc7e98fd7156e218c26b8fdb1a9e00dc1cd839d0ea233ba0d9cd6d08aa38d42218fd5022e0fb47ee8473072206cc93283ce836735b40618033085e013c3e68733010a05ac0b78ecf1e2103ce02791f6818303cc0788397190203020b1d0fd1fa90566028847f0965046e24184b28233047c78841179d3a22a207dc8c51fa5038e2ba8fd881af18747ef40c78c723f7a060d10507b5021e0978ed4810711c42378fdf0dde3f6a028c0831c6a35b406c8fc500a23f6c0438f55018e3f5c06080e301ae3f0a071c1a70aaa11bc50a876f061d035e0418e351ada015406c8fc500a23f6c0438f55034e031c7eb855508de045c33a86710cee03040548c81042a09b485e83111e223f3c036835d11b9020e0288fdb010e3d540d380c71fae155423782330182035c24f87f30ede07540718e97010e3d5404180a702d605bc08c40d7818e3f5c21d80d71fa1038e0638fd700a23f6c0438f550aaa11bc11980c1007605cc0ac8fd101ae527404240d78106031c7eb80ab085e10cc7998fd4810f01447ed81170156029c05485a701ba38d47e280d71d2e038c3ad808704e213fc7e18f11035a0854136817101d24932043c0e30e6a029c05480ab0b4e38d46b680330106031c7eb80c125823adc0438fd11faa10bc79940e3814e02a405585a713ee38d206bc11701ae07f406e8ff681af037408d408389da020c0718f1101ae38d40b781711eaa3a5c06e80fb023701347fb40fb822e13b404180e31e22035c71a81711d2e03c492c40d7822e13b40718f11010605ac06b8f5502da3a5c0788d7e81c7020c0b580c71fae01447ed846f022e029c07d831302c63f3c18b81b31f86038c71a80d901ae35b47e28f55142a15541ae876f1541038e08b808302d60c4c7e780fb014e058c18b8fc300a23f6c0d980c71fae11bc0608d6d00aa2e5c7f74083818e3f5c0288fdb08de03040718e3502363d5406e8d6d1f8a3f640eb812f1daa020c49d820d1e21020e019805500d61d7439b80a1055a020a106c0dd1f8a35b411984ff10e1075e0288fdb035a06c467b411b81c638d40638fd700a23f6c2378117046603042aa81a702363f3c7f18ed502b23f440eb8531103a1dc40ea41d780a23f6c05584d707723f4a0acc43b293a392208dc0511fb6069c0638fd70aaa038c71a80c103aa01447ed81a7018e3f5c2aa806b08de08cc06087690ee220543fa8533093e1b942198fdf1faa180478487b30fb2016c7e940e3818e3f5c0288fdb08de045c11980c101b2035c6b68fc51eaa01542aa80e31fc63f3c1bd835d050e075c3b48377045216044c640e3818e3f5c0288fdb01ae3d542aa80d91f8a35b411980c101563b54673876d0ed21cac0078b8d08be3f4c31e8fd1255a16c47ef4051822e08cc0638fd7018201447aa822b01c63f446b68b8d00721c9c394872d0eae1ccc3b782631e22046c7248eaf03aa38d42a980d9221e3f14276835d029a3f3c075820c8237046c71a80511eaa098c788816d1d2e045c07881591afd098e0718fd10466031c0288d6d171a1c9c3e18159022e3f5c05380fb02ca36b4280411b81c6))) (q (q (ReplayFast.packedGroup 6 0x35b40688fd300463a5c06580fd0e4e1cb43b7814b02d605cc71a82031c2e140c4758fdb029f003c679414b88fe014425985530aca07540d38fda81fb032c0118e97006a11fc028806707c212c2068c0231d2e3c44074816d034235b401a80cb01a21db43b5872b0eb2019c0a680fd11d503467e98d6d0196008c74b80351e2206840b6847f0926105c02881d50aa612bc1f0840500ce0e547e887270e5650c43e5822301a2047c9448ed5038a2972098c0231d2e10bc224811789b238d2068c051103e11fc0118e970eb648dc0688fc50cba0a6c17f40d180463a5c07481a10eb605342768051103e045c7ef80d11f9e0a847ec81311fa60e7c1ff93790b1a4ac2098c1a100da016c23d820e822f0a741548fc501a23f3a07ec4ed0a9503460689210809f013c7eb8397018650647ef910d01e702f4028863d058a3f12061c3fb1fb1014e0118e97038a06ec0e08ed51eaa3c440b68ce6807301444bc8fd500f243f4400840300723f72027cfd91fa2154c7eb8d6d12f2014c7ea4047891a43f44008503080628d42a840398c7218a47ef4033a6d63c42018c4890c9a3d342178e350192127a011cfd90072013c01180f31fa1008e02880231ada03f471a8033018601ac02a80390aa6011c7eb85750aca12047aa8fdb034e045c7ea8475071610dc0988f1100ea053c55080310fc21ce40a5874480630d6c7ea8031083213b43ef81bf1f9e0d743bb8fc4829f030c01981311e2201d421b81a700aa01443b587690e664ebc0a5cf7905020ab405f91eb1f8904c60b78c8a822f00e402790fc808f013c01c8d6d008e11ac0b140fd80a200c49fc405389ca43f201cc051004600c46b685531fa6013c01c8fd7156e11b406780fd085e127c3f8872b1152014a07ec0471fa2033c01880230aa6014496b83b71c6a0e644548fd50e5e10cc89c4039809e3f4c01180310aea15947aa8fdb00723f4409584e71daa135c0d98fec8073008c2ba8f550aca3f6c6b680cb1fa60f9c01c806708fa1c9a027c4e50045011e01880230aa607f46f191e9220500c6011855302d6013c71a818b03063d5478881a100623f440238fd701a60754071c76d0e56378c6b6404780623f440278e3503163d540c18f1103420644011816b0aa601446408d6d0072032c0ea876d0e56019c1f088eb1fb212042588457078500c60278e350322011c011803119023f646be83c28063013c71a818b1eaa060c78881a100da05ac01185531fae034c0ea876d0ee21cac3fa80311fa6016c236925f1ada2adc49f80c105663e140248fc4806335b40278e3503163d540c18f110342008c2a9816b1fae034c0ea87710fea1db439581910a320144018893f1f0a479c8bb80c10092345c1fe85f2818310bc225814f093d00c61cb804f1c6a3f5c023807307c20fd47ee80c119da00c2027c0230a3205ac2a9807b009e3f446b680e31eaa045c7eb804507c203f455b86cf072e0f5c1db4045818622a4022872d1fb61dbc8ee4117822e3c440c2804f1fa2008c6408fd9080a26ac1e141279f8621347e2411781c63d546b680330186013c7e8807b004614640b5855300a2051c6c081990eda1dac369872b0e9e1ccc454808507c210bc07e8117163e15f208bc0230aca0edc7ed812b072e3b547e980eb19fd03f628c8583138213dc55b40e3809e3f440b5802302f6077c0f78f11024e038c6b680c300aa01ac7eb80fd1fba04c408b846d08d63f4c7ea83fd21f904c67eb8d6d01861cc4393938511523f541f090fd156d045e0d482230eae1f648be814b05020cdc17e834f1f9d03f60d4803307ea04d4454842f08661c9c7ea8757127613b485880c6809f013c04fc0c31ad9013e0118fd901fa3b5401f83a902d6154c0288d6d1c0e3f5c2ba8f5519ce1db43b5872b0e6622a48f1808511d63f74217804d890246d2011c04f07c2008c04f8fd1009a045c0b58131085e112471a803f1ada04d645480c3254504c601181590099045e026802300a2045c22487b4822f35b40278023009a11fc8fc83e11c6a22a4394873300a23e14259842f1d1a223c5578fc523d61972026c04d01fb04ac7ec404d8046013c026840b1fb1013676a8fd51fb2008c02783e107fe35b47e980fd022e0bcc71a87d11a2e35ac884804d233503f6011804f07fe3f4c2398d6d1fba01c404f8fd107c2135c7ed80fd02d6075c08cc48300723f4c00e805700a2032c0d1890f23c63f243938ad90eae1f647c882811f9e02fc19681c102963c4207ec0230906013c1ff8fd308e6027c7e8838b07c2014408887270f8603f425941119ada22a468b8d6b233638d204fc023009e10147ec404d83060462011c0231fb10116069803311521ca439687330ede02149c28d81085e0e1a000c1a701a61fc43f980010e561dbc454893f154238d41588f8523363f12011cfd7009e0f8409a812b1eaa35b476a80231fa60fec2018fd11fba378c39387c3013e3f6c02680451e21027e6f1872f0fea1cb43b780d30aaa11bc673910302d607f2026c48d088e07047f48fd4808b378c39487c70e4e088c00e80391fa6068c02a80d300a2320463f8c8300da03ac08f917d0d2e027c09887d91fb611c42358fdf1faa167c2e0839f1f9e0b9c114871103f600c402681111f0a07f40224229871a0e3c90d409f9bc61c9c111917d0e5e1fd4396876f0072) (ReplayFast.packedGroup 6 0x1443ec8281017e124406b403180463a5c0b9803080a7032c6b6400d80a20034241800b00a612d2006c0011faa000c7e984730722002c7e88053001a1ca40e48b8d1ad9014e7e880011faa154c2b28fd7009f25e46b6400d8fb600047ea8051008e3f5c24184af085e003420c40478fb63084006c4ed006e151a005c00d07c200047ea80031fa60e44239805b00e2008c74b8051080a10247eb8d6d1fba034c01a8067003a0014393875b0f96088c1e58ad90b3e3f3c0d289eb1fde3f0c00581c1038a3c4476a80e902da48dc48787a3023900361f080011faa000c7e9847300b601c40118e9700a23f440068483081635b47ee80cb1f92478c00e8ad90e4e33e43ec8281017e07040e28f111daa05b408c400d80060032022c30d0e4d00367e883e11fa600047ea8fd70862008c74b804308e626c2001c1c900023f5402884f71fa20e2c0018fd701a610c400683e1282635b2006c0510006013c246805100063f5c27b800c807324b42a3400d9fa2008c6b6813b07e2071401b854e800712342b291e48003008c74b8fd9001a3d540008e3502e600c473180011c6a00347aa80231d2e05cc01880031fa2010c7ec80d1085e35b44758134800300347aa80451fb6069c01c84491fae011402b816b007211247eb800d1eaa01147ed855508de034c21780830002127a022c0531fa600347aa803908923f5c0698fd900463a5c87e804707c2100c4008f111ada0e5427680450aa628d42a34057801a3d540698fdb013e15540ea40478382011a029c0231d2e00347aa808f1e220684036805700a600e42248fd7085e000c7e8807900a2031c14080bf038e021c7e740c787c611b41c4805b01a6010c3ec87c4811f015c01c844f089a3f64640808f030e1b842b38446811f014402b8dad002e023202bc03908923f5c0018fd107c611b40068f5501a610bc7ed809f034e15540ea849f02d600060008d6c80a700e42248fd700063f441f1846d001a3d54069842f00463a5c24484211fb6027c0d3855503aa127c0b5816d0fda3c4400791111da900e60068f5500063f440118e9700a2015c7eb80d3007202ec23484870912122c7e98fdb013e3f7c0d3855503aa05ac0b6808f1e2235b400b8de31f92059439384ed102a186c29940398072015c7eb800d1eaa008c74b808300a63f4c8698e1309da3c44048c3951ad9014e6b680571fae11b40018fd10712016c04180390a3e00347aa80d300463a5c021841718fe320c6f18fc90e4e1f2c3ab8f6d0d26014c2a984471e2201b407481a102da1d1c0a692370e1e4fdc25f82d10b1244b2029c0571fae000c7e88de30e5a1dbc236805b007200347aa80d300f2008c74b805100a602fc14080c71e22323400d8090818f01b40d0816d195d00e60068f5500ae3f5c06980031fa2008c74b80511fb611bc0d38555013e07540ec816b02da0d6c0478f111ada006c1f88de3085a1c9c27688150a661b8c01c814f1fa500e67eb80031fa23f640278039037e057c5898fce813f000c0718fd08107000c7e883e107c643f47e94057801a3d547ec8e6301a100367ec8051001a38d402b847f0892049a02bc0031fa201e40288fd71ada01540678de30e4e015c7e98487010602fc2e3888503723f6c7888fcf08de28a4043c29508363c22041c0791fb23f5c02b8fd3090e43f4201812f1daa000c7e88d6d1bc61cac05c8fd71ada033c02a8051010e3f3c0d7809f010619747f78fc2813f3f7410c8fd6810f3f747eb82a9018d015e7ec808708da3f6402b80031fa235b46f1872704461cac067805500a233fc7ed8569088e171c788828100da06a48ca405780463a5c0738086801b000c00683e121fa23aa006c02300063a5c0068f1102e235b47e88043026a10bc0a5400d80d63f640118e97025e3b54073800d1fb606c402b818f050203247e98a5d09ae027c39f40c99cc63f6202bcfd9025e3b540068fdb0362008c74b80e700ae01ac0018fd100a23f5c01880c902d6058c2378fd3090e43f444283e108060a048c2811082c70f8c236815999fe135c3aa87d32511000e7ec80231d2e35d471a817b1fa605647eb8031019205cc0b88f551e2235b455b80030e4e04bc76a800f001a3f6a0accfd902f611fc2028162826315b425940fd81d205b41c99236808b12341cf90d3085e01e40118e9700a243f494083e1008a014c0e081bb038e1dac3b487711e223d547e787330fea05b409892971fae3f0c300849f08e23f7a022c58d017e15242a887230c4618c201dc0231d2e06dc0de820b1ea900c60118e970062039c76a80e9006500c67ec81831fae008c74b803b1ada00c47ea8433026a0f8455b83f5072e3f747ff910d23fa3fda018cd6d03063f5c06480231d2e00ec03d817b1fa62adc5d581350e4e1ca411187570ef204340228f55093600c47ed8cff010d00c601180c900f605ec7e98bab0e5e1fd4236839900f215a4018844701f901167eb80231d2e00ec09a843d03060ea40ac80451fb6154c223936905de3c420c1cfd71fa2381c6b640fd89da03f4788417b87f643f20b1c44301a235c47aa415980463a5c0b98555008903f60118e9702e203a439387290eae1ccc07e814c8297008c74b8f1102e235b40288fd11c0e3f5c7ec847f024f15d425940fd80463a5c0b88051035a06ac7ed8fcf0912197c2e8812681a3)) (q (ReplayFast.packedGroup 6 0xb74082884b071e004200ecba5001e006c11382c31f26222c6358f9f1f3a0f8409c84090806102c7a78d571f2e3e647cd80d31d6a10e4a8c401b8bc2003e1618aa9044e25cc17d8f92801b2b0c3908aba801717cc004cc2718ee094c65040058e0e0b143a994b880073fe42ce909080033f6400183e11ada00140008fd507fe0fec7eb8fd1019e10c41c59412800700247eb800b00063d5402891ef1fb100260008fd500123f446b683f11bc625e439387290aa61f0c023803718422e647ed400b80123f446b6800500023f54240848d1fae3f6c1f88de312f22e54393852108f100260028397221a506400288c51fae03cc7ef400580063d54002812f1fb1001676a8fd300023f540118e971ada00d4004800500160bca002c0231d2e001476a80e700023f547e9839108e60f8455b800d1fb633fc749874c801b000c8718f54801300346b680051daa3f4c0018f5509ae3f6c7ec800907c2438c55b400980463a5c01a80011faa3f4c1c8847300123f5c067804500cd00267e980031eaa00047ea90f5001213b422a8f731c6a2d5c3ee400d80463a5c6b68035000a3b5407380011faa3f4c1c8847300063d547e888eb02b23f6c0068fd721ea13b44d68f72801b00047ea8de3041a1c9a004c0031eaa15a4028811a800b008c74b8ed501ce00047ea8fd308e6000c7aa8051085e00147eb80091fa223ac0ac8fdb090604c2005c7d10fa64424397809729dd00260028fd7085e000c7aa8fd9080a4ad2002c42f00023f540288433086238d49e08fd0800732fc00180091fae155406980011faa11d40d38071000a497c0b58009006238d40058fd100a20d92002c00b1fa20014007801b126a3f7c144800d1f89006e0048ab70e5600247eb80d300463a5ca698d6c801f00240188e3500163f4402580031fae155406981a700a23072006c281001200c471a800b1fa2012c0288c81052a3f3c165845b08b20d9c1634005800600247eb855500023f54002804f1fa1001600280c31fa500160058fd1000a3f62005c0011faa000c0048fd70aaa013a002c3e1001200c471a80031fae155406981a700a21024002876d0fe200340ea40098006069c0008fd500463a5c0198fd1008600247ec800b07c20ffc6b68fd30196019c395887a801700240198fd1000600047ea80231d2e002c71a80c5086e13643988cbf004d002e019800b1fa623ac00d400b8016003c7ec401b8012008c74b80331fa2010c00181a700023f54029887b0e56019c6b6400f80a23204939801b090235f41d585608017002c0008fd500663f441c5800300463a5c78884f105de1d7c3f08877075a0242005c0231d2e00cc7e88043000600047ea800b1e2203a40b684f1001e0432005c053003a002c76a8fd90ade154c00480231d2e00cc7e8804300023f540018475034e147c0388d6d00aa32bc8ca816b0e564444033850711d61314939400b803a154c00480231d2e00cc7e8804300023f540018475034e01c402880e713ca002c39f816b1c6a135c7e992730036023200ec00900023f540198fd10716008c74b8043000611d40d3807100a212b425a842f09023f4c02d8053232a1f2447583ae801f0bb417740099ada02640118e9700663f4402180011faa000c23a800907c2019c39380731fa63f240078fd91daa102c02b803b1fba3f1400e802515b100260198fd10002014404183f311d63f7424083dd0b6200248da408380660a040118fd10006072402880831fa612049398029017e00ec09d408381320a040008fd508ea3f242ca80d7006e18ca01dc0011faa06f427e803a80e70ffc7ec405780a20a1c14182891f9e3f0c7ef8077247500ce00181a700463a5c01980571daa020c964874f0eda021c140809900e5021e00180571daa020c0118e9701ce00047ea8475034e01c4029873e8107135c07d405780ae0f8401980011faa000c23a81a700e232046b680550196020c78881bd010e3f747ec88c5011e3f4c2768391222205a404f8caf10f6154c2909191079e16542f886b1099612b204fc07500a20a0405f84851fbe0a541478d051f9d023e4628fd301063c440e4808f00023f5402b8d6d019601541f08033000611d40d38071195e1cf42a987db1ee610bc256408f81ea06f403a802300a20a0405f84851fbe0a2414a828f1f8a3f3c7e192af062a4e9c19380e52255021e1f680fa810735b406580231d2e015401980011faa000c23a81a700e213c4177875d0eae02843b4828100e7074c1ad82b1255e3f1202bc03300ae3c4403a8073037a35b40008fd5000611d40d380231d2e014402a80350196019c393872d0f961f0c013876f0502075405f84811fa60e441798521083d01ce00180231d2e3b546b680350196019c393800f01f5015e00180011faa008c74b84f1012100ce0118e9702d605cc70b8e34801b05ac06092d6801710dc3eb40039fb23f6c001800d156e3f6c0058051019900367ed800b00463a5c028800d1ada00d406580670e521ccc01984830aca12bc2178455022d00ce0118e971fb635b401a80cb00ce1c9c3ab822300023f540018fd308e6016c03880311c6a00cc76a80e7034604743ec80570382071c7888fcf066e48da019cfdb006238d40018fd300463a5c6b680350196019c39381c500ae0684019405780e600047ea847307221f2c1e5805b00e2) (q (ReplayFast.packedGroup 6 0x41c52a410f8ba220fa086c21f157503ee15e8a6081a716c493c9318811f1b1c04740c393b6368a03ec6131c29016e167913f06664ee41238c0880a3149c3618051096e014421786110936030c310861f0aa61b8c06985471d3613b403e81cd0396016c11e854f196e07040e2833918b60db4628405b891212346668cc300e2016c500407d8dc6154c069854709da01442178e9b0ca2184424d80c30c42187c34785270ab631844118825104248b43b087e3100e42ec244848d264a1e4c7de8ccd19860cec02d8391083e1f743f0874f0e8a01f48be84de81a7014421786110936030c310861f0c36154c2938cd5095a0f840698c630ab6299c411848108fe20346648ccf06060e449da88b281a7154c25683e1039a072c069848108fe3324667839100e2464a069c4ad07c212cc9d980db193e308c61c805511521cac75040c38a4e1a3c37185531f1a1c9441d887d10fe1c7c413864b0ab6030c12c8c22818705ac74d894519b212442a781c118b605b40b78c470f6a30d2028c0fb021a05ac2938051021e030c08b88791f7a2d1a061c6170dc6154c289842709420afc1d9867301864be406985f4821f3edc08780510bce1a6c08686170b1a05ac17e8111084e425c11d8c33046e186412f85cf07f60fe47c686b9194e21e4385807b0f0e2d145528ba504f9044608780510bce1a6c2c6811102920c0c9c3880f0c32201c2e483c1140504466698b7880a3043c08880510d36043400a858d0c2e0bf4010849d1956186421293770c0a3bac88689412085014607d8be500422f2424e8050822f03ec406830317c904460878681021a185c0b582fd0dc6154c289842702220afc33986750cda4be44a290e1123d044621385130d02185c2c680150d361d4433b891f096a45645a7410f821a03ec0878bef0a4e1a3c088811710f23ef45a44117821e20341818be68223425c30c8afb189903ee086810f0b2a186ca3c80f310f221fc01087a50ff22034413830301f62f2c17e8bc302d61b8c2a98513084e0afc339866d09d24be427d803926822514764849122a23c047b78b74821b044408b810d0232334c5dd411985fa149c347811912de1e4a08cc8810f823d945b941178042149c24e855710461e446638af282232ef4087c5270d860e0431b410d87c2186ca3c88790f4a1fe443f8827175e03ee29384bb078e133447e855881eb1a6ca53407d80fa07340bb409b8d8621243cf809b19b503ce24e895681e3005446140338ffa00ca074c3ad092d038e0788d1a81af1a3421140d38056057200ac6270029034636e8318819b184465c40cb8e1a099a064c61325f9031e2c883d08187163412e40c1820e12f40a48b3303a216ba05bc7090143139c588857c813f0be4273882e812f0be404b4095885e12b424d905e80432c9c5c980950a3e13245d48af1059e008444c8a2d14d6027c7268ba2813f3064473409595e20b3c010809514d62e4c44c8a2c812b027c5d1809516e213245d480a106520be420e40a19726027c5d18519012a2dc40f7832715e2239c41c88790f2220343068b5b278e4a2c0cb8b9d028e4e4a04fcdcb11ce027c5ad8fbd10f222649ee409f8aa602545b884c917521c2c34084cb116a27246e58021235502564738b27066600846e5809481370b3c2bb906a81331b146f840978e164f4a048c67f011f184c43440879d4e1adc75d40839b121adc6cc4073820e2f1a00fc53b0e0a02d400f402389e63a1200fc023003e026c273800c8063332c1f38cc08047233c29d87050046347c37f866f0dce06d40f98c0e804714ec3828511004607b44c380df0062138c5368037069a0ed42f6807e8063007c0064023919e14ec38285110046084415488330de6123c2bc836b09ce2eb44dc40238a76007c98c800c803f233c29d87050062007c0f1874903ee02fc31686fe803f00c429d87050136542c00f8a2f0dfe22841a384ab01c201ca00fc53b0e0a02d400f80a92a1612ac011809b00e7139c2f4824300af089c127401f8a7600c400f87050a220d349af402381fe542a00fd50b0a761c1400f86e91a3e1bfc14e80e10045007ea8580311142026c4678347064e1c1429d8349060a038400f40318a7602dc3828511017a02ac05d80572a1611fc2518c53090a00c40b34057817614ec05b851103de10a40b3401f826e007a029c70713f5014628e85232381013e365933b0f82124c1b181c91061012e1d68b94808f1bf47f18678808b0d0c477404395b2134a01dcac5043e2c32019c341229900c61ac8353004719bc3ba401d820e2a12002c6130bc21a840068a95157223cc3078a9d0d160b3c76690b52886215c0808107020a1e9440688b9110e146c19381e7033a065c0448147003a001456288510046286c386898f13b2043c0a990cb0be609ac650857f0c524352002c00d064e184c479860f0e0e402c01891fd000900c63838a95153a0b3c8748ca502ea2a7a011c613157e1b8c42893d514361bb455e401d83ce42d442f882710aa1e6c85d868b0c2623c415586430566091c17882f506521ba40a88abf0e0e155c2af8ac50a4e14ac601401b9dbe2c2a008c61b14ad003e309945c801b2e9400d82c3001a17ac17d901a801b165400e8ba50036003c16182fb19221aa442b8afb0e023ad43098221152a23b44788abb001a43ec10e86890976) (ReplayFast.packedGroup 6 0x4aba0c7c18f0aba01b40358e291c4e18ec70c418f80da01ac2ae8e2300da01ac35b8e1a829f062c30185fb00da01ac0a78e211e8e048c795863b1e8a01b47a086b71e61053e0c5860300d205dc2aa849b031e053c4cc89830a461dcc4c5418f91b623ec3b9852311c9053e035806f029d062e036806f11123c942ae8f21031e062c791418f80d21a040bb888900da01bc2aa8f03012606320c5c06d00de1ad478c417780da01ac037898d144a2d9c4748159265101a6034806d00de05dca29818b031e478498c85fd0c023c9493a82111e062224036806f0bee15740918f211e2e15544c682bb11d1063e0c581770e061a040c7819118aa01bc0368f1b111217dc2fe818d02463c0c78b835d11b2258c0cecfc1120d06460bb818b031e1bdc037806d1e4e06440498606832301b4037858d0b2628ac4008f1d0b4653b4787418fa8a61a64340860118aa071c4cb8908831705dc22391e11da206fc1a741778e061a040c58177031e01b4038806f1e3e0a840c8809312990646038806d00de3c7c0c7912304123c2c10b8c331e26062c2fc81230321063e0c5806d00e201bc62a818f1e3e30cc15185f90bfe3c4c10481231e1606461238f28831f062c381868102ef061c0c4817683171a64340807100d601bc72389fd0316478462a8c450bf217fc67e418b8e061a64035807100de391c4fe86812246242410a87431cea30041d18c0d1cda0b0c70784d7144e39420c2c06b1cd6399470584d713ea281429189f083071b940bd8a250a42285a0a5c703029505ee4c48a05065e25b20a6c14d264905e63f387e482ef024c37041759c7a3a0c2d18e6e81d3012c07441718dca23ec15d899881d3249c0b880e882e701ac03780c882e30c94726851f02e225d44c8806b00de057a0b8c06d00e201bc46c88df11c6235446889770d2e1eaca6d881111f64b8400f88e482df234434894da82cf258c49b946b12fd0596035806f02c7032430990be82bf25dc0acc7a902a31e24064414f819252848e8404b809628c4085c4e7002103a604994cc812b4e44970404b80da01c40748a1d0096284c4f492e1101e44a4497895d281223e2025ca0b0022024c27482f90e161a04034806d00e201ac08588130ece1eb4493897712ea20f42a3809513a6411497d804b1c6222da04ac06905f21c2c08588130f5a25dc4ba883d06462034411806d012a27b46549496812b148417c870b002213a408588130f5a25dc4ba8767101e1fec036806b25f61a040a788a5099602544cd414fa8ce230426589c6821701b403892e1215e274a074c06d00d6042c51886810e1600440a780e9160e13a44fa89a5178e024c98789a70a2622ec4df92fb226e519a074c14f00221c2c340815101264c3c4d3851302b2231c45584e9116e03a445241598a2a22c20a8c093261e144c0a889e1002201b4035810725f61d8c3fd84d122a613a4025c04b136d05460088933122e2444274891d01d2242a0a7c70b0d02053c4bf86c302a225a4481806d00d60c0404989a71145054630988d4829f249c036806f0612184c4784023945601ac037802302a238cc71c86010b323902011ca2b029e01ac0378e4b0c02008a0a8c06b0b36167473986011c89053e038806b1cee38ea0a6c7e927b5042e0a78a310216233438380110d320be4274837d1192245c48589030baa19f4363807c821705640a6815f021605444bb82d10f4d0546036806b12d2041c97d913702a1057e0358cb311390566049815882bb236c67888d482b31a0438389a7112a01b4035815d02f205643b1415d820e237a0acc7fb2252162c1708661099a251a0a8c69905f20df44b4915312d9053e036806b14422c1c0a688bb178e041c97d925b13e905363408707064e052e049922a82931b1495241458d42003209fd28b039228ea09ac613152904c636586a50f322d449888ede824f07740a8401185f2004208ecdd91fea0934818411ba4f2123494085e710dd046605491de822f1b144f340f3843e2ad2076c6c3001d02de0868afc812f1b0c4b54011802202dc5684011a1ca02dc5a580b70e16025c30d801121ce175407682e50f2a1c7c6218a9c81db25c405bc0b7012f2b9c5a3809700222b9c783896481432f7c5a69335179d025e04b8ae715f1025e5738aff00222b9c872870b15a62c3c04b8b070a4e454c9a887f906520ce44118add0ab20c8c97240978e1607d405090e50a2216ac532874105360b12008c01115ce2c240088ae721ca03b404b811481db03cc33f80ed00221c2c35e868315ce1b0c08b8119178e2ec4293809714ee126c308805122862d848a481c9135d046608381170d8603cc33f80ed00222b9c04b807314e2126c30894e6822f04040a240f380221c2c573809701e601cc28b81f5014103ce8728ae70022025c08a855301e504565478107179d01ce0398a8681e703b438586bd0cda19bc57390e50a4e1d2ca2b40ed80222b9c5e08ae700222bfc083809714f5004600880b78e16439c5738235000230ac1228e990482353400c802b0b7a1822008c0ed15a2045c04b8b2f020e293c00880f314a50046076809715a22cbc0838a4f09762b9c008810103ea04fc08a80b70a2246c42978a50822f2b445738b31020e025c52b40eda1ca2b5452c8097864e025c0f380ec81e7149c30d80f312aa126c1e3411195a2))))) (q (q (q (ReplayFast.packedGroup 6 0x86c05a806880d71c1c05a866f25f208bc029821b00d31a1c03584ef24ee2a62029c3450e0e0c8c03486fb0c3227542ef817300a60aac00285e11bf505ce1918345146601a4a1985450e0e1bec0f88c0e82e31a745c5416382123cd208ac1b102c502865878115014105be192833c81d31c0c0744169a276198469f4167844e08ba001c00324bd0596001858682c7000c39f415f80061f620aec4910dee08f20acc2b9057a2aaa0a9cceb04dd05462f580950bd9053e33f85e3093a053615c8958814b1a644ce85410af61adc4f74025829e03345f48b03014a283438186990eee2dbc087802509ce07a44828b3f17862a040a68bb6829f139c0528b79057a2c0c55e8227043e3e720a6c883020e0eb42674025804a1e0a0a5cce3205502960528be88247000435b8ff081d31a64a6540d797862a040838b34819b2fa458180cd17ce2af42f0821f1d9a2cfa066cb03006e1c0c27480f517ca2cfc12d8abc81932de404ac4e90021020e0418d9481270c94a6640718c26073c9a6406f8bc60082036c69d008501ae33d865702621b1c56d406980d21c1c332826f0bbd01a600f86990e0e1a74332826f218a2bec113897312be17ac63c884f17da2b0c5de871f0199017e2418ba0808b0c9c1a18153008a065c0cc831b2751012e5f9801f17d9010e12d8bee804719f436540038006008c35380030d161a244a5402391e2184c42b87872601000e001804b120e24f446c806b1965000e4788003043e249a001c02300060adc035806f04f21e2c3b292eb0f121ef43c2880b00da01c458388ff051624cc00f892125c2245a011c67f057601ac037829f0cb60592001c8c11462012c03880e90006017c011870319e2010c50388e5129e24844dd861513ae10fc4d084e901ea096c51540438006008c678806d00e21b14034867f008623444a18093128d01a6362806d00e2233448889170c2a0252021c003004633c4362804311be26cc30a945c808719fc36282fd00da01c4970880f102244a443494090c220572011c0430046289447489530bb62c1a011c04300be01a44fc802281271854899406991ca253c4908069059e3d5a011c06b00de008c04988fb126619fc0b1402380da01c44b088d1004623fa049c33300da01c498991b72a1101a64a78333142d017e00183250d02052c00180d70086017c5e38a2511d2254c33e8c070576336a02fc05f11f6233446d86c30cfe053202fc07100d601bc02f861301921e2c3f49305139e244433f87e480bf01ac03781508087000c34088d9131a010c4c580d71306185448380930cfe017c381899902f24c92021c93d11b201b40388907130a4b84a45880e8047024440893128007000c034807100d601bc1a88023008623544bf89370666401c73382bb203a0a5c8e4404380d2008c036806b00de010c47d896106560564448404380d2008c036806f26521eb4440804312a6342c4a5404380da01bc99487ad11021ea43c4817311d24fcc471402380da258c4cc898d127a21443d688810dd62622001c06d0006147c011804312c624f442891cf1f79010e001851f0046010c034814f02cd010e036806f02de2352011c0690045000e034802300de000c02180690246258c1a8893706664022091c069008601bc091806d02be1a3ca6d819c82bf262403480430246053e197814e824701b403788d911aa05bc47d404380d2048c021815f11d2149c471415f80d2048c021815f16ce149c4b6415f80d205dc03481230086148c036806f060e1ea43f3814f1316109c9928982829f01b403783070f521e2403580c8808701b4035806f133223ec021897e824701a40bd81230a4e05da091c8fb12fe01b40378fc11265010e0ac8306804701ac037899911f625fc0af89328007053c3008c330c06000c0118043024605a451588012005048e9db8a2b267a400a021c1870bf61a040c486e10d621acca7540238c02000c011806b1d0639ec31e82c31cad008e00186030bf618040a7847f0aba01ac7418c3302e2423472b863b1d02008c256818b0969008e0358169080205d451540038c0617ec3008c33029e01a40018043024605c4846802282e301a48ac81691456186c51b41698d363cf2011c47f0c06180461986810a0a008c34d85cb0bce2e9c49540238c060d5430080230ee605a40c188010309008e51585050c060d54619868100d625ec13690bd00560494400861b0046266447d89611a021abc15d8a3d203d048e02180030bf6053c161806902ee0d54340806b024605c42aa863d0c7238ac72c818102fe350a0b8c06b024618f472a412380d6394c0b88e688087000c30185fb0c02053c0348681030e06242ae86e102ee048c021817d031e1ac452d418f9eea18f416c40438bf6180c3008123186615540c786b10d6a1aac274900121fa010c515418f92621acc82e40038006053a0c5c0a90ee645ea001c06b00d205dc2fd8601000630fc61e818b0926063c29388e31e2a26220c7c9991e2a23ea0c5c6010d0201ac73e85551cfe38bc0c0817f036a1b8428286b10d564efca798e5a800701a40bb86030bf618046198681030e06240be855d0dc2048c0c5855521421ac435590a5200228ac40080028317296c3588f7c829f062c300818b00da01ac2fd8603029e38947a4855d1e86048c31e8f2c829f062c0a7818f052e) (ReplayFast.packedGroup 6 0x26201cc3e1007201a405380e1081e0ea406c80e10d02089c5c88973013630146168bf518de31c45e5895f115211b42ca87270f960f2c1e684c1264d029e33386d529ea0b12034c0a70072199c36a8069162e27642ef4069819601a41d4804116761a9c42b8791081e02d457e8b3728122aea05ac04116761a9c42b8791092644742938b0d16965024562406980d2010459d86a710ae1fe43d2866b0db219a4390856b09a22bf45ee8b3717a604040838a79050a288c53786ad16c5029e02080390152029c05580e11b9a251420783a916761a9c42b87f9016a037407e8bbf179a14d42ee861926ca2f2207ec72109a22bf40808107100629e206ecbc7222e2f5a05ac0e101ba3b1c05a403980721a0400640398cce1b54a7a86d70cca1b3401c81f509ca0dac29e40398d0203f44af803926ba1a0436a84a516922fcc361800f158503f604d80398072032e2f080b5960e2fe45a180b3801e2afa01cc35b07c200e42f08cb106d20dd465d8c65034a337c1fd8c271136330201cc5e100821b5c36c86cd0daa19a4658837518ca337c1ff81371d8e312424680390a8e140c0b68c5c815b010465a409b8d02312a04cc22714110226726851f00b501f63dc843480f3184ca4940778efe0982030c67f013500de030804117962bdc55c8077006e52a45e4825b165d01de030801f00822f2c00d8077267e2dd203bc5e31572184c15c82270e02232c1ad80770586338435b8f9280ef2f0c3628d0d009e145c5d7406180822f2c3818af700c200dc27480f517922cbc12d8ab880c301045e587030bc62f1c24e83e100ee2dd403e8b5f00f22ae415d86c517861b2432780610a3e073c1858a7480f32bdc03c8bc680fb2f1c01b8ab915ee1b1c0a74079829e2ae203bc69905f20df403c870b012a16142ea8699178e232c03b40798d8e2d7a03bc03700fa2ae2035c07700f24a82029c9d5008b26d40028b24808300cc0a2401b80a6010400f804500361a743418edf164a1a943628b028037011400d86991615006e0208045003e1a7434c868315f6006c00286a31606216461240458cca01040448045006601ac382801f0d0602645e98abb166e2ddc36282cf015a29e40028a2c815b132c5b192a524ee09d44ca40998cca010400f870500d6011404492d301321b145ac84cb150102660228089000a3ac2044c04500d6010400f869915f61a0c35388570ff2216459286e310921b145db89df019901ae34c8bcb00d32bdc597870124ed010634e868300a600cc0358bc716ea1a9c42b885510be1e44406879b104e02245978bc9177e162c9888041013201a45e185212912474c08b84bf182e03f42d0951a8133014c34c806b0d06022434e8bc915f61a9c42b8791165e4c4410d822f02d62ebc2c5810110b22f1c2eb861112322ffc0598bc281132bdc035c05300661a7434180890d4e217438f806b1dbe2c1c5718af3190e0aec54a406b80a61a0c34c869d0d4e215c3c8885901122bec056861117fe02d45f58b4316ce175c44189190132138403540b580a6022405686110d06052402992d30d061a9c42b8089015a18445ff80b517a62d8c2708a78816b014c96986830d4e215c04480ad0c222ffc3fc86e322a6519c08080cd016a02cc58a84e114a902ce42a879b059e1c4c05940b58d3a2dac27089dc8167217c4138a3b0392126c42e871f10ae1e442f7809921664a2c54f40ad80661a0c34e86a710c21f0442a88570f222ca45dd8bb913862ecc5b9888302c6162c3908099020a02b45db84e1147e2d72056c1170a421e840b24099845e4adc52a408980a601a434c8afb0d3a1a0c3538859000a30945f285d700d7014c34c86830dc603341f084eb21ae26f2034c66d0cde1dcc37892f880a71a6458580458d322d2434e8bef04b62b0a019c70700d20c9c2ef851b0066199491f403380d200cc0ee85df0a360c9c05380ad01761f3c0e0819702021c1c022805316b22754353806b136900ce0198069064e014c38385df0a3648fc30b90cb0cca3b6404c81eb224e02241b880ef112608b204cc707181e14b437c407f8dfa124437d403380d2227c02985df016a00cc1a38345095205546c88089134500ce35080690bbe02d404c8519064e014c38386fb0dfe1ba48ff8671201614fc2f589d9006e0f7405980a9052e00cc0aa845708b601fa059c6e9113e12a405982c4816b1c1c1a491eb024d026638381ef064e026444f84a91b2214fc37b80bf01670224065406b90ae491409a406980d608bc10d870700a601a405980b517fa1b8c1f080cd0d8a1a8433d868712be04c42778ecd153102d603489d902cd01ae02986e300d20f8406686c513aa01aa059c707068a081434380530dc601a41f080cd0d8a01ac2ef4099853a2c82034c05300d21a1c33d86a710b202645818135184902660348687006e1a9c42c85e50166014c33d8b3f01322a72059cecd11724b4c380406980a608c41a2890105ee0e9a029c06900a6177c4ea80b30d4e215c3c880b512e222e44418700816b46b493b8b148167275456d86c700d700144da406980d2177c28a83270a8a150c00f870702a6109c30b923f0c5a05746a880bf1f0e0224231406980a61c1c034806b014e02cc2ef406b80d6229c38387530f9e1bfc3378b9f181d01ae21481431bcd01a6383805300d61bf41a480b3045e)) (q (ReplayFast.packedGroup 6 0x2b0a052cb0b1796006c060409396da431458589731219023e945802480db1ee43db880d2176195427a401f95862c2c5c88afb00da2a2c00f8b6d0d8e43fa036cac316162f2c2a98afb02d6041c0498bf700da2db404787ff10c9024e5e58b0b020e2e4457d809310921fec432409395861b1c5b6806d1706219468c91d080db2c2c5a4870706462e4407e8a8b020a2f2c01281071389007e58586e31586010c5c1806d004a007c211842b00962ef45a480930f721efc3c888270b16040409f4093857614540ad832523a20d7c0e4832910e62742036cac300862e0c5ed832515f61b1403686d10e0a184c5f686cb10d214843e087ff1022235c8e881470392065c080886480db1b1457d804317060e940218b8317b603f45de861516161b141928afb215620a440587b923a201b40e481110a32024c28f88d7028e518c0cb40939a3e19c4068406d95f62f6c4d48bec80872d24585806d0e0e2d241a28b0b0df6189402140478b5a16dc04f4029a09a411c2788f2e800f03641dd400589ce1a64384801121ca316406b8153005a0e6c1ce80470052024c28c85631af2001400340938052316406b804702a61a6406c802d11c2049409e84071af226ac0494029808e054c014856d0ae220aa023c047029e0082023c0d702a600a4872804703e6029434c80d9044e316438483e1028614fc08780bf069604c462a404782a600b4872801101ae029409281e9008e31620a9c15318b230ac008815482a7054c0a7c011029d0556161811a82a731642f680d715d6353c98c8541024a14fc62a801f027a07cc31182d281af004406b814f85861c2407a8b390237089c55840d7844e3164008811b01ae31547b4813081af046c87292b3044e007c34c814f15624604a3880d6829f046c87292b3044e0a94558413198562ac208dcc5921ca1a64052814303d2051429f811b024e2e6c014802d18aa04c4092834b12cd052669884f11b79046e384811a828b0f7c2068020828732b498c41358e1224141da413194da43bc06940479af2001a002c005008d049e00285a4822f00148824115800a48fa089c00515dd044600288f4820b001413740fd800a132a073c005143d039600288f681c300142e140dd800a14da06cc00510e9035e0028c40819b00140c640cb800a38c2064c005042502d600291ec813f001433c40898ef61204a1e40338a260092018d05704a2367a012c031004a2de2018cbc3016a022401083ad085e00cc1da82f9006202d42178089004212b424c9048806300cc04f8030816b00cc0188441176d02b65348020811300940648032804b2c0c0448be1004a481459f805b0049022659f8025006602240184025819a0d6c0128be1057a0b0c55e8227043e31ac0a740a78bb20082048c2cf06661c72012c0250067003459f8abd17ce00cc5f486850d4e215c3c89409160501ee24c8020806301ec0488031167d00e6199878f0f2242ec3dc93311b0d00c601880391606029c0304039804a00e2018c03100f62dec01c802500622c6457082cf14be029c3618a2d16e9029e3098abc813708d4089406980420af4690403997c200c45bc803915022cfc0e78b0300d21e444418bc280d31ee4411836106520ccc5f480cd23c2127445e4039950201a45678039168101a6034803115022dec5828be3057a409c5e2409980360df2018c03100f602465828a8301222d045e2933517a902460838bc480f72cfc034c5e116060b3c06b4039a5a62cb2018c01109ce2c0c04a802100622f0c01c86c317a620240488abc80732f4c17c8be90d320df45e18a8103fe2d92018cb0714fe2cf45e3810317a1002e0738114801304445974005844e0024002800b00d23012005c253052100160028c0b013231a2004c0050d0200242f5895f184e32841138030801300e400580090136002c01c8009044e01ec2d9803080f7089c03d409b984e306c2d9863d185101ee03d825318e101ee31e825318f500e600280090b2a002c6058ca10b7232542d98c97007230bc50c86670daa3b746498d750c0900e60028ca1192e089c63483eb00421b5c34086d500f600344b9805d08ce102464d400b800a002c6058009192e0fd401085d50c72328c2e2840f000a442c04d400b84b2002a004c039044e002400282590137095c634403980120014605800b844e09546024009801600e420580088073089c01c8c748133092463e400b844e0014340800a80d309346334039800a307c1298c9a8013089c00280088063094c63b400580d200c40028681189e309a018c031000a00e40708481096200c400290fd0dae1b543bd80e5032900e6002803121fa1b5c36a803901321dea01cc069000a00c487e80210d020ed455984eb0aa6313c6688cd712f23302018c00500421a040188039198a0fd42f98cca807300c400280210d020fac1f685f319ad00c600280210dae1b6436686810daa3a7c01883b508aa10bc04d80391962337c27585650aea154c09b8ce518ca111462440318062029c65e8c14814f0f941f68c10813730ec61883ed17f502666b7845c80d3001474f4039800a1a046274005a79a00e400286670daa20146d78606800b001416181510071001616180390baa0aac333866500d2174c30c80990bbe02b400291b881331a045a486811616089c4b98ac317ea003a034c0390806) (ReplayFast.packedGroup 6 0x3ea4006852720be380c761915d24f205ba025c167003a042201fc00d1c06009c008804900a20414025803e80a3003446980031f5247e4043404b801a04240248027002618ac701801102ce05a411384f9020a3ea2024c00d1c06009c008821b0092012c082810b1d15012e00688d31c06000c04390ef1a9e030c0b785b90001012608480270026000c0b38939007a01240838bc700a22d7a024c0030212087c520402780060424013821f00921c040838a40809300340138049007e0034025810b1685012e084858b0f2e1ffc26684bb021a0422024c04910461e443fc81090b160b8486d8b2e8093003470181050646234c2ea80130e16155c2af81c9070a0aac01d800d021219fc36185232676183c98780331649009e00680491c060414013810905ca1e5c3ff88270096155c5df852700e5012e0849153099a2cdc32c800f1575012600680030212042c5e38b4317ae0b8c542403f82162f1a013c0030212059c013801d803a2f1a013c013000624e40018027007b02940844027801a380c08280030212149c2ab88230f224c440044011801a00440138575044e2c8c7fb800d004e037c0088575096a11fc05e8b230026000c55691810096061c1c180190471009e006810b00262ab4591837a8027003411380992236042408a85ed004e004c3638c6d043e2a7a013c60f128205c2009c00d004e446c2ea8105001a1a64084867f0025009e0068003004e00145424027801a0424002809916ce2f1c08395150f2e1ffc26684bb001a00145eb400383ce000a003c51f0a46022c0bd4003800e04540b384ad02ce003408a83270e160e1401e80031b46018c0328055000e01247308f6b06fe0a6c0b58059015a412487e803f115e416c7c78b9b010a0e2c00090630e620a4c23b87c302be009c20c819f20be123495d4059800e04541da4003800e04541da800d064e1c2c1c28007007a012408a837f053605ac00880ad007e000c0958264807f00344698992800702b487e8f8f17360004001915d24f1000e02c88af007e019409f8f67208e3ba4827904d08ee068c1498555000500fe6a28d9d19ea34743d8803f03461c5a01ec00d022a001c3858327070a47f453983b502aa1a6c01e8099024e02b201ec00d022a001c1da83270e160e1453991fd06fe45ac0b58109021608f4056815321fa22bc079803d02823ea44bc8fa682ab045400383b5030100f66d38d591a8a1ec467a81a70079001e0068095001a1c2c193838523d647f40858b2301fa221c1e98699024e001c0564153844e3e8c7b390490c8e4132084c109022b02540064109919604544658a95161a01bc30986c30572042499d40e5820a148434980e5235e254208ac00d000a0be488d85d501322c1c34c8a9515b6184c08286c700274f8400991aa8223003412180c90ce641e2087c115021e05cc843410f82ca043c0888dc8822b055409e811502a636ea0aac18b1b8a05546e74173a11e053c6ed41659b7e094412b82591fca3ed48de9022829305940ba8149031a043c0b98d36831b41fc2788f36829304f408a814882eb05d409e81151b8505d66ec810f210905960b283d9027e05d20c5c13f028641f20c0c3dd015904c60988d9f0262060482b40918d220b3c1998091049634f20c4c243048202e490a418799da46020c2c52717b1060e8ac81f9171d060609e9050806300040188d1722fe04c2063c0c71ae501fe456807f248e4aea03dc07b1ddd053633f8105029905fe082855682fb3694825814f20a505de05c914e8213059c0bb40c58cfe1b2c3cc91ad25aa06944278789108609ec13f8109051a0314042833f0f5e1cc20adc0c10c2e056c06986730de905760e380d880ff4aec03f8c5e805300a409f86de81130224256413182ba04c40a98da282bb05746d4417b81260092038c6c300e105e681d814f207905de0828b0682eb3d1485184f1213505ce6e884f11bb105be8248da3029e41420b6c2bb0f821e349b190ac82cf042c00641659bc22bb469d4163814e2d1a0aec14320c1056e01980c101ad019e1f0806680430fdc010415587c600820a9c3e90041053e1f3802082870fac010413f87e20082031c063004101960328020827b0fd4010413187da008208ac3ef004104461f28020821f0fcc0104105893a0082072c3c500410366276854c804b142401240d78a160092069c50d0049034628780248183109c012409382b60092045c515004901f6288802480eb179c069405f80ea017a039c037179901760398b0680af2c1c5b38e8b1219007e07483b4801b003400f405391061e4403e4041862a0d52006c041001a18ac029400d8082003402b82c3279a47f486a822701260c9402e80fd084a0dbc1bc808b02dd015e006809301821a842f58056818320141208e99141d02963f58a7881030ae415e8aa6808b0af454b400d814a01044ea800d0c560112006c6a1001a020406840a98b1a01ac05480b904d21c8a040c61701820c8c020858d0102024a068c0411292014a059cb4301662c1a060c51701c9024e0208093122a3be205fc701020e22e2052c6a10bbe0032049c95b1481012e8fe91a70b79010e1d68020803f2d245618b0b1722007c5f986c328b9007e0068093003e2a2c383851b064e045200fc04316da1b8c00f804b004a1c1c052401f803e024e04980438086))) (q (q (ReplayFast.packedGroup 6 0x129c59285d50926031c36193e100ee02240248493018e1b0c30d8081191e4cec3098ac08093031c02f80b7009203fa05bc22700ee02dc0dc8f92809304a428f852f009103fe1138077018e01447c98971298e0642055c05f0252058c055811f0bd9029e082803e8113047c055812900bf017c08f81610156036436786d1014e03fc8c7803f011205f41b9910b18ad03fe02f816101b247f4591803f02862a340a540a780be058406c85b120a6029c07f8143007d029e02f81610b660dca02fc18b014e41944a28177037a040ca59818b128a05dc62f8e9b00be00cc0ad40a7814e2f640c58beb0a4e2fc2053c0a720ce054c615818b031e0dca0dfc1b90a4e01fa0a9d0690c36031e0c58026814f06fc05390690b32166c82983350001029e2ea81530d9e029c0c5869f018e0efa0dfc5d502a61b3c053818b017a47f41219017000218ec2ce9069018e414a0dec1772689052e825813f1b49050e0a18da4823b0454083811c810740940a58082809719f433f804a8297053c0a54135826a051202bc4f900ad06ee0098a7682273b0c7dc8253049240bc7f98ced2385010e08a80430225060e3638c9918e630dc13b8a9e8007000c0c14031800600c203fc00328d9007e001807e801b007c0064005800a003209ac1350019011600180448103000c040407980f20032074c0e90019020e041800c8373000c5134123824600320a5c14b001901d603a800c81eb03d400640fb800603ea0dbc00303f105660018158836b27bc006404f809e00320d9ccf1001906c60068003102d06be0018ce0835b000c4f1800c8357000c56f41a980062d120d3ca6d0019069600188be834707a400641a1a39600320cfc00310690676674800c8333000c456419580063bda0c8c00310d5063e00187f6831b3004006418ba1ca00320c0d48f001905ee98c800c82eb3d740064173800622320b8d11b001905be62c800c82cf3934006416598aa00320b1c6c10019058635f800c82bf000c436415d89d200320aac4e70019054e873800c82a31ae400641478d6600320a0c703001904a6384800c823f1a6c006411d8006298a08ac00316e9044e0018b72821b000c530410b80060d42084c00316f9040e00182c881df000c1a740eb80062b92071c003170103662f3800c819b000c58e40c38d6e003205fc6bb001902ae35e800c8133000c548409580062a92049c003154502460018b1a811b000c5c2408b80062dfa043c6b1001902160018b5280ef000c161406d8ca62b42031c2271f35015659c800c80a3000c5d24041801a01045e381e9004901060018b75165e0ccc1748bbe804b004c53a402180262932003c00315c6001c1998ad0800f001c006803f20e21adc274806f20e5001e02880630652008400382e926d6000c37194b1007e04b40e18125148e005c0468a10800f000c01f80210dc652c4096888d054a2da40e18623295a0d4402880630aa60c94012831f032e19dc045800700a900962a986e3010d00860318051004a00840208003028e0ca437183510126525c57a4041800606fc3718041028e0ca42a982e906a22da41ab82fd01260a04152852302ba527c0368ebd1dfa3fd48078ac90242516410080770e990086194806305d2000c5238b77004234244f940258652018c01282e90006154c37194b1230e0d4417e832900f6291c0e783611e0a3b2c3df8085104e43b2012c00302d60ca402880630aa61b8c1a88b6905fa0094291815d1dfa3d0c1748e10804b000c3718351064a154c0458161269219dc012408583520212043c0930a46015606c811c80a3000c02a86e3007e0d4417e8133026e04a4194810100c60ba40288efb1bae3dd40d180851e8203bc0df80931a3652b40484085823e03ac2b9407b80062dda028c9ff1596014434884c280ab000c0808063007e04dc094813300aa01ec0288dd71df627fc0428ac905d63fcc402900d010e025419080ef23f22a446bf8fb904e639e204ac6770ce2038c08980919f72094c8174087864a024c18e408580063dd4199835d039e40bc52183250126022c18e819904d2472203dc03f026e41c202ac03f026e01548384063960e2b4400684e700b207a4025867d0d861a44032806309de452438a91f280cb000c5714063801a1c2428b8905205a15e202ccad100060ccc571405580062b1c56b405180062dd41998aca8097004c522404980fa15e201fc00d007e13a482e4025804a034c244823c807f000c024803f017a02ac9f182c1202900fe01f8ec322ba44340564049801a000c01f905d237a405410384e72302460c05c80bd054e31542a7903f02b100fe7d4803f202a094c6d1403f9f52368c12b80c320c200042f685b90532061c0b7403d88b6033201cc003044e00ec0ac82c318d5009e0018227007605641618f9c8043000c5bb93ab1599004e5df801300e6000c5ba8bc71c022cba009c07315ee2efc5978003001a2dd402d852f00fa147c16783330d1e1c242738579007215f42499311039224a469e80910f7608d4124879f0faa2f2499194a909ae0082008c06f0c2201ea001c00d05f2003404a80110006042401e80270026029c0b18bd91512040c5e4403d80220542013c109043e04343808027266a2a72013c0bf0211004e1138fae8023003470180130006009c0088049007e24e401e804b020a) (ReplayFast.packedGroup 6 0x2e08380688003002c00d816f000200540478031024e01dc67680168017006c0b78001002a023c0a08031024e003401980050016456425a819901b600a41b884470dba119200bc01726de093a00bc055035a225c2cb80dc801b00142568017001a002a00bc16f0002005400d81a721fa005c09380e7011e00d418984c6806b069c00b910d074243f406986db094900c605e80bb01de0602011c0230dc603345688195162a465c54e40238d8603345688971153a2cbc309916314aa0c940118799059a05b2017c22712e23efa016c5230181000609c80008033051c0004015826e0002004c0c30001001e0008019000e030c06c801500120ed40a285b91b823f9c03b824d204900660008007018603640048019005a04fc03b8d94805b000400380d9001200640618015005701dc81740098002001c01580c30a2e00540a385790a3e072400080050186009c004802c805700ac003815f002a000406c80c3005a3a2c0c88105057a40ba016c051044e01dc0d0402b8002001c0a380fd0056001c00a81a301b2041402b402b8002001c06c802b028e00f428d802d01fa00bc307877a805f00040158007028e0364761802d072e00f45758ced075201dc00a80c303060b6c08b84b900ea009c9938040805b0004003814703b6079407e811f0c2e244c06a402b8002001c0618015028a16e403b811a80330af40214015800e036406f8015009a0ed400c40158056001c30780150b6216e408f80d908c100ae00080072742124c06185d5039201441138f9d108e064200cc001000e036406185d527420144041401581be001c06c80152192078430b858d00d6047c254862901520352005c40f0005001e0008139023e0544094816f0392001c5e38b0700fe19f400583630f721e4400c931105be2a6c32d861327fd00660948e8a8017024404980ed0115001e000811f02a204cc01680070032002c015402d82521b4c3689441033d002e0b7811f02a204a4003801908260f0420a83a9005e0f5491681c9001605ac009804b005a01ec1b187b90f221fe47608b0100e22a4a005c00102de047c0a88129000e006420983c1082a0ea401783d5245a04cc09681c900160a04331802d00f6293c53e8621282100b603b90350a4e00b2017c15903721a3c293899f057a0452005c077001600b60b780268017002c2939034801701ec016846f1b2a3b8c75180cf001500b66cb8ee51d4a033c01a80670e4e088c0588120805710541d4807702de00ac020931b037240cc6c9825700c500ae03b8159205d006603b811f02a204a40b781c90926037c00c80af017225ec11388cb02ae042c02b802b02b200ec0ca8f94805700ac0d48a1b0c26066c55d402b8d8600b48a14019800e047c0a8812900320f54533802b100a16fc6c69376805b06fc29393ff00f500ae1138077049d00660b7811f0822011408f8151112e02d43678805230200642c783bd0886182a003c11f02a204a400390c90232121424081110b99001e08f81510252072403b802b000e041403f400782de01dc01581590d86001c33f807f213e157c4118641105100ae6ca902f027a40da014c0df01b6064a00bc62f091a05ea004c97101620642001c001028a030c08740018092057400b85ed000201240ae80170012000c0aa8030802f000c08f801724f60004024812b023e005c05f86d126d604bc369819702ba0554017805d106e049405d802c802f0124000815502ba4dac0158837024a02ec8ac803f008e005c87e910d074200a4068404780920574000802b024a47ac0018ec31fed00ae024800302ba055400080f701f22bac39d8117002e2c8c7fb40178092057405640038002000c7f190a7054a00ac07c8173047e011c0b84003809205540ae80010102047c00185ad0b72005c6c280b922b2061c05640178192027c05c80a28007020408f8049000204bc095815502ba4dac05f86d10da6065c00b8837024a000c05d8131005b43f496c814901ad005e00080490102047c05f86d302e205740158017005a03dc07c852501c22bac0ca805e81030624000405da1fa00b407b80f915d649e40688117029100be0008049025649cc016800280130f6c1ee802d01760492000c001010201dc1138e8b00fe3e4a000c0810112000402e80a7164604648c08187005e49cc15e80091b1101760538b23044e3fda022c5cd0c4e25f200ec2b900890006000808101120174082806f007e2c8c08c801c80bb01240438105007e12b45919159023203f4077822703223e847fb81b1032900766d48d172036094c4208fae8013404c0a790108003020400e80890002002402e802501424cd45ee807b01362f62050cb07161a29240328e0115f901762f681708013008407f8ad08003022400e80810202029400085ed02e2002411a8bd900ba028429380b701d6380452540b780b60472052c0810486069409d408982ba012200ec04902ba020405b80810112050401280ff020e0294004801d1272043429394c68113047c04080bf01b20224063802501ff03fc034c05316864cd45eb405380a601a40664053a66a014c03d40ff94f24cd452a40c781b202da044c081023e02fc06c8089016f2c1c52480ab80d20192044c081011200fc082801c8113020408081b7027502060aa804880bf05e46cd40498156017c0b180491196)) (q (ReplayFast.packedGroup 5 0x3141124019801e0af400180210046016c03094110a3e183c30c816700324b4401680568043003c00180f324e22ca200fc005003e005c0078625031a02cc0b2851f065205fc68491b2803f0004004800f057a007603b8c9c8037000c00085d500e61b0c00d8bc7029a2ae200dc6c30016006c3098ab8803700040048519001e000c15e85d50cfe013a00ac01501e9006600a80ca8017003c15e800b000201dc11388b90341002e0078025002e001c00c81cf001e000c083800b0c2600040048a9d11061e443dc91b306662afc00280268033003c15e8001001201dc7b0400f801a038c007808d000a042400080d9020a00642568043076a067200cc00f011a0014084800d01c6000406c8115000600640d9808509ba0252007c00f00050066086810700a5003600180190036096c001800100ee19fc00680cc80372a742ca801900aa01dc0008095046a0024a0740198032000c562825b1695006600180190cfe025c54e40198c36000c167823522be096c04a401580320002001c0150006004c5844003802a2c240038af70002006400480030036160c482807d09de46fc9b4401b8006000403282bd00122c1c082802a800700545848001000616e4004801b1646046a001c0010012019415e88cb0baa0074583810500062c8c64e89591529000e00080091bae044c001401d802a2c240038001001204d400dc005161a019400085d509262b4419994851529005e2f68000802b0004004859500da2b4403282bd0d2a2c3402a80771f95004e06c8000801b00242ea807905763272000c227002e0004009800d0d86232c15e90cf0c6a504400a4017802e047c0da81ab0002004c00680cd02121a4403d82e90a4e18fc8a4401780260004066809d01c5004e00080170026003e36180cd001e025200bc00106660056011800080270164000400d801a004c0aa8001005e3efc1998190802700340da811f00ee32245c4400d8002003403b8013002a064404c82b91f3d005646586c30666089454a4013801a0004009861309f206a4492805a802719fc00680010a72018489481912621003603b8971003a3e7a000c001161a000401c8001001a003c562400d80022d2a005ccdd02d1000607480010d8a232c006806f002601e40088ab500021b140068005006e0054005801714f203940788a88802f00043628141001a004c0028015020a0af4037801b01fa01dc00f91592065005600280b280270014084806f0d8a053404a400d80ca01bc46586c500f22a52000c16f001a000400a806f01e2008400981a700aa06ec51c8235024500560008005002a01bc07d88b9035d005600580ab160d) (q (ReplayFast.packedGroup 2 0x5740068015168d002e00780070026002a004c00f17e2000400482bd003a003c00085d5119601e45604011800e1b0c5f58b4700b60ccc28f91b302ea1f04a618bba8017000c006818500b5001e00f80070d8600e2003c01f002e006c003800b02d6000c007867f057a00441138077003200ec5628f4f0c26) (ReplayFast.packedGroup 1 0xf000e004c00680011196000c002801117e10016000800517d50006003800101b20034004800b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32320 : (runProg 6 (evenMask 217) (s32320,get4 s32320 0) p32320).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6439 := (m.poolC false [18, 46] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h44 h46 h50 h56 h64 h68 h76 h84 h86 h90 h91 h106 h107 h114 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32320 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3715,Z7630,(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R Z4616 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1850,(R Z5963 u68 68),Z1850,Z1850⟩,⟨(R u117 Z2761 117),Z6898,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z267,Z3886,Z7806,Z267⟩,⟨Z1129,(R (R Z5030 u50 50) u114 114),Z1129,Z1129⟩,⟨(R u71 Z2010 71),(R Z6410 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7034,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z440,(R Z4258 u90 90),Z440,Z440⟩,⟨Z1464,(R (R Z5389 u90 90) u107 107),Z1464,Z1464⟩,⟨Z2334,(R Z6733 u68 68),Z2334,Z2334⟩,⟨(R Z3263 u125 125),(R Z7287 u44 44),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z682,Z4423,Z682,Z682⟩,⟨Z1656,(R (R Z5638 u50 50) u114 114),Z1656,Z1656⟩,⟨Z2505,(R Z6818 u68 68),Z2505,Z2505⟩,⟨Z3521,Z7489,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3758,Z7703,(R u65 Z26 65)⟩,⟨(R u20 Z876 20),Z4667,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1899,(R (R Z6015 u44 44) u68 68),Z1899,Z1899⟩,⟨(R u56 Z2834 56),Z6927,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u7 Z317 7),Z4066,(R Z7845 u44 44),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R (R Z5238 u86 86) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2057,Z6526,Z2057,Z2057⟩,⟨Z3071,Z7121,Z3071,Z3071⟩⟩,⟨⟨(R Z517 u12 12),(R Z4283 u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1499 u125 125),(R (R Z5445 u91 91) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2402,(R Z6757 u68 68),Z2402,Z2402⟩,⟨Z3337,Z7338,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z707 7),Z4483,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),Z5685,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2629,(R (R Z6842 u28 28) u68 68),Z2629,Z2629⟩,⟨Z3579,(R Z7522 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R (R Z7737 u28 28) u44 44),(R u1 Z43 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z4931 u50 50) u86 86) u114 114),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1948 u46 46),Z6119,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 Z2891 56),Z6970,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨Z334,(R (R Z4099 u50 50) u114 114),Z334,Z334⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R (R Z5298 u50 50) u86 86) u114 114),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R u57 Z2097 57),Z6622,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3123,Z7173,Z3123,Z3123⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z4326 u91 91),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1581,(R Z5486 u91 91),Z1581,Z1581⟩,⟨Z2437,(R Z6781 u68 68),Z2437,Z2437⟩,⟨Z3386,(R Z7388 u44 44),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z746 71),Z4528,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,(R (R Z5756 u106 106) u107 107),Z1765,Z1765⟩,⟨Z2656,(R (R Z6859 u44 44) u68 68),Z2656,Z2656⟩,⟨Z3619,Z7567,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3864,(R Z7761 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,(R (R Z4985 u50 50) u114 114),Z1044,Z1044⟩,⟨Z1973,Z6329,Z1973,Z1973⟩,⟨(R u57 Z2947 57),(R Z6996 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4216 u86 86) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5344 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2213 u44 44),(R Z6695 u44 44),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7235,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z644,(R Z4367 u91 91),Z644,Z644⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5546 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2481,(R Z6800 u68 68),Z2481,Z2481⟩,⟨Z3452,(R Z7440 u44 44),Z3452,Z3452⟩⟩,⟨⟨(R u76 Z791 76),(R (R (R Z4567 u50 50) u106 106) u114 114),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1818,(R (R Z5817 u50 50) u114 114),Z1818,Z1818⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6881 u68 68),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3670,(R Z7601 u44 44),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3722,Z7657,(R u1 Z13 1)⟩,⟨(R u65 Z843 65),Z4624,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1858,(R Z5979 u68 68),Z1858,Z1858⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6907 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z288,Z3919,(R Z7813 u44 44),Z288⟩,⟨(R u7 Z1139 7),(R (R Z5042 u50 50) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),Z6439,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3021 57),Z7063,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z460,(R Z4266 u90 90),Z460,Z460⟩,⟨(R Z1472 u30 30),(R (R (R Z5403 u50 50) u90 90) u114 114),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2344 u125 125),(R (R Z6738 u28 28) u68 68),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 Z3302 126),Z7309,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z687,(R Z4435 u107 107),Z687,Z687⟩,⟨(R u1 Z1663 1),(R (R Z5657 u50 50) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2522 57),(R (R Z6829 u28 28) u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3531,Z7496,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R Z7714 u44 44),(R u65 Z30 65)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R (R Z4674 u50 50) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨(R u117 Z1911 117),(R Z6026 u68 68),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2864 117),Z6931,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z321 71),Z4078,(R Z7851 u44 44),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R Z5245 u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2071,(R Z6543 u28 28),Z2071,Z2071⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7145,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R Z4292 u50 50) u90 90) u114 114),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1553,(R (R (R Z5458 u50 50) u91 91) u114 114),Z1553,Z1553⟩,⟨Z2408,(R Z6762 u68 68),Z2408,Z2408⟩,⟨Z3352,Z7347,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4490 u50 50) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,(R (R Z5696 u50 50) u114 114),Z1712,Z1712⟩,⟨Z2640,(R (R Z6846 u28 28) u68 68),Z2640,Z2640⟩,⟨Z3594,(R Z7526 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,(R Z7743 u28 28),(R u65 Z67 65)⟩,⟨(R u20 Z973 20),(R (R (R Z4946 u50 50) u90 90) u114 114),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1954,Z6162,Z1954,Z1954⟩,⟨(R (R u56 Z2900 56) u64 64),Z6977,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4120,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5314 u90 90) u91 91),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6641,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u62 Z3181 62),Z7194,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z609,(R (R Z4334 u91 91) u107 107),Z609,Z609⟩,⟨Z1589,(R (R (R Z5497 u50 50) u91 91) u114 114),Z1589,Z1589⟩,⟨(R Z2449 u107 107),(R Z6785 u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3415,Z7396,Z3415,Z3415⟩⟩,⟨⟨Z758,(R (R Z4532 u50 50) u114 114),Z758,Z758⟩,⟨Z1787,(R (R (R Z5774 u50 50) u106 106) u114 114),Z1787,Z1787⟩,⟨Z2660,(R Z6864 u68 68),Z2660,Z2660⟩,⟨Z3635,Z7583,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z194,Z3874,(R (R Z7765 u28 28) u44 44),Z194⟩,⟨(R u117 Z1064 117),Z4994,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1977,Z6358,Z1977,Z1977⟩,⟨(R u121 Z2952 121),Z7004,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4227 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1355,(R (R Z5353 u90 90) u106 106),Z1355,Z1355⟩,⟨(R u76 Z2288 76),(R Z6715 u68 68),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R Z3233 u64 64),(R Z7249 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z651,(R Z4383 u106 106),Z651,Z651⟩,⟨Z1637,Z5571,Z1637,Z1637⟩,⟨Z2487,(R Z6806 u68 68),Z2487,Z2487⟩,⟨Z3469,(R Z7446 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z797 76),(R Z4583 u106 106),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1824,(R (R Z5827 u50 50) u114 114),Z1824,Z1824⟩,⟨(R (R Z2713 u114 114) u120 120),Z6886,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3677,Z7609,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R Z7689 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),Z4642,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1868 u68 68),(R Z5998 u68 68),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6915,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R Z296 u86 86),Z3967,Z7826,(R Z296 u86 86)⟩,⟨(R u7 Z1146 7),(R (R Z5195 u86 86) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R Z6495 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3031 57),Z7084,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4271 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1484,(R Z5420 u91 91),Z1484,Z1484⟩,⟨(R u126 Z2377 126),(R (R Z6744 u44 44) u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3319,(R Z7322 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z695,(R (R Z4447 u50 50) u114 114),Z695,Z695⟩,⟨(R u1 Z1672 1),(R Z5664 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6833 u68 68),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3564,Z7503,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,Z7724,(R u65 Z34 65)⟩,⟨(R u20 Z919 20),(R (R Z4687 u50 50) u114 114),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1925,Z6074,Z1925,Z1925⟩,⟨Z2869,Z6947,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z326 71),(R Z4083 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u20 Z1187 20),(R (R (R Z5252 u50 50) u86 86) u114 114),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2079 u120 120),(R Z6562 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3114,Z7150,Z3114,Z3114⟩⟩,⟨⟨(R u76 Z582 76),(R Z4310 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1558,(R (R Z5468 u91 91) u106 106),Z1558,Z1558⟩,⟨Z2423,(R Z6771 u68 68),Z2423,Z2423⟩,⟨Z3372,(R Z7357 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z723 7),Z4510,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1735 u50 50),(R Z5712 u106 106),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2645,(R Z6850 u68 68),Z2645,Z2645⟩,⟨Z3609,(R Z7535 u44 44),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3840,(R Z7749 u28 28),(R u65 Z71 65)⟩,⟨(R u20 Z980 20),(R Z4958 u91 91),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1961,Z6213,Z1961,Z1961⟩,⟨(R u57 Z2936 57),Z6986,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4195 u86 86) u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5321 u50 50) u90 90) u91 91) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6666,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 Z3202 126),Z7203,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z625,(R Z4340 u91 91),Z625,Z625⟩,⟨(R Z1601 u91 91),Z5514,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R Z2453 u107 107),(R Z6790 u68 68),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3427,(R Z7401 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z778,(R (R Z4554 u106 106) u107 107),Z778,Z778⟩,⟨Z1792,(R Z5789 u107 107),Z1792,Z1792⟩,⟨Z2664,(R Z6869 u68 68),Z2664,Z2664⟩,⟨Z3647,(R Z7589 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3878,(R Z7787 u44 44),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,Z5007,Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z6382,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),Z7020,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4231 u50 50) u86 86) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),(R (R (R Z5357 u50 50) u90 90) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,(R Z6719 u68 68),Z2310,Z2310⟩,⟨Z3254,Z7267,Z3254,Z3254⟩⟩,⟨⟨Z657,Z4394,Z657,Z657⟩,⟨Z1643,(R (R Z5592 u50 50) u114 114),Z1643,Z1643⟩,⟨Z2495,(R Z6810 u68 68),Z2495,Z2495⟩,⟨Z3475,Z7466,Z3475,Z3475⟩⟩,⟨⟨(R u76 Z801 76),(R Z4591 u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1831,(R (R Z5856 u50 50) u114 114),Z1831,Z1831⟩,⟨(R (R Z2717 u84 84) u120 120),Z6890,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3691,Z7616,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3753,(R Z7694 u28 28),(R u65 Z22 65)⟩,⟨Z859,Z4648,Z859,Z859⟩,⟨Z1893,(R Z6006 u68 68),Z1893,Z1893⟩,⟨Z2825,Z6921,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z305 7),(R Z4058 u90 90),Z7831,(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),(R (R Z5211 u86 86) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2042 56),Z6515,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z3045 121),Z7100,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z509,(R (R Z4276 u90 90) u106 106),Z509,Z509⟩,⟨(R Z1495 u125 125),(R Z5435 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2390 126),(R Z6752 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3326,(R Z7333 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z702,Z4467,Z702,Z702⟩,⟨(R u65 Z1692 65),(R Z5679 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2619,(R Z6837 u68 68),Z2619,Z2619⟩,⟨Z3570,Z7515,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R Z7729 u44 44),(R u1 Z39 1)⟩,⟨Z943,Z4702,Z943,Z943⟩,⟨Z1936,Z6089,Z1936,Z1936⟩,⟨(R u56 Z2884 56),Z6964,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z330 71),Z4090,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R (R (R Z5271 u50 50) u86 86) u106 106) u114 114),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2083,(R Z6587 u44 44),Z2083,Z2083⟩,⟨Z3118,Z7158,Z3118,Z3118⟩⟩,⟨⟨(R u76 Z591 76),(R Z4316 u91 91),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1566,(R (R Z5476 u91 91) u107 107),Z1566,Z1566⟩,⟨Z2429,(R (R Z6775 u44 44) u68 68),Z2429,Z2429⟩,⟨Z3380,Z7375,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z739 71),Z4522,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1761 u114 114),(R (R Z5732 u50 50) u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2649,(R Z6854 u68 68),Z2649,Z2649⟩,⟨Z3615,(R Z7557 u44 44),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3860,(R Z7753 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z989 20),(R Z4965 u91 91),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1968,Z6271,Z1968,Z1968⟩,⟨(R u57 Z2943 57),Z6990,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4203 u86 86),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),(R Z5328 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2208,Z6685,Z2208,Z2208⟩,⟨(R u126 Z3206 126),Z7222,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z632,(R Z4350 u91 91),Z632,Z632⟩,⟨(R Z1605 u91 91),Z5525,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6796 u28 28) u68 68),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3443,Z7418,Z3443,Z3443⟩⟩,⟨⟨(R Z783 u12 12),(R Z4560 u106 106),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1814,(R (R (R Z5802 u50 50) u107 107) u114 114),Z1814,Z1814⟩,⟨(R u56 Z2672 56),(R Z6875 u68 68),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3661,(R (R Z7593 u28 28) u44 44),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3882,Z7798,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1097 u30 30),(R (R (R Z5023 u50 50) u107 107) u114 114),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1995 7),Z6395,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7027 u44 44),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4247 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u76 Z1439 76),(R (R Z5377 u90 90) u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2320 u46 46),(R Z6725 u68 68),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3258 u125 125),Z7275,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4402,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1652,(R (R Z5626 u50 50) u114 114),Z1652,Z1652⟩,⟨Z2501,(R (R Z6814 u44 44) u68 68),Z2501,Z2501⟩,⟨Z3505,Z7482,Z3505,Z3505⟩⟩,⟨⟨Z808,(R (R (R Z4599 u50 50) u107 107) u114 114),Z808,Z808⟩,⟨Z1845,Z5947,Z1845,Z1845⟩,⟨(R u117 Z2749 117),Z6894,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3708,Z7626,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,Z7631,(R u1 Z5 1)⟩,⟨(R u1 Z825 1),(R Z4618 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1852,(R Z5970 u68 68),Z1852,Z1852⟩,⟨(R u117 Z2764 117),Z6899,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z268,Z3899,(R Z7808 u44 44),Z268⟩,⟨(R u7 Z1132 7),Z5034,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),(R Z6411 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3018,Z7035,Z3018,Z3018⟩⟩,⟨⟨Z447,(R Z4259 u90 90),Z447,Z447⟩,⟨(R Z1469 u30 30),(R (R (R Z5391 u50 50) u90 90) u114 114),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2336,(R Z6734 u68 68),Z2336,Z2336⟩,⟨(R u126 Z3291 126),Z7295,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z683,Z4427,Z683,Z683⟩,⟨Z1657,(R (R Z5641 u50 50) u114 114),Z1657,Z1657⟩,⟨Z2506,(R (R Z6819 u28 28) u68 68),Z2506,Z2506⟩,⟨Z3524,Z7490,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3759,Z7707,(R u65 Z27 65)⟩,⟨(R u20 Z878 20),Z4670,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u117 Z1900 117),(R Z6017 u68 68),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2851 u53 53),(R Z6928 u44 44),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z318 71),Z4067,Z7846,(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R Z5240 u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2058,Z6530,Z2058,Z2058⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7124 u44 44),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z519,(R Z4284 u90 90),Z519,Z519⟩,⟨(R u126 Z1530 126),(R Z5446 u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2404,(R Z6759 u68 68),Z2404,Z2404⟩,⟨Z3339,(R Z7339 u44 44),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z710 7),Z4484,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),(R (R Z5687 u50 50) u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,(R (R Z6843 u28 28) u68 68),Z2632,Z2632⟩,⟨Z3589,(R Z7523 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R Z7738 u28 28),(R u1 Z44 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4937 u90 90) u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1951,(R Z6131 u28 28),Z1951,Z1951⟩,⟨(R u56 Z2894 56),Z6971,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u7 Z335 7),Z4114,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z5301 u50 50) u86 86) u114 114),(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨(R u57 Z2099 57),Z6633,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7179,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R Z4327 u91 91),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1582,(R (R (R Z5488 u50 50) u91 91) u114 114),Z1582,Z1582⟩,⟨Z2441,(R Z6782 u68 68),Z2441,Z2441⟩,⟨Z3388,Z7389,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4529 u50 50) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1770,(R (R (R Z5762 u50 50) u106 106) u114 114),Z1770,Z1770⟩,⟨Z2657,(R Z6860 u68 68),Z2657,Z2657⟩,⟨Z3620,(R Z7568 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3866,(R Z7762 u28 28),(R u20 Z157 20)⟩,⟨(R Z1046 u53 53),Z4986,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1974,Z6337,Z1974,Z1974⟩,⟨(R u57 Z2948 57),(R Z6998 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4219 u86 86) u107 107),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1312 u28 28),(R (R (R Z5346 u50 50) u90 90) u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2285,(R Z6699 u44 44),Z2285,Z2285⟩,⟨Z3211,(R Z7244 u44 44),Z3211,Z3211⟩⟩,⟨⟨Z646,Z4371,Z646,Z646⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5553 u50 50) u107 107) u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2482,(R Z6801 u68 68),Z2482,Z2482⟩,⟨Z3454,Z7442,Z3454,Z3454⟩⟩,⟨⟨Z794,(R (R (R Z4568 u50 50) u106 106) u114 114),Z794,Z794⟩,⟨Z1819,Z5821,Z1819,Z1819⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z6882 u68 68),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3672,Z7602,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3733,Z7673,(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R (R Z4627 u50 50) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1861,(R Z5986 u68 68),Z1861,Z1861⟩,⟨(R (R u117 Z2770 117) u125 125),Z6908,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z291,Z3931,Z7815,Z291⟩,⟨(R u7 Z1141 7),(R (R Z5045 u50 50) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),Z6443,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),Z7077,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4267 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1475,(R (R (R Z5406 u50 50) u90 90) u114 114),Z1475,Z1475⟩,⟨(R Z2345 u125 125),(R Z6740 u68 68),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 Z3303 126),Z7314,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z689,Z4439,Z689,Z689⟩,⟨(R u1 Z1666 1),Z5658,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2530 u50 50) u53 53),(R Z6830 u68 68),(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩,⟨Z3533,(R Z7497 u44 44),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3767,Z7716,(R u65 Z31 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4675 u50 50) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u117 Z1914 117),Z6030,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2865 117),Z6935,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z322 71),Z4079,Z7852,(R u71 Z322 71)⟩,⟨Z1182,(R Z5246 u86 86),Z1182,Z1182⟩,⟨Z2074,(R Z6551 u28 28),Z2074,Z2074⟩,⟨Z3103,Z7147,Z3103,Z3103⟩⟩,⟨⟨(R u76 Z576 76),(R Z4294 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1554,(R Z5462 u91 91),Z1554,Z1554⟩,⟨Z2409,(R Z6764 u68 68),Z2409,Z2409⟩,⟨Z3353,Z7348,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4491 u50 50) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1714,(R (R Z5697 u50 50) u114 114),Z1714,Z1714⟩,⟨Z2642,(R (R Z6847 u28 28) u68 68),Z2642,Z2642⟩,⟨Z3595,(R (R Z7527 u28 28) u44 44),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,(R (R Z7744 u28 28) u44 44),(R u65 Z68 65)⟩,⟨(R u20 Z974 20),(R Z4947 u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1957,Z6183,Z1957,Z1957⟩,⟨(R (R u56 Z2902 56) u64 64),Z6980,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4190 u86 86) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z5317 u90 90) u91 91) u106 106),(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6646,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7197,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z620,(R (R Z4335 u91 91) u107 107),Z620,Z620⟩,⟨Z1594,(R (R (R Z5498 u50 50) u91 91) u114 114),Z1594,Z1594⟩,⟨(R Z2450 u107 107),(R Z6786 u68 68),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3422,Z7398,Z3422,Z3422⟩⟩,⟨⟨Z762,Z4536,Z762,Z762⟩,⟨Z1788,(R (R (R Z5777 u50 50) u106 106) u114 114),Z1788,Z1788⟩,⟨Z2661,(R (R Z6865 u44 44) u68 68),Z2661,Z2661⟩,⟨Z3642,(R Z7584 u44 44),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3875,(R Z7768 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1067 117),(R (R Z4996 u50 50) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1981 7),Z6359,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),Z7006,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4228 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,(R (R Z5354 u90 90) u107 107),Z1358,Z1358⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6716 u68 68),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R Z3234 u64 64),(R Z7250 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z652,(R Z4386 u107 107),Z652,Z652⟩,⟨Z1638,(R (R Z5572 u50 50) u114 114),Z1638,Z1638⟩,⟨Z2488,(R Z6807 u68 68),Z2488,Z2488⟩,⟨Z3470,(R Z7448 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z798,(R Z4586 u106 106),Z798,Z798⟩,⟨Z1825,(R (R Z5838 u50 50) u114 114),Z1825,Z1825⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6887,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3679,Z7610,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3741,(R Z7690 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),Z4643,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1869 u68 68),(R Z6001 u68 68),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6918,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4054 u86 86),(R Z7827 u44 44),(R Z297 u86 86)⟩,⟨(R u7 Z1148 7),(R (R (R Z5199 u86 86) u90 90) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,Z6502,Z2030,Z2030⟩,⟨(R u57 Z3032 57),Z7090,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4272 u90 90),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1485,(R Z5424 u91 91),Z1485,Z1485⟩,⟨(R u126 Z2382 126),(R Z6745 u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3321,Z7326,Z3321,Z3321⟩⟩,⟨⟨Z699,(R (R Z4448 u50 50) u114 114),Z699,Z699⟩,⟨(R u1 Z1674 1),(R (R (R Z5666 u50 50) u106 106) u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6834 u68 68),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3566,(R Z7512 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3821,Z7725,(R u1 Z36 1)⟩,⟨(R u20 Z922 20),(R (R Z4688 u50 50) u114 114),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1928,Z6079,Z1928,Z1928⟩,⟨(R Z2876 u120 120),Z6959,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4084 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5256 u86 86),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R Z2080 u120 120),(R Z6563 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3115,Z7153,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z584 76),(R Z4311 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1560,(R (R Z5472 u91 91) u106 106),Z1560,Z1560⟩,⟨Z2425,(R Z6772 u68 68),Z2425,Z2425⟩,⟨Z3373,(R Z7359 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z725 7),(R Z4515 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1751,(R (R (R Z5719 u50 50) u107 107) u114 114),Z1751,Z1751⟩,⟨Z2646,(R Z6851 u68 68),Z2646,Z2646⟩,⟨Z3610,Z7537,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z88,Z3854,(R (R Z7750 u28 28) u44 44),Z88⟩,⟨(R u20 Z982 20),(R Z4959 u91 91),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1962,(R Z6219 u44 44),Z1962,Z1962⟩,⟨(R u57 Z2938 57),Z6987,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4196 u86 86) u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),(R (R Z5322 u90 90) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2200,(R Z6675 u44 44),Z2200,Z2200⟩,⟨(R u126 Z3203 126),Z7207,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z628,(R Z4343 u91 91),Z628,Z628⟩,⟨(R Z1602 u91 91),(R (R Z5515 u50 50) u114 114),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2454,(R Z6793 u68 68),Z2454,Z2454⟩,⟨Z3428,Z7412,Z3428,Z3428⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4555 u106 106) u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1794,(R (R (R Z5790 u50 50) u107 107) u114 114),Z1794,Z1794⟩,⟨Z2665,(R (R Z6870 u44 44) u68 68),Z2665,Z2665⟩,⟨Z3651,(R Z7590 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3879,Z7789,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R (R Z5012 u106 106) u107 107),Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z6383,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z7021,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4232 u50 50) u86 86) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R (R (R Z5367 u50 50) u90 90) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2316 u46 46),(R Z6720 u68 68),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3255,(R Z7268 u44 44),Z3255,Z3255⟩⟩,⟨⟨Z663,(R (R Z4398 u50 50) u114 114),Z663,Z663⟩,⟨Z1644,(R (R Z5602 u50 50) u114 114),Z1644,Z1644⟩,⟨Z2497,(R Z6811 u68 68),Z2497,Z2497⟩,⟨Z3500,Z7471,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z802 76),(R Z4594 u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1834,(R (R Z5862 u50 50) u114 114),Z1834,Z1834⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6891 u28 28),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3692,(R Z7623 u44 44),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3754,(R Z7695 u28 28),(R u65 Z23 65)⟩,⟨Z864,(R (R Z4650 u50 50) u114 114),Z864,Z864⟩,⟨(R Z1894 u53 53),(R Z6010 u68 68),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u56 Z2830 56),(R Z6922 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4062 u91 91),Z7835,(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),(R (R Z5215 u86 86) u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u56 Z2044 56),(R Z6518 u44 44),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z3046 121),Z7102,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z512,(R (R Z4278 u90 90) u107 107),Z512,Z512⟩,⟨(R Z1496 u125 125),(R Z5436 u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2394 126),(R Z6753 u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3328,Z7334,Z3328,Z3328⟩⟩,⟨⟨Z703,Z4471,Z703,Z703⟩,⟨(R u65 Z1694 65),Z5680,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2620,(R (R Z6839 u28 28) u68 68),Z2620,Z2620⟩,⟨Z3572,Z7517,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,(R Z7733 u28 28),(R u1 Z40 1)⟩,⟨Z956,Z4704,Z956,Z956⟩,⟨Z1937,Z6094,Z1937,Z1937⟩,⟨(R u56 Z2885 56),Z6965,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z331 71),Z4095,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 Z1197 56),(R (R (R (R Z5279 u50 50) u86 86) u107 107) u114 114),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u57 Z2086 57),Z6594,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3119,(R Z7163 u44 44),Z3119,Z3119⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z4318 u91 91),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1569,(R (R Z5480 u91 91) u107 107),Z1569,Z1569⟩,⟨Z2430,(R Z6777 u68 68),Z2430,Z2430⟩,⟨Z3382,Z7377,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z740 71),Z4523,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5738 u50 50) u114 114),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2651,(R Z6856 u68 68),Z2651,Z2651⟩,⟨Z3616,Z7559,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,(R Z7754 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u20 Z992 20) u28 28),Z4967,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1969,Z6273,Z1969,Z1969⟩,⟨(R u57 Z2944 57),Z6991,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4211 u86 86),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5334 u50 50) u90 90) u114 114),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2209,(R Z6689 u44 44),Z2209,Z2209⟩,⟨(R u126 Z3207 126),(R Z7223 u44 44),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z635,(R Z4362 u91 91),Z635,Z635⟩,⟨Z1606,(R (R Z5526 u50 50) u114 114),Z1606,Z1606⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6797 u68 68),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3445,(R Z7419 u44 44),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z785 76),(R Z4562 u106 106),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1815 u107 107),(R (R (R Z5805 u50 50) u107 107) u114 114),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z6876 u68 68),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3663,(R Z7594 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z247,Z3883,(R Z7799 u44 44),Z247⟩,⟨(R Z1098 u30 30),(R Z5024 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1996 7),Z6398,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7028,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4251 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5380 u90 90) u106 106),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2325,(R (R Z6727 u44 44) u68 68),Z2325,Z2325⟩,⟨(R Z3259 u125 125),(R Z7283 u44 44),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z679,Z4414,Z679,Z679⟩,⟨Z1653,Z5630,Z1653,Z1653⟩,⟨Z2502,(R Z6815 u68 68),Z2502,Z2502⟩,⟨Z3512,(R Z7484 u44 44),Z3512,Z3512⟩⟩,⟨⟨Z811,(R (R (R Z4600 u50 50) u107 107) u114 114),Z811,Z811⟩,⟨Z1846,(R Z5954 u68 68),Z1846,Z1846⟩,⟨(R u117 Z2755 117),Z6895,(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3710,(R Z7627 u44 44),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3718,(R Z7649 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z827 1),(R Z4619 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1855,(R Z5974 u68 68),Z1855,Z1855⟩,⟨(R (R u117 Z2766 117) u125 125),Z6900,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z269,(R Z3911 u90 90),Z7809,Z269⟩,⟨(R u7 Z1135 7),(R (R Z5036 u50 50) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),(R Z6434 u44 44),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3019 57),Z7036,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z450,(R Z4260 u90 90),Z450,Z450⟩,⟨(R Z1470 u30 30),(R Z5395 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2339,(R Z6735 u68 68),Z2339,Z2339⟩,⟨(R u126 Z3293 126),Z7302,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z684,(R Z4431 u106 106),Z684,Z684⟩,⟨Z1658,(R (R Z5642 u50 50) u114 114),Z1658,Z1658⟩,⟨Z2507,(R Z6820 u68 68),Z2507,Z2507⟩,⟨Z3527,(R Z7491 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3760,(R Z7708 u44 44),(R u65 Z28 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z4671,(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u117 Z1903 117),(R Z6018 u68 68),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2862 117),Z6929,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z319 71),Z4075,Z7848,(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5241 u50 50) u86 86) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2061,(R Z6537 u28 28),Z2061,Z2061⟩,⟨(R (R Z3093 u28 28) u64 64),Z7125,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R (R Z4290 u50 50) u90 90) u114 114),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u126 Z1536 126),(R Z5447 u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2406,(R (R Z6760 u44 44) u68 68),Z2406,Z2406⟩,⟨Z3341,Z7340,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z713 7),Z4487,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),Z5691,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,(R (R (R Z6844 u28 28) u44 44) u68 68),Z2635,Z2635⟩,⟨Z3591,(R Z7524 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3831,(R Z7741 u28 28),(R u1 Z45 1)⟩,⟨(R Z969 u91 91),(R (R Z4942 u90 90) u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1952,Z6142,Z1952,Z1952⟩,⟨(R u56 Z2897 56),Z6975,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 Z336 7),Z4118,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z5302 u50 50) u86 86) u114 114),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨(R u121 Z2126 121),Z6634,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7185,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R Z4330 u91 91) u106 106),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1583,(R Z5493 u91 91),Z1583,Z1583⟩,⟨Z2443,(R (R Z6783 u28 28) u68 68),Z2443,Z2443⟩,⟨Z3390,Z7390,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4530 u50 50) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1773,(R Z5766 u106 106),Z1773,Z1773⟩,⟨Z2658,(R Z6861 u68 68),Z2658,Z2658⟩,⟨Z3632,(R Z7578 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3868,(R (R Z7763 u28 28) u44 44),(R u20 Z160 20)⟩,⟨(R Z1049 u53 53),(R Z4992 u106 106),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1975,Z6342,Z1975,Z1975⟩,⟨(R u121 Z2949 121),Z7002,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z387,(R Z4223 u86 86),Z387,Z387⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5347 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u76 Z2286 76),Z6702,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3231,Z7245,Z3231,Z3231⟩⟩,⟨⟨Z647,Z4378,Z647,Z647⟩,⟨Z1633,(R (R Z5560 u50 50) u114 114),Z1633,Z1633⟩,⟨Z2485,(R (R Z6802 u44 44) u68 68),Z2485,Z2485⟩,⟨Z3456,Z7443,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z795 76),(R Z4570 u106 106),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1821,(R (R Z5823 u50 50) u114 114),Z1821,Z1821⟩,⟨(R u20 Z2686 20),Z6884,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3674,Z7607,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R Z7678 u44 44),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R (R Z4628 u50 50) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1866 u68 68),(R (R Z5990 u28 28) u68 68),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6909,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z294 u86 86),(R Z3935 u106 106),(R Z7823 u44 44),(R Z294 u86 86)⟩,⟨(R u7 Z1143 7),(R (R Z5046 u50 50) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),Z6471,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3029 57),Z7079,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4268 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1476,(R (R (R Z5407 u50 50) u90 90) u114 114),Z1476,Z1476⟩,⟨(R Z2346 u125 125),(R Z6741 u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u126 Z3306 126),Z7315,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z692,Z4443,Z692,Z692⟩,⟨(R u1 Z1668 1),Z5661,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6831 u68 68),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3534,Z7499,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,Z7717,(R u65 Z32 65)⟩,⟨(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),(R (R Z4676 u50 50) u114 114),(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114)⟩,⟨Z1919,Z6046,Z1919,Z1919⟩,⟨(R u117 Z2866 117),Z6941,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z324 71),Z4080,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u20 Z1183 20),(R Z5247 u86 86),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2077 u120 120),(R (R Z6555 u28 28) u44 44),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3105,(R Z7148 u44 44),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z578 76),(R Z4306 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1555,(R (R Z5465 u91 91) u106 106),Z1555,Z1555⟩,⟨Z2411,(R Z6766 u68 68),Z2411,Z2411⟩,⟨Z3355,Z7350,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z720 7),Z4506,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1723,Z5700,Z1723,Z1723⟩,⟨Z2643,(R Z6848 u68 68),Z2643,Z2643⟩,⟨Z3596,(R Z7528 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3837,(R Z7745 u28 28),(R u65 Z69 65)⟩,⟨(R u20 Z976 20),(R (R Z4956 u91 91) u106 106),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1959,(R Z6195 u28 28),Z1959,Z1959⟩,⟨(R (R u56 Z2903 56) u64 64),Z6981,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4191 u86 86) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1235,Z1235⟩,⟨(R (R Z2159 u44 44) u46 46),Z6653,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u126 Z3200 126),Z7199,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z621,(R Z4338 u91 91),Z621,Z621⟩,⟨Z1595,(R Z5502 u91 91),Z1595,Z1595⟩,⟨Z2451,(R Z6787 u68 68),Z2451,Z2451⟩,⟨Z3424,Z7399,Z3424,Z3424⟩⟩,⟨⟨Z773,Z4546,Z773,Z773⟩,⟨Z1790,(R (R (R Z5778 u50 50) u106 106) u114 114),Z1790,Z1790⟩,⟨Z2662,(R Z6866 u68 68),Z2662,Z2662⟩,⟨Z3644,Z7586,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3876,Z7773,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1070 u86 86),Z5000,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u7 Z1984 7),(R Z6363 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),Z7016,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4229 u50 50) u86 86) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1361,(R Z5355 u90 90),Z1361,Z1361⟩,⟨Z2295,(R Z6717 u68 68),Z2295,Z2295⟩,⟨Z3245,(R Z7254 u28 28),Z3245,Z3245⟩⟩,⟨⟨Z653,(R Z4387 u107 107),Z653,Z653⟩,⟨Z1640,(R (R Z5575 u50 50) u114 114),Z1640,Z1640⟩,⟨Z2489,(R (R Z6808 u28 28) u68 68),Z2489,Z2489⟩,⟨Z3471,(R Z7457 u44 44),Z3471,Z3471⟩⟩,⟨⟨Z799,(R Z4587 u106 106),Z799,Z799⟩,⟨Z1828,(R (R Z5841 u50 50) u114 114),Z1828,Z1828⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6888,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3689,(R Z7614 u44 44),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3750,(R Z7692 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),Z4646,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1870 u68 68),(R Z6002 u68 68),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u62 Z2792 62),Z6919,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4055 u86 86),(R Z7828 u44 44),(R Z298 u86 86)⟩,⟨(R u7 Z1149 7),(R (R (R (R Z5202 u50 50) u86 86) u90 90) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2038 56),Z6506,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z3033 57),Z7096,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z493,(R (R Z4274 u90 90) u106 106),Z493,Z493⟩,⟨Z1487,(R (R (R Z5425 u50 50) u91 91) u114 114),Z1487,Z1487⟩,⟨(R u126 Z2384 126),(R Z6750 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3323,Z7329,Z3323,Z3323⟩⟩,⟨⟨Z700,Z4462,Z700,Z700⟩,⟨(R u1 Z1675 1),(R (R (R Z5674 u50 50) u107 107) u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2613,(R (R Z6835 u44 44) u68 68),Z2613,Z2613⟩,⟨Z3568,Z7513,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R Z7727 u44 44),(R u1 Z37 1)⟩,⟨(R u20 Z926 20),(R (R Z4690 u50 50) u114 114),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1930,Z6081,Z1930,Z1930⟩,⟨(R u56 Z2879 56),(R Z6961 u28 28),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4086 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 Z1191 56),(R (R (R Z5262 u50 50) u86 86) u114 114),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2081 u120 120),(R Z6567 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3116,(R Z7154 u44 44),Z3116,Z3116⟩⟩,⟨⟨(R u76 Z585 76),(R Z4314 u91 91),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1563,(R (R Z5473 u91 91) u107 107),Z1563,Z1563⟩,⟨Z2426,(R Z6773 u68 68),Z2426,Z2426⟩,⟨Z3375,Z7367,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z733 71),(R Z4516 u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1759 u106 106) u114 114),(R Z5723 u107 107),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨Z2647,(R (R Z6852 u44 44) u68 68),Z2647,Z2647⟩,⟨Z3613,Z7541,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3858,(R Z7751 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z983 20),(R (R (R Z4960 u50 50) u91 91) u114 114),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1963,Z6247,Z1963,Z1963⟩,⟨(R u57 Z2940 57),(R Z6988 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4199 u86 86),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1250 57),(R (R Z5326 u90 90) u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2204,Z6677,Z2204,Z2204⟩,⟨(R u126 Z3204 126),(R Z7217 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z629,(R (R (R Z4346 u50 50) u91 91) u114 114),Z629,Z629⟩,⟨Z1603,(R Z5523 u107 107),Z1603,Z1603⟩,⟨Z2463,(R Z6794 u68 68),Z2463,Z2463⟩,⟨Z3430,(R Z7413 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z780 u12 12),(R Z4558 u106 106),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1797,(R Z5794 u107 107),Z1797,Z1797⟩,⟨Z2666,(R Z6872 u68 68),Z2666,Z2666⟩,⟨Z3654,(R Z7591 u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3880,(R Z7791 u44 44),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1083,(R (R (R Z5015 u50 50) u106 106) u114 114),Z1083,Z1083⟩,⟨(R u7 Z1992 7),(R Z6386 u44 44),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),Z7024,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4236 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),(R (R (R Z5373 u90 90) u106 106) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2318 u46 46),(R (R Z6721 u28 28) u68 68),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3256,Z7269,Z3256,Z3256⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4399 u50 50) u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1649,(R (R (R Z5611 u50 50) u106 106) u114 114),Z1649,Z1649⟩,⟨Z2498,(R Z6812 u68 68),Z2498,Z2498⟩,⟨Z3501,(R Z7479 u44 44),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z803 76),(R Z4595 u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1837,Z5899,Z1837,Z1837⟩,⟨(R u117 Z2746 117),Z6892,(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3696,Z7624,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,Z7699,(R u65 Z24 65)⟩,⟨(R u20 Z866 20),(R (R Z4651 u50 50) u114 114),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1895 u53 53),(R (R Z6013 u44 44) u68 68),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u56 Z2832 56),Z6923,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4063 u91 91),(R Z7843 u44 44),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R (R (R (R Z5216 u50 50) u86 86) u91 91) u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 Z2047 56),(R Z6519 u44 44),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z3055 121),Z7104,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4279 u90 90) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1497 u125 125),(R (R (R Z5437 u50 50) u91 91) u114 114),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2396 u106 106),(R (R Z6754 u28 28) u68 68),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3333,Z7336,Z3333,Z3333⟩⟩,⟨⟨Z704,(R Z4475 u106 106),Z704,Z704⟩,⟨(R u65 Z1695 65),(R (R Z5681 u50 50) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2623,(R (R Z6840 u28 28) u68 68),Z2623,Z2623⟩,⟨Z3574,(R Z7518 u44 44),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,(R Z7734 u28 28),(R u1 Z41 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z4706,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1940,Z6097,Z1940,Z1940⟩,⟨(R u56 Z2888 56),Z6968,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z332 71),Z4096,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R (R Z5286 u50 50) u86 86) u114 114),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u57 Z2089 57),Z6602,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3120,Z7164,Z3120,Z3120⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z4319 u91 91),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1578,(R Z5481 u91 91),Z1578,Z1578⟩,⟨Z2431,(R Z6779 u68 68),Z2431,Z2431⟩,⟨Z3384,Z7383,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z742 71),Z4524,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z5741 u50 50) u114 114),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2652,(R Z6857 u68 68),Z2652,Z2652⟩,⟨Z3617,(R Z7561 u44 44),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3862,(R (R Z7759 u28 28) u44 44),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z4973 u50 50) u114 114),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1971,Z6286,Z1971,Z1971⟩,⟨(R u57 Z2945 57),(R Z6993 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4214 u86 86) u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1296,(R Z5335 u90 90),Z1296,Z1296⟩,⟨(R Z2210 u44 44),(R Z6691 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3208 126),Z7224,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z638,(R Z4363 u91 91),Z638,Z638⟩,⟨Z1614,(R (R Z5536 u50 50) u114 114),Z1614,Z1614⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6798 u68 68),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3446,Z7420,Z3446,Z3446⟩⟩,⟨⟨Z787,(R Z4564 u106 106),Z787,Z787⟩,⟨(R Z1816 u107 107),(R (R (R Z5806 u50 50) u107 107) u114 114),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u20 Z2675 20),(R (R Z6878 u44 44) u68 68),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3665,(R Z7595 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z262,Z3884,Z7801,Z262⟩,⟨(R Z1100 u30 30),(R Z5028 u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1997 7),Z6406,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7030,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4254 u90 90) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,(R (R (R (R Z5384 u50 50) u90 90) u107 107) u114 114),Z1447,Z1447⟩,⟨Z2330,(R Z6728 u68 68),Z2330,Z2330⟩,⟨(R Z3260 u125 125),Z7284,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z680,Z4418,Z680,Z680⟩,⟨Z1654,(R (R Z5632 u50 50) u114 114),Z1654,Z1654⟩,⟨Z2503,(R Z6816 u68 68),Z2503,Z2503⟩,⟨Z3517,(R Z7485 u44 44),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z814 1),(R Z4602 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1847,(R Z5958 u68 68),Z1847,Z1847⟩,⟨(R u117 Z2757 117),Z6896,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3712,(R Z7628 u44 44),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3719,Z7654,(R u1 Z12 1)⟩,⟨(R u65 Z840 65),Z4623,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1856,(R Z5978 u68 68),Z1856,Z1856⟩,⟨(R (R u117 Z2767 117) u125 125),Z6901,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z270,(R Z3915 u91 91),Z7810,Z270⟩,⟨(R u7 Z1137 7),Z5037,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),(R Z6435 u44 44),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),Z7045,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z459,(R Z4263 u90 90),Z459,Z459⟩,⟨(R Z1471 u30 30),(R (R (R Z5397 u50 50) u90 90) u114 114),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2342 u125 125),(R Z6737 u68 68),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3294 126),Z7308,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z686,(R Z4434 u107 107),Z686,Z686⟩,⟨Z1659,Z5655,Z1659,Z1659⟩,⟨(R u57 Z2521 57),(R Z6823 u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3528,Z7494,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,Z7709,(R u65 Z29 65)⟩,⟨(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),Z4672,(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114)⟩,⟨(R u117 Z1905 117),(R Z6022 u68 68),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2863 117),Z6930,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z320 71),Z4076,(R Z7850 u44 44),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R Z5242 u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2067,(R Z6539 u28 28),Z2067,Z2067⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7132 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z573 76),(R (R (R Z4291 u50 50) u90 90) u114 114),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u126 Z1542 126),(R (R (R Z5448 u50 50) u91 91) u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2407,(R Z6761 u68 68),Z2407,Z2407⟩,⟨Z3351,Z7342,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z714 7),Z4488,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),(R (R Z5693 u50 50) u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2638,(R (R Z6845 u28 28) u68 68),Z2638,Z2638⟩,⟨Z3593,(R Z7525 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3832,(R Z7742 u28 28),(R u65 Z66 65)⟩,⟨(R u20 Z971 20),(R (R Z4943 u90 90) u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1953,Z6149,Z1953,Z1953⟩,⟨(R (R u56 Z2899 56) u64 64),Z6976,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4119,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1232 u86 86) u120 120),(R (R Z5313 u90 90) u91 91),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨(R u121 Z2128 121),(R Z6639 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7193,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z599,(R (R Z4331 u91 91) u106 106),Z599,Z599⟩,⟨Z1588,(R (R (R Z5494 u50 50) u91 91) u114 114),Z1588,Z1588⟩,⟨(R Z2448 u107 107),(R Z6784 u68 68),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3413,Z7391,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4531 u50 50) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1779,(R (R (R Z5768 u50 50) u106 106) u114 114),Z1779,Z1779⟩,⟨Z2659,(R Z6863 u68 68),Z2659,Z2659⟩,⟨Z3633,Z7581,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3873,(R (R Z7764 u28 28) u44 44),(R Z163 u12 12)⟩,⟨(R u117 Z1062 117),(R Z4993 u107 107),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1976,Z6350,Z1976,Z1976⟩,⟨(R u121 Z2951 121),Z7003,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4224 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1353,(R Z5352 u90 90),Z1353,Z1353⟩,⟨(R u76 Z2287 76),(R Z6713 u68 68),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R Z3232 u64 64),(R Z7248 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z649,(R Z4382 u106 106),Z649,Z649⟩,⟨Z1634,(R (R Z5566 u50 50) u114 114),Z1634,Z1634⟩,⟨Z2486,(R Z6804 u68 68),Z2486,Z2486⟩,⟨Z3458,(R Z7445 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z796 76),(R Z4582 u106 106),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1822,(R (R Z5826 u50 50) u114 114),Z1822,Z1822⟩,⟨Z2700,Z6885,Z2700,Z2700⟩,⟨Z3675,(R Z7608 u44 44),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,Z7679,(R u1 Z16 1)⟩,⟨(R u65 Z849 65),Z4630,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1867 u68 68),(R Z5994 u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2772,Z6911,Z2772,Z2772⟩⟩,⟨⟨Z295,(R Z3939 u107 107),Z7825,Z295⟩,⟨(R u7 Z1145 7),Z5050,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),(R Z6493 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3030 57),Z7082,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4270 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1481,(R Z5411 u90 90),Z1481,Z1481⟩,⟨(R Z2347 u125 125),(R Z6743 u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3317,Z7320,Z3317,Z3317⟩⟩,⟨⟨Z693,(R (R Z4446 u50 50) u114 114),Z693,Z693⟩,⟨(R u1 Z1669 1),(R (R Z5663 u106 106) u107 107),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 Z2548 121),(R Z6832 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3563,Z7501,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3787,(R Z7723 u44 44),(R u65 Z33 65)⟩,⟨Z917,(R (R Z4686 u50 50) u114 114),Z917,Z917⟩,⟨Z1924,Z6058,Z1924,Z1924⟩,⟨Z2868,Z6945,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z325 71),(R Z4082 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1184,(R Z5251 u86 86),Z1184,Z1184⟩,⟨Z2078,(R Z6559 u28 28),Z2078,Z2078⟩,⟨Z3106,Z7149,Z3106,Z3106⟩⟩,⟨⟨(R u76 Z579 76),(R Z4307 u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1557,(R (R (R (R Z5467 u50 50) u91 91) u106 106) u114 114),Z1557,Z1557⟩,⟨Z2413,(R (R Z6769 u28 28) u68 68),Z2413,Z2413⟩,⟨Z3359,(R Z7354 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z722 7),Z4508,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1734,(R (R (R Z5711 u50 50) u106 106) u114 114),Z1734,Z1734⟩,⟨Z2644,(R Z6849 u68 68),Z2644,Z2644⟩,⟨Z3606,(R Z7529 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3839,(R Z7747 u28 28),(R u65 Z70 65)⟩,⟨(R u20 Z977 20),(R (R Z4957 u91 91) u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1960,Z6202,Z1960,Z1960⟩,⟨(R (R u56 Z2904 56) u64 64),Z6984,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4192 u86 86) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1239 57),(R (R Z5319 u90 90) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2161 u46 46),Z6661,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3201 126),Z7200,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z623,(R Z4339 u91 91),Z623,Z623⟩,⟨(R Z1600 u91 91),Z5510,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2452 u107 107),(R (R Z6789 u44 44) u68 68),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3425,Z7400,Z3425,Z3425⟩⟩,⟨⟨Z774,Z4551,Z774,Z774⟩,⟨Z1791,(R Z5782 u106 106),Z1791,Z1791⟩,⟨Z2663,(R Z6867 u68 68),Z2663,Z2663⟩,⟨Z3645,(R Z7588 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3877,(R Z7778 u44 44),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R (R Z5006 u50 50) u114 114),Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z6374,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),Z7019,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4230 u50 50) u86 86) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1362 u28 28),(R Z5356 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2308,(R Z6718 u68 68),Z2308,Z2308⟩,⟨Z3247,Z7262,Z3247,Z3247⟩⟩,⟨⟨Z654,Z4390,Z654,Z654⟩,⟨Z1641,(R (R Z5576 u50 50) u114 114),Z1641,Z1641⟩,⟨Z2491,(R Z6809 u68 68),Z2491,Z2491⟩,⟨Z3472,Z7460,Z3472,Z3472⟩⟩,⟨⟨Z800,(R Z4590 u107 107),Z800,Z800⟩,⟨Z1830,(R (R Z5855 u50 50) u114 114),Z1830,Z1830⟩,⟨(R (R Z2716 u84 84) u114 114),Z6889,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3690,Z7615,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3752,(R (R Z7693 u28 28) u44 44),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z4647,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R Z6003 u68 68),Z1871,Z1871⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6920,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4056 u86 86),Z7830,(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),(R (R Z5209 u86 86) u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2041,Z6514,Z2041,Z2041⟩,⟨(R u57 Z3034 57),(R Z7097 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z506,(R (R Z4275 u90 90) u106 106),Z506,Z506⟩,⟨Z1490,(R Z5432 u91 91),Z1490,Z1490⟩,⟨(R u126 Z2388 126),(R Z6751 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3325,Z7332,Z3325,Z3325⟩⟩,⟨⟨Z701,Z4466,Z701,Z701⟩,⟨(R u65 Z1689 65),(R Z5678 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2616,(R Z6836 u68 68),Z2616,Z2616⟩,⟨Z3569,Z7514,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,(R Z7728 u44 44),(R u1 Z38 1)⟩,⟨Z928,(R (R Z4691 u50 50) u114 114),Z928,Z928⟩,⟨Z1931,Z6083,Z1931,Z1931⟩,⟨(R u56 Z2881 56),Z6963,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4087 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u20 Z1193 20),(R (R (R Z5268 u86 86) u106 106) u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2082 u120 120),Z6581,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3117,Z7155,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z588 76),(R Z4315 u91 91),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1564,(R (R (R (R Z5475 u50 50) u91 91) u107 107) u114 114),Z1564,Z1564⟩,⟨Z2427,(R Z6774 u68 68),Z2427,Z2427⟩,⟨Z3376,Z7372,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z736 71),(R Z4519 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1760 u106 106),(R (R Z5726 u50 50) u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2648,(R Z6853 u68 68),Z2648,Z2648⟩,⟨Z3614,(R Z7548 u44 44),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3859,(R Z7752 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z986 20),(R Z4961 u91 91),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1966,(R Z6255 u28 28),Z1966,Z1966⟩,⟨(R u57 Z2941 57),Z6989,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4200 u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),(R Z5327 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,Z6682,Z2207,Z2207⟩,⟨(R u126 Z3205 126),Z7220,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z631,(R (R (R Z4348 u50 50) u91 91) u114 114),Z631,Z631⟩,⟨(R Z1604 u91 91),Z5524,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6795 u68 68),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3441,Z7416,Z3441,Z3441⟩⟩,⟨⟨Z782,(R Z4559 u106 106),Z782,Z782⟩,⟨(R Z1813 u107 107),(R (R (R Z5796 u50 50) u107 107) u114 114),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u56 Z2671 56),(R (R Z6874 u44 44) u68 68),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3656,(R Z7592 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3881,(R Z7792 u44 44),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R Z5016 u106 106),Z1088,Z1088⟩,⟨(R u7 Z1993 7),Z6394,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),Z7025,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4246 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1366 u28 28),(R (R (R (R Z5376 u50 50) u90 90) u106 106) u114 114),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2319 u46 46),(R Z6724 u68 68),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3257,Z7270,Z3257,Z3257⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4400 u50 50) u114 114),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1650,(R (R (R Z5619 u50 50) u107 107) u114 114),Z1650,Z1650⟩,⟨Z2500,(R Z6813 u68 68),Z2500,Z2500⟩,⟨Z3503,Z7481,Z3503,Z3503⟩⟩,⟨⟨Z804,(R (R (R Z4598 u50 50) u107 107) u114 114),Z804,Z804⟩,⟨(R Z1843 u44 44),(R Z5915 u28 28),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u117 Z2748 117),Z6893,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3707,Z7625,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3757,(R Z7701 u44 44),(R u65 Z25 65)⟩,⟨(R u20 Z875 20),Z4666,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1897 u53 53),(R (R Z6014 u44 44) u68 68),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u56 Z2833 56),Z6926,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4064 u91 91),(R Z7844 u44 44),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5229 u50 50) u86 86) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2052,Z6521,Z2052,Z2052⟩,⟨(R (R Z3069 u91 91) u107 107),Z7106,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4282 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1498 u125 125),(R Z5443 u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2401,(R Z6756 u68 68),Z2401,Z2401⟩,⟨Z3335,Z7337,Z3335,Z3335⟩⟩,⟨⟨Z705,(R Z4478 u107 107),Z705,Z705⟩,⟨(R u65 Z1698 65),Z5682,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2625,(R (R Z6841 u28 28) u68 68),Z2625,Z2625⟩,⟨Z3575,Z7520,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3828,(R Z7736 u28 28),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),Z4730,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1945 u46 46),Z6099,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u56 Z2890 56),Z6969,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4098 u50 50) u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u56 Z1202 56),(R (R (R Z5292 u50 50) u86 86) u114 114),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u57 Z2095 57),(R Z6615 u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3121,(R Z7167 u44 44),Z3121,Z3121⟩⟩,⟨⟨(R u76 Z595 76),(R Z4322 u91 91),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1579,(R (R (R Z5482 u50 50) u91 91) u114 114),Z1579,Z1579⟩,⟨Z2435,(R Z6780 u68 68),Z2435,Z2435⟩,⟨Z3385,Z7387,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z745 71),Z4527,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R (R (R Z5755 u50 50) u106 106) u107 107) u114 114),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2655,(R Z6858 u68 68),Z2655,Z2655⟩,⟨Z3618,(R Z7562 u44 44),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3863,(R Z7760 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,Z4983,Z1023,Z1023⟩,⟨Z1972,(R Z6311 u28 28),Z1972,Z1972⟩,⟨(R u57 Z2946 57),(R Z6995 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4215 u86 86) u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5342 u90 90) u106 106),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2212 u44 44),(R Z6694 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3209 126),Z7225,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z641,(R Z4366 u91 91),Z641,Z641⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5545 u50 50) u106 106) u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6799 u68 68),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3449,Z7439,Z3449,Z3449⟩⟩,⟨⟨Z788,(R (R (R Z4566 u50 50) u106 106) u114 114),Z788,Z788⟩,⟨(R Z1817 u107 107),(R Z5810 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2683 56),(R (R Z6879 u44 44) u68 68),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3668,(R Z7596 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z263,Z3885,Z7803,Z263⟩,⟨(R Z1102 u30 30),Z5029,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2007 71),(R Z6409 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7033 u44 44),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z436,(R (R Z4255 u90 90) u91 91),Z436,Z436⟩,⟨Z1461,(R (R Z5385 u90 90) u107 107),Z1461,Z1461⟩,⟨Z2332,(R Z6731 u68 68),Z2332,Z2332⟩,⟨(R Z3261 u125 125),Z7285,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z681,Z4419,Z681,Z681⟩,⟨Z1655,Z5637,Z1655,Z1655⟩,⟨Z2504,(R Z6817 u68 68),Z2504,Z2504⟩,⟨Z3519,Z7488,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z817 1),(R Z4614 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1849,(R Z5962 u68 68),Z1849,Z1849⟩,⟨(R u117 Z2758 117),(R Z6897 u44 44),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3713,(R Z7629 u44 44),Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32320 ok32320)
