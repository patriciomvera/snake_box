import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s19622 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16643981398) (lf 155653) (lf 155653)) (node (lf 69823216705591) (lf 1130534359360454692) (lf 69823216705591) (lf 69823216705591)) (node (lf 1957999) (lf 7231889380094826070054) (lf 1957999) (lf 1957999)) (lf 704523)) (node (node (lf 14161191059) (lf 9372062982216054931510) (lf 14161191059) (lf 14161191059)) (node (lf 119311039013063) (lf 138004682096714) (lf 119311039013063) (lf 119311039013063)) (lf 16712130777) (lf 1008892084880736284)) (node (node (lf 55528357437477) (lf 116555346788436) (lf 55528357437477) (lf 55528357437477)) (node (lf 65427317907479) (lf 936857579513495560) (lf 65427317907479) (lf 65427317907479)) (lf 3326231) (lf 17046683688)) (node (node (lf 4228259887) (lf 137998104707084) (lf 4228259887) (lf 4228259887)) (node (lf 12913288357382577635406) (lf 101165002375188) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3277145) (lf 1026915279752085548))) (node (node (node (lf 1089541) (lf 139653278580836) (lf 1089541) (lf 1089541)) (node (lf 4765294659) (lf 138000118300714) (lf 4765294659) (lf 4765294659)) (node (lf 1007715) (lf 7969885243834116915238) (lf 1007715) (lf 1007715)) (lf 136347495235608)) (node (node (lf 10256777044238889312262) (lf 102261695660090) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 7315480589) (lf 101164465094664) (lf 7315480589) (lf 7315480589)) (lf 2056381) (lf 10469851164)) (node (node (lf 15436406946) (lf 1035953265466703958) (lf 15436406946) (lf 15436406946)) (node (lf 53332287332377) (lf 7231790286609372577804) (lf 53332287332377) (lf 53332287332377)) (lf 3424553) (lf 1026937269984591912)) (node (node (lf 1466419) (lf 16844537878) (lf 1466419) (lf 1466419)) (node (lf 13134604257418382426180) (lf 972867685371379734) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3424613) (lf 123157516910646))) (node (node (node (lf 581639) (lf 864791189785149494) (lf 581639) (lf 581639)) (node (lf 1026937276696404162) (lf 1130534360165761072) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1859795) (lf 936856486981271620) (lf 1859795) (lf 1859795)) (lf 16643981336)) (node (node (lf 15944730714125) (lf 1026926274868330560) (lf 15944730714125) (lf 15944730714125)) (node (lf 1712209) (lf 765702099425329160) (lf 1712209) (lf 1712209)) (lf 140204511772910) (lf 9150485866255372320796)) (node (node (lf 90068884532267569981440010) (lf 1144040757645885542) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 136354006204616) (lf 8781388846397831544844) (lf 136354006204616) (lf 136354006204616)) (lf 3391803) (lf 102266124582956)) (node (node (lf 101167352135846) (lf 16845094934) (lf 101167352135846) (lf 101167352135846)) (node (lf 15504007335) (lf 130854232637462) (lf 15504007335) (lf 15504007335)) (lf 3359091) (lf 109964048269376))) (node (node (node (lf 11543879812) (lf 8486457137089800208438) (lf 11543879812) (lf 11543879812)) (node (lf 44535120453701) (lf 138003205521470) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523800663) (lf 130854232637534) (lf 8523800663) (lf 8523800663)) (lf 109956934729752)) (node (node (lf 1335331) (lf 109958277021768) (lf 1335331) (lf 1335331)) (node (lf 119311307530437) (lf 972874282441244680) (lf 119311307530437) (lf 119311307530437)) (lf 3293449) (lf 864785690750451752)) (node (node (lf 97318390292621) (lf 138000118136840) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510321749) (lf 6272631656766815633428) (lf 6510321749) (lf 6510321749)) (lf 3408201) (lf 8264979109117012951084)) (node (node (lf 11585104751532957909034) (lf 1130494776941264932) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 61030076801099) (lf 7305658340891777351716) (lf 61030076801099) (lf 61030076801099)) (lf 3441021) (lf 13422641224)))) (node (node (node (node (lf 548875) (lf 15435874394) (lf 548875) (lf 548875)) (node (lf 11732696719070832541742) (lf 134702523793446) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 17114718439) (lf 7969786164642314584102) (lf 17114718439) (lf 17114718439)) (lf 868363)) (node (node (lf 83418980732527781374738436) (lf 8486367067296275890234) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 14027399365) (lf 138002668699728) (lf 14027399365) (lf 14027399365)) (lf 2056315) (lf 774704903854850076)) (node (node (lf 94569074278532) (lf 1117009263874228308) (lf 94569074278532) (lf 94569074278532)) (node (lf 53332287348821) (lf 972891874627551240) (lf 53332287348821) (lf 53332287348821)) (lf 3195163) (lf 1035927976698888232)) (node (node (lf 7449468971) (lf 134702523580428) (lf 7449468971) (lf 7449468971)) (node (lf 1585320401457348696) (lf 972878684514615316) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3440987) (lf 9150593961442522431532))) (node (node (node (lf 4630585349) (lf 16643981418) (lf 4630585349) (lf 4630585349)) (node (lf 13356277955) (lf 1130522265135022122) (lf 13356277955) (lf 13356277955)) (node (lf 2023669) (lf 936849889374634032) (lf 2023669) (lf 2023669)) (lf 1035922479140667416)) (node (node (lf 48929945346057) (lf 9371981919621785370682) (lf 48929945346057) (lf 48929945346057)) (node (lf 12249124504285399777292) (lf 738671705165299720) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 1941725) (lf 9371765730346996776988)) (node (node (lf 26940786663461) (lf 1144050653250650198) (lf 26940786663461) (lf 26940786663461)) (node (lf 66526963769417) (lf 7969660049559096819724) (lf 66526963769417) (lf 66526963769417)) (lf 3309867) (lf 125351037157416)) (node (node (lf 12550824099) (lf 134701985955862) (lf 12550824099) (lf 12550824099)) (node (lf 15369789637) (lf 936839987327189014) (lf 15369789637) (lf 15369789637)) (lf 3359079) (lf 136351656640566))) (node (node (node (lf 79790579942186610048679940) (lf 864791191127326774) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1026937276696404100) (lf 134703463465030) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 991349) (lf 936857586492899398) (lf 991349) (lf 991349)) (lf 1144014369366392856)) (node (node (lf 12684861589) (lf 1008911876090445888) (lf 12684861589) (lf 12684861589)) (node (lf 15034097864) (lf 936838887815544840) (lf 15034097864) (lf 15034097864)) (lf 3195139) (lf 1144000075715493916)) (node (node (lf 102266125508770) (lf 138000118751274) (lf 102266125508770) (lf 102266125508770)) (node (lf 51133398212635) (lf 7969786150348663422988) (lf 51133398212635) (lf 51133398212635)) (lf 3309887) (lf 11543429164)) (node (node (lf 135252279746726) (lf 138000118136858) (lf 135252279746726) (lf 135252279746726)) (node (lf 15503777959) (lf 107757106135062) (lf 15503777959) (lf 15503777959)) (lf 3375481) (lf 123158187999296))) (node (node (node (lf 9961593105863934033926) (lf 1035927976699150390) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 44535120453641) (lf 1103496271069052996) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986667575) (lf 972891874627551294) (lf 7986667575) (lf 7986667575)) (lf 1008922871206674456)) (node (node (lf 3422904355) (lf 1117002666804461640) (lf 3422904355) (lf 3422904355)) (node (lf 121510599237781) (lf 12348637192) (lf 121510599237781) (lf 121510599237781)) (lf 3162383) (lf 12214255656)) (node (node (lf 97318390243469) (lf 16845832200) (lf 97318390243469) (lf 97318390243469)) (node (lf 6241820701) (lf 7305649324896429572116) (lf 6241820701) (lf 6241820701)) (lf 3457357) (lf 8265006130714777223212)) (node (node (lf 1126003273486450858) (lf 1130500274499485732) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 109412288176133265261609002) (lf 7305703376888051138596) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3383707) (lf 14227816532)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125359358771296) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 21475369022) (lf 137999849963558) (lf 21475369022) (lf 21475369022)) (node (lf 16040730801) (lf 101166210433062) (lf 16040730801) (lf 16040730801)) (lf 116554273030155)) (node (node (lf 954848892909928580) (lf 8265042167208377647162) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7181393995) (lf 138003205570648) (lf 7181393995) (lf 7181393995)) (lf 1007675) (lf 105563585773596)) (node (node (lf 125355869642884) (lf 9150621005030519259220) (lf 125355869642884) (lf 125355869642884)) (node (lf 53332287348809) (lf 666609712141336588) (lf 53332287348809) (lf 53332287348809)) (lf 3522845) (lf 1035930175722176552)) (node (node (lf 1450033) (lf 137998105296908) (lf 1450033) (lf 1450033)) (node (lf 15101272273) (lf 7674728321559367811092) (lf 15101272273) (lf 15101272273)) (lf 3318163) (lf 1116987273641803820))) (node (node (node (lf 13221601413) (lf 7379535399074901999670) (lf 13221601413) (lf 13221601413)) (node (lf 1613893) (lf 1103489672657010736) (lf 1613893) (lf 1613893)) (node (lf 2007219) (lf 7969930285327948841008) (lf 2007219) (lf 2007219)) (lf 13422362648)) (node (node (lf 1261056275853262856) (lf 900825484362317888) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 6376005711) (lf 972858889278226440) (lf 6376005711) (lf 6376005711)) (lf 2089087) (lf 8265006121918684200988)) (node (node (lf 1333088032240467976) (lf 1117019159478976602) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 103971162662587912732344344) (lf 747674506507763724) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3178801) (lf 136347495645224)) (node (node (lf 34638307680279) (lf 16442179606) (lf 34638307680279) (lf 34638307680279)) (node (lf 9003074083391570215076) (lf 972874282441244694) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359083) (lf 116560715481146))) (node (node (node (lf 221195) (lf 900819987072614454) (lf 221195) (lf 221195)) (node (lf 98531217821735768226848774) (lf 138003206307928) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2007269) (lf 114361557975114) (lf 2007269) (lf 2007269)) (lf 900825483422728216)) (node (node (lf 103914386137229) (lf 1144019866924957760) (lf 103914386137229) (lf 103914386137229)) (node (lf 6107619411) (lf 891803990382395400) (lf 6107619411) (lf 6107619411)) (lf 3449251) (lf 8412724189696705167388)) (node (node (lf 26941055131661) (lf 137998104625160) (lf 26941055131661) (lf 26941055131661)) (node (lf 104576584825608357357961290) (lf 101164465602572) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3440961) (lf 126455380754476)) (node (node (lf 136352328261814) (lf 16844832794) (lf 136352328261814) (lf 136352328261814)) (node (lf 2040039) (lf 118753161986070) (lf 2040039) (lf 2040039)) (lf 3473785) (lf 136352327729216))) (node (node (node (lf 3288473609) (lf 1116992771199811638) (lf 3288473609) (lf 3288473609)) (node (lf 48933166948361) (lf 1103496271203270726) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114783975) (lf 7969930296323065118788) (lf 17114783975) (lf 17114783975)) (lf 7114244120)) (node (node (lf 12013838499) (lf 9371972920119112007752) (lf 12013838499) (lf 12013838499)) (node (lf 9002984002601856041108) (lf 130854232637448) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293455) (lf 14227767336)) (node (node (lf 6936768500368374268044) (lf 138001997414408) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14832803997) (lf 738671709057744916) (lf 14832803997) (lf 14832803997)) (lf 3375445) (lf 900814489246040108)) (node (node (lf 12685107357) (lf 137999715647524) (lf 12685107357) (lf 12685107357)) (node (lf 893035) (lf 891813892295540772) (lf 893035) (lf 893035)) (lf 3506559) (lf 14227947604)))) (node (node (node (node (lf 1335443) (lf 139653010145376) (lf 1335443) (lf 1335443)) (node (lf 12953559217) (lf 137999850127398) (lf 12953559217) (lf 12953559217)) (node (lf 130857723101360) (lf 1071957877524906022) (lf 130857723101360) (lf 130857723101360)) (lf 85767678558232)) (node (node (lf 116558702747780) (lf 102261695627322) (lf 116558702747780) (lf 116558702747780)) (node (lf 5436432397) (lf 666609712007053320) (lf 5436432397) (lf 5436432397)) (lf 893021) (lf 10469720092)) (node (node (lf 88859811120685952419553286) (lf 136347495645270) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48934106505241) (lf 6272559594774731063308) (lf 48934106505241) (lf 48934106505241)) (lf 3211559) (lf 1026930672914726952)) (node (node (lf 11215908654132681342992) (lf 134702523645972) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7181492323) (lf 747687700647411734) (lf 7181492323) (lf 7181492323)) (lf 3490145) (lf 109963377180726))) (node (node (node (lf 882795696851353733) (lf 837769593363054646) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 6778691653) (lf 1103496269726875696) (lf 6778691653) (lf 6778691653)) (node (lf 2023603) (lf 118759604551742) (lf 2023603) (lf 2023603)) (lf 15033171992)) (node (node (lf 10404368996933625331722) (lf 954868679890862144) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 7449731147) (lf 12348211208) (lf 7449731147) (lf 7449731147)) (lf 14093884496544902529118) (lf 7822320292945868685340)) (node (node (lf 58827831877675) (lf 9150621011627589025888) (lf 58827831877675) (lf 58827831877675)) (node (lf 136904298930377) (lf 76970780180492) (lf 136904298930377) (lf 136904298930377)) (lf 3359031) (lf 1117019159478976552)) (node (node (lf 65424633159703) (lf 134704133701654) (lf 65424633159703) (lf 65424633159703)) (node (lf 13208400242012121219142) (lf 12348637206) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3285391) (lf 125356808634426))) (node (node (node (lf 3020136461) (lf 9371846809433940754486) (lf 3020136461) (lf 3020136461)) (node (lf 126457260597442) (lf 138001997414462) (lf 126457260597442) (lf 126457260597442)) (node (lf 8121147495) (lf 114361558089808) (lf 8121147495) (lf 8121147495)) (lf 105560230330392)) (node (node (lf 1843357) (lf 954873079279550536) (lf 1843357) (lf 1843357)) (node (lf 102762974726248130400632900) (lf 101166881308680) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3178761) (lf 9371954881531346681884)) (node (node (lf 11068532859376786292772) (lf 134701180551176) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6510321755) (lf 747678904554274836) (lf 6510321755) (lf 6510321755)) (lf 3227975) (lf 7379517379178834346028)) (node (node (lf 16644571321) (lf 138003205521434) (lf 16644571321) (lf 16644571321)) (node (lf 2040009) (lf 108863999754266) (lf 2040009) (lf 2040009)) (lf 3219847) (lf 13422510152))) (node (node (node (lf 1543675923) (lf 9371954895824997842998) (lf 1543675923) (lf 1543675923)) (node (lf 12101460473106039095304) (lf 138001997611078) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1693419988264583256) (lf 972891875030270032) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1117015860944044056)) (node (node (lf 15235080355) (lf 1144024264971468872) (lf 15235080355) (lf 15235080355)) (node (lf 52232775720983) (lf 891820483057057800) (lf 52232775720983) (lf 52232775720983)) (lf 3211543) (lf 15301640232)) (node (node (lf 8707709974640019669132) (lf 138003205521416) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 69825498701911) (lf 6494019607249497178132) (lf 69825498701911) (lf 69825498701911)) (lf 3490133) (lf 94564040491052)) (node (node (lf 864795044787617948) (lf 1103496268921569316) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 892973) (lf 7969885242734605287460) (lf 892973) (lf 892973)) (lf 11543085067) (lf 15033172054))))) (node (node (node (node (node (lf 286725) (lf 17046683734) (lf 286725) (lf 286725)) (node (lf 11732417495893935570990) (lf 1130496976098770982) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 69826438324327) (lf 7969759143044550311974) (lf 69826438324327) (lf 69826438324327)) (lf 737291)) (node (node (lf 115460667506835) (lf 7379562422871689527354) (lf 115460667506835) (lf 115460667506835)) (node (lf 14027399367) (lf 1103500669920936016) (lf 14027399367) (lf 14027399367)) (lf 16712130745) (lf 1116978477548240924)) (node (node (lf 10773096719422698307588) (lf 1117009263874195540) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 103367511432038939215151174) (lf 972886377069330440) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3424537) (lf 837769590141796392)) (node (node (lf 7449485359) (lf 1130494775330652172) (lf 7449485359) (lf 7449485359)) (node (lf 1843297) (lf 882806691967041556) (lf 1843297) (lf 1843297)) (lf 3342681) (lf 1035922479141044268))) (node (node (node (lf 872488965) (lf 15435907174) (lf 872488965) (lf 872488965)) (node (lf 5033746499) (lf 1130512369530224682) (lf 5033746499) (lf 5033746499)) (node (lf 1007699) (lf 7969930279830390702118) (lf 1007699) (lf 1007699)) (lf 11543085080)) (node (node (lf 10256777044238822162438) (lf 1144016568389943354) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 7315529797) (lf 882782497342062600) (lf 7315529797) (lf 7315529797)) (lf 2007277) (lf 136349911810076)) (node (node (lf 126456052375714) (lf 1144040757645852758) (lf 126456052375714) (lf 126456052375714)) (node (lf 66526426865737) (lf 7305577262904345001996) (lf 66526426865737) (lf 66526426865737)) (lf 3457321) (lf 1035944469373550632)) (node (node (lf 3959873587) (lf 137999715434518) (lf 3959873587) (lf 3959873587)) (node (lf 13134604257418382426148) (lf 792724797103849494) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3457381) (lf 125356540198966))) (node (node (node (lf 22541666230281) (lf 864791190053584950) (lf 22541666230281) (lf 22541666230281)) (node (lf 954873085387358340) (lf 16443179070) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1859763) (lf 972885284000301124) (lf 1859763) (lf 1859763)) (lf 17046683672)) (node (node (lf 1279072873654468620) (lf 105560230510656) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 6510223433) (lf 792723697592205320) (lf 6510223433) (lf 6510223433)) (lf 17114808566) (lf 9371846795140289593372)) (node (node (lf 102815948431523) (lf 9372063008604333998182) (lf 102815948431523) (lf 102815948431523)) (node (lf 136354476007624) (lf 828753600296828940) (lf 136354476007624) (lf 136354476007624)) (lf 3440955) (lf 105564659515436)) (node (node (lf 1107986675685277862) (lf 138004682096662) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16040911047) (lf 108856349278230) (lf 16040911047) (lf 16040911047)) (lf 3391859) (lf 116561118134336))) (node (node (node (lf 11544002701) (lf 9150539923744552026166) (lf 11544002701) (lf 11544002701)) (node (lf 48933166964805) (lf 16845094974) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523800631) (lf 936857579513495614) (lf 8523800631) (lf 8523800631)) (lf 1008916274136809496)) (node (node (lf 2617548835) (lf 1117002666804428872) (lf 2617548835) (lf 2617548835)) (node (lf 119311307530389) (lf 12348538888) (lf 119311307530389) (lf 119311307530389)) (lf 3326217) (lf 1026915279751708712)) (node (node (lf 95119232770189) (lf 134701985955848) (lf 95119232770189) (lf 95119232770189)) (node (lf 794717) (lf 6493992585651732906004) (lf 794717) (lf 794717)) (lf 3457353) (lf 8486340038001930223660)) (node (node (lf 11585104751532957909018) (lf 1103475378200330276) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 61030076801067) (lf 7969741127546529169444) (lf 61030076801067) (lf 61030076801067)) (lf 3473789) (lf 136352864600136)))) (node (node (node (node (lf 286739) (lf 868442) (lf 286739) (lf 286739)) (node (lf 1581121) (lf 138001058676774) (lf 1581121) (lf 1581121)) (node (lf 17047609574) (lf 101166210334758) (lf 17047609574) (lf 17047609574)) (lf 16643981323)) (node (node (lf 117108525670547) (lf 9150449853951027707962) (lf 117108525670547) (lf 117108525670547)) (node (lf 14564270277) (lf 1103512764549021776) (lf 14564270277) (lf 14564270277)) (lf 1040507) (lf 9150359765465805717532)) (node (node (lf 125355869642914) (lf 9150593983432754987092) (lf 125355869642914) (lf 125355869642914)) (node (lf 48934106603593) (lf 114355518177288) (lf 48934106603593) (lf 48934106603593)) (lf 3293467) (lf 1144014369366392872)) (node (node (lf 4228243495) (lf 137998105034764) (lf 4228243495) (lf 4228243495)) (node (lf 1585320401323098192) (lf 101165002637332) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3473755) (lf 1026915280154820652))) (node (node (node (lf 2483134469) (lf 17046683754) (lf 2483134469) (lf 2483134469)) (node (lf 15235326147) (lf 138000118562858) (lf 15235326147) (lf 15235326147)) (node (lf 2056437) (lf 972878686393663536) (lf 2056437) (lf 2056437)) (lf 12214255640)) (node (node (lf 48929945329673) (lf 1144016568390074426) (lf 48929945329673) (lf 48929945329673)) (node (lf 12249124504285802430476) (lf 747678904554258440) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 1941693) (lf 7379535384781250838556)) (node (node (lf 22542605918217) (lf 1026943867054456922) (lf 22542605918217) (lf 22542605918217)) (node (lf 53332287234073) (lf 666609716973174796) (lf 53332287234073) (lf 53332287234073)) (lf 3391789) (lf 7114244136)) (node (node (lf 12550824083) (lf 138000520839190) (lf 12550824083) (lf 12550824083)) (node (lf 15906676933) (lf 972868784883023894) (lf 15906676933) (lf 15906676933)) (lf 3408231) (lf 139650191573046))) (node (node (node (lf 79791760533807327459983364) (lf 9150449851752004452406) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56630687899719) (lf 16443179082) (lf 56630687899719) (lf 56630687899719)) (node (lf 958565) (lf 972886383511928902) (lf 958565) (lf 958565)) (lf 864793387331960856)) (node (node (lf 14832345237) (lf 1144019866924826688) (lf 14832345237) (lf 14832345237)) (node (lf 1728595) (lf 972867685371379720) (lf 1728595) (lf 1728595)) (lf 3293443) (lf 1035913683048022044)) (node (node (lf 12483649698) (lf 16845283390) (lf 12483649698) (lf 12483649698)) (node (lf 52232909905947) (lf 101164465504268) (lf 52232909905947) (lf 52232909905947)) (lf 3350935) (lf 11543461932)) (node (node (lf 135252212596902) (lf 138000520839194) (lf 135252212596902) (lf 135252212596902)) (node (lf 131407143297191) (lf 936856480001851414) (lf 131407143297191) (lf 131407143297191)) (lf 3408249) (lf 125357211287616))) (node (node (node (lf 1140957193) (lf 1116992771199778870) (lf 1140957193) (lf 1140957193)) (node (lf 48933166964745) (lf 1130517868833275972) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114800375) (lf 118753564753982) (lf 17114800375) (lf 17114800375)) (lf 116555346771992)) (node (node (lf 6644129827) (lf 9150593976835685220424) (lf 6644129827) (lf 6644129827)) (node (lf 119311307415701) (lf 114361557975048) (lf 119311307415701) (lf 119311307415701)) (lf 3211535) (lf 12482723880)) (node (node (lf 103915728511117) (lf 16844832776) (lf 103915728511117) (lf 103915728511117)) (node (lf 761885) (lf 738671707715567636) (lf 761885) (lf 761885)) (lf 3490125) (lf 8486367059599694495788)) (node (node (lf 137451504287914) (lf 134702523777060) (lf 137451504287914) (lf 137451504287914)) (node (lf 109412288167125515646877738) (lf 7969786163542802956324) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3408255) (lf 123159530176596)))) (node (node (node (node (lf 1204357) (lf 126458870415456) (lf 1204357) (lf 1204357)) (node (lf 21475369008) (lf 1103496269055787046) (lf 21475369008) (lf 21475369008)) (node (lf 1941713) (lf 936849888703545382) (lf 1941713) (lf 1941713)) (lf 123151745499147)) (node (node (lf 116558702747794) (lf 9371846811632964010042) (lf 116558702747794) (lf 116558702747794)) (node (lf 58829979607107) (lf 1103512765085892696) (lf 58829979607107) (lf 58829979607107)) (lf 2089211) (lf 109961632350236)) (node (node (lf 56628540153895) (lf 1117009263874359380) (lf 56628540153895) (lf 56628540153895)) (node (lf 66526963769431) (lf 666609712409772044) (lf 66526963769431) (lf 66526963769431)) (lf 3195173) (lf 102261695397928)) (node (node (lf 35737416605737) (lf 1130534357749841932) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709823844560) (lf 7969876226739257507860) (lf 123709823844560) (lf 123709823844560)) (lf 3375457) (lf 1144008871808679980))) (node (node (node (lf 11074183301) (lf 837769592020877366) (lf 11074183301) (lf 11074183301)) (node (lf 5704851525) (lf 1103490772168654896) (lf 5704851525) (lf 5704851525)) (node (lf 2056439) (lf 972874282844225584) (lf 2056439) (lf 2056439)) (lf 14227767320)) (node (node (lf 1261056275853246472) (lf 8265042170506912530496) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 7449747535) (lf 90162369576968) (lf 7449747535) (lf 7449747535)) (lf 69826975227999) (lf 8486367050803601473564)) (node (node (lf 1333091880732508168) (lf 136347495776346) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 123709622493385) (lf 765688905285681164) (lf 123709622493385) (lf 123709622493385)) (lf 3211569) (lf 139646433181736)) (node (node (lf 30239992635415) (lf 16844832790) (lf 30239992635415) (lf 30239992635415)) (node (lf 1892455) (lf 12348538902) (lf 1892455) (lf 1892455)) (lf 3391851) (lf 12482953274))) (node (node (node (lf 352267) (lf 8265042165009354391606) (lf 352267) (lf 352267)) (node (lf 98531217821735768159698950) (lf 16443179102) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007253) (lf 118759604551754) (lf 2007253) (lf 2007253)) (lf 954868679756480536)) (node (node (lf 121506572181645) (lf 9372062987713613070400) (lf 121506572181645) (lf 121506572181645)) (node (lf 14295916739) (lf 936839987327189000) (lf 14295916739) (lf 14295916739)) (lf 3514795) (lf 8486511165991677591580)) (node (node (lf 59926672416811) (lf 16441851912) (lf 59926672416811) (lf 59926672416811)) (node (lf 104576584825608357357961242) (lf 936849886958714892) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3522881) (lf 11543593004)) (node (node (lf 136352328261814) (lf 138001997414426) (lf 136352328261814) (lf 136352328261814)) (node (lf 1892553) (lf 101166210138138) (lf 1892553) (lf 1892553)) (lf 3506553) (lf 139650862661696))) (node (node (node (lf 5435957257) (lf 1144014369366687798) (lf 5435957257) (lf 5435957257)) (node (lf 48933703852041) (lf 1130517868967493702) (lf 48933703852041) (lf 48933703852041)) (node (lf 17114783927) (lf 7969930297422576746566) (lf 17114783927) (lf 17114783927)) (lf 136347495612440)) (node (node (lf 15235063971) (lf 9150620998433449492552) (lf 15235063971) (lf 15235063971)) (node (lf 9003002017000365523092) (lf 108856349278216) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326223) (lf 704552)) (node (node (lf 8707709976289488486564) (lf 16844931080) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123160135106716) (lf 6494001592850987663380) (lf 123160135106716) (lf 123160135106716)) (lf 3391829) (lf 900814490588217388)) (node (node (lf 12953559213) (lf 1103489671851704356) (lf 12953559213) (lf 12953559213)) (node (lf 7315742765) (lf 936849888569327652) (lf 7315742765) (lf 7315742765)) (lf 3539327) (lf 136353669906516)))) (node (node (node (node (lf 1597587) (lf 126459138850916) (lf 1597587) (lf 1597587)) (node (lf 12953526449) (lf 1130500274902138922) (lf 12953526449) (lf 12953526449)) (node (lf 1007735) (lf 7305793449980110340134) (lf 1007735) (lf 1007735)) (lf 1144000075715018776)) (node (node (lf 47832447000599) (lf 1144016568389910586) (lf 47832447000599) (lf 47832447000599)) (node (lf 6241738821) (lf 738667307118723080) (lf 6241738821) (lf 6241738821)) (lf 1711434936395595868) (lf 123155772080156)) (node (node (lf 88859811120685952352403462) (lf 139646433181782) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 66526426882073) (lf 6493920523659648335884) (lf 66526426882073) (lf 66526426882073)) (lf 3227943) (lf 1117002666804314152)) (node (node (lf 11215908654132681310224) (lf 138001058529300) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15369789635) (lf 765702099425329174) (lf 15369789635) (lf 15369789635)) (lf 3514795) (lf 116560447045686))) (node (node (node (lf 73735) (lf 9150422830154240180278) (lf 73735) (lf 73735)) (node (lf 125908377182403) (lf 1103500667773452336) (lf 125908377182403) (lf 125908377182403)) (node (lf 2056419) (lf 130854232637502) (lf 2056419) (lf 2056419)) (lf 15301640216)) (node (node (lf 10404369013426366930954) (lf 8265096213702441074752) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 6375989319) (lf 107756703105032) (lf 6375989319) (lf 6375989319)) (lf 14093884496544902529086) (lf 900805693153017884)) (node (node (lf 90067113590792198824411146) (lf 1144037459111002208) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1117015867454554312) (lf 936825693675896844) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3408183) (lf 136347495776296)) (node (node (lf 11437512784544503578662) (lf 138002668584982) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 13208400242012121219110) (lf 114361557975062) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3309935) (lf 126456320278586))) (node (node (node (lf 80999653353768227677749252) (lf 954863182601158710) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15436677319) (lf 16844931134) (lf 15436677319) (lf 15436677319)) (node (lf 8121147479) (lf 1071971072872398928) (lf 8121147479) (lf 8121147479)) (lf 1116998268757737496)) (node (node (lf 1843393) (lf 9150539933640156676168) (lf 1843393) (lf 1843393)) (node (lf 102762974726248130400632852) (lf 882802288551657480) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3211529) (lf 9371981903129110954012)) (node (node (lf 11068532857727317475340) (lf 137999715434504) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6241869909) (lf 101165002047508) (lf 6241869909) (lf 6241869909)) (lf 3260743) (lf 7379535393577343860780)) (node (node (lf 34638576115739) (lf 16845094938) (lf 34638576115739) (lf 34638576115739)) (node (lf 136354878750920) (lf 114361557975066) (lf 136354878750920) (lf 136354878750920)) (lf 3375485) (lf 123158724870216))) (node (node (node (lf 1812111379) (lf 8486529194683838267446) (lf 1812111379) (lf 1812111379)) (node (lf 114912455614661) (lf 138002668585034) (lf 114912455614661) (lf 114912455614661)) (lf 206716307161204) (lf 139646433312792)) (node (node (lf 12013887651) (lf 9372062992111659581512) (lf 12013887651) (lf 12013887651)) (node (lf 48934106488855) (lf 107757106135048) (lf 48934106488855) (lf 48934106488855)) (lf 3227927) (lf 15435874344)) (node (node (lf 8707709976289488437388) (lf 16442441736) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 69825364451415) (lf 7969759133148945661972) (lf 69825364451415) (lf 69825364451415)) (lf 3539285) (lf 1035922479141011500)) (node (node (lf 35738356244535) (lf 1103500666968145956) (lf 35738356244535) (lf 35738356244535)) (node (lf 1941733) (lf 7969930278730879074340) (lf 1941733) (lf 1941733)) (lf 94564040146955) (lf 15301640278))))) (node (node (node (node (node (lf 548869) (lf 15033172058) (lf 548869) (lf 548869)) (node (lf 11732696719620923932718) (lf 1103478676869480486) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 13503584176538181550126) (lf 828759099599880230) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 15301640203)) (node (node (lf 1220629) (lf 864793388808405050) (lf 1220629) (lf 1220629)) (node (lf 14564270279) (lf 1130522267685158992) (lf 14564270279) (lf 14564270279)) (lf 16711884985) (lf 1144000075715117084)) (node (node (lf 10773348923200854310916) (lf 1144030862041071700) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 103367511432038939215151126) (lf 108857959956488) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3490073) (lf 864791188308672552)) (node (node (lf 3154468903) (lf 1130496974353940492) (lf 3154468903) (lf 3154468903)) (node (lf 53332690018385) (lf 891813891221798932) (lf 53332690018385) (lf 53332690018385)) (lf 3359067) (lf 94565114265644))) (node (node (node (lf 1409359877) (lf 136354877866086) (lf 1409359877) (lf 1409359877)) (node (lf 5570650179) (lf 138000118399018) (lf 5570650179) (lf 5570650179)) (node (lf 811091) (lf 7969786166841337839658) (lf 811091) (lf 811091)) (lf 900814488306286616)) (node (node (lf 13745439023113) (lf 8486511182484352008250) (lf 13745439023113) (lf 13745439023113)) (node (lf 5436383245) (lf 76970780098568) (lf 5436383245) (lf 5436383245)) (lf 2007261) (lf 139648446742556)) (node (node (lf 15436529831) (lf 136347495776342) (lf 15436529831) (lf 15436529831)) (node (lf 48933972287513) (lf 666609715630997516) (lf 48933972287513) (lf 48933972287513)) (lf 3162411) (lf 1117009263874179112)) (node (node (lf 12550856883) (lf 137999849668630) (lf 12550856883) (lf 12550856883)) (node (lf 107598678076771388835266596) (lf 101166210138134) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506533) (lf 126456051843126))) (node (node (node (lf 40134926016521) (lf 8265006136212335362102) (lf 40134926016521) (lf 40134926016521)) (node (lf 1026930679425286276) (lf 16845832254) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1728691) (lf 107764488323140) (lf 1728691) (lf 1728691)) (lf 837769590141796376)) (node (node (lf 1279072873654419468) (lf 1116998268757917760) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12396644407632502259728) (lf 101166075904008) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 17114808558) (lf 85767947468828)) (node (node (lf 11544125602) (lf 1144050653250650218) (lf 11544125602) (lf 11544125602)) (node (lf 1117015867454554312) (lf 7969759128750899150860) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3244351) (lf 109962706092076)) (node (node (lf 135252279746738) (lf 137999715434522) (lf 135252279746738) (lf 135252279746738)) (node (lf 16040911015) (lf 118753161887766) (lf 16040911015) (lf 16040911015)) (lf 3424627) (lf 12885606464))) (node (node (node (lf 94568470126724) (lf 9371900852629469298742) (lf 94568470126724) (lf 94568470126724)) (node (lf 40136939708425) (lf 138004682096702) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798679) (lf 972886377069330494) (lf 7986798679) (lf 7986798679)) (lf 1117002666804314136)) (node (node (lf 2885984291) (lf 1144024264971305032) (lf 2885984291) (lf 2885984291)) (node (lf 117112149942421) (lf 107764488110088) (lf 117112149942421) (lf 117112149942421)) (lf 3244301) (lf 1116987273641295912)) (node (node (lf 130303739125901) (lf 138000520839176) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510321693) (lf 828752501322055700) (lf 6510321693) (lf 6510321693)) (lf 3490121) (lf 837764095804915756)) (node (node (lf 137451571470514) (lf 1130496975964553252) (lf 137451571470514) (lf 137451571470514)) (node (lf 61030076604459) (lf 7969759141945038684196) (lf 61030076604459) (lf 61030076604459)) (lf 3506557) (lf 139651399532616)))) (node (node (node (node (lf 548883) (lf 16643981402) (lf 548883) (lf 548883)) (node (lf 175926223028272) (lf 137999849865254) (lf 175926223028272) (lf 175926223028272)) (node (lf 1958097) (lf 882806693175001126) (lf 1958097) (lf 1958097)) (lf 864791188308672523)) (node (node (lf 117108525670533) (lf 9371810782835944980538) (lf 117108525670533) (lf 117108525670533)) (node (lf 14564335817) (lf 1130534362313244752) (lf 14564335817) (lf 14564335817)) (lf 1007723) (lf 100066027552796)) (node (node (lf 1026915284114751620) (lf 9371954912317672259668) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 66526426882133) (lf 118753564753928) (lf 66526426882133) (lf 66526426882133)) (lf 3375389) (lf 864793387331960872)) (node (node (lf 7449468967) (lf 1130511268005314572) (lf 7449468967) (lf 7449468967)) (node (lf 15101305049) (lf 1071957876316946452) (lf 15101305049) (lf 15101305049)) (lf 3490139) (lf 9150611975841031946284))) (node (node (node (lf 10000375941) (lf 139654620758136) (lf 10000375941) (lf 10000375941)) (node (lf 14161600707) (lf 1130534359763107882) (lf 14161600707) (lf 14161600707)) (node (lf 2007267) (lf 7674728336952530599984) (lf 2007267) (lf 2007267)) (lf 12482723864)) (node (node (lf 1261056275853262868) (lf 9372062984415078187066) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 5436465227) (lf 792714901499052040) (lf 5436465227) (lf 5436465227)) (lf 1810621) (lf 7379562406379015110684)) (node (node (lf 26940786663433) (lf 1117015860944044122) (lf 26940786663433) (lf 26940786663433)) (node (lf 66526963769369) (lf 8781316788803793485836) (lf 66526963769369) (lf 66526963769369)) (lf 3457325) (lf 136347495612456)) (node (node (lf 837769598262853778) (lf 16443179030) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15906676901) (lf 792726996127137814) (lf 15906676901) (lf 15906676901)) (lf 3424615) (lf 105565599039546))) (node (node (node (lf 79791760605864921497911300) (lf 9371810780636921724982) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 98530627489893313900199942) (lf 134704134553680) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 958549) (lf 108863999950918) (lf 958549) (lf 958549)) (lf 102261695397912)) (node (node (lf 12684861581) (lf 9150593972437638709312) (lf 12684861581) (lf 12684861581)) (node (lf 5839167571) (lf 101166210138120) (lf 5839167571) (lf 5839167571)) (lf 3318163) (lf 85769021243420)) (node (node (lf 1417261) (lf 16845283402) (lf 1417261) (lf 1417261)) (node (lf 52232909840411) (lf 882806691430170636) (lf 52232909840411) (lf 52232909840411)) (lf 3375425) (lf 123156845821996)) (node (node (lf 136902151184567) (lf 16443179034) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892581) (lf 972886377069330454) (lf 1892581) (lf 1892581)) (lf 3424633) (lf 126456722931776))) (node (node (node (lf 3288473613) (lf 1144014369366655030) (lf 3288473613) (lf 3288473613)) (node (lf 48933703852101) (lf 1103500669115629636) (lf 48933703852101) (lf 48933703852101)) (node (lf 16712130791) (lf 7674737355146901635140) (lf 16712130791) (lf 16712130791)) (lf 1117009263874179096)) (node (node (lf 11208532131) (lf 9371954905720602493000) (lf 11208532131) (lf 11208532131)) (node (lf 9003002018649834406084) (lf 118759604551688) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3244303) (lf 12885426216)) (node (node (lf 103915460010125) (lf 138001863180296) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101305045) (lf 7674584206371291693076) (lf 15101305045) (lf 15101305045)) (lf 3178833) (lf 864785693569187884)) (node (node (lf 12953559227) (lf 101166076616740) (lf 12953559227) (lf 12953559227)) (node (lf 1941613) (lf 101166076117028) (lf 1941613) (lf 1941613)) (lf 3441023) (lf 125358553464916)))) (node (node (node (node (lf 1335429) (lf 15033253984) (lf 1335429) (lf 1335429)) (node (lf 106115557171377) (lf 1103500667102363686) (lf 106115557171377) (lf 106115557171377)) (node (lf 1941681) (lf 972878685722574886) (lf 1941681) (lf 1941681)) (lf 10469212184)) (node (node (lf 116558232961156) (lf 8265096210403906191418) (lf 116558232961156) (lf 116558232961156)) (node (lf 99740291233317385788735498) (lf 1130534362850115672) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2056379) (lf 116558702215196)) (node (node (lf 88858040197222780681601030) (lf 9372062998708729348180) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 53332287348761) (lf 6051198665889813790732) (lf 53332287348761) (lf 53332287348761)) (lf 3227941) (lf 105559156588584)) (node (node (lf 91880723694654925561987088) (lf 137998641578004) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6913040483) (lf 936830091722833940) (lf 6913040483) (lf 6913040483)) (lf 3408225) (lf 9372062976718496792620))) (node (node (node (lf 13221666949) (lf 837769592289312822) (lf 13221666949) (lf 13221666949)) (node (lf 6778593349) (lf 1130512369932877872) (lf 6778593349) (lf 6778593349)) (node (lf 2023651) (lf 107764488110142) (lf 2023651) (lf 2023651)) (lf 704536)) (node (node (lf 50031738724379) (lf 9150485886046581620800) (lf 50031738724379) (lf 50031738724379)) (node (lf 5302214727) (lf 91262015422472) (lf 5302214727) (lf 5302214727)) (lf 69826975227967) (lf 864776897476165660)) (node (node (lf 1333091880732491784) (lf 139646433312858) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 136904298930389) (lf 792710503452557324) (lf 136904298930389) (lf 136904298930389)) (lf 3244337) (lf 1117015860944044072)) (node (node (lf 34638307581975) (lf 138001997414422) (lf 34638307581975) (lf 34638307581975)) (node (lf 56631493189671) (lf 107764488110102) (lf 56631493189671) (lf 56631493189671)) (lf 3441003) (lf 12482986042))) (node (node (node (lf 614411) (lf 8412616117599299239990) (lf 614411) (lf 614411)) (node (lf 13423403202) (lf 16845832286) (lf 13423403202) (lf 13423403202)) (node (lf 2023543) (lf 130854232637514) (lf 2023543) (lf 2023543)) (lf 105558888153112)) (node (node (lf 990895282651824268) (lf 954873077937373256) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 14295916691) (lf 972868784883023880) (lf 14295916691) (lf 14295916691)) (lf 3547567) (lf 1008892085552283676)) (node (node (lf 24741897609229) (lf 16844505096) (lf 24741897609229) (lf 24741897609229)) (node (lf 104576584816600607743361050) (lf 972878683977744396) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3547567) (lf 136350985551916)) (node (node (lf 16644513974) (lf 16844931098) (lf 16644513974) (lf 16644513974)) (node (lf 2040037) (lf 93463454760986) (lf 2040037) (lf 2040037)) (lf 3539321) (lf 116561655005256))) (node (node (node (lf 5436219409) (lf 8486511180285328752694) (lf 5436219409) (lf 5436219409)) (node (lf 12101460473106039095364) (lf 1103500669249847366) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16577781943) (lf 936857580453101638) (lf 16577781943) (lf 16577781943)) (lf 7114276888)) (node (node (lf 11476983971) (lf 9371981927318366765128) (lf 11476983971) (lf 11476983971)) (node (lf 9003002018649834291348) (lf 114354578505736) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3195157) (lf 737320)) (node (node (lf 8707655931444491223180) (lf 138002668584968) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53332690034775) (lf 828753600833699860) (lf 53332690034775) (lf 53332690034775)) (lf 3424597) (lf 9150485875051465343020)) (node (node (lf 12953559197) (lf 1103490771363348516) (lf 12953559197) (lf 12953559197)) (node (lf 893029) (lf 972878685588357156) (lf 893029) (lf 893029)) (lf 10469212171) (lf 139652204838996)))) (node (node (node (node (lf 1597603) (lf 15301689444) (lf 1597603) (lf 1597603)) (node (lf 106115490054320) (lf 134702523826218) (lf 106115490054320) (lf 106115490054320)) (node (lf 974947) (lf 7674728331454972461094) (lf 974947) (lf 974947)) (lf 327704)) (node (node (lf 10256632912558071889926) (lf 1008908577555562554) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 5033730061) (lf 765688905285599240) (lf 5033730061) (lf 5033730061)) (lf 2056429) (lf 125354795368476)) (node (node (lf 127005875298467) (lf 1117015860944044118) (lf 127005875298467) (lf 127005875298467)) (node (lf 53332287332425) (lf 828743704692031500) (lf 53332287332425) (lf 53332287332425)) (lf 3309863) (lf 116554004594728)) (node (node (lf 12953460909) (lf 137998642167828) (lf 12953460909) (lf 12953460909)) (node (lf 15369789603) (lf 792723697592205334) (lf 15369789603) (lf 15369789603)) (lf 3375461) (lf 12214517814))) (node (node (node (lf 188423) (lf 9371783759039157452854) (lf 188423) (lf 188423)) (node (lf 125908377215173) (lf 134701986332720) (lf 125908377215173) (lf 125908377215173)) (node (lf 2056403) (lf 891820490707484740) (lf 2056403) (lf 2056403)) (lf 15435874328)) (node (node (lf 10404369013426299748362) (lf 9150539929242110165056) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 7449731143) (lf 118753161560072) (lf 7449731143) (lf 7449731143)) (lf 14093884496544902398014) (lf 900805693421453340)) (node (node (lf 90068884478223274941366282) (lf 9372063005305799114848) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123159866671304) (lf 76970780213260) (lf 123159866671304) (lf 123159866671304)) (lf 3424567) (lf 1144050653250650152)) (node (node (lf 11437512784544503578646) (lf 134704670638102) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 13208400238163494748198) (lf 118759604551702) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3342703) (lf 12483117114))) (node (node (node (lf 94568470126724) (lf 8265096208204882935862) (lf 94568470126724) (lf 94568470126724)) (node (lf 15436669122) (lf 138002668585022) (lf 15436669122) (lf 15436669122)) (node (lf 8121147447) (lf 118759604600920) (lf 8121147447) (lf 8121147447)) (lf 1144019866924613656)) (node (node (lf 15101075613) (lf 9371900862525073948744) (lf 15101075613) (lf 15101075613)) (node (lf 102762974726246480931749908) (lf 891809487940616200) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3227913) (lf 11543085096)) (node (node (lf 11068532859376786243596) (lf 134701314785288) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 761947) (lf 972858889278242836) (lf 761947) (lf 761947)) (lf 3293511) (lf 837764094462738476)) (node (node (lf 34638576050203) (lf 138004682096666) (lf 34638576050203) (lf 34638576050203)) (node (lf 61030211084363) (lf 6272640672762163413028) (lf 61030211084363) (lf 61030211084363)) (lf 3391869) (lf 125357748158536))) (node (node (node (lf 1812127763) (lf 9371981917422762115126) (lf 1812127763) (lf 1812127763)) (node (lf 119310502125765) (lf 138003205521482) (lf 119310502125765) (lf 119310502125765)) (lf 1693419988264583256) (lf 1144050653250650136)) (node (node (lf 15235113123) (lf 116554273046612) (lf 15235113123) (lf 15235113123)) (node (lf 52232641470487) (lf 936856480001851400) (lf 52232641470487) (lf 52232641470487)) (lf 3277079) (lf 868392)) (node (node (lf 3288719403) (lf 16845094920) (lf 3288719403) (lf 3288719403)) (node (lf 69825364418639) (lf 828759098391920660) (lf 69825364418639) (lf 69825364418639)) (lf 3359063) (lf 1116987273641639980)) (node (node (lf 69823350956091) (lf 134701181026340) (lf 69823350956091) (lf 69823350956091)) (node (lf 1941677) (lf 972867685774458916) (lf 1941677) (lf 1941677)) (lf 12885426187) (lf 15435874390))))) (node (node (node (node (node (lf 286727) (lf 15301640282) (lf 286727) (lf 286727)) (node (lf 11732696719620923899950) (lf 1130500274633703462) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 110621361574202983892762670) (lf 7305703377987562766374) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 15435874315)) (node (node (lf 46731190542357) (lf 864793389076840506) (lf 46731190542357) (lf 46731190542357)) (node (lf 119311039013061) (lf 134704133816400) (lf 119311039013061) (lf 119311039013061)) (lf 1121531563521802424) (lf 94568469331996)) (node (node (lf 125905692565667) (lf 1008922871206723668) (lf 125905692565667) (lf 125905692565667)) (node (lf 1777753) (lf 114354578604040) (lf 1777753) (lf 1777753)) (lf 3522841) (lf 100061329932328)) (node (node (lf 4228243499) (lf 792710508083281932) (lf 4228243499) (lf 4228243499)) (node (lf 12986944728738600517712) (lf 936849887495585812) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391835) (lf 1008900881645305900))) (node (node (node (lf 2483101701) (lf 139653412798566) (lf 2483101701) (lf 2483101701)) (node (lf 6644392003) (lf 1130517867088445482) (lf 6644392003) (lf 6644392003)) (node (lf 111830139851395718072385586) (lf 972878685991010346) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 94563771711512)) (node (node (lf 48929945346069) (lf 1008908578226700346) (lf 48929945346069) (lf 48929945346069)) (node (lf 12249124504285802479684) (lf 936825693675814920) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 2007229) (lf 7084369465202851627036)) (node (node (lf 126456052375714) (lf 139646433312854) (lf 126456052375714) (lf 126456052375714)) (node (lf 66526426865689) (lf 7674512144379207122956) (lf 66526426865689) (lf 66526426865689)) (lf 3195179) (lf 1144030862041055272)) (node (node (lf 12282388643) (lf 138000118136854) (lf 12282388643) (lf 12282388643)) (node (lf 13134604257418382180388) (lf 882796790993436694) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3539301) (lf 12214681654))) (node (node (node (lf 40134926082057) (lf 8486367065097252634678) (lf 40134926082057) (lf 40134926082057)) (node (lf 1026937276495052932) (lf 134703329247300) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9224480056518695862450) (lf 108863999787078) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 864791188308672536)) (node (node (lf 10537312397) (lf 1144019866924793920) (lf 10537312397) (lf 10537312397)) (node (lf 15101206729) (lf 891802890870751240) (lf 15101206729) (lf 15101206729)) (lf 3187075) (lf 1008892084881113116)) (node (node (lf 12483657899) (lf 137998105485324) (lf 12483657899) (lf 12483657899)) (node (lf 52233044189259) (lf 828759097855049740) (lf 52233044189259) (lf 52233044189259)) (lf 3277119) (lf 116559775957036)) (node (node (lf 1107986675685277862) (lf 137999849668634) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16577781959) (lf 6308741142) (lf 16577781959) (lf 16577781959)) (lf 3252619) (lf 12885639232))) (node (node (node (lf 385041) (lf 1008906378532274230) (lf 385041) (lf 385041)) (node (lf 48933703852103) (lf 1103490773510832196) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798647) (lf 108857959956542) (lf 7986798647) (lf 7986798647)) (lf 116554004594712)) (node (node (lf 2886000675) (lf 109958277054536) (lf 2886000675) (lf 2886000675)) (node (lf 121510599237829) (lf 108863999754248) (lf 121510599237829) (lf 121510599237829)) (lf 3293453) (lf 1144008871808172072)) (node (node (lf 103915728511141) (lf 16443179016) (lf 103915728511141) (lf 103915728511141)) (node (lf 761941) (lf 7231862348601457147924) (lf 761941) (lf 761941)) (lf 3195211) (lf 864785692495446060)) (node (node (lf 137451571470506) (lf 1103478676735262756) (lf 137451571470506) (lf 137451571470506)) (node (lf 109412288176133265261609034) (lf 828759099465662500) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3359103) (lf 14227783764)))) (node (node (node (node (lf 548899) (lf 17046683738) (lf 548899) (lf 548899)) (node (lf 175926223028272) (lf 1103490771497566246) (lf 175926223028272) (lf 175926223028272)) (node (lf 1958065) (lf 891813892429758502) (lf 1958065) (lf 1958065)) (lf 109957203165195)) (node (node (lf 85771907383428) (lf 7822320309438543102010) (lf 85771907383428) (lf 85771907383428)) (node (lf 972891882211819716) (lf 134704670687320) (lf 972891882211819716) (lf 972891882211819716)) (lf 1007707) (lf 102265050841116)) (node (node (lf 125355399856260) (lf 9150611997831264501844) (lf 125355399856260) (lf 125355399856260)) (node (lf 48934106603545) (lf 1071975465952673800) (lf 48934106603545) (lf 48934106603545)) (lf 3440925) (lf 102260621656104)) (node (node (lf 7449600047) (lf 137998105133068) (lf 7449600047) (lf 7449600047)) (node (lf 15101305041) (lf 882786895791685652) (lf 15101305041) (lf 15101305041)) (lf 3277151) (lf 9371972904725949218860))) (node (node (node (lf 11074117765) (lf 7084387493895012302902) (lf 11074117765) (lf 11074117765)) (node (lf 15235342531) (lf 138000520953904) (lf 15235342531) (lf 15235342531)) (node (lf 2007251) (lf 7969876242132420296752) (lf 2007251) (lf 2007251)) (lf 12885426200)) (node (node (lf 10330573011789929414664) (lf 7822320312737077985344) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 5436465223) (lf 101165002031112) (lf 5436465223) (lf 5436465223)) (lf 1126034063100707004) (lf 864776896133988380)) (node (node (lf 26940786647049) (lf 1144037459110920282) (lf 26940786647049) (lf 26940786647049)) (node (lf 66526426767385) (lf 738667307118805004) (lf 66526426767385) (lf 66526426767385)) (lf 3522861) (lf 139646433148968)) (node (node (lf 1499191) (lf 16845832214) (lf 1499191) (lf 1499191)) (node (lf 15369543845) (lf 101166881308694) (lf 15369543845) (lf 15369543845)) (lf 3457383) (lf 109963645616186))) (node (node (node (lf 106507) (lf 7822320307239519846454) (lf 106507) (lf 106507)) (node (lf 98531217785703672605851654) (lf 134704671424600) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2040053) (lf 1071965575314260038) (lf 2040053) (lf 2040053)) (lf 1144016568389681176)) (node (node (lf 14832345229) (lf 9371981922920320254016) (lf 14832345229) (lf 14832345229)) (node (lf 6107603027) (lf 882796790993436680) (lf 6107603027) (lf 6107603027)) (lf 3350935) (lf 1144000075715526684)) (node (node (lf 26941055131685) (lf 16845283422) (lf 26941055131685) (lf 26941055131685)) (node (lf 50033349713947) (lf 891813890684928012) (lf 50033349713947) (lf 50033349713947)) (lf 3408193) (lf 125355869110316)) (node (node (lf 12886417590) (lf 16845832218) (lf 12886417590) (lf 12886417590)) (node (lf 16711999717) (lf 114354578604054) (lf 16711999717) (lf 16711999717)) (lf 3449251) (lf 12885770304))) (node (node (node (lf 5435957261) (lf 1008906378532306998) (lf 5435957261) (lf 5435957261)) (node (lf 44535120437257) (lf 138001997447238) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712130743) (lf 7969885260326791331908) (lf 16712130743) (lf 16712130743)) (lf 123151745466392)) (node (node (lf 11476967587) (lf 9150611991234194735176) (lf 11476967587) (lf 11476967587)) (node (lf 9003002018649834406036) (lf 12348801032) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3260687) (lf 13422362664)) (node (node (lf 130303739076749) (lf 134703462531080) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101304989) (lf 7969732111551181389844) (lf 15101304989) (lf 15101304989)) (lf 3342673) (lf 7822320301741961707564)) (node (node (lf 12685107373) (lf 138001058660388) (lf 12685107373) (lf 12685107373)) (node (lf 7315742821) (lf 882806693040783396) (lf 7315742821) (lf 7315742821)) (lf 3473791) (lf 126458065109076)))) (node (node (node (node (lf 1597573) (lf 136354475212896) (lf 1597573) (lf 1597573)) (node (lf 12953559225) (lf 134701315244070) (lf 12953559225) (lf 12953559225)) (node (lf 1712305) (lf 101166210596902) (lf 1712305) (lf 1712305)) (lf 900805692213133336)) (node (node (lf 954848892909928580) (lf 102260621885498) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5436432453) (lf 138004682096734) (lf 5436432453) (lf 5436432453)) (lf 1007725) (lf 10469687324)) (node (node (lf 88859811084653856798556166) (lf 7114276950) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 66526426882121) (lf 6124985642184786214924) (lf 66526426882121) (lf 66526426882121)) (lf 3162407) (lf 954873077803057192)) (node (node (lf 11215841098488869093392) (lf 137998641610772) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 7181475939) (lf 7969930269934786052116) (lf 7181475939) (lf 7181475939)) (lf 3440993) (lf 105565330604086))) (node (node (node (lf 13221798021) (lf 8486340043499488362550) (lf 13221798021) (lf 13221798021)) (node (lf 55531042054213) (lf 138000521052208) (lf 55531042054213) (lf 55531042054213)) (node (lf 2023635) (lf 108863999754302) (lf 2023635) (lf 2023635)) (lf 737304)) (node (node (lf 10404224881745549475850) (lf 9371846814931498893376) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 6375989323) (lf 96760244649992) (lf 6375989323) (lf 6375989323)) (lf 69826438225983) (lf 9371810766343270563868)) (node (node (lf 1400875) (lf 1144050653250650202) (lf 1400875) (lf 1400875)) (node (lf 136903762026697) (lf 882782497342144524) (lf 136903762026697) (lf 136903762026697)) (lf 3309873) (lf 1144039658134208552)) (node (node (lf 65425170161687) (lf 16844931094) (lf 65425170161687) (lf 65425170161687)) (node (lf 61029808136231) (lf 108863999754262) (lf 61029808136231) (lf 61029808136231)) (lf 3457387) (lf 123157785346106))) (node (node (node (lf 1155085) (lf 9150485880549023481910) (lf 1155085) (lf 1155085)) (node (lf 126457260597442) (lf 134706147819630) (lf 126457260597442) (lf 126457260597442)) (node (lf 8523817079) (lf 972891881070067792) (lf 8523817079) (lf 8523817079)) (lf 1008911876090232856)) (node (node (lf 1581213) (lf 8265096218100487585864) (lf 1581213) (lf 1581213)) (node (lf 1744981) (lf 792726996127137800) (lf 1744981) (lf 1744981)) (lf 3383707) (lf 9150593952646429409308)) (node (node (lf 26941055082509) (lf 16844537864) (lf 26941055082509) (lf 26941055082509)) (node (lf 1810525) (lf 7969885229540465754124) (lf 1810525) (lf 1810525)) (lf 3162439) (lf 139649520484396)) (node (node (lf 136352328261814) (lf 138002668584986) (lf 136352328261814) (lf 136352328261814)) (node (lf 1876169) (lf 107764488110106) (lf 1876169) (lf 1876169)) (lf 3187075) (lf 13422477384))) (node (node (node (lf 1204243) (lf 9150593966940080570422) (lf 1204243) (lf 1204243)) (node (lf 12101460469257547055112) (lf 134703462727750) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2039929) (lf 972886377472131142) (lf 2039929) (lf 2039929)) (lf 123152416636952)) (node (node (lf 12013854883) (lf 1117002666804592712) (lf 12013854883) (lf 12013854883)) (node (lf 52232775721031) (lf 118753161887752) (lf 52232775721031) (lf 52232775721031)) (lf 3162391) (lf 15033172008)) (node (node (lf 8707709976289488486540) (lf 134704670638088) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 69825498701915) (lf 7969741118750436147220) (lf 69825498701915) (lf 69825498701915)) (lf 3473749) (lf 954857684774584364)) (node (node (lf 12684992669) (lf 137999715745828) (lf 12684992669) (lf 12684992669)) (node (lf 7315693613) (lf 7674737337554715590692) (lf 7315693613) (lf 7315693613)) (lf 327691) (lf 737366)))) (node (node (node (node (lf 106663500726404) (lf 136354743648356) (lf 106663500726404) (lf 106663500726404)) (node (lf 1597507) (lf 138001058709546) (lf 1597507) (lf 1597507)) (node (lf 974931) (lf 7969876236634862157862) (lf 974931) (lf 974931)) (lf 5771690008)) (node (node (lf 10256777027746147745798) (lf 1026922976333479994) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 6241738765) (lf 792710503452475400) (lf 6241738765) (lf 6241738765)) (lf 2056413) (lf 126454307012636)) (node (node (lf 12215181474) (lf 1144037459110920278) (lf 12215181474) (lf 12215181474)) (node (lf 66526963769429) (lf 666609714825691148) (lf 66526963769429) (lf 66526963769429)) (lf 3408169) (lf 116554273030184)) (node (node (lf 12886352044) (lf 1130534358286712852) (lf 12886352044) (lf 12886352044)) (node (lf 1876069) (lf 101166075904022) (lf 1876069) (lf 1876069)) (lf 3391845) (lf 12214550582))) (node (node (node (lf 319495) (lf 7379562420672666271798) (lf 319495) (lf 319495)) (node (lf 125908377182341) (lf 138000521216048) (lf 125908377182341) (lf 125908377182341)) (node (lf 2056371) (lf 107764488159300) (lf 2056371) (lf 2056371)) (lf 868376)) (node (node (lf 1286173) (lf 1008911876090413120) (lf 1286173) (lf 1286173)) (node (lf 7449862223) (lf 12348243976) (lf 7449862223) (lf 7449862223)) (lf 140204511772910) (lf 8265042150715703230492)) (node (node (lf 90068884532267570048622602) (lf 1117018059967381604) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 136354476007636) (lf 7969732107153134878732) (lf 136354476007636) (lf 136354476007636)) (lf 3522871) (lf 100067101294636)) (node (node (lf 11437512780695877238806) (lf 16442441750) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15504007367) (lf 12348801046) (lf 15504007367) (lf 15504007367)) (lf 3482023) (lf 136351925076026))) (node (node (node (lf 10470137988) (lf 8412670160794827784246) (lf 10470137988) (lf 10470137988)) (node (lf 1646665) (lf 134704670638142) (lf 1646665) (lf 1646665)) (node (lf 8523800679) (lf 1071975470918910040) (lf 8523800679) (lf 8523800679)) (lf 954873077803057176)) (node (node (lf 15033958556) (lf 1008916274136924232) (lf 15033958556) (lf 15033958556)) (node (lf 102762974726248130400518164) (lf 936845484885409800) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3260681) (lf 837764092583575592)) (node (node (lf 97318390292645) (lf 137999849668616) (lf 97318390292645) (lf 97318390292645)) (node (lf 6241869853) (lf 6125057704176870785044) (lf 6241869853) (lf 6241869853)) (lf 3342663) (lf 837764094731173932)) (node (node (lf 32439015923739) (lf 1103473179177041956) (lf 32439015923739) (lf 32439015923739)) (node (lf 61030211084331) (lf 828753601907441700) (lf 61030211084331) (lf 61030211084331)) (lf 3416479) (lf 126457259802696))) (node (node (node (lf 12013707411) (lf 1144014369366818870) (lf 12013707411) (lf 12013707411)) (node (lf 13490512069) (lf 16845094986) (lf 13490512069) (lf 13490512069)) (lf 206716307144792) (lf 10469310492)) (node (node (lf 1351717) (lf 1008922871206690900) (lf 1351717) (lf 1351717)) (node (lf 52232641372183) (lf 972885277557686280) (lf 52232641372183) (lf 52232641372183)) (lf 3293463) (lf 16643981352)) (node (node (lf 3288719399) (lf 138004682096648) (lf 3288719399) (lf 3288719399)) (node (lf 12913288357932669026382) (lf 7969786154746709934100) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3424599) (lf 1008900880974168108)) (node (node (lf 69823350956087) (lf 137999715909668) (lf 69823350956087) (lf 69823350956087)) (node (lf 15906676909) (lf 828755801064947750) (lf 15906676909) (lf 15906676909)) (lf 14227767307) (lf 868438))))))
set_option maxRecDepth 524288 in
private def p19622 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x271c0e58a0d14321494443834d1421221e249849519ce07ec0ff88a28a4b28646818a0d087e10cc0e589c700a200ec24a888d1406051c0a68a11069a210c0ce8a0700e2060429248438926125442188cb0402221a446ca19141a271c249849503ba260c446888706f622124c1ca0d030e286468180d71306281c10d8a0a9307271c028803b00e214940a68151029e260c26689e080430084011805f1315234624a80e101ce234268dc18702fa28ba68cc493056a0ae453c8a971a1b0f2c2054ce3831e28b2270c493078a102a000c03b0002164428e81150016000c67140018076138427f800099f70afc66b4ce78926125443981fd10693306034820709de27a62dc854693b31964510840f14ca265e1f28a5a924f082c0a6819e91cf19ec4c048c3856e26da44cca2f036a26aa2a4c49513d2339c50d411b81ce046c101820703ba12dc20789dc8237124c2a285490b8e164428d84f1023601a41d982bf0816335a41cc83913b9196607786589073077451647a781de05da2afc54b0abd19ee24a8161028d19de01680c700bd19d6017816301de0422338c21b03b119ae50d81dd145d196624a815f0291150601d806b00b6012c26e84e4813b01f404e452186b20b441ba835289f7112467d449f8326084a215ccc10a41101e2ef85408087255c3ff89cf080e12144d080430686276c14282ff13a5010e37e842b008e010c4e589cf1a1a265c09789c5090a0764019849301ba02644ed833311f20dec473442b892619ec33a837b13b5101e02189cb0dfa04bc4e28d0d132e00cc09689c701da043c1d789a113a2127c215843d13b20bb405480990cd6196433880dd061219da021c95700861e9c21f843304360712021c6fd1a32010c4e8803b1072067c0a689a10926125467889db139233dc0c3840713a60bfc461889903fa249a203c7a7035e275415b806909d613b427885d90b8e1644293856709f616ec09e80e1001e002c090829501460ecc1e5837b080e277268cc9d10cb3124c24a86589a2f08a412a45298a52139e2c884e69a2301cc6884d1582d2067a689c28304b5344620b89d69a1f05a426645518b9a154232cc67b0c9a07f432c4d0d92ae18fc05289a09a1714a40088591099534264e084b71385341e23d8cdf8936172c2ef85dc8a4716fc29147a799be341c24987a7040220aa23ec449059e0c9c1ad847c99bf337c683c4950f79337e66f87a699f7115c23d45878bbe161a66fccdf0912341c6638cfb0bd5341e405837b0ffd33ee2ef85411a0d337e249882a8b9b173c2e645738bbe15ca468c14b14412126105849510923424650487f807e125466f811519f6272241cc9c713a210fc21984951342072c0da88391093124c42481fb04022342424c49310fe07f44244d0983fe20e225ec46106f212f2683c1a30402078a2f3c5e90bce332a682c9c907ca275264dcc9b12ad340e15b8a109a0304f4672c06919ca149a67cc5c70a35336e094812d12b513762e384dc992700f40348cf9014517061a68a2a8abb0be448b419799b6065a26bc4270936324c2e044cf89ae12f2266c02f00b9131e2af8069099e13ca0c1c5170a3a131c26684d90aba060a67fc4ed00d1060e0c1804c99fb171c2ac4cfb81c2052a003c05302a201b40034049857e28aa000c0490002027229bc53700d133e627d85c709d914de27783c70139149603484f10332133429b4183800a093a003c183032a33742988007007a131c4d38525027a0f944db4cf780a2014c4e44cf588061d42679c0c719b113de2eb84f699e31254677c0f5029533b666e8cd7152d33ae2ec850899d305ec673c0ef0295155e2eb855699cb17642754ce3813a012427b85d709b113d62ec84f499c317ac2d9c5df0b65044628e8069099a13c2085c10b002a044266fc0e7022933760ca8cdb80d214c42eb84e899b300b402e4cd7856e2a0266ac0ed023d334e076812099a3115c25d8c89991211e2645c017003a04222edc4bb09af179c26b853f8bb6126a26ac4571915130620484c089a7135429f40f981ee03e4223447d85b615e423e84d30ba5333e1b28388999b116423c4ccb88ae330a268c5cd09a215441074cc988de113c0e6848681e303c400f410d81de00bc0864cc788c612f229cc5e90a7133162b985df0b29330e24584bc998313442a845c5813606f22c2c5c5084d143e28785758b9e15d2286c5850bd2143265fc49308d61302282c4d30a0932f60238319157932ee2f485848a7b134429e81bc8afb17a42be4cb9892a07940f38cb783520512182c469062a026c1824cb583ea12ba1c3c479070e32ce2e685cf0b2d32c6226830b059a0b62657c0130036090a656c035049132ae0478019021d32a628b85d70a6107a624a81ef03d1329e24a81e889fb07cc25743c78b7213f21dfc257077e0f1c2234ca5893616842e785e081e303c407984469947113c23584869943124c24a88aa993f155c2eb856c993b0e3c2574c9b92e60d344be4c998452095a64bc45d065a11f264ac49b0b0a324e2f485da9923112423d83a3191f172c2cfc5df0b3d323624d852d0b7e178a645c47b097632262e48c878bd2179a642c44908b60c6c23e4c8388920ca423f4c818892117423e42d585a60b5400f4c7f8922068c0fd81e0824f03d40934c7d86220b0c63d4479889211e263dc24b04e9) (ReplayFast.packedGroup 6 0x127402b817907ba0bf418080eb04be09ac1348a8514d60bac19e40eb800e33c467b811b0076066c10f806909de16e42a384ed0b8e156402480df0406082c1d9820504a20dec07543dd8926125451689a7022228aa1bfc43f086603b466a8121038a086c1e881d886fb066c02141b187be0f8c0d843498692017c4c7834d13210d260038cf10336087c08d804919ee00d4016898505fa2632180c4170091080e092819f035e082c10142fd807601a427785b90a8e13b42e3855909d6176429382650442093c1d98121024a03840d7813b124e080a15cc9c1133a264403e80c1016d0ade24984951146226c1a682ff136d010e0038cf1008634144ee429587ca0a52149c9a714560bfc25b834d0701087e0c38ce28237066c15e82bb152d03ae01d824f044629fa024c049023628ba074c0eb01d208361fc84d683b7124c68641b7830e0774006800f017a0a4c0a0411b8092272c00384e1148228fc6788a1b03ba124c24a84b70042228a088c2ff096e226a024c00709c2001c678811b19ee00ec088804913ba20e44e18a9700fa335c03484eb0bb2142405e8153869a2a02024c03b000e33c408d811102a601241ef83e507c6076c10681b713a9083625b8a7e83b70afc53f41b78926077424a88a3000e33c467b803b091201a427584ef0bb216e42848547041225344db807d016e0d7c0d882d1113506c60db81b109ad012667b8489139225240248069134e28ac27584ef0bb216e4284858f144a06e625b807d069a0f841ee80bd01720dfc1c081db06ca0c0417e84d682a733dc249804302a628ac25b8935069a28920a9c1dd194212d425b8a7f092a228424482b906920d3c03484eb0bb214242938141027e002c07580e9029a05440a980b709ae02fc0318946822333c467b8489092627444a58a651442298c08889b300d201f427585d90a12149c2b38a5b07ca0d3414a8225017224d400780bd044e0dac259813d03be054c26b41b389d201a20cdc4e1000d046e68d81811441044615b8a5a80430d3451b401187ca2282003c007007612544d089a51382014400888c30042269c0a5801d01de268c09581111386063408d809d00e201ac47389aa82370ecc1db825d1369044600389a11382125401089a70296269407789a30256230c00880510076124c20583b3023202740c589b2813b044408b4021800e270446189a500222684028803b0926061401089c308160ecc04e81170a3a16442788069023301c403989ab082226ea04ec12d081e26aa010c0071382268424989b7069a0f9449a84b71365004624a80e101ce052c4d34007887e10cc2928011000e06d40e5811b033606cc04e806b036a06e403e81b5031600ec2498495004207741038119022a0ecc07080e30816052c2a489e5145a261425b8d0f01ae2132103c51d0a3616442e384ff0a8a028c103837906f6210c06d886e813b06d408d819b00fa01440c5803b0372027407181150a3a146c2c885c709e213fc2a2806901460df410341b9892a295451f821b1086139c41741b38a4a004400381b5087e10cc0e5811b0336062c01d8071036606e454b8051031612541068a2b03ba1c0a106c495028e053466e82b914fd06e601d818b036a046c03881b30336014401081b9096e0afc66041b9892a33b441c814d028d06ce249840b076606cc08c419b8316276c43f85170a36175c2e385310a8a081c25b89dd081e272c038819a823706d40c5803b025a04ac0dc89db139e272c4e2821b0cb23444306811b139106e6095812d036a02744248a55043628fa04ec493004207742a4809d0436210c42680b506ee1a9c06c8844813b287c32c89ee8043125441e8834800f149453189d100a2001c096812b148a28bc10d8020800f2744292843f0866072c5318011013a291400389d114b60d3438a400793a20144468803b092a035c10d889900e205fc0dc8a65057e33740a681471442001c0a7898b099a27c20dcc17f0926102c1d98117036732a40cd40118d52274402886a9041614945318011025a04ac010c03b11a228bc4f8819f0cb2345420789d9029a28844c58a65030a01ac15f8d0080231aa45318525087e10cc0e5809d002205fc0c2818d0cf62262008c8d100fa014401d84930366297403982b100d213a427584ed0bae17642e384d90992142428d81170766102c53283b714b2296c1a680b9017e004410f800504ae097c02640118076008400841b3813a06e40d988d100fa00ec26581170a3a164452d82b7069a0832265c4930766102c53283b71a262962106c94b00a200ec24484f10996142c03480b900e202fc010820d0022153c1128227084f177c2e18426813b234403e80510076124c38581150a3a164427884ff013a028c0548a6114b60adc1a6806910e601cc1bc8a5d072221ba385c17f030a0634517867b9442299433d898b0822297414c8a5a8d53082c292843f086606d40e586a913b6212438544e780a2062c01d849503ba02d4515814b028e19ec070814d13220454035802300b6139c28e470b89261254385887983fa1c0a424c051031600ec096812b147e27fc0cf86591a2a103c0a684171456264454b8a8901ce077403582b319ca04ea354c849036a339c354829113a91aa66738493107a07f405a86a901b221e41ba886c907b124c24a883d06f620ca292c43f0866)) (q (ReplayFast.packedGroup 6 0x1592259c5bf0b6d12862df85ae893716fc2b444898b7e158a243c5bf0b4510fe2f485b087c717a42d443e18a9616f21efc54b0b050f762a5856e876316e42c043818bb2144a1bfc5e509350df62ee849a869f178c24d434b8bc2126a1a4c48f0a410c0624584bc85fb124c26042f5892613120f2c49503c90bce24984be85e3124c26142ef88a60bba176c45107610ae622982f4856f114c178429588a60bb2149c45305e5089e227848683d712540f541e7892a079a003c00712f908960038978843f001c4ba420d800e25c2103c00712d90816003895e8407001c4ad41df800e25520edc00712a106c62df852c828307cc0b9411986f21de2088c00712d10386003829112e501260d8819b02320774088804919e2050407041b981da04ea0a9c007193505060248cf1000e2594250849d092a04ec076895b02e6053c64d875e823301246788140822301242078cf101c101260d88049033503860dc800712c2326c088897c8093054c02480070232257c0dc81b701c2001c64d897d096e124c399867519b506e6003897e81c3128424e849519d2051a024c153023212540a580ef01c2012421f84330926102c0e583b3036e001c4af8c9b12fa336c4aa803f110e045c03e81b5040d046608c8140836f001c4b2406989de01a20a9c00712d610fc21981cb081e001c249895f12aa25fc64d897d036a054a0d8c00712ad066e003896a82a712dc4394119887e10cc0e58007092a257c4aa896b193604620a0c00712c104fe37086df03fa1b9a09dc3c50241046e2ab84d8802300ec02a84c7002103ae14180ea823307740da88348223124c24a81dd096e228a04ec03b00d213a42eb84d9009a000c04e40bd806e091205bcc9f0589010e0288042800306d400040498302062c503404380fa06d4649402180d213c42c885bb08090046156803b044609a4127400b80d213b426e804c800f002c0388073000e272c4eb84110085001e005807300e2001c24a8049004202f408880b714c629fc54b81dd002102de08880210926125405b88a11146046425b89968233124c0108495016e228c003800b00e201cc02480bd13862a3444b82f906f22a541c8889c816f0444003800b00e201cc02480bd004207744d98a6514b60f9405b855d14c102de0058073009204440ee8a5d016e2962088c007001601c40398049017a008467884931442288c4d38a2b145a289c25b891b05f228a414080eb8792096a05ec1db146a10445394021801601cc0248071000e33c424984950236044410281dd0042054c05e8a7f096e03ac53e82f9113503ae024800b00e602f453d80b714dd02f60248007001601c4039802102a633c4088811b03ba081424a834d07ca29e405e8a910152193205ec00b00e62a2405bc28100cf0e44164402183b600845394049800e33c424a80b7009202f407581dd1142225c08c83e500cd046654b82ff138503ae53189b314ca0bfc4cb8916817b124c51089a7145628b417f84b71235012605b800b00e2001c678811102360774033834d009228fa033ca8114fe12dc15b4049800e33c4005806b0222046c0ee820500fa02dc0338cf704460d3454b899107ca01244ff80bb9a1e035c68a40b7801601cc038800719e2125408c80b7017603ac208866b017a28fa075c49514ba2a240ee80bd85fe225a05dc00b00e202ec010c411004228fa05dc00b00e62a241a68a7a816f286c2088a26809300ec01380e51a160502005c007001601244e981db008501260058049000e33c467b803b016e066c09d806909d613bc2ec85b90a12149c2b3858f036e076c05e80b9017603aa05ec489092606e40d8813f00fa02f40ee81df1296298c52d83e5052a24d40078225044e0dac259820d027906c64e181b114c906e624484931292288451289a7145628b425b81b9126906de4da8a2314b206c603e81dd017902ee05c80bb00fa07744d9413f936626dc0db829481d313cc03440b7801601240038cf119ee00ec08d819b022204ec0ee806909d613bc2ec85b90a12149c2a3820302a60814074807d016d03a60ee848906be03a453f894d069612dc65081b1041103a61af81dd0912124c24a83e5069a0d3c455813f0282253c25a80e8840b27041a689b682a7054c54b4203800e002c0ed8a79069a29ba0cdc19b030e062452c81db14c9066e6788a211446076c10f413b827633ec68c8a7e8277076c2088a79056229ca08dca63069a296a088c5c11449002e005837c81d701f44d3400b8016066c0038cf114c6288453289b305fe296c1f2834d122d002e08d819b0092001c6788cf70076087c03484eb09de17642dc85090a4e163c1be811101d6080c05b83dd001601ec03e813b132a05341bf8cf3134605544c04203800e33c441c81dd05262892088ccf70926125408888a3017a01f46844111907207744d38a2b096e0bfc1c040eb817e001c6788cf7023600ec0cd821f00d20df427785b90a8e13ac2ec85270a12012405a83dd01d6081417e811100c6053410141118926125415c89930222260217eccf1043e343c66a82b9132606bc25b8208840b124c24a805701820ae44cf8111132903ae1be80eb0691080e0038cf119ee04ec09f80e514020f944fb40eb800e0124678837f0942127402b817901d6036c0cf40eb8942001c024819b19e233dc08d821f06fe) (q (ReplayFast.packedGroup 6 0xe5c2b549b58916115c2a349b399be11fa4d5c81f07de20a24d3c491091a1ef24d2c1d1149d268e18e831f0fc52686245848d1055267e18f83210c81143e1b4850e8307128c0c1400580e60012104c18704110046039801088cb0fbc232484587de21122eec0270bb9140e011850289ab112426a46a986da1aa2278c1ff09e116461b085908acf0d6c2b3499d83da07924cbc05100aa27524c5c449192d0f061e0898a81a700b40694003876e000a4cac3330725264e2e6847a8c130cd4113455389ce0e8a2a5c54b06ba180a2a5c3fb0c0a0fb4304854b087e154a4c8c10107ee1662098c10107ee04c42cc851f8b3e147a4c7c0190026043a4a1c0ed0245045e03880038006045a2e0c033012d119611c85c0822b119422d84611285038e071818b022925f622b897c92e30f0c12b48e791ce04b44b8498d8cfe1a1c080869c84930dbc124498b886a10b421d8441130b03e40904983861e0c5418d890a93030fd41d0497f86b60b3c16c497d991212e24bcc437088a072a4bac111095d25ce17f809e8b8f07f42e3497182562fa24b6c4410525253e23c894f04ed25ae09c8c7e92d32abc5c28269170d25964b28ae704e230f24b2c26b04c62b924b0c217095d257e1348c5692b709cc62445c78b8e13ea299c3810a65255e583829d154d19661ad865892ab04ac5f94951872e0fbc1d1494f896a174a000c18b000114b61d7852c929b0994620458988a216224a5c457097125260fe8cca849f24d4573400f86c20e22001c00f0006093a385c3f70e15251e1ac84ce926b09a41378c3c924f0ffc257491b859a0b6248bc2fb1731239e5f0812f180d2346094812b15c1232e09680ab16c5230e55b80a7155917ce5778bbf014a2e2a2cdc59b0b25156e10784cb0be514ae096812b17cd060e253852a800b137c2ad8269049a001402541178306045a451c14b028a22860d2889983de079244bc22104c60932446c0e3031a045a443c371052921fe00b801d05aa0ada439c23f00660bb2437c55d08fd2136259858a8b4307b42d0450d8c761a7404387ec81871434061450f80b2143a424c49503da12ba41cc3f51071211611b8843872e0e8241ec47305e120e611a83a0906b12f42d242ab869e126c155450f818a143c16e482f87ee04040c9815c8ef300c40324733959a30341328c0e8e430a5c606471788d60bc238ac369010e193217ec47105f91c2e08083a68e071c0c59d8297166d1c0e14c829d179516c62d883888dcf172c23c46e1897e0b62354c33305291a9e1cb83a28cf70a441f3466b85220d4232cc2cf05b5171623485c48c9b0b3418782da8c1b0d8c1a545e985220faa295c52b02f1179e1a784870741156625983e88a7b15641f444d38a7a17b20dec1bd09a617522f2c4ef0bd9178e2c182d88bc303d409040fd8e4208d438b40fb81f603f422345df80c207dc02f45dd8256038c08145d988be12ea2ebcb8704de2e0a2e7c0ef0291171e2f385c88b87323c23d45c1872e0e922dfc299052e2c822dec44919be32022ddcb2901522c422dcc1cf044d16de01980948b63130c1bf45af80f201f458945ad87fa01822d4c3e90b4704dc65345a1834a329a2cdcc87097116661ca83a28b230b3418482da8b1f0f8c2ce409986da12ba049c0990026024a2c6c4e70b6916261fd84ae8b0b113c124c1f707fa12ba120c241002e09222c1c4bf06fd16061bb857f86b20e222bcc3ef0a9515d62b9859f0742109416c456f847a0ae22b5c34f09660faa2b4ccb308f1159e02880550a820b3c2c4857505b5159622b84788ac707bc257454186b615022aec55104211566259834e8aab067420c45538896123429f454b80aa014c2a245498b9a16d22a3ccdf08f115161cb83ea8a830b3c1aa410980260422298c22904fa0952297c03100bd08260ee82088a5b00cc087424f849e046c026452b88a2043a294c03100c1149e1b884ae8a4b11cc179422f845e08b42234521843212ba28ec4ef0b120d42271c019011d0f76139804b09c60f74162451b805a017a28bc221049904f6011806b027914561e1825c82df104c25740d181a212ba0b6c16f02da12ba069c0d300bd144e00e82448a23113c25740a385fe028a0bac22904b905c60ba84ab02e10176017816d019a017209ec05b0a5204f2285c0cd019e12ba284c02f00bd141e25e837e83930a1412d41c1838210e40e444cf8916133a008c2b50021060e02081828087062c0214503809e150226ac48b09a913fe0198caa89e7122c66844f18916331a026c03b0099012e01d804a87d712341f543e9891a0fa21f3c48d07cd0d462478350874b112c1d24115807e045209ec053027902e602880b8849f0104127405b809e016a126c0410499094e020825284a301041284117807e045a051c03d0145027e01e809e814300f405042df889a0b7a16ec44d05b90b6e22682da88f7112423d44b9891612e20f0c49103c10d56247835486a7123c1a941e38922078a23fc44908fd0b6622682d88977122c25d43a788960e9a1d0c44b07410e8e22583a289df173c2c244ed8b9e16b2275c5cf0afd13a62e7850289cf173c2d0437d8bbe0df2270c5df0a55135e2e385148367175c0d944cb8aaa154a264c5550a5d131e2aa8510898b155428344c38b361662260c59b0b1912fe2cd8578897b166c2b544b58b36) (ReplayFast.packedGroup 6 0x29bc484483b8e6222ec38d4831876e1ce20dec457037a1592008c90b00211cd638d82c30e691c3641d884a8e0b07f4418465b8e1a21e4382452b8cb62b142958bde8357301c0d5488f8652223a5fac7bf027220a24a2c945027222b2268c1fd09a1171e4be8bf50b8e315e3b184030ec92fd666b876c8cb7196c685470d83fe080438649db992a1f6a445c36313b5212e44582011095276e161838a91db012425748cd829605ca45ecc1517ea04ac576401198ae314c60a8c4b15da317c0c683b7002122ee1f88cb28cb704bc0948acc8ca7194c32d48b386e20b5400f808b05dd22be4ed88ed117520ce0fe81ff10650c7645788b5117a0c7446648af915e0c8c18f88b293b723ec48a831d127923b6191831f11d9193e0fd864e937726ec4ed4d0b980a14ac56c4d09806a025241dc1ff03fa20ea682c36f0a21340e03f8081088d24e639a81131271248e22c8922952b11ec27d8a94939707f426a48e186de12ba45cc9cb1295196e32d88bc8ca7194c1868653064e1952329c8b90636194a462cd051a060c9418788e28cb72314187865a8eef1f843b8c3170ffd199e3f283171005189e191832f0ccd18963128771065e189a312c317063618923b7c76f06460c343b8476f8eee0c5c3b748d991c2236418b89008cfb19f419288fa9a0b240c336831911b5340e332830b0ce534061cb88388a8f32842a3880a99f70d744074cf783b2070267ac39707cd33ce04d8bbc8a8f0d742a3453f808e2b2a1a9c3530a7d3346668815c99e30d741b387e899db08d43854a7b859e29ea647c3ef0202323a531c39707de298a674c3ef191d1386270854e8f230fdc1f7879099cf27bc4bf4a0394063352353c6a708fd32de650831f06c232da647c4790d4f323c3534cb78896151a232c9ef08c915ae246856a979707c45e58cb703cd339638586fc99c70f444044ce1896a16922b5c2910ad52ec60528bb08b37166c1c4411986ee046266bc4030ed533561cb83e899a313242d34559869e0e5c2ac4ccb82260eea426c84d07cd284604d80b08f170fc43c549e5889628424edcccb11aa0c5432f48df93b6237c1878662868f0d1c4f2435399760d4a665c3110656199a030c06100620352182c2d106ea0c12663c401197d33061198cb0997b0d8c4e3490786ce241a659c2cf052232ae18e823305860b64153849b0aed29661f883f90ea5018603080d48487005400e8242920f0d8c1ae8906921b107c2f1478787e20fe43c348dd86ee1d9a45dc90d06522372457c8af1175083e0c9820e93471f8c40b831d0fe522be19488ae835306a4653490b9216268c603866d1306240a485c90b14b232aa485c8ff12160c5c46b4cab91d60c2c48e4ca986261f5a650c48f091a202a64fc45d08b61e7264dc3430529325e64b8631062a1f5a64bc32b062218d264acc93101e0dd44014c9386f20ddc3fb4c89991218e418d87f899130cb41898634990311244d94c7f83520792603c32d06260ca433041ab83560c6c19788de8357198c18b866e835306a40d5801e943f287c1784933891e1234499479387e20fe43c94be786260ca447245a98732100c2d44be187e20fe43c84a79852229e22adc3fb0a2112ee2ad84ba868f13ec4e385c9190e0d1c25c4a0785a2281a5e5c1f103c92efe1bc8cce97330fd41bf4b8d87fa158a5c5c1ff06012cee1bd837712392cde1b1835d10092c1e224848d07e2341a54bc81306b22022497c36306ba24ba464c36306ba232254ac45908b6248a548c4490a8d2a362618388945f00d412249e593ca28ba36bc36b06c61b5a368c3630da11ac61b1836b0d611a061b586808da30dac36846d986c60dac36c4a8986c60dac34d4a8586d61a72540c03700660a4a53fc403145e33842ec40ef81de05122aac3fd0aa91346268847a94fb06940f545c387de170c4214a7b85a2240a53cca2f19c212e2539c3f706f9211611b88450dc31b842d24a6f859a2462077c39d01dd29ae1fa82390bc529962268c948973100c22f84b88aeb08e42ba4a6382023242530c0870c8529761bc84b88a9315241f34a5b872a116464849d58732100c4ea4a59861a0c8c46f45e3889a178a52ac44f109102b62bd84c5015920d6416840310490e9667a875685530aa441a83a49483246c3ff4a3f88b211ea51bc401083115ae11c83f1089a0dfc1a5856b097a139c154815508c928d61a784b3145f0e6420183e6945b0e5c24685e6945701641544a2984722602513c1ed034a07923c5c3f507f21e2a512c3f91369288e17683d70485288618687f8938b15d44e24a1f887226722c1c58305bd286e1bc85b094331bec38086fd08061762508c48d072e0fbc506cca5074527064e086048ac712542b14a0786f60d42267c46106f6133a2b4c5690711280e2da84e710852806224844b103d27fe00d8017012915161f7854493ef07644f549f188c607fc25d49ef897e16924e5c9cb0bd92386186832311c1271e24589c693cb115c4c985b493c3172c23f45d78bae2aba4eec09b1979276e18587f893b315d42e5447d810e11f24ebc017021d275612583b893a713bc2da83ea81df03bc17649d188b6200a4e7cb81171a12dc5c549cb8b9a13ea4e4c449089a1fca4e3c37d0b9613ea4e2c5cb0ac9270e22b8c909383112c2b549bb863a0c243eb49b78626199a2b5c48d07de)))) (q (q (ReplayFast.packedGroup 6 0x10bc0414ad794fe02944d649a5889e269253fc44f03b22662530c307094a0e4c4cf43dd80e60f724cfca61133d29a60ce88c694c3113c2298a6106120c4c3f94a61889e29fc186881682f31784669817892cf090453448c7889e07644b34183803a005c0c14647801a0932066c0cd0c8d226e53086a48e0b07fc382486d913621b40fd88c686070b441814ac381361e62560c3630fb50b6e166830d05b521361b78be08adf0db4199856e86a30a441f8884d06a12a7e0aa815116c52a760528b8095372a745608a9b029e2a7a560c15102aa2b0a54eca9d1582055c56b41ad803a006c0d64be787fa14425f2c48d07e20dac1be4be1892612ba5aac2390eed2d2611c87f2968b09a453a499f889e114c4cf87e6947301cc0388a38933f267c3fc4b3f8dee2044080874c94ff114c3f5411b8236088a53dc0b50fb129ce1ca85e6945b113c4004a25889e1f8a4e2c3ef1459061622e818488cf119c66549b588a607dc29349b3820225424d1cac904d62fda289c0150a25265607f8c908a6709bc617452984660d9c1fa89c4832b114428583ff0a51040e038817d01ca009c0a7812f032a14cc08141a9803a00540f881a892970ddc4a5497588b60dd41c3496d895212b40bb42d586e20b52467c4570b85222601a829483c308040d181e08cd70b443354847919e2224100884680070af400141bb88ce044c0dd492f8202207a491c7a302021cfa04fc027009501f603e809e81f703ec0a44919848a006c047490984f6345a46ec0230095078e0d181e291b303d408f43c18782334c176414187fa05022bfc3750afd234e1b682c7132917962f28cc2919713142bd42d585aa0a522f7c4a10bdd22be224836b138d210e1cb84870966210c1d148ab88920dac4d9455988961562453c3fd1091045e0bf8116801700ec00540f981f2048a44bc2bb112d088e15a8223049915862b9856089a711842698300914b0d8c1be489d858215521a4c0b5069122561b88cb48ad30d8418f8568911f2b341db8ae68377068c0fd81ba91030fbc2cf85b30b32210e3c280ff026e05ca41ac96d05d91ec61e58120800b0abc002478787de33d23c2c3ef19a91e0e24985888eef0fbc421454d8916153229bc03d0a6d1da609588ca8c8b09bc014804a8abb112c539450786ba0d2a268c035195e024218ec341149d07961258c4a83230d9c66041858aba11ea09ecb8915da02945de40e783fa1eba067c443086a0712066c1fd0c89004606781f700220dc453d4011879a035c0ec80cf03ee0fec228897501ae076406781f7029a03341fd80bf06de004409e81071232057c6698191068a103c073831d115e268c447845709a104f60fb83fb0a0d00461b7834501ae0d5c0ec80cf03ee03341fd8011027a05dc2f081e5030a268c3c241e5868a22bc44a4185868a07644e4818511b20fc44e3418598a62d5414e8c42827b033c0f280d706de0d140ec814d019a02fc0af8cd3081e242c073cc2718a630545aa8aed18be061407383e50279079600880cf03ee0fec176844303c9004606780d7019a0fec1d781d903ee05e41b782c9081617841b7834502ea00423b2c76911a51c3e605812b15c5141e1a384f3873a141a1d2c11512450d1e0a58178819f0f3422883fb01ae1c3c067876117c21d9441640cf819e199c22883fb01ae033c3878761068e0e94279476d85221bd21d2c4fb0baa132c1d244f389e61dae27d854783fa15721a3c54707f211243e687c7068e1dda1d2ca6f07491c3e067870f105a2f9c40c470f9796035c48481ab019d0e9624f870e819f0f3422883fb019e1d841d287930a9a1dac4164277808e09da3b5c44919f626ca1d2c0d7019e11441fd8761074a2f843b2c7d10f7e07f4406882510520a4453f43a581ae033c22883fb0ec20e942b285d50996172464387650f0e11241fc89b506ba1ed23b2c44907f226d41ae87c6874b115c2248547074a13ce22487650ebe13cc3b1454788921dac3b3876d09e70fc41a343a583fa13cc52c83a50a8d1d8624a81f111c11c4637882330ddd171e1b387b0819f033c4168bcb0f261534224892f13651536248848d1155033e1e68bcb01ae033c3e887bf03fa23742a68c87104a20a441a85d8819f2f2c06b80cf0f0611244648a24819f1d8406785c68e1f112438987110e1e0fcc1a347838aca175426585c9190e1e0c3c3c1fd11011e0e2248b3f0f0e229c44e834711491d8622485c70ec207f4279878306ee0d7460349098fa2205c3df81fd12121534643830110012cfe22483f91979288e0fe820e8a0f0fec51142a785860d8465582a70846141a492c925184a2d240aa8bea924b24940a781571689249659f815117c91d8662b8760826b064c09a4919829605da41dc19d04391e1640b8785107522565768c15185604b4380410980320422448c91905222492447c88f11220c8c44a488f863e223a511c015003a288a62ec19d02f520ee392883b0e75315e62b875f06ee22e2603c78713692fd65fa875494f70fec22888ec94330dc464d4945887a12ba496cb3b12320de4496478595da30ac0968c148f071e14201878291bb07f448448ad928a1e52440c20f14311da645681fb1101033e46e8768819b0fec0678451019a23b2537c1fd042124263aa820f0dfd22ee22488d907e6271a43ccc3918ba12dc62f484b94f6) (ReplayFast.packedGroup 6 0xbf441183951072169425a864907260b043ff831718f519261fd881d08fa1f8417e8823072a20e424385d1060e333223ec64910560f64414864b090e17442b2830708f9192e1e9882307ae20741ca847d066628a43f8464987b220a423e87ff08b60ccc3f8830705fa208c1eb881d072a11e42e5859f145111f61ec8829058e0e4c1b6836f0c921fc4350880b10560bf4411845908f919261ec82c70726202c1b786a106da1fc4414845708fb11f431f46459056115c3b884788b7f12541fe81ef0b7e1fc404cc453013116fe41585650b9615cc1b385bf1481151e2a38c848c4f011c37e45bf846608e42df87e08bbb159441545bf87ae20722ddca59152116be1ec87e10b5e0f5440e45af8ffe0f44411824b072a08d441c85a5096a1bf431f859b863209da0a2c14518e515660f9883a82bb01641b58c8d02b914de19f82c70681149e29383170c4d149e293831b064e2352293c65f061a198228cc9bb11be235c334831911fd0af61758cac82ab0af40aa8b32837f044c04d81be812b00d41758caf012913964c281c689bb0e54514442f88ba10862248d06880b12440d1842687c3151c2b243cb865a15921e4c1fd06010f0e085810f07fa1e9a1d0c3c502490e0657e829915f50c763818bc8857b015c0aa8b9b02ae2eb2117c22f04a90ace11c87d481fb03f415982330e310ace11c80fc855b1a7c3f780870c790a160fd8201116d094e1a58421074109461178258841320cc42041eb86ee166a0f0c92d1279077618f8a90839333441d141c587de15620dec421192106d622d87f68367006c00b808e835f1fa404386988313260c0c48327065a23fa0c5c4ab043906264c1891d13060c84481416197762e1c0528aea829f053c33c866d061219ca09ec13d02c22d6c0558ab882c302a40538aae829f053c5108668829f0c7c4db4145830e09bc581413b87fe0bb208fc2010346026c18d81bc81ef04e40f040f5861a0332074c34305dd0336166823906ce0b62051c1f1092a114c29340a1888610d40e1409d856206ca034c0cd02c207fc100864a807f0f0c12d400d84520712004c14b11320512000ca9900120004593800d164609cc13780a1165100260008b27055a00045938069007e002458b8a9916222c4c2d78b1f00a2062c0da809d0a6e04b407482b3163501a60398a98807f2a641d9800d164600045938069007e095c11485bf164901a60048b1703162c7a01fc3b3001a2c8c051803f02ea2c8201fc5bb00022c9c0048b17007e191426c80690365028e0068285164500360068b108087098428b400d80022c9c1578009162e2a645898b2b163e01cc17f804280032a6458f8b11000203a42068b2c8003002458b8001025a0032000c009162e0004038800c814314c4590406980a22c4a022c28104b500260048b2d162201a454c4009827603b407a8b1901ee002458981eb163e07742078b19162a2c6c0b8814f0dbd00265888045035e2a6400480e9008e2cb40e480ed19a616bc59587b107662c8c05182ff057614042af8250808b047c0768009153203a40e48b2c801b105c58d40099532002466985e1024a2c540e48b19035e04bc596805303122c6c5888417164e0ab403985af0a6d002658883c5165a0f2459182bd153200340048b2a801b047c0768b15163a00341e881d0801b2a6458e812f04362c6a004cb2305fe2cb41d981af014214042af820904a60114004800d0a6e063c58f41c9962a04bc18e40e98b760f2c01d8b1116262cac58f8069162e0e040c784b700a203a402183e105fe101459183b303910f2e15f8b2a80d300f4034838180e201cc1c08b1a84130bfc1284069963e063c59584b7057e2c4c028806901d227a41f08405076604942f081af04122c621c0c417164d0c762078b1a855b0ab459242b3881e2cb20e2c27f12e1061e0c38aff04d231c20c3c26104ca2c220c1c847115207ec43e4179908e07fc0fe883682c30334327865c819b0334324415f8e1a1d920aac15f02aa053c59a415f965e05445ce40838c461a1c043874680b716fc5c8404d809a2e5414e8b26809b0a9414b8b248033067400c88c6804f1ec41e5801d04b90066227819d03b2009c0b080830032114c0ce805b14fe287402689ac81c70cfc527404d882e029452680730099027e5a28a82809b00ec52982b1013e1364026409f80a606cc0c38a4280b7031c04b404d88a2114c04f864504be09045234027833a26240718027033a053428180bf089e114c0ec809302be29fa013c18300e6038c1fe84a70106009c2278453033a05340ec8989038a016c2728cfd09ba01340958a09081e05e41e48a5707660f4c52482b3144a094418d831c838b113c0ec8453017e024c56b4183889e06740ec842e82bf03044e640e3810611442278453029a097c20b840f07b60ecc0718a8b02be284c1e48a7104ca259a0afc12b111a14641c085dc81c7113c12f8453033a09cc0ec831c8107038c041815f03061144229816901c606740e28989889e07644c441c5889e06740e2829d03b2291a0e2c44f03b2292a04bc02d012d05a601b82468107067404140e3833a05a4041c44f13ed0066227819d03b229a4228898f13d6009c04189ad003210a42188453029a024c05f80c7038a290c4c4811f00d6016c50484e5025606d467c80e2885f105c52640838862)) (q (ReplayFast.packedGroup 6 0x11643fe4435886a110c21d844108a21392421c3f101891b4e1b1836b0da505de28481768eb3125446b44cf83fa133a382c3f1052228d235ec3f51149187e18b832f0c3d00be0b9802f02ed1ab600c819e8bb722241774327864e18cc18d87e6864f0c3419386348a530de4294415d87f205721f0c48b0bb50e1e1b586ac86030dac1ae86bc83c71f8c1808799070e23fc2b285cb080e0f843d7820114f6078a1f0c6ab0c2e047c35d43878f320c044c188f10d86117465083f506d61082180c3e10e0a238c36f85650b92321c1c383010f5d0e1e42a88530aca172464385cb08ae3284428896706ee252c2ae8387080222743ac43018fb60c043eb483f87de210a382c0dd07c1194609b814087c31e643d786df07c2194408f88b087c323fc1f046df93061f92142c377128d07ee0fd883f03f60a1444141fb8dbe07ec38288589313112c2f349838e2e231a4bac13913a52256229889486ab15a45e540c381860d523c2c1390f09259e429835910a125761fa87dc92af167421f8784929f04e42a246bf86d60d8c35f493782021f72493c927126e0a6414b8b4c926f30fc1528b50831b06344ab8297054a2a92493cb5318a20a74620491b8462202a47fc7e30c620c6c3eb48ef86b225d2471cca90fb51a9e35380c4835b06b411748df8b56119a46ec43505e5235e1248bca90df21bc5e848d5810e18c2437c48517711b8607f89e4842307ec108441f86ce08e4437841d083e1b844c046e7898e1b9a3a9c3270ea5231e17e83da8fc30a443f048c58522331c3f04753898e2782332c8db047223ba066ca2913de03321c0c6650ea506361c08aa280070634001467b87e219ea202c2cd080922de094895c915f2b4c564812915bd00161e3800491532dcc556812b16c5226e19c8cc891330c3c48d489797622dfa449cab502522aca446c12b174521f654d892501520552283c48f0a0d1c0e3818bc690df0fd465b484787ea29ca420c3f5084120de1758d08905711b41134829858e1062411c36d072520760978ad4902b1c0c5e2470988b21174384480b86e20ae23ffc369010e0b6a3f8c4531a060b9407847e18eee16362c687868f6332543d8880480df01bc5a98075168d01be036806f1851062602780551679053e0c4814e8e071c0c17f82f918c91c0e63382fb18d50c76381831d16720a945e7402f805e043a340c3630d011f3e54e8ae28f7b0be403e411784d2045a001c06b00051ec640c837b0ff107b60f68ca68f231c043c6c1010ead1ae61b583670d711dc654f80008ecb014c0be8cfe8ccb06ac47583150cc907261fb8193020207223a9c1ab0ce6238c195891c8e330bdc17c8bc28ac31e443c683f3127d09d61858cb10ac209d2386c1f70d451bf622589c48dbf1c14449455187ea1542350c12d01f919ae44d87f48cd30fc44574661835e18da327c6410d46021c3f94649990e1762322c14b02e10c0610083008c7f24b449b44c787ea131a216c46114b909461ae866a82c710b41284043855e010a086c1630219189e03588dc828306740a045dd85ee225a1d2c477074916fe1fe85be854f113415345c583e231fa2b5c35b0ad50aa61fa82a8874b115c1d245bf83e631722d7c5271189160e1f78a02896f07b465c422d845208b4149418788922032078c03301e1008625b8020828b05140c3826b04ce098c57e4145828a160c138826d1601160e636827315f105160a28c6e849f093c624457f86da0cd41c94251886a110c21d82508aa311241a58a9109ce107441c43cb94de15441e540c5818a20542d788290ffe0c4c22d84790ba6130c2bf880a87870f0c0bd457593b211fa2b8cce118f915a61fe89b486a707ec1a9446988d2092c1ca81130779151e204852489a7026c2694133822604ca294c45b0ad1134e10081a309a5003e190800e86a7068c2e240b586be02d41a944c786ce15d223ec449138d0a861ca846684f311444934191863633ca062c0c503221c5c4144191832203142ee8393081a0bd20c8c0c505fa208c23e87e1060e18fc0c887f1066a1ffc414824b01b632142e8848905421bf40ec804704f20b7e14b8ae8854306443f88335105218fc06287ff05fa208c23e87e10496116c1838627129d064631f8307018a0bf4411847d0fc208cc3ff8191049615dc24482770df9031631f89a108fa1f842df8645018a1fc405186a106d60a843278828854326842df8645018a1fc4051847d0c921f82062c82b08fa1f8419280c5105214a42a380111039031623e87e1064a0d9c119844d134216fc4158645089e1d84350808705be160c2b8857b0ffe32ec26380c50542281c405464587f6191440e882908fa1f841e8880b10460d7432e45bf8b7e1ef232fc3fd09f916fe2df80db0f9d193e1ea83d1103a197441145bf8b7e193a32ec44b072a0fd465288388c9f208c3278829104626841ea847d0fc22074225839507ea20e4243834f06ba202a327c82b08fa1f8423b832f0aca151c2e580110b3e2074325c3951071192619785468b7f11f42df83d1105116fe41581fd0fc20cbc43745478d4220ac22b89a106d616ec41580db0f9e16fc3de87ff0a8e18fa2eec47d0fc20db43f8880b064608cc4bf84bf0ba6333441182fd0bb9191623e87e107f60ff440e8753046a192432285cb0b3e3392324c47d0fc20fec40e82350952) (q (ReplayFast.packedGroup 6 0xef419583110ce50ef633c831912390e1e1c38aeb04ce2b9a1c3c26b12b50d4e17f8c4e865b0a44398430d861a310a057c047015d0c4e49a826115c90c365768265189509d61198274860b08cc125827484a70c04129835d06d61b3c36289d50d950b5635b838706d61abc4ea86b285970d7431b413386d604ca15fc36b06ba1a22129c35d0369084623d85cb0b9a167c12941e3892210ba0ebc30d0dcd06fe1cc840308cd061625684ab106904ce1ae8698823f0d8c3634019818a006408f862a8033006408f831b0f39047e08f83270031047e099811f08ba112423d85cd0c6e2964283413380320cbc23b88ff11a604ca08fc11f030a1174224847b037e172a0d1c3170c69064630c83170c2d061600c832f0636047c23b818507ae23fa0c2c48d0ff60fbc34b887b0fed04ce6448018823f006423b81d3023e117423d85cb0b0e18d431b825105220be45dc411f80320c9c00c832f023e07dc183845302660ffc644884d06aa06440fd8184832308f42b786a9011a110416a8107027504ce00c832f08ee32241aa88d303c5047e23b8019023e0644329847703a604cc22985e5049201a45224191803211dc1aa86528267195c1898654823f006423b865300320cb418d8477023e22fc1b881f711a61e0a08fc13311ae0064197831b08ba11dc0f1811f00320cb418d88be8267006423b8653092a0064196831b08a6092445f411f918211ec2e5848d08920e5c2e184270462047a00cc0c5026600643cb847f0baa132c374849f0e7d04ce00c813308fe172c2248be50d1904ce1f88477003204cc0eb846904220afc4a34133803204cc3d1847f0b96131c3cd413388ee075c00c83fd08fe174c26181f711de17943d087ab0b021e7a08fc2cb0d51006608f801908ba11e42e58449060a06440d181bf08ba11e42e583530ba2148c2248be50d0e1a4c0c9804702660f3434f4353891a1b7433f83f3085e0d7c37a41a38dda1f04317804708ba11e42e9850514221f120c8c0df08ba11e42e5847703ae11240d18191037f2f9430a419188ba11e42e5844917ca11dc1a081910d2d068e1fd845108ba11e42e485390b9611241b6856317ca107a08fc4770032075c08f845107f61d8423483d7079a117423c85c90a72174425085230b96101c0d181bf06a6064c4b5889d0f5e1eec023813286a70ef4314876306a61dea1dec399022606ec1de875b04961d720dfc11f003211441fd876108ee075c23483cd0346117423c85cb080e1b744b586ea8347117423c85c90a72172c20386ed0c5e1eb43d987cd034606fa234c4510222092208fc45d08f2172c2038019023e2f2c234889d1796117423c85cb080e11dc1eb87b306861a3a2bec3d7068511a624683f111923202182c3d7003108460fb80f586e203d208fc4770032047c1ab848d07e216f20eec1130f99047e0fb80f587ae1e0a00cc45d089211e42e580191162006422e84790b9215f43fd863b100e0c1406c8810803303d400c811f07de123434a8c80823f117423c85cb0b3e25441f7848d08a6037c1b6811f171a2634640835f04220774109c61d0202188a0eec45d08f2175426581dd042508463a48c8f0de5077622e84790ba6141404d80b1025e1bd208fc45d08f212341f785d50996172429c841f19020d7c10887b4803303d422e84790b9214e42e58407023e1ac40ee8019179611a200cc4790ba211dc0eb81f707fa23c429b81110492006451b883e83bb117423c85cb0d620fbc2468477067e1a3c31c81dd0c651ac626387e68d1f11dc0eb8190823f117423c85cb01ea172429c840708ee075c08f833317961a3c234c89d06a61d0464786ea866707dc1fe88ee823f03d422e84790b96175426585c90a72101c08f8bcb0d1e22741a98741093e1baa08fc3ef091a320422e847908ee075c2f28333023e0d8c31c43338b92321c3fc8803192613c208fc09b135e15a207ac7cb08ba11e42e580f50f8a15cc08f86910c5e1ffc3e1411f88ba11e42e5859f11c6114c358836d171a117423c87c50ba2128419987c10dda18bc3d68469023e1f3417e87d28d6303d435883ef128f123464040f588ba11e42e5859f01ea238a478c9a514a20922471c7cb12a21d0e37681010e8503d622e847703ae238c3e583fd03ee11e42e5857311de1f1407a87c291df044404c48e38f96117424683ef1192108246bc1a30f5922c65f2869c866711dc0e983330c5d1a3e5e587b28bcb124c2b4441f8d2e1a4430a83530d1d0c7e18f841e837b106c0de42e9862623ba0c4c0510311032e06582e9012514f6246853c84a7112c1294497891617920f5c35903d507761b081dc854f08cc15341c5891a07120dec49703790d461ae8350913b188c4b5862c91130ff404c46b786d61ada441c54d190121ee1af842e8d9b0dac1ae86cc8dab0dac36a43338666064243ac3670fdd02d6168837b016921a65d980a915c50d5624a83548307117422c887a82f305e40c147b3818a1f143d9874912d61e72389c491091a1c4a428c45910a1218620180c490bb21d418f886090b30fec2288cb4857f0d8c1b3885c843b075410e4021857e008236ac3630da91a561b3836b0d29215631d831b0ff5214e0d1897490a3116c22e886882ef05dc0b947838f0600423b9c3f907e21dca272c35d0fb1108e32d870085b3108c16c444388b6) (ReplayFast.packedGroup 6 0x6740a0883f026e100c2a28d0105221f641e9880881c3041400f811f029203142b480e1100d052600f869d0cd2031208fc01f0fda047c40885290ff5047e06e801f0fda0d9c27d85cb0ae6143416d87fa820b007c0a481050c7e1c043c6811f10320d8c0c2c1bd0ca6108208fc0dd023d04ee4a880c4823f007c0a481050e021e340de87570c7e1124352836b194a1664676882707a61f92082c149020a04ec1fb84fb0b96122c224817d023d04ee06e813a82fb13ec2e5859f1366031209dc149020a13ec2e5848b0275041627d85cd091611241fa81050c1a1d32082c0dd0209052600f8821003e05243c580dd065220420a4c01f0e9e115c24583f9150a108209dc1330ab904161fa8104823f229437b4105857e11f2081c1f5043903961b383230466040a00fc3cd003e20f40b1401f85d2007a036c24b16ad007e0b1883d003e0f5c33383d7003e210c35d847c803f0f5c1d284790ba6130c08f801f0db201b44d0842107e20a8c1c5893a80db0e9423c85d30986041436c85d109122c1c4a088f918fa24ea00fc11f07ae007c0b1847700da039442182310a9a0e9423c85d1091222ac36182770d0901b608f806d06da11445c68793074a11e42e884a107ae268409d842081cb0764072411f82920e9423c85d109420f5c421847d0d921b54369836b13aa047a0a4c06d0292007c1eb845106da2e34421847d074a11e42e884a106d60e940be80c50d2e1a7c20189d509aa07f4355417d85aa1ad20a4c3d7074a11e42e884a114b211f409dc2530d99041648f888b11c9040e22481030b9611e420d890c820715cc16c406d8d2a210c6508443084100e6473820f158d007e1eb8163107a11dc0088039033a007a01cc477002201b400f83cd0071007e00f81ab079a007c0b1806d060e289c312819100b20fe41b5854d06da114422483fb00922584072823107260b04155406d88ee16bc00fc01f033a007c0b1802b003e0fec0b1845100da289c08183570309040e52c888280db0fec22882151342012425783570b76115c30d402b881e149200fc3cd08ee007c265801f02c600ac41e803980720ffc036403987fe07cc0bd84510a7210ec01c402b82c620f401583fb00d9039621a85bc80db0b2430c402b87f6007c1b68451109229641d2854d0266108200fc01f02c611dc41e8010803f058c00f83ff03e605cc450802a807314bc09d401f82c6289c00f402b89e6052a00fc477003e0d1427981490416018c049839f124a020c0008b6f16f62dfc01580e502fa01b40cc853509ae041200fc4770d960fec293816305da0e74513801f03e6233200fc52702c60bb41ce8a270292024c00f801300ca040a00fc52701260bb41cd839d00c600e400f452788ee149c365c1f50475149e1fd85270ef2134412181630206289c0a44103841611dc1a0892501062dfc5588b6f02062dea35dc36b03230644197831b0d75149e0f9852f02f5132e0fa80f486530d8c23e416382c6035c00c42e988ee1b1211dc3fb08a2213436241638476058c1eb852684f311dc13c423b82c61a5406283f1047507ee64f842082c70f5c0fd801908ee058c0a0819d11b209e60ea852a82c7058c37b86ef05861bd417486f283f7058c13c8a59079a07ec22c8a89040108ee224847f0476172a13cc44902c6296423f85cb151208ee650837c84033284210416387ae0db400c816303e6012413c416382c6006423b83fb08a20db40ea8185822214820b1c3cd04760db423b81d50222162426581850b7a048c66c8163040108ee11d877908ee075412c8125040314ac37786dd0df619fc379805904962d3a0fdc7df0652204a0bcc20103f6092c0bc46c999421afc64042d985b20df2363c36b14551b161eb80108c371e4c64042778d92186c36d824b04ed1ace1fa86b28d6f0c545df46b387f21b8a358c70f17d91abe20a89248d5310340a244e18d060164372420f91ce2b440948adc82b30564270820e8a77255c4a841bb86fa14ec0dd445d88ba3202154c2910551117622e84208d1f04042ea4689872e220446f46798472211a339c3f310a5199648189110496236a30bc6170cc9195e3b88b608c7f0fd431f465588b611644904653883a17521ddc3950775117622c845d10b918fe1fc878e8c53112c539461f91ee0a44474461d86ce29aa18ec04d031a029418e415582aa029454d46198816106230ac3910c290826489891108062452100c86d0412080441988848c2f08d4119890e8c2b21a461c45d5889628320f0c92d03c218fc1ba89288b7b0fec176458d8f9e2eca282c3af07b5109e2828426885f10bc2c6827104e630b22c6cadf04da2b6a217c42f15c10cb6196873a80b70aec1588b00809b013402d8b8e8b032aa40948aaa8adf0dc4120456399b60812265c3fb073a0bb21c3c3870995131e2638acc877b02945db4381877a0e02189c61f06250ef60d583bc8a730db427e4533982a02a45d2430d92ca0c32291cad104c62b3a282c50515a609c460e450584e609b456744cb9896257c57644c7981e09a460944ab89562344565812d17d512ae604881d17c5127e5658bfb04d22fe2234cbfd186604bc5864441888204b444b444196ee02945d5442f8a6630c2213cad5183e09bc611441f95aa307c1328c20880f16344a843138c420c64396424f849e0c4c4a68aea877b))))) (q (q (q (ReplayFast.packedGroup 6 0xb0616a8c0d159a14cc29882d5181a2b342998ba5182e0b0460784c705fe0a2c3eb43538cbe042a16ac2a516850b4e1588c1684bb0ebc29540bd851602f2111c2991821084614183be82b307f40ac418d98c20d4c5e0416988920f5c1e68231009b1dcc66f400d984630c40968b0880030e4c1b7804d04f214240c681690422088c000800d17260a945cb422387260dbc4118092801b013423b800d104616ba108c39306de013413c800d104604320c6c393001a0dbc026827910460434006818c82d3208c1c9836f001a041a026c00d07260dbc411816904220134083c69311aa1f52026c00d02d2041c411839309520dbc256804c84230634086c3af048101361ea840f0482263c08581770b820434026418d807e1aa2083c10702d203fc1c98357104620343f98211059e0b54062410782d200341c9836f095a12a4411881f0d4620343f987e3059e08cc108850f0eaa041c37f840f075e0f34090842f02ee109c096867503190846411839306de193a0b4c1690422207c411800d02d2084430b8401101a1f840624211801a0f444c1840a815702ac255420f8a7220520b4c3d5104613cc1e68121001a0e4c1b784ad0952103c3f181690a5e32640bd82d30dfe1a8c3aa84ab041e0164133826b154d05a61c984a9001a1f8c176839b12e20512006c82307260dbc0b4809304f212b4254800d081e05dc1ec83d30bc2036c0ec813d042100361c9882306de05a40068063012609e41ec80b78c9e0132006c39306de14bc411809302d209e412f84ad09520e0c20783d702f60f64006864f070e2da45b18b6d16de2dc45548b6b057601c417b80b7044505a641183d706460f4c0b4825d051d106e12f825a86a30b441a8415582aa106c32b449f802a138a23ac09310f219ac5c443878dfe24bc3aa41e385a20dec0f1434781fe0382199c1a503d10b8e22587dc85a7127c4d1827304ce2b1a149c3190a7d08c623d84fb0461094e45c87e48463116447a42118a561882073c0e70f81070e5f98aeb1826312462d812b106106460f98176823b23cc47d840311ed03c63a187ca8117158c23a808a811b00dc018834681170e7c045808d01c200dc19183d304890236046847703b20ccc0458231166e0fd4108408b811a07dc1fe808b06e2114c4a28292811b0e7c3c5808b011a031424680f106ba1072078c21103223202046c39f0f16022c23b83d3011a08c41d384870ba2094c23f408d90160c1c353408b81920474172845308ee0e7c04581d902220234175823106e20f4c0b7824504520e1c4ae821101b22b02045c08b08a603c208ec56306e20e7c23b82e3052a10f408e80e10ad2042a08ec371052a0b4c04681d90386047445942e388ee0b8c06c83d3143103c6070804901e1158e08180188887110c377454995d22bbc1a68abe8a8b24c443881130e61000e6058ae3186e2d2c0018c3a885b115c21043619796173a0fdc35d03f50c26184837906c210b454685f0835b06b412a453589ee155c17f82bb0c8e25ca055c53501561514094820f05f62ad22a2cac705f62aca055c8e7025e04b448b40a981561da40548b588a6b14d417d8b9d111a2ada29cc7190e0505660c981588a6b083c5f445298226026c5ac452788de089a28ecabf17b609a45ec44e1969e2a841348b52808300ec0208ae6838710dc0e144d7981e0aec60b431381ba053a036c71b0e721cb4270831300d90576360877503260572182c2c306090e761ff839d020e0bb226ac1b310fd0d461ba8350899711bc3044489889a1f52232c44b0d79110e0808744886b164466286b6884b178c2128988883b1bd4080874a883700043b8815716f10e2e2458a1a845b06cc116435f866a33220e1c44503850b5623282d4865308d42b8864a83530b3418588448287050c0d440f1864603c20d5c1ab14e90c8e00e89d682070aac23b839f0206042c070431f87ee1a3a18bc47707b50ba60ea855885bb1664324859c85b7167c09d42ab87ea0aaa16cca8908410aae13c80ff0266061213cc2ab003e2a1400f82ab04f2210c23e883d104106661bd819885ab08e416e42bf87de0312157c059105d0aae13c82a3055e0d741fa81b50a4a1b34155847b08020e5c14d8548855f0a8c1fa80c5091a108417e8442854704cc15142ab8d9a06d42e142a387ea052623e814884f3038400c42118892084420e841b0bcd09de24885d484a723fc18b832f0c69087617785db12320a5208bc12d022d0856249889483f7123438241e3891e1472061c35f018500860c78020822f0abc08b41b7817e19820d5c26514d90386070883d035611dc0db8103833a040a0dbc1b7003e06ac5e589a70f162cdc0fd41b781ba06ae070883d01c2036c0d58681036e287c17a84090e261c2442041b7803e1be40d5c1ab033a050446c82788357038441e801f01b612dc54481ab0d661bac0f186e88357327c0d580c5089211ec53185cb17ca1a1a0d5c0e1003e036c0d585470da21e2c32a82008357007c06d80e10da20bf43c5818304010666168835083230c1c48d410592ee28ec09789fa81c30384082801f10421c040cc81ab10320c7c3fa819d028215a41aa8cef032106ae06e819981c21a941b5801f10420fd40a4c9a1029106462b181b682932744210411f847215d2070c10501c2031427d85cb0b66167c2e881f307fa) (ReplayFast.packedGroup 6 0x2de204806680971904018863d018a0e5c27d85cb0b3e0f4c41c8630806303141cb83ef0c82158c05d862f147e172c2d9804b0c8602dc2018030809703141cb83ef08b2324407f8073009609e411c85e50c6502ee3208459018a0e5c1f78563192228fc07f85cb0b6602ec321852508020fa409b85a10c5a1e140a086228177190451f85cb0b6603141cb83ef08b2324407f80b7080619441f440b78c82115c31183f709160b2c21040a184a2031204cc4170c89025e1ea86c4812b100c0df85ef13e101761f9847c804b0314201882c800700941ea81d90005005e09c81588007000c1d78017071e0dbc2848926804b005c1c783fb071a000420c800306de0db41eb83af07aa155410d809305ea11d401287e30c9e175a012c36d06ae199c45d876e802f036c00b805d081a0e4400183d7075e0f341ea80ff07f6114401280950ec2322c12b82f5012e105c1eb8ca1017e0c040b4409588a20fec00b80250092327420683d501a207e202ec3d50006142402e823a804b11440018017081a0e441eb83af079a0f54024824904b60094179847303a2006418687e2804b005c1e683d704b6000c2288b8d07220ebc1ea81d9061a15341e683d707aa1f5c3f18301022a210c210401780060fec1d783d508a2005c5f0805d03b2249a00bc3fb002e10641e6840a802f000c1d780bb002e16240b3819e802f081c10f82a503b5000e1ea80cf0ce2000c20b80ce8007028406780b7033e000c22880b701a20bd41fd83d7022212bc04c838d002e024c3278475027a273c33e866c80070bd41fd83d7079a12b40b581ef0726096c00f88250e1a000c67b83c1012a00943eb811d03190096270851d018225a2001c12502be070c01286b1186e09a400140d185ea1b1205bc40f019d02861eb80a1019e086406880dd07f6114408884af01320e3400b84d10c9e1f8c5c48b8704e62aba050c0cf043203441fd819d01ba0f3417683c10876028404c806302c6024c05b40d188a20fec1c788ec819f036c1eb80d3019e0bd400840cf87f6034c20c801f071e0f5c1e6845105ea076406880630a5e2e3417680cf024a057c29586150c4103461c881d90222327408d80d102a304942f08a7c823707e412d817119de14ac0e0872d0e7a196c10740d3803e0f34205883d03a60e84068c52b0dfd02fe05f871a818f0dac1fc834a817f32843ba86c1116a01640c9898702b902e61c780010831025e0ec830c8123022c13c4089904a1cb4125871a8103248c374407f8f22208203ec2130c7501ee226879a80f3021c3cd40778ab60902039c5c3018901ae089800480cf149400c404b88f6172c2d980c50b860064239848d0c461574025840105e5012e1cb83ef05360f9a018c9cb07d218b4016c137066500964478af080471bcc0808748802f0dbc13c400580ce3034011801704f6304c6088299168614bc5058229006201ac566825f000a2dd401280730096136c27a80bf17a601ec04482d70059019e00b802318220a5c1418c12802f01e4609802304aa005c0338c0d18222824505829d00ee2d0a03ccc110e42019e68b8022805b06541234023800a2dd45d280791822303c15a806b005a30343998023182d00b65d2807d1826303c0168b43159a30440358067031e3052033c28700cd00b60168ba480fb304414c829716863034016c52f017e2f4c0028b7500f2304401684f919d602e41a68c16805b00145ba8079181e01ac01640778b5a0b2402f85df11c100b64b98c16804725cc17f85010abe145a00dc2c906da0902002cba5005a303c5048a0b000a006c03f8081018e08446094005804630340488c15000a09c45664005982e2f4c0488c15000a0e0c03582f90f7a14041e383df09be0cc416b8acd00ee01ac3138097168500b603b851b1686024460a8023181a098c0358acd0c4e13642ab802c8047008c6078091182a2b341358091159a01dc2978b430046303c60a806b0c4e136427b8ba517a60bec03e4023959a008c4848c12804703445a1802301223054002838300d60b4c1ee40d180ee146a048c0911826031e1408c0d00ee14bc1118b4281230e44002407781b20012016c5dd182d001612e80bf000a093412f806b005a2d0c20b8acd180a0544281402d84ba00b42d680d31412282c0684005982e2e940028c1505f2304c1c2806b0cdd0016609824d04be046c035828d181a00d413e8acd181e031c0488c1700ee2e9417f800512e5031e5668c0f00d6031c5a1862709b22e9429a8c16851b046c04980c705a9097608d8092849b093408d85191829093608d833c84430f6c20b825c823701ac08d8c13051a3054110824d0cc6046c609828d05823052126c2731599088608d8c13077e097c1468c150236304c16b827f159a303c110824d00d6189c26f83b106620b061c28c16851b046c60982eb181a0a06152822082370b241468c1518220a0c5668c0f0236305a126c2f7182d046e03582f70236088633b8b42823709ac08d418f84d60bec08dc11b0c4d01ae566853307362d0c566806b0076013c1608c13182e302c5d2836104be0a041438c0f09ae303417f8221049a33f467f818f030230642088c0486c30b040338c1282a305340a8815717fe0d845ef44278126023c040829487370e6c56642c185822b321dfcc0d052e3042160c2c1073719dc5ba80a51749)) (q (ReplayFast.packedGroup 6 0xb22053c0a7000e00dc1ec8519032a332402580a91286263c19181310b6e095c220814515862af2054c04b014e001c01b8519032a33240ec820f17422b2c04d80470f3100de05480e506e200dc06a83af0529035601b80e5087a0eb444a403781ca042c01b8887087a15a201bc0db0646042c07280a703ea0dc42278037021e0914079848304fe076c3f8816d01a9039605480e5006e0ebc19183d9048903961ea80070152012c1ec84ff0a120b2418e40a9841a001e06d80a906da029c2278393000e085c0b740a981ba0f441ec825b01260f640538cc901520ab402587df06322d7404d87a48153012c05380db0152076c2278217193a039406d8093043d02a606d809307b2065466480a90a5e0514083821b0a120632054c09307b233240d982430246012c06d8195021a02a20d9c3d90096088c06d8093032a029c6648943028a084c294821b109e0c3c0d9422381b6024c025821f832a332409280a8842701e4156811301362e9c59882a51751083e49189dd126e1d12106c0a701b6012c09c8315032a086c38b87b108d1076e11281df05f608320d9c04b020e11045584007800e089417c81de832b029c025819506320f643774195814e332402586e90136065443741a387b20902053c6f307a2029a054c21b0151029e1ec80a6831b04940d140798c5601e43464131833a042a072c3ad0319029e02587d70ffa332402380e50f3a044c664812515aa029c55a40e58fae1ff407280db199204c40ed81b304b2127c091820f02261e72107c7d7089e084c10284830069076e0238ab10656219c08981da82631ff4664879d02261f5c023813103b7049455541318fae011c66487fd0f3a044c07281db0e9204c400187fa83b7024c1b680490431039607283d10ff902a605484aa8047008c3fd40e599921e74089804b076607d422783d907aa1f5c3fd804702621d241fe80e515aa081464b88e10271036e10783d503b61fec3798cc90f3a328c401821f0e92036c062421f83e606741fe80c508061a220edc3d9041e20ac66481db0dd21bbc10f804a83b70f641ea820f044e10cc4158cc90096076c09c821102160494035879912460a4a0edc82b199204941078cc900d6076a10fc09b04960c6420d8bcc843307cc5f34213883e148c138826b18350846227865f07fa067405c420f90560844415820f19921e9437d89dd009508461ec87de841f20ac3fe4201810e012a0edc3d907aa1e6419487a283b333241e8819d01ca12aa0e1c22d04a906563b680c4830b112c37c40919912070c06283ef091a0c9c0ca8421030a116c22c80ff01221ff20e9c3671209070e0018854832b0d743fb831b009502a60d180a9032a029c44941a391521604097812d16bd065605488c2831f2554575418d87fa042a0bec907069d05c621382b881730e3405c401787e6005a0b5c3ef085905a637880870cfd00d601a81b3011e28bc1d48d0282cf0fe43634163889619e20afc48d0ce502d624780b482bb0c84514823919cd056649c887682830ebc29785be8273033c06988170dee03043d0810303aa20441e68813022b044c06840c181a6033c06083d7022a204c09c84010a4a218440c413981a618e440b81150fb60cbc409845908f2172c2d9811510262014062811d873219ea08ac3cd01a6033c060c0c1102103964a181270281034e1ec83d1023a204a067c0c502721f6c0ac881707e2033c07287ea819f045440980cf02b2205c06281151026022c0694159822a0f444094139822a0f4c40941158272205c00c884300ce0ecc09c8115102e2a542e585b310321f24062839908060fa44e5813706661eda08ac11502730f6408ec3d50fb61bdc40887f9072a20e42d284b5046a092c2cd804a822b205c2248459022a241c23d85cb018a12341f8837c82370fc42f4411580ce179434d8817089228fc2e58be50189033e1e6881080cf033c409806707a2205a067c067102e0f540628811167e033c4f2811b0f6d033e3a68139073e0e6403388170dee2cfc4c8853b0b3a100420183e31032033c29287a081b726442c781be80cf1d3406283f3091a019c08e881308b20b62033c74d07f2047440980db02b20d5c08a8493023a204c22c874d018a2f2c1cc847b0f6e172c09c85b307d2100442c806682b3047440984590401045640c848b023a204c22c874d02b2045440883f705b104561eb811482b31d3423b83f9023a204c36280db81b6204208ec2fd079a1bdc3a6881102fa206208dcbcb151104563a6881908ae122c23b844900221a6c4c980c68183205c06280c10a4a100406b827901fe101c1488804818303141cb83f5102e030440c40db967e296a069ca890dc209e2068c1250009033e6638466817f121456c40bb8c9e0aac28640a1901a0284400404b8096000c31c836307aa19041eb86311906173422480c5091a0fc41a540b7817602dc31c8003009718ec018804b0c8102de3218631016e18ec05f83d50c8102fe31881a3006218ec00186390aca174c261888a81770f64320803107ae18ea05bc363073e122c05d863b00620f44320404b87b20f4431e863b017e190c31a84610c62192c2ce83e313aa0312018c477006218f4067804b016e190a067c4770ac600c431e80c5072e0fbc2a3864301830d1c4e140bf818a0f643188235118a18da05dc65d0c79) (q (ReplayFast.packedGroup 6 0x3d437780950f81041e03383b3024a1bbc07a80c50f321f640898205112a12240fd4103859e125a053c04d07aa139465087dd0dde029c3a240f784062252077c4990bb20b7425d85ed025213b41dd4067809a0f5436f80c501de1f7c201839900ce1f041fe87450fba32843778443014e101c14f81c881df0f44026406780ce0312039c48517dd019e07784a9093a0fb4026806707aa08644c187dd08860e5c3f287450f3203dc2a9854280cf013400384a9093a0f5410c87dd0216110c3d78bcb00e6019c36f40738fba013419a8241020e024c0ec8b6680cf0134254849d04320fb43eb804d000e01cc02683d505c6001c183838b00cd03d602683d50dbd03be02681cd082a062a039c04d0d720cd435f404d8fc601cc0018ac10fc603bc2248ca1009a0142077c0ef00221f72077c7e300a2172c1cf844919422574560837c80e701cc3ee40e983223082061c06b05e1024615f837c80db20f4048406b81de11ac239809108e22094074806d00d6212c06189c908aa10e43d48801103e2034062835b03521f8c1638b4901ea040c0f98555033a100434486fe82070a443aa815f133a1efa07ac0c5052220041ad87a900da0ff407a40ef88d611cc048847101dd03d63aa815f0f7e012c44c85771796126c0b386a281df20940e880b501a103a6001806a818711ac06187f280d701ac061c473012300d400c406d872a0e6449f406b80d6241c23587f308d6200409c8471104a01b440f8089872a0332036c3d7060a1f8a035c46b029d00d603680d505e201b400184b708aa024423c85cb00da00d4483847308e2269c035845c80db035c06182fd143e12c4036825f026220f40818183012211e409c85cb0b0e1a7404487b881870bf4258806d04be04c4048883d0206060c13c8169020611dc05d84790b9615cc32c87ec81130d243fd406d85fa0c5a035c8510892031406183f307321cfc3a08749080a1d1a008c3d5005620f400883cd128603540e8801901d100ae04b80ee803f01b4376401187ae0f541e68003003e022407781f701ea0044279806b12160cec090802b095503be00180d501bd02261ea80d503a20f3409283d70006007c1ea83cd01de00140ac81090e6a326416480891891042600288250226088442b82c3031d03be1e6839d02460f5406a81d1003e03a60028825016b02d437f40d580060ffc22881f3033a03a41ea83cd07ae025c077841911da0dcc0a0834309aa095c20083430d52276c06a40f382ee052c02fc01500be0432077c00307ae0b22074c3d503b5030e062875107e611dc06180c5091a024464040c38006019c48383650d3e014c362408f83a20832036c1dd0f2d01ae48386ef0e4a1cb439a808904e9014e1788035806a11c41eb825b08e611ac0e88019086e000c036847108d620942398401024a014c03580050496030c626406d87ae096c0e88019000601b41d78a19099a0b24079406d904a01b46238c55076e0342036c8251122187c196824b17e22b9c09580d080a71f5c47b839900a5019602581550db900d601a843705e100d61ea808f009600d403282e7107a075409e4065811e000c1ea823d01d200d6047823d079a0f54282801f19320fec10a823f00ca000c249845105d6127c01a812108e60e0403681d51179023e17883fb042a000c077808f03120f3422a846b07ae096c54481090fc6000c2be86a8831307b421c82f0821302440c4408f80060fec46e85bd07aa085c1798437042a04240478212842f237400183fb10e60f541798437042715f415b404f889226841a54021809e008204ec04f0139002e027800a832f013c0cb420f809e3372039c20f073e260c10987e508ae01cc13c808b03b1084e1cf89830462172464387e5018a1f7c25c87d706f61f62107c0ff05b6172c028420d80d620920edc83d05d1076611a82b28367103465f41a3800e16e20cac48516050646242800482cb0cd40034131901e04c40b28983031b0f64406416587ae1f62098c7d902620f5c0b24189934e16ea0b6c003100d05a6001849308a60db41a94165907a040c4034131907a006205fc0bf15c1030e412854502b20dd403540b582261ea2035c86b00d61cb2051c3f50169015635180590ea9014e47488f706a223aa027c0c500a6013c2bc85b50b9a0142029c05500a6028c2e585b30186181c062839907e20faa061c3cd0c09028e0278051812211fa027c0a30bea014402a804f0c06180416880c28147182c02a813102ca05b40b486130bf60fe42a580a30c220a9c1ec860e82d305b40b280d306b2152c051848f00a201542fc85ff07f205a20bdc54f14dd05b60b2805100aa014c0a38bd482cb06244cb805100aa014c0b6817b136a05945ea417b920e17fc301805100aa123c2a0844b09822e620b6c3d50c0904c61b78131132e1612098c1310bfa17e402780030c0a0f443038395039217da098c1310c1605b40fa89970a9634120b6c60b000e0c1c0b6804b0bea021c2b3860282db04c43058007066a17fa0b4ca650a8104c6098860a8287044c0b4804a8263034c1ea836300aa014c4e080c4821f2df45d780a515b104363d3817a81e7074449340e587fa06740c840db9502043a06ac2530fc502a60a18bca814f0e5418f408380fa1434041810102d100de4cc899b095d001e1e883d5006e068c00380a707b2) (ReplayFast.packedGroup 6 0x11c01887b503fa00d43a5819b049100d6014842b144500c60058759004d005e37a80190e2e203c01380c500621d2c20e8bcb002e1ed2018c0350f6a00c43cf80c100321c5c407848b08ca17ac1e487f6806b002c00c8717101e009c5c683550fd2338c1ab848b02c500c637a80190e2e203c01180950189008e67180198032203c036880c803320340188019101a12c401380510b9617342d980c500460fcc01a80370f6a013c0f881a50b5233c40458808806f20340118035018a01442e5859f0eee16cc02e829b129d008e062880d00ce01c403a80370f6e0d8c0114075901a00c43b587c680e3031440680510b96167c018804b00e21f1c6808b55079600b43f488d3019d01c63da806780ce0314406801100e2126401140718016069440680510b9616cc01381f7018a16a41fe8761096201c454b814880e3002c01383fd0ec22034258807112560d8c0a44071818a203424580270116241c0b54067804e019c5e5875e80cf00c43b3880d00a217246438949023220343bf800300ea1e0201ac4b100ce201a018c07100620e544068035101e115c07083f5132900c64068071004e202404587e90ea600c203ac0510b96167c20e813a80e3201c406803500cf1b14013402f846a234c0164027809600bc0b68026805f019c0178131036a122c099884080cf00bc0c6802c8087002c5c6402f805e20341978043100e09e409980ff037a1542021c003004d00f611b8241172500be01386990fee010c19a87e90e2a15ec262802f0079010e3fb86990dea011c02187e9007a232c38a40438086009c29386f5008e1fdc18c825f06da070c0ca824b19c5010e3fb83190d32009c3cf809b00860cd45de84830345010e3f481b7015a1c5201ec7e9036e0c940594027804e037a01bc003113d009e01b8027101a014401a880f091617340c38699018e1d2a01bc0d5100e009c40680350545009e01e8037004e00b409c804b039a1bd438b8047192a2bba01ec037113600b40038335039a1c5c37a80b70126011c0d78aae806f00dc40682ab100e061c3cf8003027203543a58035101e122c34c80c70b9a262c0254037800e0c1c013802d006e0cd434c879f00961fa43fb81b70e2a026c2bd86f5098a02ba01bc7f7006e1c5c407403b87aa201a01bc027005a001c18380d30d321e7c02586b70136165c27480b1005f011c37a402784be04c401386988053040409a4027800e0cdc19c804b0fd204e403387f680470fc423e402184da00b2005c45108a600f4005802d0086008412081ab04e209ac53340218042010c005803d0046009c2288453048229b407586a114290086021800b005a00dc228845314760904048400b8046113c22985370046002c163899e8017008c2068a8f00ea29d415d8a5f006e28ec0c0803d00e2097c01d802315260f4c0108087076e00a450a800b0bc200bc05d4087851229b203ac2830045010e011844f08a614da01ec023089e114c013853712ed009e2278453029e0b1c2d74023804629844de8037007a28e401d802704be008c2278453067e0e0c4d489b9137e0ac416289b10ada060404e403d8046254a013ca61006e128c20c844f08a600fc043802d089e114c1a0809e8047298401180ff004e28b422887fb08a600f422b8ce90dce240201ec3f508a6030c48281d3023d009e01b84a30832114401183230a2a042c0a681b914c210042278453004e2a1c4bd8a3d14ee285c0968117007a0ed407180cd0e4900f622884530186116c23c85cb0b3e22e439384dd0e6d009e01e82ff006e29c4519896f141e01d4158817f025a065a011ca61006e128c20c840108a2129c22784530046010c05383c50bc2009c0b980e5070e030c03f897d05fe28cc097896e81cb27f417f89f48087113c229804301c6039439280891049039601b84a30832100402180e308a6030c1d284790ba2128407287230e4e0e544be82ff0771039622980c300860e940eb80e388a21be2021c0370946106422883d3078a00b437c844f08a6010c392873b0352241c1b480d90d05010e21484310396158a011c03709461064228844f08a6008c20483d3078a00b405387290e5a1c74395872f046e233a011c44f14c2114422980230e521cb438e80c3074a1b9a011c037089e11441ed803d14c2128c20c84a7014e1784013817301760a2c011895913f227f44f389e313ea27cc51c82b10eca33f4021402388a2008a05dc037020901d601b8a3900ea258a053c0a70176256409689de817704bc45b40a7806e258c4f3812b140900be01b8451094e128c076802e812300dc4b18271146100be017810a810f0d044bb4037810e1ab410d8036810f1ab422784530436037418980e2806f129422884a7089e114c2518093017600da033c087086901362268377020500b602683d10fbe01341ea80c5005a03d420180a700ce13943ee81c5026e0392016c0c501221bbc2d5802d01ea06fc3cc4091809a0f543ee844b09ca3284048402d81ea117c05384e5009a0f543ee82e3072a041c06283ef0a7a00b4073410790c203d2033c0f510c2029c08380f508be139402683d505c61f740fb80c50fb20fbc03381091076039a084c04d07aa1f741aa81d90fc1019e02683d505c60734033849501cf039c1f04067809a019c0fb87d91a0a15a4069851903d5041e3cc80c5020e)))) (q (q (ReplayFast.packedGroup 6 0x34e61a80b9186d02de03580b700a103360478ae6815b100c08240098012030c0018051018a15ac00b4083807a1b140274073819a04e407c814f0715013e06b801701f20314148835d00a20e5c22581f1009e281c0d0858b0966168c08d404d809a168202cc0d318a1013608b80c4805f03740178059015a013406e802f0006041c003808302161434083824103b201ca056c0dd005e041c0038063890a044202cc0ad020d00be06e800302ca002c085812d00a200bc061810902060e9c2d285a7097a13240b2800300a200bc005810900c60314080805902ce056c1f28b40821b2fc456280b517e5040e2008165007a033407c800300a203141cb8199002d04060b280c081a731641a68bda819f0404067837501a503fe1bc8075199d03ee0018051005e047a079c37b002d039615780ba81af00f4066402d84c200b206ac267005902e6132802c816b09a401640b184d600b2057c26f005902a6138802c808f011c01640a3864a00b2050c2630059023e139802c811b092c0164075862200b2027c46103c50136108800a802b0054046402b807a0026004800b01da0334075802b1402122c421804d06fa05ea026c35d002d004600583f901850026062848d0022014450083ef072e0024035834f0966013409b811b002d013601e800b1402123402883ef00d60d2c1cb80ed019a07bc65381a1034a03a423181ff09de005c01e80cd03de125414282cf02722224073400983de079c00b803d001603b40f7849507fa013c05080e7015204e4062801100a20e5c06688a101d2118c0ff804d03420022035c36b0181014e0ff8706807b1c5c029803d000207c41aa806b00ea0ff4008805102060bcc06280b30802103c41f89c902f901d65e5803c80a720f403a403d815e02d4016883d014600f417e8001025e0f6c0e88053024a023c12d833b12160792057c0b9016a00b4058883d05fa00041ea812502721e8c40d8113015e1fea05cc0b5005a00045448235016f1bf406240b5907a00f405182fd00020f5c1ec8109021604bc07d8051025a07441ca89ed0ba902c605a80b1005a0f6405d40b581760f5437c40b1800204e405883290de502c617e86fa814f08d401640a3907a287c03a403d85fa0bc421c847308d601d4097800b03d2049c01e40758e2e0bf409280a300ea00441eb802d00a6051c17e812f0002029c11980b5025630041d78bdc814f04bc05b80e50226096c094833b12163082051c2fd025e01d4008805301fe13cc09183d7028e000405a812b12160cec601407585fa04bc0288a0107ea028c096800b00ea02ec07480eb01da12440dd40a380a20fd417e812f072a000409c80eb06c609da03ac0010926241c2b480fa800301d403582f30002005c062807508020a4400180510f0e16d4273811f0eed01d6000800311a6231a01ec1d1016a001201dc3fd0785002e01e805f0016067406a83fd0232090405c8207007500f602f800b005a0354028804b068a242c03a810701262ac4023803d016d01d60f983fd00be002c4858345044a008c025802d01aa15bc08c8aff008e02ea02fc0b105d2289c41e801701aa017c028400b8016031202fc44b019a030407580a301f1002e2ac83d301ae0ff40ce882903aa07cc0ce83fd0a4a012c005817700be228a005c12f01aa01441cb81f3033a0ff4058804900ea005c005896d026e029c201810d02ba033a053c0510a76029c2c140d787a606741fe80d703e603cc50f840a822f0e5c09b811a814303140088a0100a20fbc05880c5091a03ec1bf84c1022e0282028c051103d02d602880b4811f0144047405580a20152050c051014100960288024825f0144412412d80a20e1a095c05117e904a60288664823f01445a4411980a2185a08bc05103c104360288208821301442b0410780a2193a082c0511159040e02889328203014459d40fb80a21b5a07cc051100103d6028868a81db01443e840eb80a21efa074c0510f51039e02887f281cb014443140e380a21e22070c0510f29034e0288928819f014449e40cd80a220b2063c0510ef9030e02887548183014435140bb80a21bfa05bc0510e4902ce4d580519086005c02885cd0892141a058c0490ad102be12f824b0622096c07440ad8672001a053c0ff01c22d2440f409f861600b201fcc45187e0d345eb400180020ce419a809f000232fc0d98339005a121401f824e813f0f541204001997e1034000409d828a0a3c016409b87fa008a000c001197d002e00588ec812b002c1174091801606b2045c00b1309021e005824880ef002c07d40758016142a038c00b114d01b600580f880cf002c3b0405d8016340a027c00b11c100ee00584fc806f002c2904031801605ba013c00b1939008e00584ae8033002c2234017802e1f1c01187170031008e0138023009600c400c8007006e0cf4407879f01a61fdc26983550f6900de02580310032008c0038335005a00dc42d871f11fa011c04d8485157100de018802d046600c400c802706de07d40118007066a00b43cf86f50fee011c04d81df00ee2aea01ac24f0059008e00c83d5004600c40168807046a192c2d284bf006a33c43f48cb10fed00d6018802d100e008c00c803506be04e419487f6806b005c3e3403187b2006200bc0170076006200bc00b00321c5c40780270dea005c1ec80b7005a) (ReplayFast.packedGroup 6 0x2dc5c586f2802300f41aa80c504b60042016c025007a004c002824106aa0bac02580c50b1900860128111000a15a4060824101fa032c5da8ae517060294025401b800e00940028323017a0b2402f4015804a00541918017000a009405e825700a900560098025024a044429580150ade03040564015824a14ac20b80590206005a009c071000f01440028063000e004c03c82ad02860342009c00500c6001c0498b81000a018c0038093013a00040098aaf002a00040028063000e004c049809d006e0e4402c40138cd601e40ff8073040201d2003c0070026019c0028063013a0eac12040138026005c02c801b05be2b9200dc00500b20274057803e8027001c20980668023034c5714007800a0e440088059002601440008005013a326400d8ae7000e2b8a00dc001000a027402380b500d230da009c005013a01640168111012e0242008c01100b200140258111013a000400980c515c6163405780451869004e0028063004227fc2e280130035008602580010e0216342f980f300a6017200dc00500c602744ff8d0904aa00b2008c391000b013c00d8021082e014412d80a9000a00bc046802502160044289812301561bea017c01b0042105c02880a9005d001600d8021082e01440548005005f0094085808f0de50016028825b189a03cc002402180a201640278020803702a4027805100fe02cc010805904b60044012841700ca10dc00d82410a26010c06d852b005d01fe054807f024900460508010800b001403fc07f00c900160598827000a0494054c08300c900160598701000a044c059806501061eaa047c1250a55008601080a902ea03346254021816200840478ae48163310c0578aec8153035405a8aec8143028457380a91879028605080b115c9015e05f8057011e035457940bf95ea318c0588c6880af2bdc05a8c64806700cc02b8b0501aa2c3202bc08f016a31da01cc375027100be0628056801b003401784aa801b003401c80b1115d001e0038178803f001c00f4003817e000a062c0070845030e26580028183161400140bb8afe000a034c00700d102e6003813e816f001c07840b39946000a056c007033d029e00381f8813b0ce400140998906000a04bc4810005020e237800280ff11b4001407d866e000a03ac0070f8501ce003869080e3001c06f406f800e1f32036c0070f9501ae242800280cb089c0014063866a000a030c00307aa0fd442f405d800e1f1202dc03d0e01011641b82bd000612041d4805c8083001c0e7403b8346000a017c0d5007100560ba8045170602bc5c3400780060f640018007090a000c00a803b0126001c19e802f009601045c1805b008e2aba02dc0150e21010600180150076024c003833d005e012c1208aaf079e011c37d8c990de602345c2403b8006005400380dd067900de55780b5170900560018007090a005403580610a5d005601b8003000e01ac17381f307aa0ff40ce803b00e2005201bc0510006001c01b811107aa042c2408413082e000c003806b05ce295417582e1011601dc032403780c6000c0358007066e0f4464c804107aa042c08882e705d60b84105848100da0014083803700de14ac02581170be60414087805b154205fc0ab820e806f105401b40638006001c19b806b07a205d403183d5021601f40864063800601ac003883d05d605941ea810b00c6005a035c00307a2001c242833700d6096c01a406b8006059400383370591018e08b85f300fe0ddc59f40618006001c2428111112a104c0018007090a0184031801680ab015401f406380060cdc081805880c3000c1b881f5000e0184031851080c3000c24e800705d60dc40fa8be700c1017e12c803480af2b8c61c80b1015230dc64c8c3480ab152405c810080a30f44001404f87b2000a026c377100500ce63a8c7901622c2a015c003000e0dc41b680de804b0f54001400980120094001836d066a0f441ea821d0a2610dc0d1812112f1009600181ef06da0cd415c8171013a127c33b80330131002600183d500060cd41b68889087a0872001c02b002e0094004803d012e0f5c00180cf009e0fe406380f501c6118407f80750b2e13ac1e6804d025d013e01e83f901c1009601280d7007a002400180cf025e29e40624025879a002600b835d01ae005c07c8025009e02cc00480510896133c07540258056030c028844b00d602cc06b800909160302005c3f500e50026076801700160024001805101ba01ac0628397025a03ec02a82a880232bb462180b91895002601283d30176002402f80a70106042c09680c500a2004405689510b4e1324095815b00ae051c004834307021abc07b40a78176014405380b681770f3401240ad8012017c0614073814e18a2012c01700e600f40128003019e0f5c05d804b0702011c5864073804a000c2be404d811a0c0a012c0250012017c0844025809a002402f812d007a04bc0288395074616741f180bb004a0a84074404d8012017c084812d00a20314004805f007a04bc1ca83a30b3a10fc00b811b023a01340564009807a002448389c9108601ca004c0e7007a0022060c0c1069e06c4072405980b2005a08bcac5173e02945b241078216058403e8bf2820b02d41de8b8480cb14ac0324103807e02bc2a44101989a2f641a68c46805b00b457280b5187900b601680af15cd)) (q (ReplayFast.packedGroup 4 0xac0048295001e242400682ee801300140158007001e020c21e8445012a005400c8009014e00c200cc0d90029003e00780bb0271005609c800f80a2096c0028017002a00cc007804c802b0e0c1644013811201b2002c06b000900460418006801b0094006400f817600e4019400d85ca00ac10e80c9002e00340a982c90826009a006c2e500560874064851300a20484024800d082a008a006c0050a2614b404c82e5005608740648a2f045619dc024800d003200f401d809b0096069403b805710fa02e2003c041000b003c002809d004a001c061801304820042009c00f000a0274028825a80230014007809d072200d2007c051009e0b240038005067a020c088800f003a069c12c81c7006a0b84045400f82420704003c051003e001c00880150272001403e8907001e1ba400283070712164c64384f100b5003e0038011002a04e4002807d120e003c00981150fdd004e002807d060e01ec010848b00c216c2007c00f00261ff2007c0070022005409c800500fa241c025800f0b2a15cc32680850be500560038139002a006c02d401f803e034200dc01b007a04544134021807a219200dc03d0f5500561bc87fd0de6004e08a879c8023004c003803d004a00540c287010916006c01086b3005a004448380fd06fa2fbc2f58b3f0102) (q (ReplayFast.packedGroup 3 0x3e003800b004a1fb401e88210ff62184184400d800e002c01287ed00960c3c3fd400b800e00f4028804f00161fd441382390096028c0068577090e1372006c007007a00443fa400b800e013c02880090096011c005800f0e8e1fbc0068990801f002c027804b008e014400482390146003c3a883951302169425f801192fe005a007c70b001b147c014400b800e013c028800b10ea001c02587ef0472028c24583f50849002e027848b0016218422f8009001a07f4077400d800e0d5c02185c680130094004805100dd00260278007009601d4051801300b9001e0048007034a004402881510395002601e804f000a) (ReplayFast.packedGroup 2 0xe00f4012804f00021bc437c870109161bcc04f82cd0c390006000800b004a014440d4001800a013c00380090002064c0078139001a002c012874f0096011c11280870a1a024c5584001801e04e4000800d0016009441088610096011c001840f161d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19622 : (runProg 6 (evenMask 217) (s19622,get4 s19622 0) p19622).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h64 h68 h76 h79 h80 h84 h87 h90 h102 h107 h109 h111 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u101 := (R (R (R (R (R Z1921 u69 69) u102 102) u103 103) u109 109) u117 117)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s19622 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1566,Z6400,Z1566,Z1566⟩,⟨Z2825,Z7570,Z2825,Z2825⟩,(R (R (R Z4279 u26 26) u90 90) u107 107)⟩,⟨⟨(R u65 Z422 65),Z5508,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1849,(R Z6672 u101 101),Z1849,Z1849⟩,(R u116 Z3105 116),(R Z4914 u84 84)⟩,⟨⟨Z877,(R (R Z5757 u107 107) u117 117),Z877,Z877⟩,⟨Z2208,(R Z6864 u68 68),Z2208,Z2208⟩,Z3430,(R (R (R Z5087 u26 26) u84 84) u90 90)⟩,⟨⟨(R u7 Z1137 7),(R Z6036 u75 75),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2427 u15 15),(R (R Z7128 u28 28) u95 95),(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3729,(R Z5286 u109 109)⟩⟩,⟨⟨⟨Z35,(R (R Z5407 u26 26) u90 90),Z35,Z35⟩,⟨(R u1 Z1663 1),(R Z6460 u95 95),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2942 57),Z7614,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4766 u76 76) u84 84)⟩,⟨⟨(R Z518 u15 15),(R (R Z5562 u109 109) u117 117),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u38 Z1934 38),(R (R Z6721 u28 28) u68 68),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u126 Z3199 126),(R (R (R Z4948 u26 26) u90 90) u117 117)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5802 u107 107),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z2255,Z6893,Z2255,Z2255⟩,Z3510,(R Z5151 u84 84)⟩,⟨⟨Z1235,(R (R Z6172 u75 75) u77 77),Z1235,Z1235⟩,⟨(R Z2581 u52 52),(R Z7211 u75 75),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3778,(R (R Z5320 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5434 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1759 u102 102),Z6532,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u121 Z2961 121),(R Z7743 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4797 u26 26) u76 76) u90 90)⟩,⟨⟨Z657,(R Z5619 u107 107),Z657,Z657⟩,⟨Z2030,(R Z6794 u68 68),Z2030,Z2030⟩,(R (R Z3259 u95 95) u128 128),Z5000⟩,⟨⟨Z1049,(R Z5865 u117 117),Z1049,Z1049⟩,⟨(R (R Z2292 u76 76) u107 107),Z6958,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3591,(R (R Z5194 u26 26) u90 90)⟩,⟨⟨(R (R Z1388 u75 75) u95 95),(R (R Z6224 u75 75) u111 111),(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩,⟨(R u116 Z2643 116),(R (R Z7256 u28 28) u75 75),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3833,(R (R Z5340 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5468,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1819,(R Z6588 u95 95),Z1819,Z1819⟩,⟨(R u57 Z3030 57),(R (R Z7767 u28 28) u111 111),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4840 u76 76) u107 107)⟩,⟨⟨Z811,(R (R Z5676 u107 107) u117 117),Z811,Z811⟩,⟨Z2164,(R Z6835 u68 68),Z2164,Z2164⟩,Z3357,(R Z5060 u84 84)⟩,⟨⟨Z1105,(R Z5984 u68 68),Z1105,Z1105⟩,⟨(R u62 Z2360 62),Z7083,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3653,Z5228⟩,⟨⟨(R Z1469 u30 30),Z6352,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2731,Z7494,Z2731,Z2731⟩,Z3876,(R (R (R Z5359 u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5392 u26 26) u90 90) u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1579 u15 15),(R Z6410 u28 28),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u120 Z2856 120),Z7584,(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R (R (R Z4299 u26 26) u90 90) u117 117)⟩,⟨⟨Z462,Z5516,Z462,Z462⟩,⟨(R u116 Z1856 116),(R Z6680 u111 111),(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z3124,(R Z4929 u109 109)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5766 u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2243,(R Z6874 u68 68),Z2243,Z2243⟩,Z3443,(R Z5097 u84 84)⟩,⟨⟨(R u7 Z1145 7),(R Z6062 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z7133 u28 28),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3737,Z5296⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z1689 65),Z6480,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2949 121),(R Z7692 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4779 u76 76)⟩,⟨⟨Z555,Z5580,Z555,Z555⟩,⟨(R u38 Z1949 38),(R Z6734 u68 68),(R u38 Z1949 38),(R u38 Z1949 38)⟩,(R u126 Z3207 126),Z4965⟩,⟨⟨Z971,(R Z5816 u107 107),Z971,Z971⟩,⟨Z2259,Z6897,Z2259,Z2259⟩,Z3524,(R (R Z5159 u84 84) u107 107)⟩,⟨⟨(R u121 Z1279 121),(R Z6190 u75 75),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u116 Z2589 116),(R Z7222 u75 75),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3784,(R (R Z5325 u26 26) u90 90)⟩⟩,⟨⟨⟨Z162,(R Z5439 u117 117),Z162,Z162⟩,⟨(R Z1764 u102 102),(R Z6542 u28 28),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7749 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4812 u76 76)⟩,⟨⟨(R u80 Z690 80),(R Z5625 u109 109),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R Z6801 u68 68),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,Z3319,(R Z5028 u107 107)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z5906,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2304,Z6988,Z2304,Z2304⟩,Z3611,(R (R (R Z5199 u26 26) u90 90) u107 107)⟩,⟨⟨(R (R Z1392 u75 75) u95 95),(R Z6248 u77 77),(R (R Z1392 u75 75) u95 95),(R (R Z1392 u75 75) u95 95)⟩,⟨(R u116 Z2649 116),(R (R Z7266 u75 75) u101 101),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3858,(R (R Z5345 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R Z5476 u107 107),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1825,Z6610,Z1825,Z1825⟩,⟨(R u57 Z3034 57),(R Z7787 u95 95),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4861 u76 76)⟩,⟨⟨(R u1 Z828 1),(R Z5685 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2175,(R (R (R Z6842 u28 28) u68 68) u101 101),Z2175,Z2175⟩,Z3382,(R (R (R Z5073 u26 26) u84 84) u90 90)⟩,⟨⟨Z1114,(R (R Z5992 u28 28) u68 68),Z1114,Z1114⟩,⟨(R u62 Z2367 62),Z7088,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3675,Z5240⟩,⟨⟨(R Z1498 u77 77),Z6360,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2741,Z7515,Z2741,Z2741⟩,Z3881,(R (R (R Z5374 u26 26) u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5397 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z6428 u101 101),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u120 Z2914 120),(R (R Z7591 u28 28) u101 101),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4559 u109 109)⟩,⟨⟨(R Z488 u76 76),Z5525,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u38 Z1879 38),(R Z6692 u111 111),(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4939 u26 26) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5781,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2247,(R Z6884 u75 75),Z2247,Z2247⟩,Z3458,(R Z5110 u84 84)⟩,⟨⟨Z1182,(R Z6092 u111 111),Z1182,Z1182⟩,⟨(R u80 Z2498 80),Z7147,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3756,(R Z5308 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5419,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1712,Z6502,Z1712,Z1712⟩,⟨(R u121 Z2953 121),Z7723,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z4787 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z5589 u107 107),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u7 Z1986 7),(R Z6744 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3211,Z4984⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5830 u109 109),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2264,(R Z6904 u75 75),Z2264,Z2264⟩,Z3545,(R (R Z5170 u84 84) u109 109)⟩,⟨⟨Z1353,(R (R Z6198 u75 75) u95 95),Z1353,Z1353⟩,⟨Z2611,(R Z7244 u75 75),Z2611,Z2611⟩,Z3801,(R (R Z5330 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5446 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1790,(R Z6556 u28 28),Z1790,Z1790⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7754 u28 28) u101 101),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4826 u76 76)⟩,⟨⟨Z695,(R Z5649 u117 117),Z695,Z695⟩,⟨(R u57 Z2095 57),(R Z6811 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3333,Z5036⟩,⟨⟨Z1079,(R Z5956 u68 68),Z1079,Z1079⟩,⟨Z2316,(R (R Z6995 u28 28) u101 101),Z2316,Z2316⟩,Z3616,(R (R Z5203 u26 26) u90 90)⟩,⟨⟨(R (R Z1442 u84 84) u90 90),(R (R Z6260 u77 77) u95 95),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z7279 u75 75) u101 101),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3862,(R (R Z5350 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5486 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1833,Z6634,Z1833,Z1833⟩,⟨(R u121 Z3055 121),Z7808,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R (R Z4872 u76 76) u107 107) u117 117)⟩,⟨⟨(R u65 Z845 65),Z5697,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2186,(R (R Z6847 u28 28) u68 68),Z2186,Z2186⟩,Z3388,(R (R (R Z5078 u26 26) u84 84) u90 90)⟩,⟨⟨Z1123,(R Z6004 u68 68),Z1123,Z1123⟩,⟨(R u126 Z2393 126),(R Z7092 u111 111),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3707,(R Z5249 u107 107)⟩,⟨⟨(R u126 Z1536 126),(R Z6368 u95 95),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z7524 u28 28),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3885,(R (R (R Z5378 u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5402 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u80 Z1646 80),(R Z6440 u111 111),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z7596 u28 28),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,(R (R Z4742 u76 76) u107 107)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5555 u107 107) u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u38 Z1928 38),(R Z6713 u68 68),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u62 Z3191 62),(R (R (R Z4944 u26 26) u90 90) u109 109)⟩,⟨⟨Z942,(R (R Z5794 u107 107) u109 109),Z942,Z942⟩,⟨Z2251,Z6889,Z2251,Z2251⟩,Z3500,(R Z5132 u84 84)⟩,⟨⟨(R Z1206 u56 56),(R Z6130 u28 28),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2518 57),(R Z7202 u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3762,(R (R Z5315 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z5427 u117 117),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u38 Z1729 38),Z6514,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u121 Z2957 121),(R (R Z7737 u28 28) u95 95),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4792 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z621 u15 15),(R Z5608 u107 107),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u7 Z1993 7),(R (R (R Z6754 u28 28) u68 68) u75 75),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z3232 u64 64),Z4992⟩,⟨⟨Z1032,Z5845,Z1032,Z1032⟩,⟨Z2285,(R (R Z6911 u75 75) u101 101),Z2285,Z2285⟩,Z3572,(R Z5185 u84 84)⟩,⟨⟨Z1361,(R Z6214 u75 75),Z1361,Z1361⟩,⟨(R Z2634 u52 52),(R (R (R Z7251 u28 28) u75 75) u101 101),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3823,(R (R Z5334 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u38 Z267 38),Z5453,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z6576 u95 95),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u57 Z3020 57),(R (R Z7760 u28 28) u111 111),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4834 u76 76) u117 117)⟩,⟨⟨(R u80 (R u79 Z788 79) 80),(R Z5668 u117 117),(R u80 (R u79 Z788 79) 80),(R u80 (R u79 Z788 79) 80)⟩,⟨Z2157,(R (R Z6829 u28 28) u68 68),Z2157,Z2157⟩,Z3351,Z5041⟩,⟨⟨(R Z1098 u30 30),(R Z5974 u68 68),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u62 Z2351 62),(R Z7040 u75 75),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3645,Z5210⟩,⟨⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6280 u77 77),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z7355 u28 28) u77 77),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3868,(R (R (R Z5355 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5493,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1843 u52 52),(R Z6644 u111 111),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7843 u111 111),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4887 u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z5704 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2196,(R Z6856 u68 68),Z2196,Z2196⟩,Z3424,(R (R (R Z5082 u26 26) u84 84) u90 90)⟩,⟨⟨Z1127,(R Z6016 u68 68),Z1127,Z1127⟩,⟨Z2407,Z7107,Z2407,Z2407⟩,Z3713,(R (R Z5277 u107 107) u109 109)⟩,⟨⟨(R Z1547 u90 90),Z6382,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7548,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,(R (R Z4191 u26 26) u90 90),(R (R (R Z5383 u26 26) u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1574 u15 15),Z6404,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2836,Z7574,Z2836,Z2836⟩,(R (R (R Z4283 u26 26) u90 90) u109 109)⟩,⟨⟨(R (R Z436 u75 75) u77 77),Z5509,(R (R Z436 u75 75) u77 77),(R (R Z436 u75 75) u77 77)⟩,⟨(R u116 Z1850 116),Z6674,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u116 Z3106 116),(R Z4919 u84 84)⟩,⟨⟨(R Z885 u26 26),(R Z5759 u107 107),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2210,(R Z6865 u68 68),Z2210,Z2210⟩,Z3434,(R Z5088 u84 84)⟩,⟨⟨(R u7 Z1139 7),Z6052,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2454,(R Z7129 u28 28),Z2454,Z2454⟩,Z3732,(R Z5287 u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z1672 1),Z6468,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2943 57),Z7623,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R (R Z4768 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z519 u15 15),(R Z5565 u109 109),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u38 Z1936 38),(R Z6723 u68 68),(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u126 Z3204 126),(R (R Z4950 u26 26) u90 90)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5810 u107 107),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2256,Z6894,Z2256,Z2256⟩,Z3512,(R Z5152 u84 84)⟩,⟨⟨(R u57 Z1248 57),(R Z6180 u75 75),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2582 u52 52),(R Z7216 u75 75),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3780,(R (R Z5321 u26 26) u90 90)⟩⟩,⟨⟨⟨Z158,(R Z5435 u109 109),Z158,Z158⟩,⟨(R Z1760 u102 102),(R (R Z6534 u28 28) u95 95),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2962 121),(R Z7744 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4798 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z5621 u107 107) u117 117),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u38 Z2041 38),(R Z6795 u68 68),(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R (R (R Z3260 u95 95) u111 111) u128 128),Z5001⟩,⟨⟨Z1054,Z5868,Z1054,Z1054⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6961 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3593,(R (R Z5195 u26 26) u90 90)⟩,⟨⟨(R Z1389 u95 95),(R Z6232 u75 75),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u116 Z2645 116),(R (R Z7258 u75 75) u95 95),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3835,(R (R Z5342 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5471,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1820,(R (R Z6592 u95 95) u111 111),Z1820,Z1820⟩,⟨(R u57 Z3031 57),(R Z7777 u95 95),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4842 u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z5678 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2166,(R (R (R Z6839 u28 28) u68 68) u95 95),Z2166,Z2166⟩,Z3359,(R Z5067 u84 84)⟩,⟨⟨Z1108,(R Z5986 u68 68),Z1108,Z1108⟩,⟨(R u62 (R u38 Z2362 38) 62),Z7084,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3656,Z5230⟩,⟨⟨(R Z1470 u30 30),Z6354,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2732,Z7497,Z2732,Z2732⟩,Z3877,(R (R Z5361 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1606,(R Z6412 u28 28),Z1606,Z1606⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R Z7588 u28 28) u95 95),(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,(R (R Z4307 u26 26) u90 90)⟩,⟨⟨Z473,Z5519,Z473,Z473⟩,⟨(R u116 Z1858 116),Z6686,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u62 (R u57 Z3125 57) 62),Z4935⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5772,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2244,(R (R Z6875 u68 68) u111 111),Z2244,Z2244⟩,Z3447,(R Z5101 u84 84)⟩,⟨⟨(R u7 Z1146 7),(R Z6068 u95 95),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2480 u16 16) u64 64),(R (R Z7134 u28 28) u111 111),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3738,(R Z5299 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5414 u26 26) u90 90) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z1695 65),(R Z6484 u111 111),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2950 121),(R Z7693 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R (R Z4784 u26 26) u76 76) u90 90)⟩,⟨⟨Z561,(R Z5583 u117 117),Z561,Z561⟩,⟨(R u38 Z1950 38),(R Z6735 u68 68),(R u38 Z1950 38),(R u38 Z1950 38)⟩,(R u126 Z3208 126),Z4967⟩,⟨⟨Z973,(R Z5817 u109 109),Z973,Z973⟩,⟨Z2260,(R Z6898 u111 111),Z2260,Z2260⟩,Z3528,(R (R (R Z5161 u84 84) u107 107) u117 117)⟩,⟨⟨(R u121 Z1280 121),(R Z6192 u75 75),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u116 Z2598 116),(R Z7223 u75 75),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3786,(R (R Z5326 u26 26) u90 90)⟩⟩,⟨⟨⟨Z163,Z5441,Z163,Z163⟩,⟨Z1773,(R (R Z6546 u28 28) u101 101),Z1773,Z1773⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7750 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4813 u76 76)⟩,⟨⟨(R u80 Z691 80),(R Z5631 u109 109),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z2083,(R Z6802 u68 68),Z2083,Z2083⟩,Z3325,(R Z5031 u109 109)⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5918 u95 95),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z2308,(R (R Z6992 u28 28) u95 95),Z2308,Z2308⟩,Z3613,(R (R (R Z5200 u26 26) u90 90) u109 109)⟩,⟨⟨(R (R Z1393 u75 75) u95 95),(R Z6252 u77 77),(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,⟨Z2658,(R Z7267 u75 75),Z2658,Z2658⟩,Z3859,(R (R Z5346 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5479 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1827,Z6612,Z1827,Z1827⟩,⟨(R u121 Z3045 121),(R (R Z7791 u95 95) u111 111),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4864 u76 76) u117 117)⟩,⟨⟨(R u1 Z830 1),Z5691,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z2177,(R (R Z6843 u28 28) u68 68),Z2177,Z2177⟩,Z3384,(R (R (R Z5074 u26 26) u84 84) u90 90)⟩,⟨⟨Z1116,(R (R Z5996 u68 68) u95 95),Z1116,Z1116⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z7089 u101 101),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3677,Z5242⟩,⟨⟨(R (R Z1499 u77 77) u95 95),(R Z6362 u28 28),(R (R Z1499 u77 77) u95 95),(R (R Z1499 u77 77) u95 95)⟩,⟨Z2744,Z7518,Z2744,Z2744⟩,Z3882,(R (R Z5375 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5398 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6430,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z7592 u28 28),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,(R Z4623 u109 109)⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5531,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1888,Z6698,Z1888,Z1888⟩,(R u126 (R u121 Z3151 121) 126),(R (R Z4940 u26 26) u90 90)⟩,⟨⟨Z926,(R Z5784 u117 117),Z926,Z926⟩,⟨Z2248,(R Z6885 u77 77),Z2248,Z2248⟩,Z3489,(R (R Z5111 u84 84) u117 117)⟩,⟨⟨Z1193,Z6100,Z1193,Z1193⟩,⟨(R (R Z2501 u111 111) u128 128),Z7148,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3758,(R Z5309 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5422 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u38 Z1723 38),Z6506,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u121 Z2954 121),(R Z7727 u111 111),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4789 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z5591,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u7 Z1987 7),(R (R Z6750 u68 68) u75 75),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3228,Z4986⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R (R Z5833 u109 109) u117 117),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2279,(R Z6905 u75 75),Z2279,Z2279⟩,Z3546,(R (R Z5171 u84 84) u109 109)⟩,⟨⟨Z1355,(R (R Z6200 u75 75) u95 95),Z1355,Z1355⟩,⟨Z2613,(R (R (R Z7248 u28 28) u75 75) u95 95),Z2613,Z2613⟩,Z3803,(R (R (R Z5331 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5447,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1791,(R (R Z6558 u28 28) u111 111),Z1791,Z1791⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7755 u28 28) u101 101),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4828 u76 76)⟩,⟨⟨Z696,Z5652,Z696,Z696⟩,⟨(R u121 Z2117 121),(R Z6813 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3337,Z5037⟩,⟨⟨Z1080,(R (R Z5962 u68 68) u75 75),Z1080,Z1080⟩,⟨Z2318,(R Z6996 u28 28),Z2318,Z2318⟩,Z3619,(R (R (R Z5204 u26 26) u90 90) u117 117)⟩,⟨⟨(R (R Z1443 u76 76) u90 90),(R Z6268 u77 77),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R Z7322 u28 28) u77 77),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3863,(R (R Z5351 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z5487 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1836,Z6636,Z1836,Z1836⟩,⟨(R u121 Z3057 121),Z7823,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4874 u76 76) u107 107)⟩,⟨⟨(R u65 Z847 65),Z5700,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2187,(R (R Z6849 u68 68) u95 95),Z2187,Z2187⟩,Z3390,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107)⟩,⟨⟨Z1124,(R (R Z6008 u68 68) u101 101),Z1124,Z1124⟩,⟨(R (R Z2396 u102 102) u109 109),Z7096,(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,Z3708,(R Z5254 u117 117)⟩,⟨⟨(R u126 Z1541 126),Z6370,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2781 62),(R Z7526 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3886,(R (R Z5380 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5403 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u80 Z1649 80),Z6452,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u57 Z2938 57),Z7605,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4750 u76 76)⟩,⟨⟨Z503,(R Z5558 u107 107),Z503,Z503⟩,⟨(R u38 Z1929 38),(R Z6717 u68 68),(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z4945 u26 26) u90 90)⟩,⟨⟨Z943,(R (R Z5795 u107 107) u109 109),Z943,Z943⟩,⟨Z2252,Z6890,Z2252,Z2252⟩,Z3501,(R Z5136 u84 84)⟩,⟨⟨(R Z1207 u56 56),(R Z6132 u28 28),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2541 121),(R Z7203 u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3763,(R (R Z5317 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5429,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1746,Z6518,Z1746,Z1746⟩,⟨(R u121 Z2958 121),(R (R Z7740 u28 28) u95 95),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R (R Z4793 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z623 u15 15),Z5610,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u7 Z1995 7),(R (R Z6756 u68 68) u75 75),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3233 u64 64),(R Z4993 u107 107)⟩,⟨⟨Z1044,(R Z5849 u117 117),Z1044,Z1044⟩,⟨(R Z2289 u107 107),(R Z6912 u75 75),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3574,(R (R Z5188 u84 84) u117 117)⟩,⟨⟨(R Z1363 u28 28),(R Z6216 u75 75),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2635 u52 52),(R (R Z7252 u28 28) u75 75),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3824,(R (R Z5335 u26 26) u90 90)⟩⟩,⟨⟨⟨Z268,(R Z5465 u109 109),Z268,Z268⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R Z6580 u95 95) u101 101),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R u57 Z3021 57),(R Z7762 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4836 u76 76)⟩,⟨⟨(R u80 (R u79 Z794 79) 80),Z5670,(R u80 (R u79 Z794 79) 80),(R u80 (R u79 Z794 79) 80)⟩,⟨Z2159,(R Z6831 u68 68),Z2159,Z2159⟩,Z3352,Z5050⟩,⟨⟨(R Z1101 u30 30),(R Z5976 u68 68),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u62 Z2354 62),(R (R Z7043 u28 28) u75 75),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3647,Z5223⟩,⟨⟨Z1459,(R (R Z6284 u77 77) u111 111),Z1459,Z1459⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R Z7357 u28 28) u77 77),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3873,(R (R Z5356 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z392 1),Z5494,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1845,(R Z6656 u101 101),Z1845,Z1845⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4900 u76 76) u117 117)⟩,⟨⟨(R u65 Z854 65),Z5707,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2198,(R (R Z6857 u68 68) u101 101),Z2198,Z2198⟩,Z3425,(R (R (R Z5083 u26 26) u84 84) u90 90)⟩,⟨⟨Z1128,(R (R Z6018 u68 68) u111 111),Z1128,Z1128⟩,⟨Z2413,Z7114,Z2413,Z2413⟩,Z3715,(R Z5280 u107 107)⟩,⟨⟨Z1554,Z6386,Z1554,Z1554⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7557,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R Z4223 u109 109),(R (R (R Z5384 u26 26) u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5390 u26 26) u90 90) u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1577 u15 15),Z6406,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R Z2850 u56 56),(R Z7578 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z4291 u26 26) u90 90)⟩,⟨⟨Z440,(R Z5512 u107 107),Z440,Z440⟩,⟨(R u116 Z1852 116),Z6676,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u116 Z3117 116),(R Z4920 u84 84)⟩,⟨⟨(R Z889 u26 26),(R Z5760 u107 107),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2212,(R (R Z6866 u68 68) u111 111),Z2212,Z2212⟩,Z3437,(R Z5089 u84 84)⟩,⟨⟨(R u7 Z1141 7),Z6056,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2459,(R Z7130 u28 28),Z2459,Z2459⟩,Z3733,(R (R Z5288 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5410 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z1677 1),(R Z6472 u101 101),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2945 57),Z7639,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4772 u76 76)⟩,⟨⟨Z548,Z5567,Z548,Z548⟩,⟨(R u38 Z1937 38),(R (R Z6725 u68 68) u101 101),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u126 Z3205 126),(R (R Z4951 u26 26) u90 90)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5812 u107 107) u117 117),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z2257,(R Z6895 u101 101),Z2257,Z2257⟩,Z3517,(R Z5155 u84 84)⟩,⟨⟨(R u121 Z1274 121),(R Z6184 u75 75),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2585,(R (R Z7217 u28 28) u75 75),Z2585,Z2585⟩,Z3782,(R (R Z5322 u26 26) u90 90)⟩⟩,⟨⟨⟨Z160,Z5436,Z160,Z160⟩,⟨(R Z1761 u102 102),(R (R Z6536 u28 28) u95 95),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2963 121),(R (R Z7745 u28 28) u111 111),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4799 u76 76)⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z5623 u107 107),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R Z2055 u56 56),(R (R Z6796 u28 28) u68 68),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R (R Z3261 u95 95) u111 111) u128 128),(R (R Z5021 u107 107) u109 109)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5871 u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R Z2294 u76 76),Z6978,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3609,(R (R Z5196 u26 26) u90 90)⟩,⟨⟨(R (R Z1390 u75 75) u95 95),(R Z6240 u77 77),(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,⟨(R u116 Z2646 116),(R (R Z7261 u75 75) u95 95),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3837,(R (R (R Z5343 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z5472,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1822,(R Z6600 u95 95),Z1822,Z1822⟩,⟨(R u57 Z3032 57),(R Z7778 u95 95),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4847 u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z5679 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2171,(R (R Z6840 u28 28) u68 68),Z2171,Z2171⟩,Z3375,(R Z5071 u84 84)⟩,⟨⟨Z1112,(R Z5988 u68 68),Z1112,Z1112⟩,⟨(R u62 Z2364 62),(R Z7085 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3658,(R Z5231 u117 117)⟩,⟨⟨(R (R Z1496 u77 77) u95 95),Z6356,(R (R Z1496 u77 77) u95 95),(R (R Z1496 u77 77) u95 95)⟩,⟨Z2735,Z7508,Z2735,Z2735⟩,Z3878,(R (R Z5362 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5395 u26 26) u90 90) u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R Z6416 u95 95),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7589 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z4319⟩,⟨⟨Z484,Z5520,Z484,Z484⟩,⟨(R u116 Z1861 116),Z6688,(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4937 u26 26) u90 90)⟩,⟨⟨(R Z913 u84 84),Z5773,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2245,(R (R Z6878 u68 68) u111 111),Z2245,Z2245⟩,Z3451,(R Z5102 u84 84)⟩,⟨⟨(R u7 Z1148 7),Z6072,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u80 Z2493 80),(R Z7136 u28 28),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3739,Z5301⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5417 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z1700 65),Z6492,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2951 121),Z7707,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4785 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z5586,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u7 Z1981 7),(R Z6737 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3209 126),Z4979⟩,⟨⟨Z976,(R Z5821 u109 109),Z976,Z976⟩,⟨Z2261,Z6900,Z2261,Z2261⟩,Z3531,(R (R Z5163 u84 84) u107 107)⟩,⟨⟨(R Z1282 u90 90),(R (R Z6194 u28 28) u75 75),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u116 Z2599 116),(R Z7227 u75 75),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3787,(R (R Z5327 u26 26) u90 90)⟩⟩,⟨⟨⟨Z164,Z5442,Z164,Z164⟩,⟨Z1787,(R Z6550 u28 28),Z1787,Z1787⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7751 u28 28) u111 111),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4822 u76 76) u117 117)⟩,⟨⟨(R u80 Z692 80),Z5636,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u57 Z2086 57),(R (R Z6808 u28 28) u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3326,(R (R Z5032 u109 109) u117 117)⟩,⟨⟨Z1076,(R Z5930 u101 101),Z1076,Z1076⟩,⟨Z2310,(R Z6993 u28 28),Z2310,Z2310⟩,Z3614,(R (R Z5201 u26 26) u90 90)⟩,⟨⟨Z1427,(R (R Z6254 u28 28) u77 77),Z1427,Z1427⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7274 u75 75),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3860,(R (R Z5347 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5480 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1829,Z6614,Z1829,Z1829⟩,⟨(R u121 Z3046 121),Z7798,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4866 u76 76)⟩,⟨⟨(R u65 Z840 65),Z5692,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2183,(R (R Z6844 u28 28) u68 68),Z2183,Z2183⟩,Z3385,(R (R (R Z5075 u26 26) u84 84) u90 90)⟩,⟨⟨Z1119,(R Z6000 u68 68),Z1119,Z1119⟩,⟨(R u126 Z2386 126),Z7090,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3689,(R Z5243 u117 117)⟩,⟨⟨(R u126 Z1530 126),(R Z6363 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2772,(R (R Z7522 u28 28) u95 95),Z2772,Z2772⟩,Z3883,(R (R Z5376 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1643,Z6434,Z1643,Z1643⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z7593 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R (R (R Z4735 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5544,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1897,Z6700,Z1897,Z1897⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4942 u26 26) u90 90)⟩,⟨⟨Z938,Z5788,Z938,Z938⟩,⟨Z2249,Z6887,Z2249,Z2249⟩,Z3491,(R (R Z5119 u84 84) u109 109)⟩,⟨⟨Z1203,(R Z6104 u75 75),Z1203,Z1203⟩,⟨(R u57 Z2509 57),(R Z7158 u101 101),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3759,Z5312⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5423 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u38 Z1724 38),Z6508,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u121 Z2955 121),(R (R Z7733 u28 28) u95 95),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107)⟩,⟨⟨Z609,Z5596,Z609,Z609⟩,⟨(R u7 Z1990 7),(R (R Z6751 u68 68) u75 75),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3229,(R Z4987 u117 117)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R Z5834 u109 109) u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2280,(R Z6906 u75 75),Z2280,Z2280⟩,Z3547,(R Z5176 u84 84)⟩,⟨⟨Z1358,(R Z6208 u75 75),Z1358,Z1358⟩,⟨Z2629,(R (R Z7249 u28 28) u75 75),Z2629,Z2629⟩,Z3805,(R (R (R Z5332 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5448,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R Z6560 u28 28) u111 111),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨Z3018,(R (R Z7758 u28 28) u101 101),Z3018,Z3018⟩,(R (R Z4829 u76 76) u107 107)⟩,⟨⟨(R Z703 u77 77),(R Z5663 u107 107),(R Z703 u77 77),(R Z703 u77 77)⟩,⟨(R u121 Z2119 121),(R Z6814 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3339,(R Z5038 u117 117)⟩,⟨⟨Z1082,(R (R Z5964 u68 68) u75 75),Z1082,Z1082⟩,⟨Z2320,(R Z6997 u28 28),Z2320,Z2320⟩,Z3620,(R (R Z5206 u26 26) u90 90)⟩,⟨⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z6272 u77 77) u101 101),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z7337 u77 77) u101 101),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3864,(R (R Z5353 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5489,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1839 u52 52),Z6638,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z3059 121),(R Z7824 u111 111),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R (R Z4879 u76 76) u109 109) u117 117)⟩,⟨⟨(R u65 Z849 65),Z5701,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2188,(R (R Z6851 u68 68) u95 95),Z2188,Z2188⟩,Z3413,(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109)⟩,⟨⟨Z1125,(R Z6012 u68 68),Z1125,Z1125⟩,⟨Z2402,(R Z7097 u28 28),Z2402,Z2402⟩,Z3710,Z5256⟩,⟨⟨(R u126 Z1542 126),Z6374,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z7527 u28 28),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,(R (R Z4059 u26 26) u90 90),(R (R Z5381 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1654 u95 95) u128 128),(R Z6454 u28 28),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨(R u57 Z2939 57),Z7607,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90)⟩,⟨⟨(R Z514 u15 15),(R Z5559 u109 109),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u38 Z1931 38),(R Z6719 u68 68),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u126 Z3197 126),(R (R Z4946 u26 26) u90 90)⟩,⟨⟨Z958,(R Z5800 u107 107),Z958,Z958⟩,⟨Z2253,(R Z6891 u28 28),Z2253,Z2253⟩,Z3505,(R (R Z5148 u84 84) u107 107)⟩,⟨⟨(R u120 Z1223 120),(R Z6160 u111 111),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2542 121),(R Z7204 u75 75),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3775,(R (R (R Z5318 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5430,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1752,(R Z6522 u111 111),Z1752,Z1752⟩,⟨(R u121 Z2959 121),(R Z7741 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R (R Z4794 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z625 u15 15),Z5615,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u7 Z1996 7),(R (R Z6760 u68 68) u75 75),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3234 u64 64),(R Z4994 u109 109)⟩,⟨⟨Z1046,Z5852,Z1046,Z1046⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R Z6926 u77 77) u101 101),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3575,(R Z5192 u84 84)⟩,⟨⟨(R Z1364 u28 28),(R Z6218 u75 75),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2637 u52 52),(R (R Z7253 u28 28) u75 75),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3825,(R (R (R Z5336 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5466,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z6584 u95 95),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u57 Z3022 57),(R (R Z7763 u28 28) u111 111),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4837 u76 76)⟩,⟨⟨(R u80 Z800 80),Z5671,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z2161,(R Z6832 u68 68),Z2161,Z2161⟩,Z3353,(R (R (R Z5057 u26 26) u84 84) u90 90)⟩,⟨⟨(R Z1102 u30 30),(R Z5978 u68 68),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z7049 u75 75),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3649,(R Z5226 u107 107)⟩,⟨⟨Z1461,(R Z6292 u77 77),Z1461,Z1461⟩,⟨Z2722,Z7489,Z2722,Z2722⟩,Z3874,(R (R Z5357 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5502,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1846,(R Z6660 u101 101),Z1846,Z1846⟩,(R (R Z3094 u28 28) u64 64),(R Z4903 u76 76)⟩,⟨⟨(R u65 Z856 65),(R (R Z5753 u107 107) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2202,(R Z6858 u68 68),Z2202,Z2202⟩,Z3427,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117)⟩,⟨⟨(R u7 Z1132 7),(R (R Z6020 u68 68) u111 111),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2418,(R Z7118 u28 28),Z2418,Z2418⟩,Z3716,(R Z5283 u107 107)⟩,⟨⟨Z1557,(R Z6390 u111 111),Z1557,Z1557⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7561 u111 111),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R (R Z4263 u26 26) u90 90),(R (R (R Z5385 u26 26) u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z5391 u26 26) u90 90) u109 109),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1578 u15 15),Z6408,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2851,Z7581,Z2851,Z2851⟩,(R (R Z4295 u26 26) u90 90)⟩,⟨⟨Z453,(R Z5513 u109 109),Z453,Z453⟩,⟨Z1855,(R Z6678 u111 111),Z1855,Z1855⟩,(R Z3120 u128 128),(R (R Z4921 u26 26) u90 90)⟩,⟨⟨Z897,(R Z5761 u109 109),Z897,Z897⟩,⟨Z2242,(R (R Z6869 u68 68) u101 101),Z2242,Z2242⟩,Z3439,(R (R Z5093 u84 84) u107 107)⟩,⟨⟨(R u7 Z1143 7),Z6057,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2475 u64 64),(R Z7132 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3735,(R Z5294 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5411 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z1678 1),Z6476,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2948 57),(R Z7648 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4775 u76 76) u107 107)⟩,⟨⟨Z550,(R Z5568 u117 117),Z550,Z550⟩,⟨(R u38 Z1945 38),(R Z6726 u68 68),(R u38 Z1945 38),(R u38 Z1945 38)⟩,(R u126 Z3206 126),Z4953⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5813 u107 107) u117 117),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2258,Z6896,Z2258,Z2258⟩,Z3519,(R Z5156 u84 84)⟩,⟨⟨(R u121 Z1276 121),(R Z6188 u75 75),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2586 u52 52),(R Z7219 u75 75),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3783,(R (R (R Z5323 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨Z161,Z5438,Z161,Z161⟩,⟨(R Z1763 u102 102),(R Z6538 u28 28),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2964 121),(R (R Z7748 u28 28) u101 101),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4800 u76 76)⟩,⟨⟨(R u80 Z689 80),(R Z5624 u107 107),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u120 Z2073 120),(R Z6799 u68 68),(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3318,(R Z5022 u107 107)⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5878,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z2297,(R Z6982 u28 28),Z2297,Z2297⟩,Z3610,(R (R Z5198 u26 26) u90 90)⟩,⟨⟨(R Z1391 u75 75),(R Z6244 u77 77),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u116 Z2647 116),(R (R (R Z7262 u75 75) u95 95) u111 111),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3854,(R (R (R Z5344 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5474 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1823,Z6602,Z1823,Z1823⟩,⟨(R u57 Z3033 57),(R (R Z7779 u95 95) u111 111),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4859 u76 76) u107 107)⟩,⟨⟨(R u1 Z823 1),(R (R Z5683 u109 109) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2173,(R (R Z6841 u28 28) u68 68),Z2173,Z2173⟩,Z3378,(R Z5072 u84 84)⟩,⟨⟨Z1113,(R (R Z5990 u28 28) u68 68),Z1113,Z1113⟩,⟨(R u62 (R u38 Z2365 38) 62),Z7087,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3663,(R Z5239 u109 109)⟩,⟨⟨(R (R Z1497 u77 77) u95 95),Z6358,(R (R Z1497 u77 77) u95 95),(R (R Z1497 u77 77) u95 95)⟩,⟨Z2740,(R Z7512 u28 28),Z2740,Z2740⟩,Z3880,(R (R (R Z5373 u26 26) u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5396 u26 26) u90 90) u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6422,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7590 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R Z4483 u109 109)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5522,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1866 u68 68),(R Z6690 u111 111),(R Z1866 u68 68),(R Z1866 u68 68)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4938 u26 26) u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5777,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2246,(R Z6880 u68 68),Z2246,Z2246⟩,Z3454,(R (R Z5107 u84 84) u109 109)⟩,⟨⟨(R u7 Z1149 7),(R Z6080 u101 101),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u80 Z2495 80),(R Z7146 u101 101),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3754,Z5302⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5418,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z1701 65),(R Z6500 u95 95),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2952 121),Z7708,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R (R Z4786 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z570 u28 28),Z5588,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u7 Z1984 7),(R (R Z6738 u28 28) u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u126 Z3210 126) u128 128),(R Z4982 u107 107)⟩,⟨⟨Z982,(R Z5822 u109 109),Z982,Z982⟩,⟨Z2262,(R Z6903 u75 75),Z2262,Z2262⟩,Z3534,(R (R Z5164 u84 84) u107 107)⟩,⟨⟨Z1341,(R (R Z6196 u28 28) u75 75),Z1341,Z1341⟩,⟨(R u116 Z2602 116),(R (R Z7238 u28 28) u75 75),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3789,(R (R Z5328 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5444,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1788,(R Z6554 u28 28),Z1788,Z1788⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7753 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4825 u76 76)⟩,⟨⟨(R u80 Z693 80),Z5646,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u57 Z2089 57),(R Z6810 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3328,(R Z5035 u109 109)⟩,⟨⟨Z1077,(R Z5942 u111 111),Z1077,Z1077⟩,⟨Z2313,(R Z6994 u28 28),Z2313,Z2313⟩,Z3615,(R (R Z5202 u26 26) u90 90)⟩,⟨⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z6256 u28 28) u77 77),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u116 Z2694 116),(R (R Z7278 u75 75) u101 101),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3861,(R (R (R Z5348 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z5481 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1831,(R Z6632 u101 101),Z1831,Z1831⟩,⟨(R u121 Z3048 121),Z7799,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4869 u76 76) u107 107)⟩,⟨⟨(R u65 Z843 65),Z5696,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2185,(R (R (R Z6845 u28 28) u68 68) u111 111),Z2185,Z2185⟩,Z3386,(R (R (R Z5076 u26 26) u84 84) u90 90)⟩,⟨⟨Z1121,(R Z6002 u68 68),Z1121,Z1121⟩,⟨(R u126 Z2390 126),Z7091,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3696,Z5248⟩,⟨⟨(R u126 Z1535 126),(R Z6364 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2777 62),(R Z7523 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3884,(R (R Z5377 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5401 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u80 Z1644 80),(R Z6438 u111 111),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R (R Z7594 u28 28) u111 111),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R Z4739 u76 76)⟩,⟨⟨(R Z491 u90 90),(R (R Z5551 u107 107) u109 109),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u38 Z1925 38),(R Z6708 u111 111),(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u62 Z3181 62),(R (R (R Z4943 u26 26) u90 90) u107 107)⟩,⟨⟨Z940,(R (R (R Z5792 u107 107) u109 109) u117 117),Z940,Z940⟩,⟨Z2250,Z6888,Z2250,Z2250⟩,Z3498,(R Z5128 u84 84)⟩,⟨⟨(R Z1205 u56 56),(R Z6108 u77 77),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2512 57),Z7163,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3760,(R (R Z5314 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5426,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1726,(R Z6512 u101 101),Z1726,Z1726⟩,⟨(R u121 Z2956 121),(R (R Z7734 u28 28) u95 95),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109)⟩,⟨⟨(R Z620 u15 15),Z5597,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u7 Z1992 7),(R (R Z6753 u68 68) u75 75),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3231,Z4990⟩,⟨⟨Z1023,(R Z5837 u109 109),Z1023,Z1023⟩,⟨Z2282,(R Z6909 u75 75),Z2282,Z2282⟩,Z3550,(R Z5182 u84 84)⟩,⟨⟨Z1360,(R (R Z6212 u75 75) u101 101),Z1360,Z1360⟩,⟨Z2632,(R (R Z7250 u28 28) u75 75),Z2632,Z2632⟩,Z3806,(R (R Z5333 u26 26) u90 90)⟩⟩,⟨⟨⟨Z247,Z5452,Z247,Z247⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z6566 u28 28),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u57 Z3019 57),(R Z7759 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4831 u76 76)⟩,⟨⟨(R u80 (R u79 Z787 79) 80),Z5665,(R u80 (R u79 Z787 79) 80),(R u80 (R u79 Z787 79) 80)⟩,⟨Z2136,(R Z6818 u68 68),Z2136,Z2136⟩,Z3341,Z5040⟩,⟨⟨Z1088,(R (R Z5968 u68 68) u77 77),Z1088,Z1088⟩,⟨Z2348,Z7018,Z2348,Z2348⟩,Z3642,(R (R Z5207 u26 26) u90 90)⟩,⟨⟨(R (R Z1445 u76 76) u84 84),(R Z6276 u77 77),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R Z7354 u28 28) u77 77),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3866,(R (R (R Z5354 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨Z387,Z5492,Z387,Z387⟩,⟨(R Z1842 u52 52),(R Z6642 u111 111),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z3071,(R Z7827 u111 111),Z3071,Z3071⟩,(R (R Z4885 u76 76) u117 117)⟩,⟨⟨(R u65 Z851 65),(R Z5703 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2194,(R (R Z6852 u68 68) u95 95),Z2194,Z2194⟩,Z3422,(R (R (R Z5081 u26 26) u84 84) u90 90)⟩,⟨⟨Z1126,(R Z6014 u68 68),Z1126,Z1126⟩,⟨Z2404,Z7103,Z2404,Z2404⟩,Z3712,(R Z5268 u107 107)⟩,⟨⟨(R u126 Z1546 126),(R Z6380 u101 101),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2790 62),Z7547,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R (R Z4127 u26 26) u84 84) u90 90),(R (R (R (R Z5382 u26 26) u90 90) u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5406 u26 26) u90 90),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1659,(R Z6456 u28 28),Z1659,Z1659⟩,⟨(R u57 Z2940 57),Z7608,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4759 u76 76) u84 84) u107 107)⟩,⟨⟨(R Z515 u15 15),(R Z5560 u109 109),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u38 Z1933 38),(R Z6720 u68 68),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u126 Z3198 126),(R (R Z4947 u26 26) u90 90)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5801 u107 107),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z2254,(R Z6892 u95 95),Z2254,Z2254⟩,Z3509,(R (R Z5149 u84 84) u109 109)⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),Z6168,(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2560,(R (R Z7205 u28 28) u75 75),Z2560,Z2560⟩,Z3776,(R (R (R Z5319 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5431,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1758,(R Z6524 u111 111),Z1758,Z1758⟩,⟨(R u121 Z2960 121),(R (R Z7742 u28 28) u101 101),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117)⟩,⟨⟨Z652,(R Z5618 u107 107),Z652,Z652⟩,⟨(R u7 Z1997 7),(R (R (R Z6769 u28 28) u68 68) u77 77),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3258 u111 111) u128 128),Z4995⟩,⟨⟨Z1047,(R Z5858 u117 117),Z1047,Z1047⟩,⟨(R (R Z2291 u76 76) u107 107),Z6955,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3579,(R (R Z5193 u26 26) u90 90)⟩,⟨⟨(R Z1365 u28 28),(R (R Z6222 u75 75) u111 111),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u116 Z2642 116),(R (R (R Z7254 u28 28) u75 75) u111 111),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3830,(R (R Z5338 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z5467,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1818,(R Z6586 u95 95),Z1818,Z1818⟩,⟨(R u57 Z3029 57),(R Z7765 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4839 u76 76)⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),(R Z5673 u107 107),(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,⟨Z2162,(R Z6834 u68 68),Z2162,Z2162⟩,Z3355,(R Z5059 u84 84)⟩,⟨⟨Z1103,(R Z5980 u68 68),Z1103,Z1103⟩,⟨(R u62 Z2358 62),Z7082,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3651,(R Z5227 u109 109)⟩,⟨⟨Z1464,Z6350,Z1464,Z1464⟩,⟨Z2723,(R Z7491 u28 28),Z2723,Z2723⟩,Z3875,(R (R Z5358 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z5505 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u116 Z1847 116),(R (R Z6664 u101 101) u111 111),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z4905 u26 26) u84 84) u90 90)⟩,⟨⟨Z864,(R Z5754 u107 107),Z864,Z864⟩,⟨Z2207,(R Z6859 u68 68),Z2207,Z2207⟩,Z3428,(R (R (R Z5086 u26 26) u84 84) u90 90)⟩,⟨⟨(R u7 Z1135 7),(R Z6028 u68 68),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2425 u15 15),Z7124,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3719,(R Z5285 u109 109)⟩,⟨⟨Z1560,(R Z6392 u111 111),Z1560,Z1560⟩,⟨(R u126 Z2816 126),(R Z7568 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4275 u26 26) u90 90),(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19622 ok19622)
