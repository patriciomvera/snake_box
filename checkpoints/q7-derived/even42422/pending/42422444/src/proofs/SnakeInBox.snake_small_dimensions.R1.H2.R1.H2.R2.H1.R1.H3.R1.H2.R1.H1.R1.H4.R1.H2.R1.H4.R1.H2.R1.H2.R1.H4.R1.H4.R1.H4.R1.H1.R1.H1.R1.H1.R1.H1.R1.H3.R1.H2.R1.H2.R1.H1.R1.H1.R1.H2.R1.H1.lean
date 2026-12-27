import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s21647 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1130496975964553252) (lf 155653) (lf 155653)) (node (lf 105015777091735) (lf 7969885242734605287460) (lf 105015777091735) (lf 105015777091735)) (lf 123709958095064) (lf 3408249)) (node (node (lf 1543675923) (lf 747678904554258440) (lf 1543675923) (lf 1543675923)) (node (lf 13624729795) (lf 909835988728627270) (lf 13624729795) (lf 13624729795)) (lf 8523735119) (lf 1409068)) (node (node (lf 990878240020267148) (lf 999907975236206600) (lf 990878240020267148) (lf 990878240020267148)) (lf 5302214727) (lf 1941725) (lf 9371900862525073948744)) (node (node (lf 3288653833) (lf 7305793440084505690132) (lf 3288653833) (lf 3288653833)) (lf 14564368585) (lf 3375413) (lf 137999715434504))) (node (node (node (lf 4630618117) (lf 1130534359494672422) (lf 4630618117) (lf 4630618117)) (node (lf 16711622839) (lf 909828290939273254) (lf 16711622839) (lf 16711622839)) (lf 15369789637) (lf 3383707)) (node (node (lf 14295408787) (lf 891797393312530440) (lf 14295408787) (lf 14295408787)) (node (lf 8412670170696942895236) (lf 8781541996272953114686) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 203417570787410) (lf 9150620983040286703660)) (node (node (lf 12819095707) (lf 7453151215494289850380) (lf 12819095707) (lf 12819095707)) (lf 8781650092566125297862) (lf 1148555360443678942) (lf 139652204838996)) (node (node (lf 11068532857727317475340) (lf 101165404782618) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 122610245066955) (lf 3547567) (lf 137998104789004))) (node (node (node (lf 1206980094371930116) (lf 138003608223792) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 96114251527134608588390430) (lf 101166478655530) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 16577781927) (lf 8043681221830785957916)) (node (node (lf 14563860629) (lf 101166210138120) (lf 14563860629) (lf 14563860629)) (node (lf 40136939708425) (lf 8781560015069509140550) (lf 40136939708425) (lf 40136939708425)) (lf 2040053) (lf 125356540198966)) (node (node (lf 15235063971) (lf 891789696731185164) (lf 15235063971) (lf 15235063971)) (lf 14295916739) (lf 3260681) (lf 136354743648356)) (node (node (lf 3154468903) (lf 936839987327189024) (lf 3154468903) (lf 3154468903)) (lf 14832853205) (lf 3260753) (lf 137998776008726))) (node (node (node (lf 1695919) (lf 1130517869235929162) (lf 1695919) (lf 1695919)) (node (lf 175926223028272) (lf 130854232637488) (lf 175926223028272) (lf 175926223028272)) (lf 7315480619) (lf 7379517379178834346028)) (node (node (lf 981871590655615122) (lf 114361557975048) (lf 981871590655615122) (lf 981871590655615122)) (lf 14564270277) (lf 2039929) (lf 123158187999296)) (node (node (lf 1026915284114751620) (lf 7969687075554907602964) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 121510330671253) (lf 3326231) (lf 136354475212896)) (node (node (lf 4362477585) (lf 828753601907441700) (lf 4362477585) (lf 4362477585)) (lf 1144037465621479630) (lf 3424613) (lf 1130512368456482842)))) (node (node (node (node (lf 1335429) (lf 1130525563267301412) (lf 1335429) (lf 1335429)) (node (lf 105015642841239) (lf 8191327236412815376420) (lf 105015642841239) (lf 105015642841239)) (lf 1859683) (lf 3506553)) (node (node (lf 10403094675) (lf 882786895388639240) (lf 10403094675) (lf 10403094675)) (node (lf 15235375299) (lf 1071965575314260038) (lf 15235375299) (lf 15235375299)) (lf 17114718415) (lf 136350985551916)) (node (node (lf 1302559) (lf 1071975465952673800) (lf 1302559) (lf 1302559)) (lf 7449731143) (lf 2089087) (lf 139651399532616)) (node (node (lf 385067) (lf 6125012669280108625942) (lf 385067) (lf 385067)) (lf 16711885001) (lf 3522869) (lf 16845832200))) (node (node (node (lf 13221601413) (lf 1130511270018580522) (lf 13221601413) (lf 13221601413)) (node (lf 21072691242) (lf 1071957877524906022) (lf 21072691242) (lf 21072691242)) (lf 15369543845) (lf 981879282806915079)) (node (node (lf 14295408773) (lf 3221487624) (lf 14295408773) (lf 14295408773)) (node (lf 12027628456416746422278) (lf 8191327250706466537534) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 2007219) (lf 8486367065097252634678)) (node (node (lf 14966841503) (lf 8781316788803793485836) (lf 14966841503) (lf 14966841503)) (lf 1513262256791076880) (lf 3187075) (lf 1884262)) (node (node (lf 103915460010125) (lf 936833390257373210) (lf 103915460010125) (lf 103915460010125)) (lf 9224371956933029675210) (lf 3162439) (lf 1130488178797658132))) (node (node (node (lf 95118293049477) (lf 138002266783818) (lf 95118293049477) (lf 95118293049477)) (node (lf 140200686117039) (lf 891813892698193962) (lf 140200686117039) (lf 140200686117039)) (lf 1892581) (lf 119857237147676)) (node (node (lf 14496743572) (lf 972868784883023880) (lf 14496743572) (lf 14496743572)) (node (lf 48933703852101) (lf 8781650087062056714310) (lf 48933703852101) (lf 48933703852101)) (lf 8523817079) (lf 9150566945342316298294)) (node (node (lf 12013887651) (lf 828753600296828940) (lf 12013887651) (lf 12013887651)) (lf 981901281160872082) (lf 3244301) (lf 139654620758136)) (node (node (lf 7449468967) (lf 108863999754272) (lf 7449468967) (lf 7449468967)) (lf 14832803997) (lf 3490133) (lf 1130514567211335702))) (node (node (node (lf 2214731789) (lf 1130534362313244752) (lf 2214731789) (lf 2214731789)) (node (lf 106115624304824) (lf 909835981346619440) (lf 106115624304824) (lf 106115624304824)) (lf 1630363545496207434) (lf 105564659515436)) (node (node (lf 1286173) (lf 882809985133166600) (lf 1286173) (lf 1286173)) (lf 6107553867) (lf 25233924184) (lf 8265096213702441074752)) (node (node (lf 1368103) (lf 882786895388737556) (lf 1368103) (lf 1368103)) (lf 9003002017000365523092) (lf 3277083) (lf 9371954915616207143002)) (node (node (lf 100067571941522) (lf 101166076002340) (lf 100067571941522) (lf 100067571941522)) (lf 1144037465621381278) (lf 3539303) (lf 1130534358689366042)))) (node (node (node (node (lf 1597603) (lf 134702523793446) (lf 1597603) (lf 1597603)) (node (lf 7010591510958326464662) (lf 101166210220070) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15369789635) (lf 3375485)) (node (node (lf 12013723795) (lf 82465519747080) (lf 12013723795) (lf 12013723795)) (node (lf 11953868501719538221060) (lf 999917876880851032) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1144045712428351662) (lf 125355869110316)) (node (node (lf 6375612447) (lf 6051198665889813790732) (lf 6375612447) (lf 6375612447)) (lf 14966989007) (lf 1720444884563640414) (lf 9371954905720602493000)) (node (node (lf 11544125602) (lf 891795194289324054) (lf 11544125602) (lf 11544125602)) (lf 51133398278219) (lf 3359035) (lf 138002265882632))) (node (node (node (lf 882795696851353733) (lf 1130525563669954602) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 12953559197) (lf 7969876236634862157862) (lf 12953559197) (lf 12953559197)) (lf 13208400242012121219110) (lf 8412490002516081475612)) (node (node (lf 10256632915856606773254) (lf 111055640723464) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 113263121064130) (lf 7969885260326791331908) (lf 113263121064130) (lf 113263121064130)) (lf 2023603) (lf 116560447045686)) (node (node (lf 10625612834976808796176) (lf 7231817308207136849932) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 15101206735) (lf 3318163) (lf 125358956118106)) (node (node (lf 1062944631225090188) (lf 891813891624452122) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1810525) (lf 3162443) (lf 137998641790996))) (node (node (node (lf 94568470151309) (lf 1130514569895690302) (lf 94568470151309) (lf 94568470151309)) (node (lf 864796144030826654) (lf 8781505956480817807402) (lf 864796144030826654) (lf 864796144030826654)) (lf 16711999689) (lf 136349911810076)) (node (node (lf 14497022100) (lf 107756703318024) (lf 14497022100) (lf 14497022100)) (lf 114912455614661) (lf 8523800631) (lf 8486529194683838267446)) (node (node (lf 368677) (lf 7453376395475658784780) (lf 368677) (lf 368677)) (lf 12544200349672429731860) (lf 3211535) (lf 139652204838996)) (node (node (lf 16040452267) (lf 999903577189629984) (lf 16040452267) (lf 16040452267)) (lf 12913288357382577569822) (lf 3391835) (lf 137999044313114))) (node (node (node (lf 3288473609) (lf 76967961526280) (lf 3288473609) (lf 3288473609)) (node (lf 1597507) (lf 1071965570347876400) (lf 1597507) (lf 1597507)) (lf 892973) (lf 8486367059599694495788)) (node (node (lf 18143888187405) (lf 891820483057057800) (lf 18143888187405) (lf 18143888187405)) (lf 14631420107) (lf 2089211) (lf 9150566950839874437184)) (node (node (lf 88859811120685952352403462) (lf 6125057704176870785044) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 66526963769429) (lf 3277089) (lf 9150621011627589025888)) (node (node (lf 1499191) (lf 882806693040783396) (lf 1499191) (lf 1499191)) (lf 53332690018337) (lf 3244399) (lf 16844718112)))) (node (node (node (node (lf 1409359877) (lf 1130512369261789222) (lf 1409359877) (lf 1409359877)) (node (lf 9076653869361651826838) (lf 1071947978161651750) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1876069) (lf 3473789)) (node (node (lf 7748434236364146507923) (lf 891795194289242120) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125908377182341) (lf 7969876249829001691198) (lf 125908377182341) (lf 125908377182341)) (lf 15973843152) (lf 9150593961442522431532)) (node (node (lf 4228112407) (lf 828743704692031500) (lf 4228112407) (lf 4228112407)) (lf 16040714443) (lf 140204310388959) (lf 123159530176596)) (node (node (lf 26941055131661) (lf 7674728322658879438870) (lf 26941055131661) (lf 26941055131661)) (lf 50033349713947) (lf 3350935) (lf 138004682096648))) (node (node (node (lf 581639) (lf 138001997414448) (lf 581639) (lf 581639)) (node (lf 4362592311) (lf 8191246172719034187814) (lf 4362592311) (lf 4362592311)) (lf 16577847527) (lf 100066027552796)) (node (node (lf 12282159251) (lf 891802890870751240) (lf 12282159251) (lf 12282159251)) (node (lf 126457663250626) (lf 8191291225207982391364) (lf 126457663250626) (lf 126457663250626)) (lf 1859795) (lf 136351656640566)) (node (node (lf 2886000675) (lf 738667307118886924) (lf 2886000675) (lf 2886000675)) (lf 1008921229322158224) (lf 3383707) (lf 125359358771296)) (node (node (lf 3288719403) (lf 90163174998048) (lf 3288719403) (lf 3288719403)) (lf 6510321749) (lf 3342667) (lf 137998775877654))) (node (node (node (lf 1433745) (lf 1130514570432561222) (lf 1433745) (lf 1433745)) (node (lf 9371810785588483047582) (lf 108863999754288) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 2040009) (lf 123155772080156)) (node (node (lf 10404368998033204142098) (lf 104465953177608) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 14027399367) (lf 16712130743) (lf 8265042170506912530496)) (node (node (lf 125905692565667) (lf 828747003763834900) (lf 125905692565667) (lf 125905692565667)) (lf 121510330785989) (lf 3326223) (lf 136354072559706)) (node (node (lf 1071961176664260774) (lf 936857579513495584) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 140202833862863) (lf 3490145) (lf 137999044444186))) (node (node (node (lf 5436219409) (lf 891789696731021320) (lf 5436219409) (lf 5436219409)) (node (lf 13356277955) (lf 1071961177267748926) (lf 13356277955) (lf 13356277955)) (lf 15906676909) (lf 109962706092076)) (node (node (lf 103914386186381) (lf 1071964470836232200) (lf 103914386186381) (lf 103914386186381)) (lf 5436465227) (lf 2056429) (lf 1638472)) (node (node (lf 126456052375714) (lf 891794094777827348) (lf 126456052375714) (lf 126456052375714)) (lf 1549304248956297288) (lf 3260711) (lf 137998641561608)) (node (node (lf 1396180759832092694) (lf 1071957877390688292) (lf 1396180759832092694) (lf 1396180759832092694)) (lf 123710025212121) (lf 3359091) (lf 138002668584992))))) (node (node (node (node (node (lf 548883) (lf 137999715532836) (lf 548883) (lf 548883)) (node (lf 101717107859607) (lf 8191246171619522560036) (lf 101717107859607) (lf 101717107859607)) (lf 123709958095056) (lf 3424633)) (node (node (lf 1812111379) (lf 81367081844744) (lf 1812111379) (lf 1812111379)) (node (lf 14161600707) (lf 936857586492899398) (lf 14161600707) (lf 14161600707)) (lf 69826438291535) (lf 119858310889516)) (node (node (lf 990895282651873428) (lf 1071965570347876360) (lf 990895282651873428) (lf 990895282651873428)) (lf 6375989323) (lf 1941693) (lf 123158724870216)) (node (node (lf 3288637449) (lf 7674728321559367811092) (lf 3288637449) (lf 3288637449)) (lf 16711885013) (lf 3391797) (lf 137999849668616))) (node (node (node (lf 4630683653) (lf 138000118186026) (lf 4630683653) (lf 4630683653)) (node (lf 16711688377) (lf 936849888703545382) (lf 16711688377) (lf 16711688377)) (lf 15369789605) (lf 3408255)) (node (node (lf 117108525670547) (lf 90162369658888) (lf 117108525670547) (lf 117108525670547)) (node (lf 1026937276495052932) (lf 7969903271426765963326) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2023669) (lf 9371981911925203976236)) (node (node (lf 14966579355) (lf 7674512144379207122956) (lf 14966579355) (lf 14966579355)) (lf 1712209) (lf 1148555360443678910) (lf 1785946)) (node (node (lf 103915460059301) (lf 855768595756744730) (lf 103915460059301) (lf 103915460059301)) (lf 122610245066907) (lf 3195205) (lf 1130494775330652172))) (node (node (node (lf 1206988890464952324) (lf 138004682096688) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 106115691372719) (lf 891806189405732906) (lf 106115691372719) (lf 106115691372719)) (lf 15503777959) (lf 8486403079600620503068)) (node (node (lf 14564139159) (lf 882796790993436680) (lf 14564139159) (lf 14564139159)) (node (lf 48933703852103) (lf 7969930297422576746566) (lf 48933703852103) (lf 48933703852103)) (lf 2007269) (lf 126456051843126)) (node (node (lf 11476983971) (lf 936825693675978764) (lf 11476983971) (lf 11476983971)) (lf 14295916691) (lf 3326217) (lf 139653278580836)) (node (node (lf 4228243499) (lf 891806189405683744) (lf 4228243499) (lf 4228243499)) (lf 14832853149) (lf 3342673) (lf 138001058545686))) (node (node (node (lf 113261375897744) (lf 1130525565817438282) (lf 113261375897744) (lf 113261375897744)) (node (lf 175926223028256) (lf 891820483057057840) (lf 175926223028256) (lf 175926223028256)) (lf 7449894987) (lf 100067101294636)) (node (node (lf 119857371906203) (lf 118759604551688) (lf 119857371906203) (lf 119857371906203)) (lf 14564335817) (lf 206716307161176) (lf 125357211287616)) (node (node (lf 125355399856260) (lf 738671705165398036) (lf 125355399856260) (lf 125355399856260)) (lf 9003002018649834406084) (lf 3162395) (lf 139653010145376)) (node (node (lf 11215908654132681342992) (lf 7305658340891777351716) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1008928926708908190) (lf 3457381) (lf 1130514567479771162)))) (node (node (node (node (lf 1597573) (lf 1130534359360454692) (lf 1597573) (lf 1597573)) (node (lf 100617327796375) (lf 8781623046772594769956) (lf 100617327796375) (lf 100617327796375)) (lf 6913040483) (lf 3539321)) (node (node (lf 12013707411) (lf 891794094777597960) (lf 12013707411) (lf 12013707411)) (node (lf 8338874188302428700867) (lf 972888582535184458) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 17114718383) (lf 139649520484396)) (node (node (lf 2214846491) (lf 5534689831825006821388) (lf 2214846491) (lf 2214846491)) (lf 7449862223) (lf 69826975227967) (lf 8265123239698251857992)) (node (node (lf 96218878664867) (lf 7010456384819777716246) (lf 96218878664867) (lf 96218878664867)) (lf 1117015867454554312) (lf 3359031) (lf 138001460477960))) (node (node (node (lf 11074183301) (lf 1130512369530224682) (lf 11074183301) (lf 11074183301)) (node (lf 21072691226) (lf 7969849215037097885734) (lf 21072691226) (lf 21072691226)) (lf 9003074083391570215076) (lf 1116987273641295879)) (node (node (lf 117108525670533) (lf 12348293128) (lf 117108525670533) (lf 117108525670533)) (node (lf 98531217785703672605851654) (lf 8781623061066245931070) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2056439) (lf 9371810780636921724982)) (node (node (lf 999903581552459926) (lf 6051225687487578062860) (lf 999903581552459926) (lf 999903581552459926)) (lf 12396644407632502259728) (lf 3195139) (lf 2031736)) (node (node (lf 130303739076749) (lf 972862187813208090) (lf 130303739076749) (lf 130303739076749)) (lf 9224371956933029675162) (lf 3227975) (lf 137998641659924))) (node (node (node (lf 774704907479523460) (lf 138003608961118) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 140200686117023) (lf 972878685991010346) (lf 140200686117023) (lf 140200686117023)) (lf 16711999717) (lf 123155772080156)) (node (node (lf 118759605059732) (lf 101166478606344) (lf 118759605059732) (lf 118759605059732)) (node (lf 44535120437257) (lf 8191291228506517274698) (lf 44535120437257) (lf 44535120437257)) (lf 8121147495) (lf 9371927874227233570870)) (node (node (lf 15235113123) (lf 7305658327697637818380) (lf 15235113123) (lf 15235113123)) (lf 1744981) (lf 3260685) (lf 123159530176596)) (node (node (lf 7449600047) (lf 891817184522125344) (lf 7449600047) (lf 7449600047)) (lf 1826911) (lf 3539285) (lf 1130517865746268182))) (node (node (node (lf 3288473613) (lf 1130534363252768862) (lf 3288473613) (lf 3288473613)) (node (lf 12953567420) (lf 936857579513495600) (lf 12953567420) (lf 12953567420)) (lf 1630363545496207402) (lf 8043645201829859950636)) (node (node (lf 18143888236565) (lf 891817184522125320) (lf 18143888236565) (lf 18143888236565)) (lf 1486237360290619458) (lf 16712130745) (lf 9150539929242110165056)) (node (node (lf 6912532515) (lf 891794094777696276) (lf 6912532515) (lf 6912532515)) (lf 9003002018649834291348) (lf 3178785) (lf 9150621008329054142554)) (node (node (lf 2523172) (lf 891802890870849572) (lf 2523172) (lf 2523172)) (lf 1144036915530023070) (lf 3359083) (lf 137999715434528)))) (node (node (node (node (lf 106663500726404) (lf 138001058676774) (lf 106663500726404) (lf 106663500726404)) (node (lf 9076653869361651925158) (lf 891803990382477350) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15369789603) (lf 3391869)) (node (node (lf 14161207443) (lf 747680004065902600) (lf 14161207443) (lf 14161207443)) (node (lf 11953940559313576148996) (lf 1071978769453793374) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1958125) (lf 136350985551916)) (node (node (lf 2080595991) (lf 6124985642184786214924) (lf 2080595991) (lf 2080595991)) (lf 16040730831) (lf 1720444884563640382) (lf 9372062992111659581512)) (node (node (lf 11678343330) (lf 828753600967917590) (lf 11678343330) (lf 11678343330)) (lf 51133398212635) (lf 3391803) (lf 138002668584968))) (node (node (node (lf 73735) (lf 1130534359763107882) (lf 73735) (lf 73735)) (node (lf 12684992669) (lf 7453376409769309945894) (lf 12684992669) (lf 12684992669)) (lf 16040911075) (lf 9150359765465805717532)) (node (node (lf 1252017190627065862) (lf 114354578259976) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1035941177416278210) (lf 8191246189211708604484) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 2056419) (lf 1490998)) (node (node (lf 10625756950164884652048) (lf 7305604284502109274124) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 15101206729) (lf 3350935) (lf 126458467762266)) (node (node (lf 1062952877763674252) (lf 972878684917268506) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 6510321755) (lf 3195211) (lf 1130514567077117972))) (node (node (node (lf 94568470126724) (lf 1130517868430622782) (lf 94568470126724) (lf 94568470126724)) (node (lf 1144019871287656622) (lf 8781541985277836836906) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 2040037) (lf 139648446742556)) (node (node (lf 1269787) (lf 108856349163528) (lf 1269787) (lf 1269787)) (lf 119310502125765) (lf 7986798647) (lf 9371981917422762115126)) (node (node (lf 6778363941) (lf 8781559983183671934988) (lf 6778363941) (lf 6778363941)) (lf 12544200349672429617172) (lf 3244303) (lf 9371927890719907987540)) (node (node (lf 12819226791) (lf 891820483057057824) (lf 12819226791) (lf 12819226791)) (lf 123710025195727) (lf 3277151) (lf 1130493676758532122))) (node (node (node (lf 5435957257) (lf 738667307118723080) (lf 5435957257) (lf 5435957257)) (node (lf 4765294659) (lf 999917870841004080) (lf 4765294659) (lf 4765294659)) (lf 7315693613) (lf 9150449846254446313516)) (node (node (lf 86322065875085) (lf 936856480001851400) (lf 86322065875085) (lf 86322065875085)) (lf 14631395522) (lf 2056411) (lf 9371927879724791709760)) (node (node (lf 127005338427555) (lf 738671705970737172) (lf 127005338427555) (lf 127005338427555)) (lf 66526426865737) (lf 3293473) (lf 9371981940512506298464)) (node (node (lf 34638307581975) (lf 891813892295540772) (lf 34638307581975) (lf 34638307581975)) (lf 53332689952801) (lf 3285391) (lf 16845832224)))) (node (node (node (node (lf 2483101701) (lf 1130514568285077542) (lf 2483101701) (lf 2483101701)) (node (lf 9076653868811560468630) (lf 855785095410728998) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1603340847750594628) (lf 3506557)) (node (node (lf 1220629) (lf 936831191234035720) (lf 1220629) (lf 1220629)) (node (lf 1026937276696404162) (lf 7674737351848366751806) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 974947) (lf 9371954890327439704108)) (node (node (lf 6375596055) (lf 7010429357724455305228) (lf 6375596055) (lf 6375596055)) (lf 14966972615) (lf 140204310388927) (lf 125358553464916)) (node (node (lf 24741897609229) (lf 7674737329858134196246) (lf 24741897609229) (lf 24741897609229)) (lf 12765570287955625000986) (lf 3408193) (lf 1103463281961631756))) (node (node (node (lf 9740205138888510980100) (lf 138002265882672) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8523358271) (lf 8781541983078813581350) (lf 8523358271) (lf 8523358271)) (lf 16040911047) (lf 9150449837458353291292)) (node (node (lf 12282224791) (lf 936838887815544840) (lf 12282224791) (lf 12282224791)) (node (lf 1646665) (lf 8781623064364780814404) (lf 1646665) (lf 1646665)) (lf 1859763) (lf 139650191573046)) (node (node (lf 11208532131) (lf 747674506507845644) (lf 11208532131) (lf 11208532131)) (lf 1728595) (lf 3178761) (lf 126458870415456)) (node (node (lf 3288719399) (lf 91262686642208) (lf 3288719399) (lf 3288719399)) (lf 6510321693) (lf 3178833) (lf 1130493676490096662))) (node (node (node (lf 1695889) (lf 1130517868967493702) (lf 1695889) (lf 1695889)) (node (lf 1144019320927797406) (lf 111063023042608) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 136354878750920) (lf 125354795368476)) (node (node (lf 120407194837147) (lf 107764488110088) (lf 120407194837147) (lf 120407194837147)) (lf 14564270279) (lf 17114783975) (lf 9150485886046581620800)) (node (node (lf 125905692565637) (lf 7231817312605183361044) (lf 125905692565637) (lf 125905692565637)) (lf 121510330785941) (lf 3162391) (lf 139652607492186)) (node (node (lf 3288719405) (lf 999907975236206624) (lf 3288719405) (lf 3288719405)) (lf 140202833862815) (lf 3514795) (lf 138001058578458))) (node (node (node (lf 14026940557) (lf 693635708220506120) (lf 14026940557) (lf 14026940557)) (node (lf 13624713411) (lf 891820490707484740) (lf 13624713411) (lf 13624713411)) (lf 1957999) (lf 9150485875051465343020)) (node (node (lf 103914386137229) (lf 909835981346619400) (lf 103914386137229) (lf 103914386137229)) (lf 5436465223) (lf 2056413) (lf 123158724870216)) (node (node (lf 126456052433063) (lf 882806691967041556) (lf 126456052433063) (lf 126456052433063)) (lf 136904298930389) (lf 3457325) (lf 137998775795720)) (node (node (lf 105015777091763) (lf 7969849213937586257956) (lf 105015777091763) (lf 105015777091763)) (lf 123710025212113) (lf 3391859) (lf 138003608223776))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1130507971080994852) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 135802102669479) (lf 8781541981979301953572) (lf 135802102669479) (lf 135802102669479)) (lf 123709958062288) (lf 3449251)) (node (node (lf 1812127763) (lf 101165002031112) (lf 1812127763) (lf 1812127763)) (node (lf 15235342531) (lf 972886383511928902) (lf 15235342531) (lf 15235342531)) (lf 13503584176538181550126) (lf 123156845821996)) (node (node (lf 990895282651873420) (lf 972891874627551240) (lf 990895282651873420) (lf 990895282651873420)) (lf 7449731147) (lf 1810621) (lf 125357748158536)) (node (node (lf 1400875) (lf 7674737328758622568468) (lf 1400875) (lf 1400875)) (lf 15101272265) (lf 3424565) (lf 138000118136840))) (node (node (node (lf 10000375941) (lf 138001058709546) (lf 10000375941) (lf 10000375941)) (node (lf 136352328261814) (lf 972878685722574886) (lf 136352328261814) (lf 136352328261814)) (lf 125909316706469) (lf 3441023)) (node (node (lf 10537312389) (lf 91262015504392) (lf 10537312389) (lf 10537312389)) (node (lf 1026937276696404100) (lf 7969930293024530235454) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 2007267) (lf 9372062976718496792620)) (node (node (lf 12819095703) (lf 7969660049559096819724) (lf 12819095703) (lf 12819095703)) (lf 12396644407632502259728) (lf 1148555360443547838) (lf 1835104)) (node (node (lf 95119232770189) (lf 882790193923620890) (lf 95119232770189) (lf 95119232770189)) (lf 122610245001371) (lf 3227973) (lf 1130496974353940492))) (node (node (node (lf 95117487743109) (lf 138001461477438) (lf 95117487743109) (lf 95117487743109)) (node (lf 106115691372703) (lf 855785095679164458) (lf 106115691372703) (lf 106115691372703)) (lf 131407143297191) (lf 116558702215196)) (node (node (lf 14564139157) (lf 891803990382395400) (lf 14564139157) (lf 14564139157)) (node (lf 44535120453641) (lf 8191291226307494019142) (lf 44535120453641) (lf 44535120453641)) (lf 2007253) (lf 136351656640566)) (node (node (lf 12013854883) (lf 972854491231813644) (lf 12013854883) (lf 12013854883)) (lf 14698569923) (lf 3178765) (lf 136354877866086)) (node (node (lf 7449468971) (lf 108856349163552) (lf 7449468971) (lf 7449468971)) (lf 15101305045) (lf 3391829) (lf 1130507970141470742))) (node (node (node (lf 1187857) (lf 1130534361910591562) (lf 1187857) (lf 1187857)) (node (lf 106115691421881) (lf 936856480001851440) (lf 106115691421881) (lf 106115691421881)) (lf 7449698347) (lf 8412535047308448284716)) (node (node (lf 119857237680274) (lf 122058139484168) (lf 119857237680274) (lf 119857237680274)) (lf 972891882211819716) (lf 25233924214) (lf 126456722931776)) (node (node (lf 1026915284114751620) (lf 747678904554356756) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 9003002018649834406036) (lf 3195163) (lf 136354877866086)) (node (node (lf 12282388643) (lf 7969741127546529169444) (lf 12282388643) (lf 12282388643)) (lf 1144037465621479582) (lf 3424615) (lf 1130517866014703642)))) (node (node (node (node (lf 1335443) (lf 1130496976098770982) (lf 1335443) (lf 1335443)) (node (lf 105015642742935) (lf 765703199339659302) (lf 105015642742935) (lf 105015642742935)) (lf 827491) (lf 3187075)) (node (node (lf 14161191059) (lf 936830091722391560) (lf 14161191059) (lf 14161191059)) (node (lf 1613893) (lf 999910180299456586) (lf 1613893) (lf 1613893)) (lf 140203773452495) (lf 116559775957036)) (node (node (lf 2214846487) (lf 5682263784414951669772) (lf 2214846487) (lf 2214846487)) (lf 14027448523) (lf 69826975096895) (lf 9150566955237920948296)) (node (node (lf 95669055742114) (lf 747680004065984534) (lf 95669055742114) (lf 95669055742114)) (lf 1794139) (lf 3424567) (lf 138001863180296))) (node (node (node (lf 13221666949) (lf 1130514568553513002) (lf 13221666949) (lf 13221666949)) (node (lf 21072527386) (lf 7305793449980110340134) (lf 21072527386) (lf 21072527386)) (lf 1892455) (lf 94568469331996)) (node (node (lf 954848892909928580) (lf 107756703186952) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12027736546106405347334) (lf 7453376426261984362564) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 2023651) (lf 109963377180726)) (node (node (lf 53328528793629) (lf 6125012663782550487052) (lf 53328528793629) (lf 53328528793629)) (lf 1513262256791027728) (lf 3252619) (lf 2080894)) (node (node (lf 846771849111306380) (lf 7305649328194964455450) (lf 846771849111306380) (lf 846771849111306380)) (lf 9224371956933029609626) (lf 3260743) (lf 1130494775867523092))) (node (node (node (lf 85771571798148) (lf 138004682702958) (lf 85771571798148) (lf 85771571798148)) (node (lf 140200551833775) (lf 999900283755282474) (lf 140200551833775) (lf 140200551833775)) (lf 2040039) (lf 125354795368476)) (node (node (lf 118759605059732) (lf 891806189405683720) (lf 118759605059732) (lf 118759605059732)) (lf 48933166948361) (lf 8121147447) (lf 8486511180285328752694)) (node (node (lf 8338730055520019054755) (lf 891813890684928012) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 46734814781461) (lf 3326221) (lf 125358553464916)) (node (node (lf 11745452199) (lf 936853181466918944) (lf 11745452199) (lf 11745452199)) (lf 69825498701915) (lf 3178841) (lf 1130525562327777302))) (node (node (node (lf 5435957261) (lf 666609712007053320) (lf 5435957261) (lf 5435957261)) (node (lf 12953567416) (lf 972886377069330480) (lf 12953567416) (lf 12953567416)) (lf 1941613) (lf 8265006130714777223212)) (node (node (lf 18143888236557) (lf 936853181466918920) (lf 18143888236557) (lf 18143888236557)) (lf 119860593516738) (lf 16711884985) (lf 123158187999296)) (node (node (lf 3691372583) (lf 936830091722489876) (lf 3691372583) (lf 3691372583)) (lf 1777753) (lf 3211553) (lf 9371981937213971415130)) (node (node (lf 2523156) (lf 972867685371478052) (lf 2523156) (lf 2523156)) (lf 1843297) (lf 3391851) (lf 137999849668640)))) (node (node (node (node (lf 1089541) (lf 1130507971215212582) (lf 1089541) (lf 1089541)) (node (lf 9076653869361651925142) (lf 909818389160394790) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15504007331) (lf 3416479)) (node (node (lf 12013756563) (lf 855766396733407240) (lf 12013756563) (lf 12013756563)) (node (lf 125908377182403) (lf 7305793463174249873470) (lf 125908377182403) (lf 125908377182403)) (lf 1958097) (lf 139649520484396)) (node (node (lf 4228112411) (lf 6272559594774731063308) (lf 4228112411) (lf 4228112411)) (lf 13893198023) (lf 1720444884563509310) (lf 1736788)) (node (node (lf 1417261) (lf 891795194289455126) (lf 1417261) (lf 1417261)) (lf 52232909905995) (lf 3522875) (lf 138003205521416))) (node (node (node (lf 188423) (lf 16845832240) (lf 188423) (lf 188423)) (node (lf 105565801250972) (lf 7674737338654227218470) (lf 105565801250972) (lf 105565801250972)) (lf 15504007367) (lf 9371720694350722990108)) (node (node (lf 1252030385236402182) (lf 101166075904008) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 126457260597442) (lf 8781541999571487998020) (lf 126457260597442) (lf 126457260597442)) (lf 2056403) (lf 123157516910646)) (node (node (lf 87046201075363972919820304) (lf 7674539165976971395084) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 14027399313) (lf 3449251) (lf 136354072559706)) (node (node (lf 1062952877763625100) (lf 1071957876719599642) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 6241869909) (lf 3244363) (lf 1130534358286712852))) (node (node (node (lf 9961593105864873607174) (lf 1130525565012131902) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1144019871287656606) (lf 104465953177648) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 1876169) (lf 116558702215196)) (node (node (lf 6107144219) (lf 114354578391048) (lf 6107144219) (lf 6107144219)) (lf 13490512069) (lf 17114800375) (lf 7822320312737077985344)) (node (node (lf 827429) (lf 6051225691885624573972) (lf 827429) (lf 827429)) (lf 119311307530437) (lf 3260687) (lf 9371954912317672259668)) (node (node (lf 16040452263) (lf 936856480001851424) (lf 16040452263) (lf 16040452263)) (lf 140202833862875) (lf 3318163) (lf 1130494776270176282))) (node (node (node (lf 3288604689) (lf 747674506507681800) (lf 3288604689) (lf 3288604689)) (node (lf 5033730115) (lf 1071975465952673840) (lf 5033730115) (lf 5033730115)) (lf 1941733) (lf 9371810775139363586092)) (node (node (lf 103914386186389) (lf 972885277557686280) (lf 103914386186389) (lf 103914386186389)) (lf 119860593516738) (lf 893021) (lf 9150593972437638709312)) (node (node (lf 100067236438178) (lf 747678905225494548) (lf 100067236438178) (lf 100067236438178)) (lf 66526963769417) (lf 3326241) (lf 9372063005305799114848)) (node (node (lf 65425170161687) (lf 936849888569327652) (lf 65425170161687) (lf 65425170161687)) (lf 53332287299617) (lf 3309935) (lf 138001460477984)))) (node (node (node (node (lf 4630585349) (lf 1130517866820010022) (lf 4630585349) (lf 4630585349)) (node (lf 12953526455) (lf 882806693175001126) (lf 12953526455) (lf 12953526455)) (lf 1603340847750594596) (lf 3539325)) (node (node (lf 5704491029) (lf 84664543035400) (lf 5704491029) (lf 5704491029)) (node (lf 954873085387358340) (lf 7969885257028256448574) (lf 954873085387358340) (lf 954873085387358340)) (lf 974931) (lf 9150611975841031946284)) (node (node (lf 6375858207) (lf 7231790286609372577804) (lf 6375858207) (lf 6375858207)) (lf 16040714439) (lf 140204310257855) (lf 126458065109076)) (node (node (lf 26941055082509) (lf 738675003700281370) (lf 26941055082509) (lf 26941055082509)) (lf 122610379350227) (lf 3440961) (lf 1130484879725854732))) (node (node (node (lf 1155085) (lf 138002668585008) (lf 1155085) (lf 1155085)) (node (lf 69823350956087) (lf 7969930279830390702118) (lf 69823350956087) (lf 69823350956087)) (lf 16040911015) (lf 109961632350236)) (node (node (lf 100066162565266) (lf 972867685371379720) (lf 100066162565266) (lf 100066162565266)) (node (lf 44535120453701) (lf 7674755370644922777670) (lf 44535120453701) (lf 44535120453701)) (lf 1728691) (lf 8486457137089800208438)) (node (node (lf 11476967587) (lf 101164465258508) (lf 11476967587) (lf 11476967587)) (lf 6107603027) (lf 3211529) (lf 136354475212896)) (node (node (lf 4228259887) (lf 101166210138144) (lf 4228259887) (lf 4228259887)) (lf 6241820701) (lf 3211601) (lf 1130494776001740822))) (node (node (node (lf 1433759) (lf 1130525565549002822) (lf 1433759) (lf 1433759)) (node (lf 1581121) (lf 114361557975088) (lf 1581121) (lf 1581121)) (lf 7449976907) (lf 136349911810076)) (node (node (lf 120407060603027) (lf 108863999754248) (lf 120407060603027) (lf 120407060603027)) (lf 119311039013061) (lf 17114783927) (lf 116561118134336)) (node (node (lf 94569074278532) (lf 7305604288900155785236) (lf 94569074278532) (lf 94569074278532)) (lf 117112149942421) (lf 3227927) (lf 125359358771296)) (node (node (lf 4362477615) (lf 1071965570347876384) (lf 4362477615) (lf 4362477615)) (lf 140202699612367) (lf 3375461) (lf 1130507970409906202))) (node (node (node (lf 13959831692) (lf 81366008102920) (lf 13959831692) (lf 13959831692)) (node (lf 14161584323) (lf 936856486981271620) (lf 14161584323) (lf 14161584323)) (lf 8523735143) (lf 9371846803936382615596)) (node (node (lf 121506572181645) (lf 936857579513495560) (lf 121506572181645) (lf 121506572181645)) (lf 6376005711) (lf 2056381) (lf 136352864600136)) (node (node (lf 3288653861) (lf 891813891221798932) (lf 3288653861) (lf 3288653861)) (lf 15101272277) (lf 3211569) (lf 137999044263944)) (node (node (lf 101717107957927) (lf 7305793448880598712356) (lf 101717107957927) (lf 101717107957927)) (lf 123710025179345) (lf 3252619) (lf 138004682096672))))) (node (node (node (node (node (lf 1204357) (lf 1130514568150859812) (lf 1204357) (lf 1204357)) (node (lf 135802102669463) (lf 7969930278730879074340) (lf 135802102669463) (lf 135802102669463)) (lf 123709823844560) (lf 3473785)) (node (node (lf 10134659219) (lf 855765297221763080) (lf 10134659219) (lf 10134659219)) (node (lf 14161633475) (lf 999907981276201030) (lf 14161633475) (lf 14161633475)) (lf 17114718439) (lf 125355869110316)) (node (node (lf 990895282651824268) (lf 999913472794427400) (lf 990895282651824268) (lf 990895282651824268)) (lf 6375989319) (lf 1126034063100707004) (lf 136352864600136)) (node (node (lf 368683) (lf 693636808134836246) (lf 368683) (lf 368683)) (lf 16711950553) (lf 3473717) (lf 16844718088))) (node (node (node (lf 11074117765) (lf 1130507971483648042) (lf 11074117765) (lf 11074117765)) (node (lf 4228210715) (lf 999900283486847014) (lf 4228210715) (lf 4228210715)) (lf 15906676901) (lf 3539327)) (node (node (lf 14295474325) (lf 93461307195400) (lf 14295474325) (lf 14295474325)) (node (lf 1630279) (lf 8191291221909447508030) (lf 1630279) (lf 1630279)) (lf 2007251) (lf 8043645207327418089526)) (node (node (lf 14966579351) (lf 8191020978444014092300) (lf 14966579351) (lf 14966579351)) (lf 1513254010252492816) (lf 1148555359906676926) (lf 1867876)) (node (node (lf 103915460059277) (lf 891797393312579610) (lf 103915460059277) (lf 103915460059277)) (lf 120410684874907) (lf 3342661) (lf 137998104920076))) (node (node (node (lf 95118293082253) (lf 138001998348358) (lf 95118293082253) (lf 95118293082253)) (node (lf 140200686117047) (lf 882806693443436586) (lf 140200686117047) (lf 140200686117047)) (lf 9076870067985174806694) (lf 1277980)) (node (node (lf 12349259924) (lf 936839987327189000) (lf 12349259924) (lf 12349259924)) (node (lf 48933166964745) (lf 8781623065464292442182) (lf 48933166964745) (lf 48933166964745)) (lf 2023543) (lf 139650191573046)) (node (node (lf 15235080355) (lf 6125057699778824273932) (lf 15235080355) (lf 15235080355)) (lf 14698569875) (lf 3195149) (lf 139653412798566)) (node (node (lf 4228243495) (lf 114354578391072) (lf 4228243495) (lf 4228243495)) (lf 15101304989) (lf 3424597) (lf 1130512368188047382))) (node (node (node (lf 1140957193) (lf 1130525566220091472) (lf 1140957193) (lf 1140957193)) (node (lf 106115624304824) (lf 972885277557686320) (lf 106115624304824) (lf 106115624304824)) (lf 6644391979) (lf 105564659515436)) (node (node (lf 119857371898002) (lf 130854232637448) (lf 119857371898002) (lf 119857371898002)) (lf 1663051) (lf 206716307161176) (lf 136352327729216)) (node (node (lf 125355869642884) (lf 101165002129428) (lf 125355869642884) (lf 125355869642884)) (lf 9002984002601856041108) (lf 3244315) (lf 139654620758136)) (node (node (lf 12282388627) (lf 828755800930730020) (lf 12282388627) (lf 12282388627)) (lf 9371954918371161129118) (lf 3457383) (lf 1130525562596212762)))) (node (node (node (node (lf 1597587) (lf 137999849750566) (lf 1597587) (lf 1597587)) (node (lf 135802505322647) (lf 828755801064947750) (lf 135802505322647) (lf 135802505322647)) (lf 843875) (lf 3219847)) (node (node (lf 10403111059) (lf 693636807732150280) (lf 10403111059) (lf 10403111059)) (node (lf 55531042054213) (lf 1071967774337515594) (lf 55531042054213) (lf 55531042054213)) (lf 140203773452463) (lf 123156845821996)) (node (node (lf 4228128799) (lf 666609712812425228) (lf 4228128799) (lf 4228128799)) (lf 14027448519) (lf 69826438225983) (lf 9371927884122838220872)) (node (node (lf 11678351531) (lf 855766396733489174) (lf 11678351531) (lf 11678351531)) (lf 52233044189259) (lf 3522871) (lf 138001997414408))) (node (node (node (lf 13221798021) (lf 1130517867088445482) (lf 13221798021) (lf 13221798021)) (node (lf 12953559213) (lf 7674728331454972461094) (lf 12953559213) (lf 12953559213)) (lf 61029808136231) (lf 8043555121041219354652)) (node (node (lf 1237015) (lf 108856349032456) (lf 1237015) (lf 1237015)) (node (lf 12027736546106338197510) (lf 7674737355146901635140) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2023635) (lf 8486403093894271664182)) (node (node (lf 53330676293661) (lf 828747003226963980) (lf 53330676293661) (lf 53330676293661)) (lf 14027448521) (lf 3285391) (lf 123159932829786)) (node (node (lf 1062952877763674276) (lf 828753601236353050) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 9224362949183415074970) (lf 3342663) (lf 1130496974890811412))) (node (node (node (lf 94567664820356) (lf 1130512370872401982) (lf 94567664820356) (lf 94567664820356)) (node (lf 140200551833759) (lf 7969849217236121141290) (lf 140200551833759) (lf 140200551833759)) (lf 1892553) (lf 126454307012636)) (node (node (lf 14497022102) (lf 12348424200) (lf 14497022102) (lf 14497022102)) (lf 48933703852041) (lf 8523800679) (lf 9150593966940080570422)) (node (node (lf 1351717) (lf 972878683977744396) (lf 1351717) (lf 1351717)) (lf 12544200349672429731908) (lf 3162383) (lf 136353669906516)) (node (node (lf 12819226795) (lf 972881979022753824) (lf 12819226795) (lf 12819226795)) (lf 12913288357932668928030) (lf 3277145) (lf 1130534358420930582))) (node (node (node (lf 2214731785) (lf 693631310173929480) (lf 2214731785) (lf 2214731785)) (node (lf 12953551032) (lf 999907975236206640) (lf 12953551032) (lf 12953551032)) (lf 893029) (lf 8412580083304722071596)) (node (node (lf 15944730714125) (lf 972881979022753800) (lf 15944730714125) (lf 15944730714125)) (lf 13826089154) (lf 1121531563521802424) (lf 136352327729216)) (node (node (lf 6912663591) (lf 972858889278324756) (lf 6912663591) (lf 6912663591)) (lf 53332287332425) (lf 3244321) (lf 9372063002007264231514)) (node (node (lf 20669825044) (lf 855785095276511268) (lf 20669825044) (lf 20669825044)) (lf 53332690018385) (lf 3457387) (lf 138000118136864)))) (node (node (node (node (lf 872488965) (lf 1130511269750145062) (lf 872488965) (lf 872488965)) (node (lf 9076626847213796245654) (lf 972868784883105830) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1035953273856082082) (lf 3441021)) (node (node (lf 14161240211) (lf 882787994900283400) (lf 14161240211) (lf 14161240211)) (node (lf 125908377215173) (lf 7674728344649111994430) (lf 125908377215173) (lf 125908377215173)) (lf 1941713) (lf 8412724198492798189612)) (node (node (lf 6375596059) (lf 666609713886167052) (lf 6375596059) (lf 6375596059)) (lf 14966972619) (lf 1720444884026638398) (lf 119860995244116)) (node (node (lf 26941055131685) (lf 7305793441184017317910) (lf 26941055131685) (lf 26941055131685)) (lf 52232909840411) (lf 3244351) (lf 138003608223752))) (node (node (node (lf 319495) (lf 138001460478000) (lf 319495) (lf 319495)) (node (lf 1564735) (lf 7969885243834116915238) (lf 1564735) (lf 1564735)) (lf 15504007335) (lf 100066027552796)) (node (node (lf 10256632915856606773254) (lf 882795691481792520) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 126457663258823) (lf 7969930296323065118788) (lf 126457663258823) (lf 126457663258823)) (lf 2056371) (lf 125356540198966)) (node (node (lf 10625756967207516225552) (lf 7969687071156861091852) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 15101206673) (lf 3547567) (lf 139652607492186)) (node (node (lf 1433647) (lf 747687700647411744) (lf 1433647) (lf 1433647)) (lf 6241869853) (lf 3293515) (lf 1130488178931875862))) (node (node (node (lf 1302673) (lf 1130534361105285182) (lf 1302673) (lf 1302673)) (node (lf 1144019871287591070) (lf 107764488110128) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 16711983305) (lf 119857237147676)) (node (node (lf 6107127827) (lf 118753161773064) (lf 6107127827) (lf 6107127827)) (lf 119311039013063) (lf 16712130791) (lf 109964048269376)) (node (node (lf 6778363941) (lf 6125012668180596998164) (lf 6778363941) (lf 6778363941)) (lf 119311307530389) (lf 3293455) (lf 9372062998708729348180)) (node (node (lf 16040583343) (lf 909835981346619424) (lf 16040583343) (lf 16040583343)) (lf 123710025195679) (lf 3342687) (lf 1130496975293464602))) (node (node (node (lf 5436088337) (lf 76969035268104) (lf 5436088337) (lf 5436088337)) (node (lf 5033746499) (lf 909831590682116158) (lf 5033746499) (lf 5033746499)) (lf 1941677) (lf 109962706092076)) (node (node (lf 121506572230805) (lf 999906875724562440) (lf 121506572230805) (lf 121506572230805)) (lf 1695823) (lf 25502253148) (lf 9371981922920320254016)) (node (node (lf 126455515504802) (lf 828753600833699860) (lf 126455515504802) (lf 126455515504802)) (lf 1549291054346960968) (lf 3227943) (lf 137998104625160)) (node (node (lf 1396180759832092710) (lf 972878685588357156) (lf 1396180759832092710) (lf 1396180759832092710)) (lf 12986944728738600517664) (lf 3482023) (lf 138002265882656)))) (node (node (node (node (lf 1409392645) (lf 1130525563401519142) (lf 1409392645) (lf 1409392645)) (node (lf 136902151184567) (lf 891813892429758502) (lf 136902151184567) (lf 136902151184567)) (lf 1603336999258325028) (lf 3359103)) (node (node (lf 10537312403) (lf 747682203089190920) (lf 10537312403) (lf 10537312403)) (node (lf 1026930679425286276) (lf 8191246185913173721150) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 811091) (lf 9371972904725949218860)) (node (node (lf 10671579287) (lf 7305577262904345001996) (lf 10671579287) (lf 10671579287)) (lf 16040845519) (lf 140203773386943) (lf 136353669906516)) (node (node (lf 11068532859376786292772) (lf 747682203089240090) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 122610379350171) (lf 3522881) (lf 1130488178260787212))) (node (node (node (lf 9887652997286160605188) (lf 138003205521456) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 8523341879) (lf 8781623047872106397734) (lf 8523341879) (lf 8523341879)) (lf 16577781959) (lf 109961632350236)) (node (node (lf 12416376981) (lf 999889283538255880) (lf 12416376981) (lf 12416376981)) (node (lf 48933166964805) (lf 8191264204709729747014) (lf 48933166964805) (lf 48933166964805)) (lf 9224480056518695862450) (lf 123157516910646)) (node (node (lf 12013838499) (lf 882782497342226444) (lf 12013838499) (lf 12013838499)) (lf 14698586323) (lf 3227913) (lf 126459138850916)) (node (node (lf 7449485359) (lf 891803990382395424) (lf 7449485359) (lf 7449485359)) (lf 15101305051) (lf 3244369) (lf 1130496975025029142))) (node (node (node (lf 1695903) (lf 1130534361642156102) (lf 1695903) (lf 1695903)) (node (lf 35738356162593) (lf 118759604551728) (lf 35738356162593) (lf 35738356162593)) (lf 7449976875) (lf 139648446742556)) (node (node (lf 86871888846994) (lf 111063023042568) (lf 86871888846994) (lf 86871888846994)) (lf 14027399365) (lf 16577781943) (lf 1572928)) (node (node (lf 125355869642914) (lf 7674539170375017906196) (lf 125355869642914) (lf 125355869642914)) (lf 119311307415701) (lf 3277079) (lf 126458870415456)) (node (node (lf 4362477613) (lf 999917870841004064) (lf 4362477613) (lf 4362477613)) (lf 140202699612319) (lf 3391845) (lf 1130511268944838682))) (node (node (node (lf 1204243) (lf 738671705165299720) (lf 1204243) (lf 1204243)) (node (lf 15235326147) (lf 972885284000301124) (lf 15235326147) (lf 15235326147)) (lf 7449927759) (lf 116559775957036)) (node (node (lf 846763051944411276) (lf 972886377069330440) (lf 846763051944411276) (lf 846763051944411276)) (lf 7449747535) (lf 2007277) (lf 116561655005256)) (node (node (lf 2617548809) (lf 972878684514615316) (lf 2617548809) (lf 2617548809)) (lf 136903762026697) (lf 3309873) (lf 16844587016)) (node (node (lf 105015777091751) (lf 7674737337554715590692) (lf 105015777091751) (lf 105015777091751)) (lf 123709890961617) (lf 3375481) (lf 1130494776941264932))))))
set_option maxRecDepth 524288 in
private def p21647 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b43d447a18f561f4407787a0976313c45d846358c6a2b5c319479389e2088c11082528a5b14b40eb84f1176213ec09481810efe1e5c24a879308060fcc34747a789e21e9c2484bb184b6087412b4b9785ea1ede18684988aef1fdc08687c88a5b14b408485770f6e2cac006800702ba2eaa3dbcb970f6e042c3dc45778a5a042427984f104022d4c12d80610aee045c08583eb0ff515de0c0877c8a5f04243f7810b021a1f5c5a987be8a5b060412a8b5117321e142bb852c890714bc01b85550af201542418170963b13e458e4b9d82520faa2bbc30506122e72296c03704aa06fc02a85530a5a15dc09c84f108ca2e74217817103e215fc12e8252975f13cc4168b0110552eb605887be975705f40c08780975315bc29fc5fd0a7d2e76279879116021e3a5b0c255037e066c2788ba317522e740928b5304021f5412987ed04ba042c05f87830f5a00cc0758b60973b066c5d487bd173a04343f64ba980ea1fb25cec19b0f7a00d412a8ba3037e01542a9852d0aba2e745d3c03501652e96232881a974713cc18283091743206c580881896ef00d45bb4b9d80fe02145ce4b9f83d6051c11545918c4216425cecb570fa92e6e02f825a973301d4038877e972f043408987d0972b206c21788588a8f183c2a34add894213dc56e85f88a7314e428a4b9386362de25c8c54f0c1a15125c7c30d17012e36182830910b12e2e2d7853380aa14cc2ac4b898aa601525c3c27300aa0aac2a98b838bfa16aa5c0c4f305e12d3e27e84f1096e12ac10b8b4e96fb09dc1574b7989e613c41f54b75839e064a41ac4f3060a0c243f9c83b160220e23ddcb0110b91e9603f808516ae1f5a0cdc2550f76066c0e984fd09e21e94137825304ae07c41068109025204843f947a785ee15fa3d2c2550f76066c41a462f861a018a0cdcb6d16a2074c27e84fb09e613c40ff825b02ea017c08481290242004409d810505ea2dd43d287f10fb21e9c4018823108220ec0768397033618ba3d2c7a508ca06fc3fb87e31706218a3d2c4fd09f6041427987a510021f5c3f7882d1062067407683970c5d2dd60928b5116f21efa3ddc1d30f7604ec5be825509fa13c45ba810902520494090826f04a607c45c04b7796ee01525c2c5fd0ab92e0641a87f3837e1f0c3f987db006a021403a80b117022dee2ae85fd0aa52dde297855496eb074c27e84f1166915fe02a855703c614c6298857e904b044c08b87cc8f77074c27e84f10f76095c12d81ff04dd156e306855a8f772ddc0e98b7504aa04240948125024220940e287bb02ea07fc5bd47bb90061eec3e987eb10122e0e03a830b16bf00d45af4b4980aa2d2429d4b818f86212c01a830b00a92dfe0e98b7d83fe05d2412c1d302ea07fc41245698be615a25bdc83503061e225bcc01109e6017c09282f508ca1f225bbc4fd09f2074c5ba81af001213e424c884d80f6013a12ac4fd09f2213412a8b4103a606bc5bac14303252dce168829e96830954405882102fe1e62297c52f0abe02c212ac8431682074c09d825502e92dc608980b096df087413745658c1e15925b6c4fd09f22dae0d981b5039e2d9a5b4c1b516cf04f40c94b65862e0faa2d4c60d0b512cce3078550909b2ccc4264b638ad604ca5b0c13100aa2d242b54b5b89e6038a5a7c26f04a52cce4218b5110662ccc3fe8799006601d45a781b916b604a4092812110d61f3c3f48b4516bf02145aec0550aa614b42ae80b296b713c412d81ff16b306044104b5782422caa5a0cb4110412d562ad860d0a7517b630a85ec96a713cc5a54b51839e063a0afc15f0012059a5a7c10909e6042c08687e916961f3a5a6c3eb10d52d2e04780e6969318342a74b47820a040c012804e809700940254b4589e60c1c1818b4390be2c044324b3383a62ccc4104b4183021e6259fc05700b2096a59ec1d3167704ec0ba4b3983a62cde09d8176966b09bc12b4b338f3206044214b318992144c56acad509c52cbe13c82b4965b002c008815c8a73187c29c86118c2213da595c4f301cd2ca618d83ea95af132456b425583fe2132129c25500ba094a593c4f103ae1244592c05f04ad163e24385228a6f14dc2c74aef8456164429c85ff09c9051e5778590828b05140a384be9647026c0644b218992145258fc6010b0718542c145358c0614d42ce82608a5314a42dd8326963b0c8c24c4b1b89820884277421f89b2130410f84ee96332bb40094b17827a009c0b04b1589a214522c5c6210b152c4e09782629623029c0814b0f8c3e2bbe31085808b0b13dc57785848b8f18142e34b0d89e213542914b09961212fa585c6050b09124e2498506961300340078416960f08c42834b0589a208f40fb4b03800e003c14e4b01862a0a0417a4aff80ae016c1f14afd8636049c1f14afb89e22be6117850695ef16b457ac5f30abd10d621a843f097d2bce09383e109ba02f2578c4f70bc22bbe302861695db04fc0a084be95d70c541584ae9862e0bd2573c31f00c52b9617c832895c7130426a84ee95c318342dd4adf8f220e5c3cb42ed84f60bb21f2c30f05a209e415943e187ca017c1f042ed861a0bb256ec6210c212b6e0e8818e95b3139420e85df8c0218542ef4ad789ca144c56ac5ff15a7188430f4ad1812e0382273c4cd09cd2b3e1a0834300251b5e36b83750dd92b3635683750d7d) (q (ReplayFast.packedGroup 6 0x5fc4014b6184be0e5c3794b4f816a11fa365c0b50d9611fe23f87d49053017c02e803309e60b9c17a801104e209ec0c98829101a2d3c5d746cb8096049402f84f305e21b2a5a7c42f17e51b2e113846510a1012e02586ca907f012c09386cb97d21ef22fdc195031d15e630a85fb0941012e2bc804b0d951ffe09e81b48d9706043f846a78aba2f222bcc04b0fd905c611c86ca82db13cc27886a7047e1bca025c04b025215e40b680af00be0174278880f169e2d840b884908f5b09e41af829c82e3207c27d84950876113c40e840310320fcc162870282db04a40b887ad0ae217cc2aa806f0212017c019818102da210402a8303170220ea3d6c10900de04c409b84f102e207c412984fd04de04a405a81810fb2210407583f10f62031441f404b80962f7c0b8404b97be02d42bc87d5102a02145ea8bc50f4603a407587ad00961ffc5f0c22710192f7e5f38bdf10291ffe0d287fe97bf02d43ea805d044e2fe25eac0b50faa15e4037810900ba03b40988571044e17cc406854b031e06545e9c017007d15e612e857917a613c40f8825317cd2f4e12e84f10af207c4129823910292176012804c8af301bc05a8109006605c43ea8bc90abe17cc2aa857900aa077440745798f26207c0948bd3102905c605a81810fb204240c0806f00662f242af85f30aaa15e40bf8170902f10b424841718212017c02e84f1100604e40e0805502e220d42168491108511fe0c087d8816b042402e84f30242048c23f8bef17be02d440a881f0fda205c40687db0326065400680e501d221745e9c25f101d21765fa8bd502622f142b88bd30be61eb42a587c3007e1e8a05ac05f00ba13cc278885d168a2eec0908109006602d441387ef00de2ffc5f0805497ff2eec0de882297c32fbc5dd87ef00de04844138bdf0a9e154c30685fd0ad615745f0825f104502d65f1812117fa042401980b500a92ff60e181b9106d02d65ef8bef021200cc2a985fd0aba02d242ecbbb17be2fbc0918121021200cc42a87fb106201bc0e1885d00aa153c2a9860d0bfa15ac2ae8be104be210242ec12309e62ff44318b0110ba0bec5c7886697fb017c02e84f106020c1442e886b088b11142484bdf97be048c0f8847f103e2eec418805f00ba13cc0ba801117da0bd4435846510c52f7e23f805d17be205c5fcc80d032604f43ffc7ff0306203a40bc47f0f26048440a8bd50212017c02e803309e2070c02a85530bfa16ac40b881b08ca2084248842d16fa10ec40c4bf5802e00643d187c30f59205e23f879300be00cc2798b0105ea2064138827b05520b0440b479389e61e4a5efc05f00ba13cc2788bdf168b0c0c1858307168a124422282f110b12f7e5dd812117ea16ac2fe855317f2209c5ef81c517da215a5fccbf50b5617f42a98bbb021200cc5fc87ef00de2fb402a8bfb839620ca5fccbf50b5617f42a981090066070c5f1805497eb2fd45dd81f10242042402f805d006613cc0ba800d0022039417a80e90fee2144416806f038601542a7860d0ad608e40984bf5977607c402e803317ea11940bd842d08862df44154bf780ba2cea5fac1f100ba00cc0bd842d16fa2fb4221885e97e70b041554bf187e60caa5f7c7d708fe1ef45dd87bf00be13cc5f687cf08ca0bc43e44bed80be0174278879e88ff1f5c23f8be983021f0223fc47f17c701bc5cc87f088ff2f8c091810900be0174019818102fe200c23f85f317d12fae1858b448d9713cc278823b0d952fa62af8109006602d25f0c109006613cc058813100fe2f825f3c1f317cb060441b4be382421f5c0c08bdc97c303a40724bdf82421fd4037812310aa042402f803300aa0c0c5c0885097bb20dc0f987c088ff070409c84f10aaa15e402a8171085a11fc2488b4510d52cce0028055166614aa401c80316ce208a2d2c5fd0b492f6e09e81b28b5f16642d74b91972201525ecc027034a04f40ae4bd78aa20152570c05506562b842a74bd580de1fb25e9c08301021f543eb87bc97a3208c5e7c227106d2f36074813096ff04ec5bf4bcb8066019c01f803b0a7e15225e4c08501612f1e5958089020d164e30a8592978b00cc037810d026202c45c2856e9787170c2cc854c97830c3c5dfc27905612ef616c82b68a6714cc2e14bbb828607340c94bb989ca2ede27b86010c2a184a5dac4c909c92ece5b0880e8ba318542e846038c0a180a5d0c55700a92d4e3ee87d70f892cd610e826895bf0ccc20345c58c2a17123edc191031e003402e8b2a8faf047c5a947c389e6022407980e48c3f188430f8b2083c31f5c23287e2814b07840cd80a5102606043c441e1814a13f427881d703c22cd23d5cadf0ef907860eb80a509fa13c402f810902420494094849104de2d3c222825303e219a4423884b060e07740f087c30fb602145bb47a98626018a3d2c1b9037620323d0c03510621e9408d80b68f270c1c1818ba08c6b13c4092820104b514b60c187fe82cf02245ab40a58a5a2d840eb823709fa13ec27887931762017c09084910c6a040c0528b6103ae13c45d8805f0922059c0c1843d0f05059e0eb84f11762017c24887a10ffe11240b347a183ae13c45d8805f0f3f10f4248463588f613c431a80570f3e012c3d087a901da10f43f647a9887a1f523d0c43d0f45012e02b804a8f3f01443d087a90f3a03ac3cf47a981e2) (ReplayFast.packedGroup 6 0x143c217876c816f02dc16280d709e613c423d8189046e075c248844f089a1c3c56b870c831302dc605804b09e613c46188189179e15861138529830220520c4c1890a522fdc0dd88148a53062405b803309e201546158be103a2205c60c4189906e208c5f08b8c816f0c8c27c84990f4e018402584f1063e02dc6168c17104902de18c831f0f4e2eec03082c5009600cc278852904b607c4106856103120b1401980550aa617f42d5855d016d158641687bf04ee1e842b085af055114a616280330a520c643d38bbb01ae00cc4138823105a06f460e47a7864613e43d38498968320a46078b408f4f0c7c3d3811717cd1e9e5ea81850f4e1e963d281c1101d1e9e5ea804b09e201845de825704ba0c64162803300aa154c2fe85ab18722d3c01980550aa617f42d58bc9085a061c3d34c39806620ec13b82a897ab01845de8c37032604f461c8bd5037614b261cc061009613c412b825d186e063c0ca8319006601542a985fd0b562f543d3842d03022f2440d4bd580c22f544074c37904630ae0c0880c977b0c646158bbd171b035c0198bf7171a307602a8277183930ae16280330a532ff42944b93972630aa61acc35044e214c187884e986b20bc187882a986730bc4164c1d983a1542618c3eb1859211e18e8846816f0aa40018277016e1f22617c27705d530b608a811710a930662a985fd0b562f245ef8c1910a130ae27982f705e22012614c5bb0655309e30785b2984b13cc17e82f90f75308e0198528984300bc14f4c1f8a1e0f4260ec60f0b660baa60dc00f05e5306613b822717192ec627881d70096095c27e8bb104dd1b2e27881d7092210ec3658c138302206206bc0d709e613c40258c1307d5305e106825a982b13cc17a4c1381ae13e41888c11863e1262607c1bf0392203a606c2cb064911160ea8444981713c40ea879e981306043654635822a18d2603c311063e21a2602c4f318070c5c1784b7980962de2600c193027a14b25ffc18110792fee18883ea90b72fe442c82f9092a216a5fcc30105f612544304bf7837a071c4074bf389e2074421d849097db13cc278804b163b0c7c1f54635810a07cc5bb40d781ae18d45f684f3163a2fbc4334bed8c6a218c06b863510d62fb45dd846510612fb65f3863581ae18d45c78bec97df0c341784bb39766204a5f4c819030220e25decbe51029215e12a8856972b10bc2424635872e18d45f78397172a089c4164b9581ae2fac08b8635036e00cc1cb883b00e22eec43281cf10a2143c0308bf317d210b45de8b9497d301542ab88458baa17d4242463581ae0e5c4328635105a07145f581170066211402a8071107521161cb8635105a045c025803309e2154c2fe855d044e214412d81f117d2211440d4635872e18d25f9c0d717d92fbe42881d3169d2fb627c849897d3060441d4b8186322e025f3c8410302207a5e4c2f9006609dc5e44bdf80662f2616282aa908b08345e488448a530154294854e969f202441d4849907610f4404c1811035201e41686359776201a06bc0d501ae18d44248b4f03ae202442a4b4f8f9a012c278880910aa096c12b81f104ba2f143fd484989e62d3c424484b832e0292424cbdf072e18d406b80d5009613c4422885103ae096c12b81f104ba2f143fb46359092202442a81d70c6a212a404c22710622eec0e881931012207a424c39717be13cc5a7885103ae18d44244be183a2064c00884f306320bd25efc227072e13cc5a78b8d905a2eec0e88806969f0c6417848078326206c09e817f100d2d1622182b6968713cc2788827106220cc287875a80972f8c0254ae185ae0ce22acc55900a921163e683970f9120fe2798b428fa7021c05641e183c21fa23e8c1c317f51f160f881748d4f0fcc57040b58a7e16fa025c04b0d4e02d441b8bed033511162788444816b02d435387d900962eec11388228d4f012c5f686a68f27089c3f746a7816a012c353819b17761fd43f782270fa107d60fa8adc8d4f02d40258bbb0212017401984fd09f21e4c41f819b093214cc3e98195035e04ec5c7817702ea110c0f8880500aa15fc2a9825f0bfa1f7435387c4900b2e3442f830110c91f1642a81270f891f4e0c1804b177602d442287d310092116025805d108920062a780548f27012c02f805d09e613c45a283cb016a012c5dd810900ba00cc41f819b025614cc0c1879304be15fc0ca88450fa71f4c1138800908b04ec0bb844902bd1e4e3c98804907f2fb40254793908a080c5fb453397fa06f4413404b816a042402e8033107e012c0928b4f0a661f543f68815103e1e4c037880f04be15fc0ca818f17c114ce299883f03022102365c43b107114ce36581810fe201bc24a853305fa20f2299c7f1169e0424019853300be13c402e86cb092210ec24a8839107a0fcc162832a96c313cc181830710a22c044274b4f809604945a781c7037620da5a7c04b024a20540de880e8d97012c09286cb105320a40e481cb102920a641081c710ad1b2e025812500ba1b2c4108857105220cc0c9813d02fe202a414c0b5044e1fa2365c04b024a20fc05a86cb103e21543f38829044e20c23ddc7bb10c520a602e8193101304f40bf88088d972f8c0258125021200cc27e84f309e20c2c13586cb169e01542a985fd0b5620a45ef87ed102a206c407850f16c12f7e02e818117ab))) (q (ReplayFast.packedGroup 6 0x3c17a8321061a0c5c3e5881d10d2219c0f9850f0d8d05c605b804b063230540078b2b08fd02ce0b88189177607843eb87a102e206245dd81e109e6012c073808900fe003c0068be30fae1f44059803309e20c8c42c87c90f660064241805505ee2fac1f58862890700cc2a785530c1a17f429d855d007602c415d81f109050c8e0b8818917760784279804b01ce022403f800f001a2f8c3eb87d1016600cc278832300aa0bdc181830516990c8e5dd80330a9e154c30685fd0a761574191846510561ebc5d6801903e200ec15d848382ea018415843238a9e183429d80330f6a217c00c803b0576110c15a4189816602dc02584f309e20e543eb818902321c3459487c6831302cc0c488090e1d06260b88829072a1f5c5f184f30096039c006807f064615440c2848303120c1429444838fb60654279804b01ce01fc5ad80e917c61f5c01980550a9e154c30685fd0a8a1574241818117ea00fc3d181a50a59120e01987c10906203a2a8c55f16f21e9a059c1710aa22eec0f087d717c61e843e880b28f63097c09840b383c213cc02580e700fe1f5c153880500661ec402a85530bfa15742b08033016515862b087ce8f6300cc5ae87c88b5720ec4118465108515460b880b7072a154438687b106421eea2a8c17110520e543eb8be309e6012c073807f054e201401980550aa617f42ae87bf02e220a41ca87d709e6012c073807f17c60a9c402818117ba2ddc3e0432380c2064c191417182e2302c0b88551072a012c27980e7001e16ac40c879f88760ae22d5c1710aa20e5402584f301ce003c0c0883918120ae21cac0b708fd0e3e1ca838f15b915460b88c0b02e216ac3d88be30f3e07442a88b4e8f6302dc02584f309e20fac386455184ee0c045fb84f30096039c03f87d7006601542a885530c1e17f4295855d186e1ec43dfc0b30f791ec6279804b01ce022403f80330272001400c81810f611e7e279804b09e21244031842d00ca12541f58bf7016e1c345a7830101ae1efa2d5c171016e1f8c05b87d9009613cc27883eb016e0c040de807100661c3402a854f0c1a16ec24a87e5058a0c9a0b8c0b7009600cc279806105ee0c4c18f831d0f3e1c342d587d701ce003403f81930a6605c441c87c700aa154c2fe855d030202c43e2881882e30184279804b0b56039c00681710fdf10f40bb453397fa14cc4114171862605c43dfcbff103905c617b8bf7016e0c7c38683130f3e05c22d5c0b7063e1c34189879f063a0bdc01987d90fc61f943f081bd058a09dc02a85530bfa16ac154455f89e6012c073807f0fae00cc1828465101a1efc0f980b10abe17cc2aa805500de1fba3d3c0b70e1a13cc02580e700fe1f5c019886b0f4e2fac2af85f30aaa015403787fc83c302dc0f047e78f7e2f143f747bb80c202dc02584f30622301c18b87e510c2039c232800d032620ba191c2f700660c8c02a85530bfa15743d384651036120c3e447a780661f3c241882086470bdc019880d0f7e07cc02a8b7b17590c8603084f30096039c006819300fe1f5c25b84ab04360c8418b83230f4304643e787c90ac311943df43238fa201cc17b803306461e8402a85530bfa15742b08033085e1f3c241c1f301610c8e15384ab0966111c03982f700c200cc27880d710ca206c40387c90272120a190c2a709e6012c073800f06460bcc190448383e6120c36947a1906610bc406479f80de01cc3fc476d8b5214ea386c119023a1f343eb87e682e30b1461140d780662e2c5e440b797c602dc06b817104aa066c0c4855783022e8a0b8cbb101af02dc17b804b09e613c406b8b6107d6215206bc22701ad05b60b8816c81af02dc02580d717d606242948309060a2e4c27987ba8a5320cc5dd8b58831320d442140d7816e035c0c48baf06062fb44184189860e2fe4602883081af0bdc5f08bf310b502de0c480d7016e066c38640b781ae062405b804b09e2075c12d852903721e9c24a81f1103a08343e5808502262dda294c189016e12544178bbb0aad035e06b876d016e13cc294885310ae11945f788508a53089c06bc0b70a522eec41780d7186a20ac2d9c2d91689035e2d985290eda035c0258bbb09e613c41f58b428b6714a45dd80b7105e1e8401981890a6601542a8860f0b66035c1868c328edb02dc29484f103aa1e7c113876d10a51e7e0ea8bbb09e220bc3b6c3130f3d15865d288208a5306242b081890a52035c3b687a1006620a402a85550be6174c0c487a7104220343f98b79183e207a3f9c06118011e9e0c081888f43045408587f48edb12540c480b70aaf060440e4189816e20f40c4876d0336203c421817f0aae11945c7883a8aaf208c0e78802831302dc41e8033106e04543b68843039601542ab85d50bea062441c830f106e210c0e58b791082143c24282d9085a0ada0c4c76d016e035c0c48bbb17a1062641e818906222de23b6c0b7092a20f205bc0b705f60bfc17c8c2517da20fa387c4f30fe502de19184f9016e1262386c181176502de05b804b09e21c340eb825b0e1e302c0ff88468e1f1db438786ca8edb20e418e84450d951c3605b870d1776302c18e884f044e20aa386c0b70e1a14a411380b70e1a1c3c6158bf317d11c3e18e8c128e1b20e418e8bf317a102de19184f9016e12620c4c2a7095612cc22384f309e220dc40788431082) (q (ReplayFast.packedGroup 6 0x51c1144621805a1eb230ec30f0561186e1fa81328c330b541584617861e0ce230ac4970a0d06ae07d8506835306ac0d485068c2701ec07e804c8c1f114c0af460d8a3e1242302c279053917f6008829e8bf7130428345f98b622d8a2fbc279057106c6013804c835b06c428181ac8beb009c2f9c07b009917be01280528bd713dc2cf826284ff09fc13e84be8433009c0d5804e84230844258821881af0c0406b45e780e630322f2c2fd17e1178e1818b7c8bc31b5c377447f821a11fa2edc2fb17bd012e02587aa8bb300ac0ae403b806600ea155c03905550aa601c82a8855f00e415742ad80720ab2058c0350161175e30285e48b1b18142c645d58c0a17822b1c6150ac516c630688008b4318342d8459f8b42167a2cac5a10b2916262d085888ba7176c2ec45c98bb617222e7c5f70bdd170e2fb85e68b7317dc2f144a18c4212822d9c6210bd516662cc85d68b5716642e145a78b32169a2d1c5d50be9165e2f985d28b1f17cc2e745718be615c2002c60f000915ee30785a289ef187427b45778c3613da2b1c61309ed158630c84f68a57185c27b44a18bf21282002c52b0009157e042803516e115761e48b108aaf0c3c2d9455589e2163a293c4f10a4d148e27885228a4313c4290452589e214921b2c4c506c90eae27983aa875b13cc1d643af89e60eba1d4c4f3075110ae261842a86d713141b54367898a0d9a1b1c4c506c50da6262836889df1304277455385022baa2a8c04b0f31153e02587948a67012c3c7452f80961e32296c04b0f0514a602587808a1b012c3bf450b80961dea27cc04b0ef1120e02587768903075c3d4446788220a2a0d0c1a10733161c2fb857a820308bc0d740ff8202141407f42e98b760ca20f9cb850b2d0626282826682db16642dc40b78c1a158a02ac04b0f16012c3c8816d177614cc27e826b03121f5c025878717321dec3bf80350232097c05b877901020154091879706062d7202ac04b0fae1dec01a84f309e22d6c07481310ae217cc2aa805505ee0c0c1f58796816f012c3c2878709fa13cc27884f90f8602243bb81b31656066433581230cea118423380b70f2d05b6025878b00961e440c487d7096e12ac10d84fd04d605b41748bf70fae0e6402584f30f061e1c5cc877b0efe07cc08c825f00aa153c2a9860d0bfa15ac2ae847f0ef202245e680e488ff02040584463801e0a8a22ec04b0f1111161fa8324873300d401b87bc831306240cd41e1827607543f7418980961e2c0f08188872b04ec0b14099817202621c9c05700b60faa0f0cbbb03c106260c4819b80961df20c4c18903350c8e0e8849083eb01741f5418986462fdc08a84fd096e12ac278826b08fe01740c4881b107621943fb803704be01d42418863024e086c3e481f30d56089c240882d0bf615fa0c4c47f00ba13f41358323088a049c285818f072a06940c487ed0fe205f43f54189832a12dc255821b02da0e4c1cc8bf7022a143412f807505d214a4231845d0a5a1ef40fa81888a5b00dc2bf4529904205f4405450d896e12ac10d880f10862f740c484f104761aea0c4c16d07260e6427881888a1712dc255821b09fa09ac5fb85ab0f2605b403a82e90ac2142c23286351019142e1138832888b012c222878689071fdc432811509e613c45f5850f00aa1bcc2a780d50c1a15ac098447f86460c8423f84448313118c22e81890d5511fe27984f107d613e41c7444589fa09ac191804b09e613c43cc877f0f561e5c12f850f0de50e5627e84f916d2063a1c7c31109310c8e0f081d1032604f4190804b17561e0a190c04b0f0d0b9e025879084ab155402a41e18096089c3c2419b80961e2a0c4c50b15b905c65c88042816f14341c740b38f0a012e05981890166012c27984f1016e0e54073800f05ea018418b825704b609740f88170816f02cc02584f3072a039c0068b75072a1f5c059819b04aa02dc29784650aed066e059804b09e613c40eb825704b609740f88b1d02e313cc02580e700fe2d6c07487d7016e05c45e2811b0ff505c63dc81110f9902de05980b717c605c45c0819a82e302dc02584f3072a039c00782f500c20bdc18c8b4102e102de05980b70313012c27881d304b607fc12b84fd04dd02de5f180b3009613cc2788189036e095c12d825d03e202dc3eb8b5b01ce03a4006807f03261e943f340b7816e1f540dd87d8831302cc02584f3072a039c0068b75031202cc0f082550aae16aa0f0c18905ee02cc27881d709221b2c1808848831302cc1ca8171039e075c2d58255186e1194404417189e6012c073807f16b603a43eb80b3006613c412b825b04ba07c402a854f0aa618342fe856b0aba04c405887b8816702dc02584f301661f74073800f02e20bcc4284171816e02cc5a987dd09e6012c073807f001a2f8c0b888151776209c299846510ae07540f081890236215418f8c0a831300cc0c4805483c30bdc1808445109d062601985530bfa15743e280b082e32f94059c0b7009613cc27880b302e22eec2998b81031213cc58080b7009613e40f087e101ce003c5cb41e189e6012c0f08c1b01cd078605b80330fb21fa4038830900aa153c306853b03c2305413d87df003a0b0401d41e189f21eda0c4cb650e1905c627980b316020b9c0b88c130e1d05c6059817109e6012c25b84ab09e20e543eb80e70436) (ReplayFast.packedGroup 6 0x382603c83709d1301630084e48dff0dd437f4b5d96ba1802600c4d50f192ffe005816297fb0c6424c4bf9979e033a0a3c22d028e07aa301c60317692fde2b1860117692e7e11d8b9e95b3132456c4bf589aa1492383c36f06e21c1a5f9c4c90f8d2ede5db84e88f4f00bc3d3470d80d21c325e2c07317891c3e034870e97e301bc09947b782361eda06bc07301ad001601b8004901f01ec4074bed80da010201fc01f007d1e1603687848bcb01dc2f245e38072178a5e5c01717952ec617c8bb087cf048c1f34beb82462eaa09cc01f0271299e0928a66904701c44114b15847a2c52413c07b104d11fe01a847e97d313cc072800f01c6017c17a812100a9259e09189668c2700943094be7863e07440314be586361ef25f1c33f17c3029c1b44bdf848e28623fdc15308e61fea5eec00d000e058a5eac13b02f12f4625e8216979f1ddc0684bcd80f601424d5c02b015924de1da83bd0c9120c649b883113552f261e2836492cf025c4b34bc5859e11125dec429027a05825d9c33f075514462648510976309d41754b7188762a3a4f1c9e303022dc21f3c317074a0f9a318c15102aa18c2152c3c705492ebe1188268975b0af44834ad5876a0cf41a7451195aa1442387c01f0e1d2eae1d280e0974b0ffc2834ba382ba10aa5cbcb7504d52a4e1a484be926f03c40758936951b12bc25e821a949b2a4c546846514992e4e08d8ba69723046c0584b8d8476187a09cc0f11719001609c8004971b01a4020470f81e21c3a5c0c4b906d122b645688b3057a22ba44dc2bd11352df60c08a6a96f70f2c2004b79830228b25b8c17f13d5187e30f8bb496d305f44694b65857e234a5b1c83303d90ba62d882e89097212c0594841908207b24eac9d3058a27525b0c44905412d7e206846f083927b60c089ec96bb160c0f74b5b821a267a53ec2c114f92d660c08a6e926724cc4d380ef128124ce07880eb12651fa626187e896a713242884b2184762c825a7c355071521f619f83c1018a0da243dc11316bd21c60aa81ea90df21bc43e886d01da21ea437c86f10e203bc44e486f81e203ac4374b4d968a23725a3c22f04dd260616282cb1301222644582bd11112d1616282cb14f52d0e23c85068f6709cc3d949e393c6060c5094b3382fa05fc46b4a17907607aa4f2c8c913ca060c50b457b8af60a42594c2611617167c3134af78a0e0f2414e4aeb8786141a4f4c18102fe27a2573c18114b12b761e18106959709cc15f82a8957b0f241b14a8f863a0aca536c443166d299e0e98c168c1b016c02c860c94331374291497f837e01ac5c449678746039a4acc14502e9254e14484be92a309ec0168012928b0e945804935812602f2435c0f50fe921a618c828905dd219e2d98580893b121c26d852086a312741a84865878e100a431c4dd048e1492430c50304d5217e2818501168d118e003846290b708f41314859918228741608a1e90af283c5108465145121561c184ee90a7119450c455589b61552428c2771665213e1c384ee90930f8c293484788f608dc291484392ce256407689189083162430584e2907f11ec291483d883a20ee2dc85869073258c07689108b0b16140f548378c02160c0f54835881a10721a8c3510b9707b42c485ca886710cc25f48338b1220ca1cdc3cd0735171e07880eb126914ae2e3852a8aef15dc1a748338c161392418c0ef128920be4bf89b301de253a416c1cd028605da415c471030e18442c88228829705240a584be905306e45d04827909a08cc0264825860616c2411c06b00ea21c2410c12101bd207e2678512903b0c7415b461f8c3e17fa40dc017008120661cb82ea902f06640b84815839e018a407c477009d203604a80e6901700d45ae4809805e201e2148162900b00bc0094803823e023c05e47ed862a1fb2400c121039e09423fecb0b0b391fee205841c8ff30f1c20047f7878a0d8a3fac08901bd1fce1e982ee8fe30cfc1b147ed85020aca3f5c4f30a0d1fa623a85068fcf1304152c23308ee141a14dc29b00160a923f2c02f05491f8e25985068b9300a413d829c8aef17242bb47e187820cfc1b247df867e0da22e3c5c706a11f7626484e28fb3073c12b47d78826104400947d5867e0ea23e8c48b0912018c19b84028f9f122c03147cd814e0d923e5c0c502051f26308859104591f1e5db84e28f870c4419b80628f830c142d847bf800e05723dec27905a60ac23ddc02900991ee601581628f6f00d42f18af7016100fe078803e82e301ac01081708f6b0f1c08347b3803a0b04155876d00751ebe3d78a6d059a298a3d7c2c1058e299a3d6c953085e25423d5c11f011e037a3d4c38508091c3601f870d02651e9e214829f05460b841e083648f4b037c071809707511e8e014804e8f430e341f1479986220fa23cbc79705fa0c1c55e479795960bec55f47958792141a3c9c285050612fa3c8c27f05391e3e18782b28f1b1224290478b85fe0bec5478a8108760b54159478985fa16c23c3c12500c51e1600b82cb0efd1e0e167803b0f03150c2d5832a8eff19d401d477d80c20ce23bdc12904a11b2e09486ca8ef309cc1544777810e02f2240c12509011c3e09980410e1b151c2b646f3841e082425f46d786360ae2365c1d715cd1b1e18d82b68d7709e4355c31b056119d629e854700810cb62d5832c8c6b)))) (q (q (ReplayFast.packedGroup 6 0x27ea308c47b0dfe145e5988c650c222b4c11d851693bf01243a9c7010ea61ff66348bb70e911fae11d82628ed71c0c3fe81ea8eaf012437a8475174518d64ef8aa904be29ca22fc8d514ca0b0453540498dea112423a84c3046618d402483c716a612cc279842b05e606943b582e7016611942a840498092108c0248413046611d40d780470466064c0e8875681bb0f0c06e40498dfe11d437a842b02b218d4024844908be0f0c00980dd868e03743f58b2b98ea0eba22fc14f08bd1fae1e183ab01ba004a31ac2330dea112423a84c3082210ac660863516a6117425a83c7001e0894255840706622e3c15b828a895712ac3e580c316ae2cac10d805d166d18d637f84c308ea1bd422484110856053c31a82330fd6117a28ac23b0a2932fe06d83aa88bf1c6422f463587620f0c22fc6db197a301c0f5858909ee32fc22f8634998311d420886f50466112426184b71982141c1e18c42998308cc25b8b53097a011c145881d0c2e126265fc1eb047616045698516997b2ae43734cbb841e031a37ac4490de9137e26f8ca9097d2cc611d8b309947006401d49e793ce29040c188ca93d3328c45a89e913c11d560a886da8ea71d4c3aa4cb9809e32de02c805704ad32d65158498832f297c4fb8197149532ce5da8cb18c02160c62f4caf87160342656c37d080d317607c85068a2331742884c6f98de1f1a654c1e519511dae3b585068deb1bd46578475195a1262657c029109931765c686708d47049c067469b8d361a8c3388b8d08fa1a82351c5110d111a6e34d86a50d4631a43ec8c5c995b1bd40148cab809e28ae02c805b0921282e505850f13f728ac4fd4a0b941624240bf8a3e99471dc465146f588521bd2654c1e70025329e1888338964f07540bb476b964e015237ac23308ea130c37a85c904f60f243f582f28eaf06bc24c877d03251bd61198475035e00a4119847509861bd4030805f0eae064a37ac0470052329c1e480a70dea0d941be8029008e1dac23a8ca48deb029c567835503161bd2653c0290ed6011c119847509860a740088193039e01545a98ca58672126257bc6e7176a18042c9822c8fb30ee43904771830605f4460476b846611d40d7847509860744191819300be0c643abc0110fb2015457b471187922b3c00980a306c91c063ab87110e011bd603180d1044a1bae05d80c88a2f145c40f876b079a1dc236dcc070e911b6625e82128dab1b5436d86eb06de1bd236ac6d506e60dc436c47578e261d5c1b787748e230dcc1b88710994728444f488ce994307a413f4c9f8b1a189264ec08b011a12fa64dc3c3075118d60f5823b0c6932665878c0e992f07ac2c4860b18a313945da8c5096a70f1c28346038c062d4a4ccc1250716032239bc7370e41265e1a282ee8d1b1a341b98678912f266444b82c5132d325619883ea9927133c3b247f38fe60eba648c38515bd323e1988406984f309c2de4c0d8e6a0ed438f47d1878e1f44290483587721c6a2efc5890c1630320a9c46f02a6177a3b4c5a10a89177e27185df10691d563b4875499072fd464183e28ea70ee41d98752961f2c3c0f54c8d814e0e0c1b2467188fa19c2645c40d08d5285e0aa8a169913055c50bca171069321e0e88b0c990b05bc2184c83961a0c7c5fa4c81862e0f8a41ec83d03d531fe3c982b898fb017c19c4c7b80c2074442449d193a20eba63cc00d00220d2263bc05b07d131d618b82ee8ba31d2c5f9439b8ba20e6a620c3cb0a491c66620871898e711c43314c7188e219fa3b0c00900220a723a5c4710d050e6e19e839a8e0f11c4342466b879a19aa0d0c1a103d51c063aa83750e011ba626681f68dab1b54374470383be098236ac3750da91bfe38187070dfe1d3a381c74b0e061d82637c4c9099a132c3694ba38022002c2088ba2954f0c5c18c8c3e93a30c5c1f449cd939a2a9c1fa89d0939b0fc41f789cc939f273c55283f3155128ae515817f11dd31b603083e298d709ec1774c6988e21a2a633c3750e113196238868898c7029c0834b29981e08f45944c6195da057262fc15103d5317626587c6957320dc5da490795722b1416089068edf029c1b5473187661cc2378c73507661cf2364c6c90de208f43b74c5b879a1d825f0c3c917c131661e0833f06c61f8413d8c57805a0a7a61ec475187918ee37a83bb0c7531560a8869a98a71324628c4cb0e8d313e1c08364989b1ce41dd864c98970f0419f802f00560da261ac47518691c6638c8716989311bc38d4c4788ea310a622c477093114d629a84e48e330ecc38c45d586e21c922cec5d50b391cde1da873698872ff41784c41876a0ee43974769876a0ee43b447a986661ea2250c4d309411c0e1b9870289cf20dc2734c3f89aa148261ecc35183d30ee013805292a70a1c4a94c3988de30e261ac011001630d261cc4710d0d30de04d8350986b0a2413d8ba2986710ac22a829c98630dc4616c09d06a11916616864507761c62616c3b9077a192a2f5c12f0bd50d461a88840985705f41304c2588de1ce2611c46f0c99307e1778bfd861a2ff260ec09d16c5306e18682ee983313742924c1786e21ce2578c33d18091076206846f15e21072609c4950a41303e268823d0a25303626684e4980b103c265857918092c7e0f68b1f1769111e26d84468c07180c3124c0b961e144a604c11f011e) (q (ReplayFast.packedGroup 6 0x144609e819084c308c4082810704c2176207cc04b000a03e41188475036605645cb40f98dfe03e2286c0ff04d3032408f80e684c701640308ca4826b048407340f987860ec41188005089203e4134823704c503e61d8821d026a03e43a44147830e051a285c00d0f7d012e118800508ea130c0258507096610ac27cc105020e09840448167005a015423fc27b00250bce3838bf683c70bcc208827b0855012e1e183b108ea001411881b503c609a411b82630e0211fc1cd804a84c71ff405fc0bf04c6012a0f1c6ff03c511fe3838bf70e790e6e1b88c7117ed078e00281e308ea08c40da83b10ff9078e10e81e284c7187c1e685d084b700240088c3283c711d40028231036a04d61d880bf07620f0c09a81e317e6034c6388c3701fd02fe05f873c83c704d45da8bf30c0231c41cd874a826b1a24415823f0d7100f61818796800b00f41188475098600141e4850709e604d462380550a520f24118832105ce066c1308b10826b00f42618475046200141e48507162212d41e480f308520da2025c82b0d11001601e8231000a012c1e380fd08ea112409a8cae83372e5c0d7413584d6066c24c807b0672018409a419b8c6a075c09ac05f043a096a07ccc6918dd02fe3838bf2809711d4224823104ba03a4261850709661174294842b0b920154190850d173203e4081819b017e042c285808504c60fb409a856d0ae6159429880d900960b9c0ca8047035e078c365882d16810b9e5a8884a81f3172402a8b0316ad001601e823108ea130c5ec80f9078e2d4c214845d016600140628407092a2e3c2a8846505cd03e601e823108ea130c07c80fd0a0e1174131c0c50dfe153a07cc449007a08c407c804704d6098c5a3821d1332096a131c06103ae0ce462240f988ea03e2002cbd9004e08c412e84750986141c279852f08ba02cc27c802304c605740ca8c470642015417381b916fe09d4296810317322d5c0f1807f000a15f2131c23102060986008800d09e6039c5ab805f0437305402a41a1850e0bd207cc0270cd500f601e83c90dea11d4053836901f212e421540f9804e130c07c803d07921bd41b484b5067e06a442684030726013a07cc03d0dea068410d80f9097a2f8210dc3c908ea130c3f1842a81f300f41e486f5004e03e40ac826101e62b3c1b440f9804e00f437a815d001a04ec10d8261079203cc073836906d6048408f84af01f2031a130c03d0342157210dc3c917c5068601e83c90dea112423a80fb04660da41b584af097212f419f8341068610ac01382b51956068465c802702ba04ec5ec83e101f2031c10980bd00be0bd410d86c904c219b43898a4711960b04524426198b6293210dca79148a119453b41a186da05a627486010b06053c0f540f98342089206dc8e314be060451240498e6e158c3008c50807b1bd402480db078e00f41b68407109a1fe407c802506620db41f58127019103e61e38475098613cc1e98b5301f2101c426800b004e0bbc21584b9075d00f606d80490dea112423a84c3007a10ac259841108262d4c07c80fb0a2e05a43a48c690e6e2eda0b4c517095a12ec20481690436319464986ef181a08ec29c4169878e0fb407483cb10ca10041988337092a05a201ec049004e0574008803c843732cc288416982d21b9c10d8c65181a158c31184f70b3e08ec1308263022201d4099856b08fe0c2c0df85b102a218aa23fc81f0ec9086e6068c650b0905a60c884c9176a181c2e18ab908fe086c0b4822502f227a20b4c50f02d2030c4f382271369086e56b81510ce105a611b850f043605a421886e488ff11fc129822502f208ec28a447f976a182c2cf847f018e02ec031823b04c227a40c181d311b111fe0f88bb50c16167c061823b15ae0984131830b037e044403a81330ade2e140c1847f02fa07fc44f887b112511fe443847f1129145e25c83c70fe60eaa28ac8d902fe286a255c2130343030c10d403d81b60f1c024844908ea130c013815d001a04fc28a81a1004e05740068349007906861e38b5308ba153c2558224807b009c426815d029e00f427e8aed0806131c1e581a08a2b009c426815d001a053c1e3803d09e62d4c07d8403080e0f2c1eb8517018e02f428a813b027e009c65c82128a2f0f2c279802702ba04ec09f814f007a0894061851715da145626381a18a2a1a5441b84e30cda11c40d045158a2a301c3774515961e145228bc4af1972086a12bc1d302ed036e37f85170eae0124224825701b518d60eb849084af009c0ae813b17b2053c1e1804f00ae016c65b8a2b05de0e2c36d83e9075a034c31a869b04ae1a9653a8a3f0302242234dc7d90d3518d631a825704762aaa12bc50f149e119455140db8dea112402485170eae11d4261842b08261a9425c83c30eea326c1d582ef10d2036c030825702ee1f241c58a0a8eeb0f0c2798c750ee91f2634d80d30f921f660c38af68f9305445cf46a589720f0c63487c905de0c5c1d580d30d4a13a430086db0ac61f6462a47c9878613cc3bacc5d075d1a9663487750cda1f643e4466d830e1a9228bc517004e012422484750cd7213465a804e8a2f012422489df0a2e184636a8cbd0c22054434d461182a219ac33645178e3211d437a8449009210ac20989df0c22126403d8339194e018402f825702ee1bfc28b89fb071618d24fdc50f0716) (ReplayFast.packedGroup 6 0xf9e17d83e70be22e0c21c82aa87cf06fc03c82fb090a142421c82ab170616fc19583ed07ce2434085890e887309c463a4433887210ca47ac2d516e1041e1198047020d210e1b286230fe90e3e0318431071e1e323ecc7d911ea0b1455b47d9857a0b04482468b88e61a2a369c7d910851aa635482390da508ee11d86a8934b01bc09849a1878632fa193c2fb064d111617d8444933b02045bb4999804a02b24c5c02f054525be01680ac8f0701cc3c14965863a0ae2286cbc3064d0aa6405850d0007000c1544963812a037a4b0c31101f20fa24aac3bd0e3920c61e38c908ff320c43fc493b878e24c240fc81f162917ae1dd85ea907320e44aa493992722674077896290a30c04428493381de24ea3f8c9330fe12576076813292af004400781e8927f11bc50b493d89ea126a498c4f10a0d24be1dd85628d2f01c401d457b8af614f22f4c15502a21a5a29bc5370bd11db63b686d4925b01cc27c48b3866e101a44fc4c10e5508b60c3822c912b055455c489389a63212448c08917d51e5626282330f29221e0e98958850f0a1c1d082f490f722ec16389fe8bfb00242fe449b82aa126a434c16f03ed216e019885a90cf01c403a80791165216e01a80391131213e089810b11212136039806f138d212e26284f30782141a419c5010a0a06ca10dc21b04f601523eec02d06c51f6641987d90fb920f61e48368906703c43ee46f781e203ac49646d9895e1b62354c6f7047e1aa20e8c1d1032520ae18782b6903f2c2c42d47fd8ffa03bc075893e8ffb24c407889a48fe31fc448f47e38fc6244a3fcc92512c203b44b747f392b603b44b447f192d603b44ae47e392ae03b44b247dd927a03ac49747d981de2682332c15502a219923e7c01b00751f360428ba68f732bb43dc47c9810a03623dfc14b03191ed621b84be8f17043c4c5477f85a22f023bac01700751dce1e2837d01a210040648365043a1dbe09389348ed70c346354757878a32b23aac0070ea91096106820304d9059621281648eab003c14f47538022003c650461b80ee186a3a5c9cd139d1d260a181cd02e90c5618a82810571111616184448e7b09ec63a410188ee040239bc3bf07aa0eaa38fc1d502f5126e389849b10791c4e41b84e48e230be41934165805e0592144c4b907560ebc1448c748cd313cc3344701848a09b237ac22f04d51bc61cb89ae8ddf03cc07045f7888617da04fc019010603ac03780d9013e00ea372c30715951b6e17d8aca8dab0c0413b82a88d93020c08580d88d430b343bf469b87e204445f8468d811e2faa339c3fd194d19c603d830d009a002c17a466d87822eca335c38315c519a61e185fa8ccf08dc620462b81362d8a313c0e901bd188e1e487cc8c3f0f240538c4e8c2301bc0988ba90075181e1c08a248baf0f2458345d18462037a2e4cc0f193e2c122e1c8c1085e23722cdcb81085500f61e5803c8afb0f24646457388de322a2a8c4f10fd100fe034803e8a9f0f043f8452f89b20884427451785f21e2a286c035171513e6165801d00750c861df8320891f136c2478522890702740f6443189121f3a1fbc3d90f190d0e125824900c50c861ea840282cf04bc1dd83f6820b011c0da409f8aca14f2024c33f0686039a002c0490466001423a84c3036606d409e8105013e059a082c00508ea012411981b5036604f41e38166813f2d4c3da81050a2e13cc04f813500be09f6178805484b7104c12d41678366064c02c806103a2329205fc0a706fa100407f896706c901262248048809708ec60581ea809301243a4804b064201260b3848306da02fc00284750986012427c8c3d04fa0cfc3f080f5075d09f62418049000a059c1b680a717920d0c28640498862130c23a8167090602fc0028c3d009213cc5a9868d18a218042c18593030e09f40f5814f085612e429783ae84fb09f407f852f81a608b213ec02d01ea0a7413e83ae809331a40244431809602fc241836d02ce10c4297419f830e067a27ccb5309f212d43fb452f9966199a218c40107962e320b3c48302ce1d2463387730a5e09a6265883282cf059c134848306da029c3f042698dfe120a0b3c04b09060db405f82690ede059a134c04b090610c40b38299052a120c002854f06da09a400687108a9f029c07f426986da03d413444318096120c05f800518c6059e36a871902ce153c218453186fa1002241c4830ae511ae0c38c5f10ce11aa241c04b000a166c3ee86010b2615442988666864315f421840a5864202942414531963e14c4294459b8d1215f6373823b02a21daa2b9c7550d15153e63286f10a9e158c2cd455199621f72218c6730d4208ec267840f08fa144c31186250c4e160c2eb859f03d630ac218454f84761c0a29cc71f07721cf212dc47504b514c6069809b01fd14a611d822a85cf0c8402a82e70a5114be62a81ea8a5b0ee436e45178a0e2f1c082439b88e219a205fc3c9078e1bfc05f42f3830e08a20b3c70107360bca05fc3c700960f241e183b1089202fa07cc05718f902fe3a98611047602fa059c07d00c5012e0028475098608c402583c716a60414083816704d5012e118800508ea130c02583c90a0e145c23a83c901f102965a880a5033202ca130c02117d903e626182310a0e12cc27c82610855012e118800508ea130c02580f90a0e098428bcb6d04d5))) (q (ReplayFast.packedGroup 6 0x5fc4dd4437830605f4452441f9372228c0c089b687cf11dc42f435388de126a17ac83b083d0ae61e28406855b048c64042ab895e12f410a42278fb20b2c47f41d587ee22cc03141cd877a02742e58352838704a41f441bd81121bba0bac0750571050e118826a812701dc3c44035844a13b40644015802a00d448981bb122d00d600a8175037a246a00ac035002a01f404989210386050a049c3050125070e1848093812624a201ac0350fde244c0bac90510da2cf45234035922e00d44368183030205d4488813b122505d600a805910da06040ba8912806b246c0f881c31216046400a806510da00cc2d88b890ad62e140e1890b023221b401a87b3121e245c2af825f05e9070e01a87b3017a1fbc4da41738576154a0a1c91f05b2154a00ac917002a10e206bc51f0c69005648b8a7310da00cc06b81b703aa07340e98929122a246c0a1892305fe005448f82c50306244409d82ad02e610b4242850f08ca249c490880907ce2aa448e417382e621b200ac01501ae073448a81d51252110c3f684de802b245c06b81b70286248c0e1891f055600520e1c44308fe070c4934015923a21b448b891901ae073448a81d31236060c488814312460a9c13982e5044e00545ea422790da00cc21685db01862e0c113890a8287050c2ab891e855721b40c18911027620220a1c86d028605ce48b817317aa29120b9c86d01ae073448a81d31236005600a890e8287035c0ea892903a6246c0db891702e60aac490876b123a09cc0a142ab925209dc0a1c42d061229cc43680330306244448c8809123a0b042d782ab124a2e0c0618b890232242a06bc91714e621b401987b30f3a1e6c06b89230c5e24840a1891f060209dc0c18495122224644948b3716fe2cec10181fd040a06fc21684371236242c25f811917122e0c15585e305760b1c1608927124a24744ef84ed169d050e06b89230f660c3c03140d7922e21b43d98143123e0bec27c842d087a24a40df8183122224641568b7f1676080c242891b1216143c08c892701ae248418b806289f3245c56b886c8287110c0a1447f85aa247443689fb09f111060a28176857306fc5c442a985f6043416182a88287050c53541c38636070c15c42279546074c0ea891b1252046455b41c380220a04490882d164e24542328928802b245c0e18a0b00de00cc01a87b3030624644888a1702760bdc11380150076110448e802f08fd005617b8035002a007448e847f88fe17dc4908301123d089e12f822688830aec16089c7123e249c22186c6844f00d43d985410ae2089c17ac9a50c4e24320e5c27911e9025e0888824812721b448b818115ee244a01ac00f0f6a247c220890d006a0bdc18383010126249a01ac03514d9024e17a8920806b1edc4938097039a24540ea89290396245c5398093121600d40e9891b02321f142d8856b00c21ecc487825f023227fc1f147c5888224341d284df88ca248204bc441121a025c0078007001a1e743cd817502ee10dc26f42f5874a0bd23dbc00d0fde244c40581d30f8a1fbc489880b03a6024c485811b039601fc5bb800d0f6d202e532880a8f6f1edc21681769017246c03f80931216202c08d8b0a90171fbc489891714e607c4049890b023600340bc882902e9110648b844108711ede3da891f0126242c03f87b300ca2a8c031892306220c3449387b712411106532880b162a00342208b0e963f0c441fe83e2962b1ed448f830912522bdc436480b801a202c0e9890502e92c4628f83929017299448d843d10161ed448f892906122c3e049890b022601fc585c1cb16ed202e0f88749044e24523daca6d0886003c15c80931216072c03f82f706360c3c493892302362a8c405444183e205e221cc4391225024e48b84391226003404880930f3a1e6c48c820302f211043da4a6594ca243a536c9130fdf10e448b41cb961606dc006817516161fbc49481cb14d91fbe58581b7001a1fba585c913038224540db8b05801a064a27cc03305fa2a8c5c4853f09f1050e008831512ca24844948b0b1226050c58246a782221a9a585c86d02fe244409e8b0588ca245257bc91703aa10f456bcb3714892ade17f81cb17111a5e17c83248b5f00741398309057e10b415585af0a861a5c48b4aab80de00ea554c2bd170d186613c8618954701dc4874a79857a1de23d9c7b310d9271e183891f06160c0c494892105022dc23d9c7b3138e244a53bc14b032529d616b882a94e701d44874a6d920a246a535c44302ed299603a89168f671ecc4874a4f878a0da2526c2d70aa51ece43687b3148f24440c189168f6721b4037805d027629b459b891f085a10f449483090f66202448e4a458306244251fc125017906f60de8916905310b40e68915122e07544948035036e20a42d885a30ad61214030805d0a12143c49383e907da243c12f8136942f097c2d8856b03e2080c113890b121a2ddc4d2807f0c4d282e086810f1216083448d49ff87da04da4fdc111121d1a9e17e86a693bf0b14163892307fa24924e7c10f037a16c24e6c2d90c39271e0c08916936b24641018912900b09fc40247a18f422ec22f8c07906550ab621c8913027601e42f88b830b460c2401c82ad085a20b459b891503a620a448d8119121605e41018918855b0b1418482ac850f0c5c143490583fe246221cc18110d9) (q (ReplayFast.packedGroup 6 0x25d2294c3b70c9512de29484b703d915e649b804d114514d629a86b2881315e4204842a9277130c49d883190620012082c10500c52ac625881d112ba148a2cdc5050a06166a465c8df11ce11944654a8388e21a02382ca830e0914d636f84cd09ca17fc2c586010b0608e429a4a55867e2cac3364535899a07ac29a817d0dd128be38f8498814702ac05187d6942f05ec38f8262939f0f2422a8ab0933f060452a493788ee016425481ae8d4313c42c64649933e192217fc0670d41040e118810280f301e417f481980ce206206ec00f01b9132610484c88887134c221485180722142350c0210d41210e03a89ce8127044404940498092210a3a8ca1705de017c3fa8a2e8e131c241b987509267033c4998a3e8e2f24dc32383b70e2d267e1d9864a92ab255432746c1899a1b02499c0d1010e033a092c127024a1492354c4cd09961b4211dc23b0d511f8e1ef87d48def1f8c37b8933133d1936326871a9587305c3a648358a3e09aa361c4cb0d851af641a873886e31b341b886bc8d6b11d42618b068d631ad41dc86b08ca718dc1dd86b4877b194c1de87208c9b0ef43264ab78d620ef431b46c3899a1b0a529ca53035d2ac62a88004955f285c3f0467788e219da554c07b036508b606a822c89cf05442734aa3877e054a541c3730e9929e612684dd078a199c1be81d48c4f08cc3134a7392ca1b5c290421389ba08741094a6d84060322126c24d09162862535c3c7160d299602c87ba84cb09942834245843a091405dc0bb0421296e383837118e1294e0d881b29287104c050466789ba093c4a1416782ce199c5894a47877e141a0b0c01100160582522c50119210aae1558440945f19b418b8a17867e0f04505c15301120eba20ac05718ed0cd626284f3067e12fa100c0c904020342197c32f066a018a0e7c1cf082903fe01380fe93ff093403149fb84f22dc244ec1af113a06ca3eec7dd06c9277e187855693b304a403149c790c60c7c5ef49bb848a018a40fc3cd103d26e61ef8bf5024219b22ebc4c50bad15ce1ed8400830f061c2b949b7848e177610e826c8b6717742d985728df718f41dd86fa932f04a46368250931b01f41a1494387b61492430c753053d18d64ab8556817f0f2405f8635014e0df44a18407080200a44b3898c8e6f155422d44a787aa1cdc4cb83ac89472f3424c43d784620f0c1ea886507ae24c419b8331068621821ebc3d5094e128c1eb87d08f3b091c3ce49b5832607440e78522934b0884571497587aa14824b9c2c1145d23961178626848322ac47283f311c107ce0f98240910725d4441817f12e5268e26283c51261268616089d8809f0a94027498f82022dd437a47df87821f7a3cac4790f292636081882701fd262611981ae930f2d543e6496d86fa1fda46bc8d116ca235a4aec1cf0951250e1e4836a9257131464e835d105120e6495883881df250c07780ed12d9250e00a80eb128524e62328a5a925724e407880eb125507164ae8a71038a290a4aec1b9037e294a48fc3f3123d24a60508366924f148c1f542ff85fe0caa492c08d1355248e4d5896f0855215611084d910a922760138162911f0cdc24c484f8216044c4c8478b8f16042c089898c8f172d6c4c44119909e2274086888e822b0454089810d0232268a08ac78b021604544c7478b8f16261a490c31905dd247e17c8077012e30a241bc83709c50f4e1df83d30759247607f8add1151246e0dc8b88923308cc328491796f62c8248ac00f001602b2489cbd503b124462b78b850f99243e581896e808701a4021490d89760852485c9631612037a25bc0eb0fd512a625884a9096e12f453b44c9812228fa0a9c3a9075d02a61c0838301521cac0a984c90e59054e15a8b710c3a0db42248c450e4e054c34049058faa1c8a054c38105620c6c24e82b4814302840548012904b042c412409f8216027a242c01d09090aa603b82a8888b01dc222419f88e2067a06ec00d01b923fe118810490db017443648f5860230ba27cc2fb14f1083610684f891e7069458b40a596da02920b2c14102c92136038884c8eeb019c3ba46c981d61b22380c21d0e0122ce23b88688fab0f043ea48a9823e2d2a452c07b0f75228e23b81b48a2f0bdc28b40dd800e037205fc3c7017d224e2388c8890db092463d4869845e06d242fc3bd186120ee0af8163027a20ca168c2d10c2d0ab61d282ac905300ac58c482580d225723e6c1130f9920660cc8bd2901700a413d829e8fdf048440a47d9895e2f42113c2270fb20b1c16182bf11e5089e11387ef059a0b2447e47ef955e0b3c4784227844e2ac23f6cb4d15051f160e9817a8f6f09e45b9458d88ee1e520fbc58d03ed1ed626988688f67088c5a3478d87ba1e32133c24704cd1e9619f861e8f3b08c459a479b8a5e02f23c4c3c506f614bc3b5c9350eee0d92377c23104dd18d61be86228c4f130c5a145f788ee2be2298c3c50a61089e1138ac28be708bc13345e38f4a0eb220ac4150325176e28589aa842f255c3c94215842a085c0e984408b9713345dc45af82aa161221ec43d0e3d123626d83d9091a14821d4c0df01ca048c1d445578f260ac229bc1d30ef513e609281d304a1137e16c8616890b0b3434d8ba9155511fe1818818888721a429b8892887300942f944378f260ad21ebc3d71341107e20f84371152) (ReplayFast.packedGroup 6 0x7e405c80df06da08541048c3d155e0c645fb421598ce1d8a104c6810e0d037e10e80de817307e405c823116dd02e627080310dfe07e4018836d043a2dbc2818505080e100406783110f5602e43668289124603420cbc4e1000901ae1b080d080631124270803106a207e40358189843a2d1a06fc701078a0df429887570622037c366873d0a9d01ae0fc89b7006207e41a6826f00d613f40c4826d032e066e27e84c312d6166c25c84bb018208520cbc4c306be0d5406384210de5062601881f9069a01ac256896b06be32ec13640cd87d21e64608406b83f200c41a68c3d04de141438080df08ea0334251825d155e01241f0806a81bf0df42988757155e2fea035c19714be253c5258a8b13662a4403581b90606045c1cb86290afd03360c78adb04c500c627081f900620d341188267000900c60fc803108f208bc0d7821d04b62dd42f9403189c207e41a68031071626dc06684c312d612e425984bb095a08540cd826c819b13840fc834d00620e2c3808b0301be243c146864518a6138c06686010b8a066c0c486828337299c45e41898312260419d834f0f8d00c6270826908ea08242158413006208bc0cd4031898607e4104842b097612b425984b9069a085405c8209085612cc25684c3097207e425d834d042a104c20885dd084a091c2518031018222f2018c03100250826270820904d308c4134420988ea1d84104822f10d206ba104c1f9136e243c23a81f913060dc462382e7043a2c0c261826d018e082410784210e650dc6487847503f20874581870104da031c06f82430f0e2ff41e9434d843a07e627081f9069a14d41a8c231139d0d362e581f90a6a08c426184e108ea096c268834d06a204021a6c34d0892172c3588c7306e10d360fc84e1069a08cc4e78535069a096c4c7434d83f214d41a6823108111336436818e881313844e7434d889211d431f85cb0e321334272837116c618046388a5b0b8a198c146834d081118fe0fc83c30a6a13cc35a462b89c21c5a2e5c1f909c209a4118853486a31c5c436819284d311d449d41f983f21c541a8837304d21154356435183f209a455b8351013a18da273c33706622792134c1f90a6a09a426684e30c02160c241825b09ce263c316426986e609a422a863e84d3133460e41f988aa09a429a822f13fe172c1358237159a0db426684e50bfe162c0fc80af0c5603222e5c53504d208bc13586b3046e13a42ff858b08921ba40b7872884d327fc22482690cf2172c34284cb099a194c35746859962139233cc2690cf213a43008685125e18b2342c9ff0d0919e665884e884d311244ff866104d219e44ff83750e0d09a6134868186ea19da134c73b04d2317a330c4e90c02160c62f86808b971a141ba86fb0b9619824ffc4490a6a1dcc04d86c316c527de4fb88e30306297a366c401173a09b2357c5cb0d9a0dd43574985930a158a4f7c5050369265e0d7885d00b2064a434c86914ca064a38bc4550009128e0288a2b09451a0e38b866388e231c456a8682869f13d41a78c7088e711cc33145158a2a27ba4c6c495044d223625f814d159d1ffe12789fe8fdb2bfc1c747658a061264199845a8e6b278c5b488c48cff125403e84308b6716cc5af43b9877219fa082c47702090dc61b88bb68d8b13c40a589b48d331ffc4da448f8492123a1b8c37117710ede32883b70e690cbe124824b065e3112269c6c509a61d92319c98d04d5117e22f888d0fd90eee31983bb0d311fd650582ef18ea017c3fa83aa8ffb140c3eb842a8fe730fc4cb8b0c802b1ff43f98014940f304c20149d595b62d44291412181c60484091852492ab1c5c26589548e2f1c5c3e3473384fe2a4a38ec66708611a2e3458742876b1c741da873286e3132c26683709343316455749839456223a456c8ad13aa0b2c4d04513940e144c4c14a07952a23a41638a988c4b1a8c5fc4513859a0afc475428b897a0a2a268c4f315d507de268851303ee1892500c05f17f127f639686b3047a1b7a4e8c4f3148d26161db872f87761cba4c1c8ef05822a724c0c9d1075525ae23a842a9197232c42b495b8852116a41cc83910dd226e4ad889b05820b2c54d495b952e23a41628a9491031fc443782c10ffa005444080ed12b525a64c0898305822612446c2cb058a298a444c889111922064b482c112d521fe43f817d110127b623a8413085527961a1826a907320e40bf86f6913723ac15e88ec912f279446045b9912e16e444d88989187231415f88c293cb287c1628a22933723dc5d68900917b279459989ed117925d645e8a07058a28024b9c29b044d24e6124838e919724e40c088ca9273290449c8a60918f25cc46382c3118925ce16382cf146923264ba88c8919f232451b82c51479071e52c8a570582233a0e0c1c10392071c5284937926e25ca21fc43f0aad25d651882c1146d22ee45c88bb057a22da4b9c8c711860af44624937926e0b2c1628a2c926f25cc51a48a38032005c00a4853941a214c50a47ed91a20af446945e380de04da2dcc2cb0582266a2bbc36d059a0b1c3d7818313f9129e3f684a714fa2382145c4bb05151586363881d187d129e5a282bd11b5127e0308b9a883715842dc828f0836127c2bb40ab853202ac3ef43198e460edc323400f8cce13741df83d512ea178c18c82ef094e003c06f464b89ba))))) (q (q (q (ReplayFast.packedGroup 6 0x154615f86e50b5a163c1bc447f84ea11fc3b480408a6f0c444ec452988ee2622287c8c7119d140e1c683e089ff05540a8869c88e31124515446b88e211aa1ccc1df033f05440cf839918bd13f64ba887b059e0b0c45c44e790e621dc0be887489bf226c22f825f115913460ad8159002513160408b90897300e41808b8888d316ac234443d82aa05443374413887a104a25bc50f11f112ce45283708947094c02a449b8c6a0ac2248c46d184e2ec2246c5fd1011094602c805704a1120e21d881c88e71c243b3446d85f2179a234c2bd064d000e2ad85a9060e000c5c94461803a00ec496806f1381111e63c8aec884b1e4c5394413961a14dc61f43d38aee0f4c15f88d088232bfc653440980b21df21fbc22709d610da1ebc2c311a90f4e39a89ea87731f1438f8b0c876b00cc01c88dc87371b1c40e85208197032c4f84391943e0c1c51340ef9056207424c4015802a1fc415e80ef135203bc2e3895e86fb241c4cd82c505962aca1b8c47908260564215414b95da052a1a7c33f069d0d56265875e869f13cc2628c4b18c10b9e0bb8c7908810aae09d82e68423136426082ab04210d364b48888865f271c1f188628297052c0d7414583ca13740a280d2839f19240e7872e85cf2c9c24c426f80ba017c24840bb849e02ea115c01117fd084e0af80aa841b1684614420980620d4c39341ff932e06d20fcc88f09320cc41a141ed82922ac20f1c3c114a9075627885d6839f0ecc294418f97d2242a0b3c57303a9050e3ed87be82070efc20340dd80ee1a9a069c247042502ae06e81670f3a00c406e816709c202ac23b88ff0286092c1248431071e0cbc26d845a815700c40558c39093502ae01880ab01a630e436087390e622ee2069c03102ce02ac0a1823718720f0c24d82310d822bbc06981030aba026c5618840815703740b3879d006203740b384e1015608c441a81ce815708c41e383d709e2063c125824903da136c246849d04de078c3e181ff0f96126405586f9053620344b384ff0aae221c0cb41ed83fe116a0e7c23109ce21920c7c55503f1059e0c780dd02ce066e12386f482cf063c080818502ce05540cd847b0b65066e2708031039e03720b3c4e101ba063c08080310336082424381d10d52116c00686f5006231342728bb90c02059c2c1838103da28fc591420989c200c40e7c19b02021d244598c4500f6137c0e784e108b60cbc37a41cf8aaa073c223419b845e066c24388350f52116a0cdc477188a223c198833306861cda0c7c0dd136e063c0cd849a83ff0ccc522849883f31d94135419b90e2177c239419788be24dc0c0817d1175063e018872681bb037401883530e85037606e8101030a2ed430085930dea08dc1144167984a312442f8c2281bb00c406e81670d16126a0b3c89501bb00c43a1803119661a1a065c8b5058227ca055c0a70ee5028e49e86bc8133255c4a94031889211540fc819702ce00c4278858d04b608cc23a84dd136a06ba018c47502ce082401880a3085500c610482990336059c0fc819709ba13844e780ab049a063c0188475098602641b68623097212f406540998412059c05382950532066c0fc819709ba13844e780ab049a063c0188475098613a430085931952032c25c84130fae188c0bb80990956034c11b822a8197029c12684dd09e2223425f83550dd61fb460c820d03fe032a055c0dd01561f5c3fe8335052a32a210ac3b90d1d08260cd84e10dfe19820cbc19702cd066e0cd80bf02cd078e1e387d10f86101a0cdc16708ea066c0fc84dd04b609341e381e3085605dc50384bb09ba0fdc126866700c60754255860d111d078e0b3819b078e11d40fc84dd0cce078c1fb824d09e2189c146806303aa0db427486010b8a198c2b1820909960ed2104c4e90c02171433185ed17720ed42078c05041211ec447420988d20e4439141e387aa1f420cdc62b02cf066c1b6816705ce02e418c834d1771066e1b881f905ce085423a816709ba0d3c05c884b073621f40cd416783f2085426e82e708da059c1b68455049a0dc41048729099630145b1833b01360d9c1b2850506f9059e1b8821503f2093417384e90c16167c30485d308da1374018847102ce078c1cd89ed0856064c20880a10b3606ba1cdc299052a0d541cd41e388da0b9c0f183d28737137427884c31952108425f41e385ce08541b8864703f200c426e84e90c12174c305859f08e2059c05c84f108da09341be8505052a0a64654839b06ba12e409081e308122a2c4178461034e292a204c1f909ba048426184dd09e21fe40d38a6d11190e6e26184bf12860d921bec4f1098615440d7835914ed059e1cd81670c590dc610a82e714f207e21a7c4e9176e0d3c300416782ce1c1a10ac03109c211541be837118a608521e9c42b13da12e4208892886e31cb417383c506fa0db4018837117690df63968c5309c6182c2cf86010b26160c01886df096e191a1b8c5ff15a6245c36f435181421f7a1a7c9850c91085610a85e109ca18042ff860b0b06164c569859f0fd612dc59083f10cb10b9e38a82e70b12182c272834d89961ca2173c4830c8d09a62ea871484cf0184592426393c61cd445c40a38972028c41e4189897212cc486403188aa00c206fc21d0be500c60fc89b7006102e655787e10a9e09ec3a8403189c200140fc81890062) (q (ReplayFast.packedGroup 6 0x16402b4079808e072c513405782920632023c01b073e00fc03289bd017a024450e88c108c2007429d8541016e15c402b89af008e04fc3084047812228741cf803f118211842a185ab0a8215c400d89bd017a288c0328a11008e2bfc1f68079026e28a412f8b111435011e0818949137a015c4d780eb12ee006c0458091143a0a1c1cf803f1182118429d85a1008e288c1c68bb114420a044cc80a90a9d015e0488a1d073e00fc46084610a761684023801b1446015c04a80e117d60372081c091143a0e7c01f88c108c214ec2d08047137a006c511805701da040c4d78a21012a03841c68bb0808f011c4d780e90122287400d89bd017a0e7c01f80651182118400e853b0a82184405b8571027f04cc50883ed04be2bfc50d838d099203640428992808f03a40488a1d003626f405e84b1097a0e7c01f8a2300ca016440888c1006611843c2853f12920a1c0238a11028625145078a2105f2246a048c091118102f6087810d143613244c94091812202f4067410381e213da05ec9bd17ca287c0dc8029003627a409f8806812300cc4de801b073e00fc51180650992286c048897701a200645f2803b143e14ec17d88431421024600d8057012202f40f284c9143626f401f8a23018225445128a2105f200fc5118269142103761c68bb11441006e21d8a1d052628944608433129226f401f8a2307ea284401980dd073e019402b8811102614b450f82fb020628a40df807905521e0c2dd89930032006c42185b1179e25dc4f08a1b0216021c10789af04fe20a41d181bc820700fc511852d143e0bec1498a25118226f450880dd00b609a450d851f1622040c0e142698066210c134452d8876287402d861888770a4c51288c1137a00fc51183f5142203741cf828708c2150c2d5807908da28a4510828108761b5a219c9bd1182005c1498a2501ba0e7c01f8a2307ea2aac29e85430a8e16ac1cf803f1446019402b813900820c944bb82f9086513de0b28976841b28841c682f9041a2ec20dcc9491182005c01f8a2305f60e7c03281b90a9216d42df832507da2bfc1c6806500ae04e402088f509ed0a4e06e8293050e28741cf82e10df10cae21489e8850f230450f839f00ca007401d853b0a8614fc2d5803f144626f450882fb00720e7c032881110261c441958a2107da0ab44d7810b108605d448d8a1b14520a1c507446988d2150a149c0dd00b620444098292887f1c44510429385b610fc36340dd81ba289c01f8a2307e626f206eca2701ba072c4a441b9873e06e20e5c8c1137a0e7c01f8a230bca16fc0dcc53f0ee903760e58a1f0072289c1cf803f144628444de852d037228a40df80dc8373288413b89bd1422230401c803f1446289c1cf847b037214e450e41b9803a11b42df891f030616940dc85b3052514e64de8a11007200fc511839f0a72164c5074539805227a40d28bbc8a5b00fc51182fd073e019419589bd118200fc51180931422016c0df81b91452283c177801103a1072e513852d039628841408a11037e248451441cb807e288c17e85390b7e16940e58a108ac705844a441cb837e06e44608a29073e072c50e801d04ea0a4c0c185b28a730e7c01f8a2300ca0c92296c03f1446289c17e8a110a5a23044de803f1446024e01980930b7514b61cf803f0be2288a294c03311810e7e01f8a2300b60aec1cf8a2505920b0c50e8bbf143d13de4bb843382ca28821cfc39f00b610cc3de8a1c886700fc5118415859623021cfc03f112d0a1e4ae82870866183201fc03f04e31254514416581d203b44d78089175505065f589ae820f000c0608992807f230403d8949002e019401f814110b200ec0a08a1f061205945138a11037e230401989bd00ca14ec08385b1021626ba0a0c141144a059451383fd142206fc02d805705ae1b1c1588b1f0aa610542168271071a2884284830505d621142db4165937a044403d894911820c2c50881bf007e2874019897f0a7e058442c89e9139a05c40ca8b2c82c31dd44604141807e287450881bf118200cc03d8949002e26f403282cd155614ec0a08a27061604442d8414180f625244de803f143a230400b82cd1556041c4d780ed05fd041e29e85470a7628440df88c1006601ec4a48017137a019408388430b62286c0868993011e01040748820820f0c241828a1f128a288201fca11037e2304019807b1292005c4de80651022204c3bf8a1f061200fc51282c7155614ec42185b114360444085810d144e26bc4c989e901a2023c02b8bcf0992083c402827f02822bb449583a318f100fe3bf8a1f061228440df88c1006601ec4a489bd00ca0b740838bd70a8e27a40178429053e05840ca803f12ee0d7c2b14107937a015c40888130222043c085810d144e286c4d78993163e200c1cf83a30de603043d5810702ca27a21ccc4d5187e1dec29142698b762f1208ac84f0f1604544d68b7f136108562ce87fa8147028c10a839909ed08561d886450e3213cc35a86bd1126028e10a826901461802134c53904d213a2051c5830a7207ac0a78031014513de29686e0842b085432283b10fce13cc38c41cd839a1d3a114c81517ce249a052c0a500a9061627b85950b0a053c11481850a5109f613e85068b2706e406e458d80de17e22bfc6b508b515ce4b986f88ac710a414d455d82a21a222abc4dd0a69) (ReplayFast.packedGroup 6 0xc0c13a80f7135e03f40b6854d0086156207ec08914420104175838d01c9010e02181db142103de076847e81eb03340428552809f021406688c1009e0be409f40f38036010442e40cd9182287c0668a23112e0bec0278a1d00e6010400083ed00361eec4a487810ee903360428041019a28741af890e819b00044de83fd144e23040378a1f0582007401d81070a7502161c28000809f00041f681368083204c40880010082252400d8025009d010600080e90082287446089bd010a288c07980fa810b02144d780f5137a23040208a1d00020f1c40980f7144a0d7c16e80cc81ef019c07483ed00361dfc50f82c70eea14f42a085470ae204cc34d810f144e286c18887ef141e20645084085937a23040208a1d005a00041f688250ade14fc5c2877501e6021451282c7143e0f9422487b6810b00041fe8a270182264c0428b9281e70f1c203886517ca225a066c7e90535015e51481bf1421010602080691379010600080411326008407483ed137a043438680571421010607980411182029e4d7800107da0b343ba85410ae201e641289bc808303a40208a1f057e008402f88c0808326f401080e900020fb400d80410a9615c40998111021e289c50d831b128a1fbc365885680bf1dd40338674800301e4074805f057600044a488c11422015c5e5400180f2029c0004079803621744608949000201e407b8a1d00be0aec00d80330eea019c29d853f0b520b8c16c8a25143e1b945138497092a284451481bf06122e24084862f019a09345fc407981fa01e4079c0c11449029e012880f0c26204440981aa80f32304510800100be0aec16c8a1f014e01e44a440a79442017c00082d9143e0c0407b8a1d003603f4460801d00660aec05380e901e626f44d7806f15561214085853b144e16c41888127036e018a053c025014e1f4c07eca210002017c15d801b13260b8c16c8a25143e230407e807901b903f607b8a1d003a017c15d80e905fe252407989bd135e261c55540f780020b7c02f4001944603dc5128143144626f403b81a5144e03dc02f82bb118200040d089490eea03ec0678543024e16ac0b28697144100064608a23137a01dc07b8a2500be0aec07480fb129203cc4d7810b0c3615c42a087cf13c2000406740fb80ee1dd429e85471035000604380e91182069451380fd143a03dc5128a2300be0aec053801b1022204c07980fb043226bc085861b0ade15b429f85651556000406c838d15e610a4479815f088e22720d2c9bd144603dc51283ef00be0aec46080938bca04442e080930ae2178c0c6c1dd142103f607b8a25144603f451383ef05fa230409bc92d0a8616ac2f340fd937a0a3407b8a251446017c408881307ea04dc4c9812711820b944968afd0a7615041c685a10eee15c424880fd144226bc14083150742209421a8949004a32a209bca2301ee28941fa807700be0aec09b818d135e02240918beb041a03820c6c137031a288c07b8a2507ea20944a481a1803621720c6ca2300be03dc51283f500ee0aec1968574826f043451180f7144a0fd4074861b0ade15b45c18b850aca151c36d8261143e252418d80f3135e157c3e4838d07c604a450d8baf04721bb207bc05f01ee0b6c50f40fd86360ab409187a1144103de02f82e1137a288c460807700be0aec50e892d0a8616ac19340dd90ba252202fc9bd00be0374053891501ee187409b40f79182037450e8a23082a2874511892d0a8616ac0378327143e154c21f405f9182017c06e8a1d01d203dc51180fd0f0a252207ec01b102603ec07980fc81ef017c00d8813118201bc07b818d01f603f607e83e70bf5063606e8a1d11820074074801b129201042a4853f0eea185c42c40f79022204c07b80f50c29017e02f80a70715017e51280a70dfe037450e8ae300be069451183e1071a2304496853b0b422ec451083170d460fa202fca2709c2289406e8a1d137a0fc42a8844d143e0adc277805f09b22fe206ec0dd143e06840c68a24834b2b8c35187988343029c1c5819d88a60a6a0ccc32b08b5063637c82c711810376053802d0c09029e06e80a7019d02f649685430b5611b409f40a781ba289405e8a23014e058616788c0814f037451280bd144605840c68a1f033a289c1f780a70aa606620cec6bb0a9e2bf20ccca21144e1f543858c090de1063606e8a25017a288c16186f902c3037451280bd1446058450e854f05ca230449685430b56050c2368b011441058615d80dd144a02f4511801b06ba0b544608a1f02c2252430f885c82c31dd42a185ab029311144de414387ea26f209fc553144103761c0835f143a02f4511834b01ba287c2a988c114420b2c00e892d04ea15ea06ec35f143a02f4511834b057a09cc460801d0af624b205ec01b017a037430b813790b21be2081c2bf0df1037605e8a1d01ba288413a834b00360aec053885d1292008414885a70a86058206ec01b061a0ce4303801b061a0ce405e836d0a9e068458083630c26252450f82bb143a12544608a290eea0c2429d85a9159502f616f801b05a2287c1af8a2506c200b4408881301f210243178a210c2a209c4a4809191820b1c03cc76d0ee9015e0ca8199033a283c28889e0807f01b42868040803701e44a488c11422011c51389bd007e288c1cf8057141e006c0d289e880af00cc2c9401b8036))) (q (ReplayFast.packedGroup 6 0x6b40a784230852056c1b180ad193a131c057c7130e5502a659b8177096606b2053c1a3013f00c4395409388f611d424c8091066207d423d8475111e114c22a8499012200141fd8331098614dc11a827c81230f6c12687c2811b19ec044c40f08d5021e3c783e5050a10aa042ca6113f2060c4734083802a194203cc901060623ea039c99f11b101b60aa81510d3d01a631885e9025e10f202fc16f0001015e017829f06fe262a020c8e703022982011c5c311cd007e16a8b2e803705ec26d8958803325944ab8c7e802f05bc35c4001800226f2001c31f01ad000629480170046288c1f9807700062884181811105d2010450e8019003600044fd80568003008c44b853f0046288c03b800112ee328c460401b8046005c51183f300ee000c51085bf15c9006600b802314460fcc0018a21003201b450e40198576008c00f8949002e288c1f98111000225dc00d88c100be0062020c0031442005c0118a2307e601b2011c0170222000c510800112ee01cc50e802300f2010403482bb05ae230450f806f007614fc25c406980f2005c0018a21000225dc041894900d204e42a28529012d020e0398085143e216403c800112ee01cc50e8023002e04440018a21010612e429f803b1181021600d881110261874005880f0c2e01344138b528083000c5108073143a005c181811100f201045124079892a015a039c001018e01cc4d78079071a22a203cc77f143e01cc4d780790006288413b88c100de00cc00b8303022212e42ac8b830b320abc1e8847d04e101e608f801b036e018c189805680e72304037800112ee00cc03980031442005c1818111072e1b242b480b704aa15ac0c68130803300645558ba917e101ce000897701d203c4452894880bf03a43dd4041918200cc166806f169201e200bc05f144e005c0398897144e010400d867280e701cc513401f800225dc078801e810701bc460407380821be2036c02d1181010617082e3143a005c50f8a2300ee2304234892c802f000c510801b17ca28740208a2300ee005c15d88c1125a150c2d58710802f006c000804117ca0c6c158828300da293c00b406d8d8e113418d82b10506002c00d800100822f941c587df107a0f8c026812312921b4c00f404186360ff4570400380e6000c51189bd000225dc0368041143e2c044a2838d135e027c46040419182000c5118041143a24b429d85a909f101ce4de80031446010450e8a2707e62304165809280db010450e82bb057a154c50f4003937a017c5268002808300044bb80731292010400f80f11379010602f806d008101ce02f82e10052006c02687a304f6204c14e87951015017e00080d0809f0ce401fc3c50535007e0278a25144600044bb801f00be288417c8161007d017e02f8173144626f407d88c080bf013c5128a23000225dc00f8a1f05860bec01f404f800225dc00f88c1009e017a036c2d30aa5013e51188c10f0a287403682bb112e05cc13c8517103615342d5832907da2cbc226827901520e2a020c9bd000723040208a1f000225dc037804f0a7615042b8807301d203c44a48671114a0e9442c8a2700061eac4c94073861a006c03982e3067101ce1f683fd02660444513404f80de00044bb80190076216413d82ed074e1e9c4f44041800225dc4d7808301d6042c460801900de01042b7856d0a7e159401d80d900862162020ca1f118201bc0008977003226bc08580eb061a006c09983ed06720aec16e803b143a14ec29f85a90ab601043e687791326049c1c84041942200044bb80830216159c06c838d003618bc0208a29009e2c0450f404f821600e418481748083075c50880411435010e1c682ec808301d43d840179446005c13c82d50aa6288459788c100e60fb457285bd0a8e01044a4802916c101060008977027226f2016c92d016a11b200bca1d14460fb4460892d017a150c2d5846d1442113c18a40018002010400b80891326021c0168a23057223040278084805b010c50f830f011a0ac40218a1f005a005c020800105061fdc48a408d86660002044c0af002e033a042c999129101e600e8aaa808700b450e8017144a010400083ed057e010c1a583c506c6023403c899306ee17342d4855b00061b543e68a270282288203cc001008600b400b854f143a289415f804107da006c60489bd135e230400e806f007615042b8882501b9010e00b8a250082006c42e89490086006c020885d12920a9c00083ed010a264c03c8391137a022444889ae811324444124085802e28940168a1d057e010446087750a7616a43728a270d1a029a03cc041002e28940168a1d057e00041f687790b5a2bd42c787cd06f226bc1048067811226aa021c091144100b60218a1f002e289446082c700ce288c4608041114a252401687750a7615042ad858f00f20d2c05680870112264c3e689ae80f3005c512800107da0dda033c043143e005c512804100360b0c03385bf0a7e21742b140678086287c00b81491449010e46080430efe288a021c0f31292010c027c017144a0b3c3ba85430b5615042b88067008200041f6832505fa0be45138a2117d601e44d740438082006c06e8087132602244d7811300fe00041f68ba7170a15bc03c4017819a021400b86211439005e00088c101e6252400b80670066013c51183fd137a289c08880f51442) (q (ReplayFast.packedGroup 6 0x1601c802d010e11240028033003a30b438a401d89ea2552002c00506da10040198505005a00c401c84050bea0cdc010801d054e021c224804708ea00ec59c805102b22dd45294051876200c4214850b0bb6039443786f7110219dc5fb8181033e19f201dc00506da101424a8021005a00c4214801d010e011c1b682a70df20dcc15f82c70a261c8425b88f6804300840168169006100e6229803b0e2d00ce22480330076193c0238449005a00cc01d80870caa00e4028840f005a00ec265837309c6195c2ff833d094218da028c64115e2190a01cc03b005a00c4214801d0892011c0028c1909ba2ce429084950c7a00e415383ed08be22b41be893710ce06ec18381110bf100ee278802d0892114c0238005078e15fc2ab8a068067114c38b8646805b114c395402188a6001423a836d080a1254290852709ba07e41128932803b00740108047089211d441584988043011c241401d800a007417b82f1007612543cb803d05f22b1200ec453089200743a28087008e00140108495005a101437e803308be01441be84a7126e023c06180c5030206ec0b78899133a222a028c44903c2096c593403388521d845938262804311d424c8453089200743a28047000a2fbc0168021006601445348a6f14e21bf40478055105a284c4f1816f039210a452c8b890f5e030c5c280c5132a13144bc405594e21194521405180422fbc224805113ae27740c089bf105a11944e14051804200742248453000a01440c18181140628e45438b3917aa087454f825f0dcd0146010802d08a60074224808f0e8a0fb40c1818100a2281451d8a8916722f5410e80550dcd014601981bf08fa09542cb83ce804300b45f78087089200141f688af1202240c47d88d3011e06fc23288cd105a098c4628429006e23c42fc80e9004100b602888af00ea234a00ec00500ce311c016849500760074028c07100de271201dc03b06060c2c560403b957e0c14564401d8062019c0198449000a0fb400e805113b628e45378b39153e043c12f88430ad6178a00ec031188e00b403383ed000a10a424a8079003a00ec0478b588077060401d81c914e1023e0888117023a046c4d389cb1322023c09a403b806616c40c0853b0ad6271401d85e314b21ebc12e80c5018614d44bc899503e22672028c3ed000a00c42148067188e00b424a80790066108c0a78533010e11242298475098602444168b3717aa2ce40e2805d049a177438b85f500a2080c0fe8205097e249456880c90fe204545d282350b1a06544a08171138902460198a33137e284c51d8111037e1f042c6856b01d2178c2fa81df02e2252a03cc033155a2acc53189d3156a01d408881bf0f8215ac2f1825f152a29ec5bf8b78805b311c03380310852001423a83ed00f212640f0802d16f2298a016c84d007a00b45be892d05961e02016ca33005a28d203ccab3157e00b4562406788ea310c002807911f600c448088af08ea0fb4469807500ce23f424c81e1065223142dd80370376025a033c03111f622bc03a8067000a01e44808111085223c429980870892114c02383ed092a0ffc48181bf004203a438b857f0bf2281c29a83b5040e216a010c1110bea0082033c8af000a2404088842911e2021c1f6840508020cdc1e381b1004321e4010870f01ee222c03388a0810f00142984051929a2a041da89c9150e292452c8a7b0606044440b4017802e0002023c7a9000b11d4224804707b609bc00283fd09310016229804707b604a402886f5089209bc093805d08aa00141e5847509320fec39580310a6a180c2148b370d4a2a341b1870880ab277412f8aa0808f011c23a8054808f112422a845300a211d40438499091610c428c851f0dea011c0488505080e1d5c1b684f10d8e300c26182e7095612ec0f38093006210ac48c828d0399024e214828b09a10246261847500a2115422484990a3213c415286c71262268c1fc86f909e211d404886990365024622a84c3008a263421485790f21011e29a82250e3e011c00b8744810f014422984f109860ff41fd80910bee024a02acb1d17f61262028c45300a211243a28005081e11ac344405180a2112402a844900a20ec400283cb0a6a180c0438c5318d22ee2043c03100a20f1c61d83fb07b20f6c12680b280a3300c27080a70e2e0e4c02880a50fd2021c11a40a7810e14d4224803108ea130c27883d907b624c4048824d09ba101c0318b37014e183424c40a7965a142c07384ab046a12f4654882901fd021e224803108ea130c288808709e20f641ed8a6b1876029c19b807c814f10c41a1806317be244a043c449010e09bc58e405588ea14141fd826b00061262002c47b180611d424c888f08920cc41fd800500aa239405380310a2202a4043c47508aa00c4214849907f6300c198805511ca053c224808708a615fc1fe8b9d016a01740938b37048a032404d80b7017a07bc2c085910d2a08b43ad40bd96ba2ed205bc63d0a2618e411f865e816b11d464a849880ab13c45ce805481530f6c048834312261f0a053c47508aa11ec24c8449000a0fec47284530afe0edc632855d0b09001623d847509320ff42298005012708943124087810e2cb43c7400588f611d4229849907f60ff4198844908aa300c2618091000a024c1f5805d0252049c02a827d014e02a454686eb0872) (ReplayFast.packedGroup 6 0x53c270806f0e25005e0cd800388a600ec12684dd000611d427884c30892014c01e805d0032108c59b850b165a12fc069834900b6005a01ec45509ba0014224839b003210a426184bd029e000c37f84f1049a110406d81fb1432029401e401988ea014c00c805d849a13741c7405389ba001422a844900061bfc12684f10986093c60c83df024e0b9c54688bd01061baa01dc0050006044a00bc44908ea001422a845300760ce404b83df0a4a093c29a8225002e1d1201dc00308aa0014229838b08920e6c2618019029e10a4052803d0a4600ec128403d88f62634046403b98ca0e2c100809b01060cec37f80a30a561d3a00cc0590006115400284530892096c0bb86ff071622f2001c45508a600ec00c8475000a13c4261844901de30f4029805d069e011c24c82ab0df20194576822706ae0d34253845f126e030c1128867037622b42dc8a8d03e204344ce8003007a0df2032c50902ba1764013898d069a129c22f8937018608940dd867f0b7207c4084824f010202c444d84df03e5017623a844901de30f4029811508a600ec002803113da0d4402386fd09322c9c0cb405388a611244ad809e8077006426e84d50a6a1caa00dc18314b1006600c82970532001427884c30892114c210895b003612bc25e833f00ba1334446817b0e020cba00dc0a10892114c00c829712b600c423a81d50532014c00284f1098600ec02e801b088204844ad81d51072197200dc0190142001401d805d09e2130c26e801b052e1124229895b006211d40ea829900a60194282807f09121254319407f8cba126407c80e31071019623a81d50076006422982970892256c018800500ba13c426184dd0036019427889e909320994208852680cb114c28d865d01aa1d6201dc0a10032108414b844908a6256c0188b2f08ea075414c8053052a00140f18095007611d460f403b936e0f040a987d50fc6003403f851907ba1474074819101ce018c32e80650126098c20f80f109ce228c01d89470306214a01dc745007607043d6816b025a214204ac29503c60f0419a878d012a31ac1d440a188ea075400c845308420a5c224895b09860d8414a835d0fea0014266805d09e20284057849517be006c0a684b10a4609940cc40af88ea075400c845308420a5c224895b0062130c14a80050532014c0578489093102be1b0835d0fea133402e835f165e256c27880a100fa0d0c0a2801b029a12c4291847b01ae023200cc47503aa00641e0833f0fbe282c61a8750810700ac08d4019815e1254057848908ea0314125845509e2039422484c3048e00640ea812108f628bc22980cf0892020c01881970119020e037814f18761c4c041808c822b0d0423340cf8bde19fa062c0af092a1154057800500ba1224072852507c6049c22480cf103a045c0a7845304da09ac28280c506d20dac546836d00de0452062c14f015e112440e800500ba033c23d80c5048a089c03787130119045e23d84490062114c046826d04d62634062859a81cb11d40ea80af08f6112425684c70a36146426a845512d620740a7850b01ca30ec389808d092a263425380c3025619fa057c44917be114c037811712d6053c057411b89e2318208bc4ad0a42148c125800500ba11d43f64115906e1caa089c4550715017602e80610492122c42441118062042e0a780a583d6162430580a4820f0dbc20d4105863e147c0e140ff87b208a200bc42d0f8a005a06ac0d501fe1bd434940ff82a2051a07ec383016d03ee05b84ed04d903de27684a681eb0f6c276840481e7125461f40eb8672329c60040ab8156066c0af403389ca18042c1803303d5029605284e881d3137426d817904d600342e840e7875200340bc819103b1037612189ba81b3092c23b893881af13f4287817d02fe22f41eb826281a32f6c0da40cf82ee2cdc4f6408d811a1d1205fc0bf0d55033626084f109aa109205fc4510dad02f641d81b4810f109c04340b982aa029a05bc223043e24cc13640b59192230c16682c7145902ce0598ac715760b0448440b381662ad416388f881670afc1668902815312d410d87f6814b02a405280b300661612059c46f0e4d02a600280a501520dd437c8209029e115420e872681530294104814f0b0a07ac61285890c1613942248354814f054434840a5814e0294054836d07622b7c49e87048153029405f831906da02e405280a9000a1932054c0a5003a13d410483bd029e103456c40a7800a029605281cf014a0db405c80a2814b028c39283b306ea1be43d28722812f10c424c4093910621fc0c1818112e102460be88b6811f1584253408788ee057a03cc7af11ad01d655382ee80e308543814067895a019a037c6c309a5019e252818880ab08cc0824051870e14bc3128400808f1254208852080771b3c0b787448073061c42382f28067053c104401d877e007419040218ea6315a00ec3d508020f5424e8333070e116c002c453000a1caa007c4530e2d00162618475000a274400782310a6a0074190864b066e1c7200ec00f09c220c2007c031029e130c23a800513a2112400e822f0a6a003c64b401d88aa112400e8031029e1384002802107aa314c41b8ab908e5008600283bf0062142c5968021154612bc224814f0802281c1b68c53106d008600283bf18ea306c201401d800a0cfc4b684290061)))) (q (q (ReplayFast.packedGroup 6 0xc628080170006093426e809109e200c40af845b09da00cc50c8521049e00d41ce80d313d100d60058aff00b900ce24a801709ba00c4048800308b60e6c37c8855009900c604880170006137458d845a802f00c4002807d001e024400584590df20e6c42a822115c60a6c00b804701ed005e22c8855001e0a6c1108ae301220e6c37c8017006601ec07b403388b22154007829b044202441cd86f9049a00cc24a8035183600e459b8b67119500e60e381ad01962eec3b84035802208ac4da81ac8067116442a800f0536088457180f70df100b601d803900c5005e26e878d049a005a00ac5e90b09001e029841c800b001426a800b005a00543f984f10122114c01a800708b21be42b0849500be13c40194035800a19ac0028383000a135400a800b0092320c092809108b21584016845300aa13c401a4055801601d2024c00509aa015404884590ac20054005804900eb011c0224049800a1354016845908a613c43aa8a3f006b008401a402d800a02dc1c1802c80670294150402d800a114c016829b0df2024426a80b7002a002c2768047011d00560028459000a114c048800b0ac2005401989b901f215ca019c005002a02442b0845300662c3424a80490ae615f44d04049800a00540198b0d092a114c048856100e900ce0028015016e114c04880330ac2002c12880eb012e14040248075867e15ca024c3af009215ca00ac015000a114c0af8091077213b44f4405587060012026c29b01ed00ce26a84f1009a01d200ac015005b11640024015805a002c23b8015000a03ac204807b1066024c24a8398805b00cc00284d5012213c4622845900aa00b2019c00509aa114c04886a1067e0f044dc80af05120eac019833480ab037c547402d800a114c14d86f901ee011200ac00509aa1e34229809109e2033c4ea81ed136a0d1c1a2833f08ee0334004813d031600b45868bf507be0e744b380550bf602b40d382a3092a116437c80150c8d017e07b898c805b001426a80cf001627544da818b0f660e64082880104a211dc1a28075075a14141e1802c8073055c0f585870b02173c2c88038800b0244046807f0132017c112800500c6317c2c0858b0f6a08dc018883f01110266048871f0f8a00c4291409188921134048400b801601f2002c005012324fc01dc03b0e81023601d8744811700ec1dd4081807618ea03fc03b0d7101f601d872a80f300ec373406380761a4a02cc33f0e4500fe15e89f2807b196c04e874c802f1ffc00b8062803b19b43914019811a058a005c3870016269400c84f109aa029200cc00b08b2007424a8459001600640ce401d88a600fa00cc4530016315c61f83db0f120322005c4590032002c24a8b0c8017002c26a844d0735002e00580f30031002e00c84d507f6059c37c800b03a6024200cc52f09aa13c4202804507b20352005c60f09e2002c1c380b715c600f400c807f0135006602c8c3f161a04a4005838715c6114c5ee879b045602fc00e803d16fe13c42848ae900fa116437c8079003200ac06440198df202d40598bdd07da058c09e80c301c2060441181c910b60464040808b174217e42d18b950031022e182830911f502064538465116101f616f8c2080b3125401ec059001601f411580bf007a30fa03ec44b08ae158202cc00b070e011421480e905761232022c22705ca1be2005c4d5001606b4073804500b20e1c2004059803a0f6c07f4045866e01f4005c38715c602dc00585010a0a06bc03f80f5008a02041ec8404808b0e1c05b8ae3001601fc07a85010a0a06bc02c8045160a1e6a022c00b078e0f141c3844d016e2b8c03f80450192101457180f509aa13c44cc89150a5e022c36b80990df2028406b408180c62054643407f878e135403d843907f6149461f831309021ffc01a400b870e13c406180ed01d1001e0048007001601fc0f48349010103b607688a5080d03b629784d5057610041ec84f101aa02dc2098091816a22f413183d30aee0afc04840e988b21be2073c50113dd00fe01f84068133115c05b82e508c61e6c4b78034809b013404c40e5809a2182071c04d0295037e02682168043013401040dd809a124a06cc04d13bd035e02683f681ab013424d40d3809a1102068c04d05cd033e02686c4818b013421b40c3809a0a92058c04d105102be026818e815701343dc40a5809a1d4a050c04d0f21027e0268c9c813701340d44095809a1852049c04d15f502360268aec810701342834081809a12fa03fc0090016105a037c4a70df1019614786f880b70b2437c4053807613fa026c03b113d00f618e879e8077042c1044031807613740188534807713543954033897a258c4ab8b2a8063044401880ab06a61aa401940318aaa121c24784db0412084c5b3822f08ee311455480d8803322840768878801f003c229814f014a1caa00bc3df1831003e229809e800b0064007800501ba037a002c479000a126400b8470801f11e40028499002e003c117805b005b294c0e88009009a0342002c455002e003c117800508f200ec1b88409005a016c0c98a52805b1154117800508f20ce437a807b16d500660188c4500760dc4016800508aa006201dc017001e10a445288b280631bd400b8449005a127c191402d802e08bc23c81010366003c0d88b3f0de900662048192802f00b400b84490062) (q (ReplayFast.packedGroup 5 0xcc46d40098126002400b803b11d5024e4768a9b00662a92004c8ef006a2a72003c009000d01f60048266800b0024002405180a201f202bc05700f9023e108807c811b00244fe408b801208ea044c009196d021e110807c810313ac03e407f89b201f203cc0090db901d6004825280e3002412c406d89de01f2035c37b00f900ae1c4807c802701f409d802b17aa004c26c809e80d3002436f406380c60004470818114b9018e03e8063089a021c155406393ea29740c188e080ab1aec02a405f870601f202ec38700f9002603e8223001101164f8828d116a01740188a7513e9002603e80030dde114c2268b4702be09b44f4825714ce031c022800880bb27cc4f8803911690126159806e808b03f403e402f805e0114475802d15390116081803911dd00be54c88e900662a52012c19d00f9005603e845900fa005401284ef095e01ac017402580fa2154229801509f613ac022802501ca00ba022c07d089a21541e284fb097a0d6c062805d126a032200ac04500fa017c00a83c50006140c1e480b710aa1404226845301de057c03180491406282401988be80c70f34396405f80fa0f14229875c808b000c237807d08320f2405b8855002a0f141d880490b0900be1b18367157a0094017800f0872141428080bc805f01f4017845900fa13bc26c84d7008900be03e802f06ce0d8c27d84eb001e02aa017c07d005200bc26b84d909d601160228a01056d00be1b38363157a141428084fb01c607fa014c45900f900963ee8029004a0d9a014c7dd005200bc073402580560094073405d86b203e402240558aa62412029c8e314fe00e4542404d82de07da023c04712f5012621e85e900da1994034881e801b005c46e4009801200340564047910a00e44be403f80b200541b2403b85861be201cc2c10df100d616286f880670b1c37c403185961be2016c2cd0df1005e16786f8802b0f04391400b89e61c8a002c4f10945000e00b8a83000a000c03e84530016215438d400b80fa002c2d788550145000e03e800b0122000c278801508ee08cc334834b0146093426a8185044208dc06880bb19050056005834b014601f422c86f908a6005408380a700160d2c0518584800f01e422986e28007001400b8091000600c4003824701f6116a003c00709e200b406e8017046900b6278800b0122137400b8003006228640038bdf046a00b461c8095046e00cc0af86f909ba2154110829b13ea0e6c01f89f0806717a421e85eb0c6100c600b80030122002c22c808d0076014c0188a1917be107411b808b00e20202018c017000e13c406e89b70469001e00b8003076200c422c80070075) (ReplayFast.packedGroup 4 0x340158001092a29d4009805f061a009402289e9010a20b44f38011002e119446f40178072006a008c8db0306295a000c011001a00ac22e801300fe018c00b8019056e007c24180c50d8e018417b80450992082c00080370952070428a817f1156090403b810f05d10066006802b00de017c0124017801a00ac22e805f002e0adc012806e802f0044030807d011d004e0078027001a08ac015805f0fca0ad403780130182011c00c8017007900660068011005601fc22e8019072a008c36c4027801a017c0a780a30839008e044807d0671005e013815f04662472009c22b08ba2f74063801100ce01fc05880130fb10046048800d0056005c0078011001a00b40af822b08ee015c011806f151e1262011c003002e102407c878f092a01c4011402d802e003c4f4801182f605e40308409002217f4024401780ba0036014801700620034048882b001e0cc419b802d009e1002018c00d07f60142006c09100c600a40064023800201cc011808a805b00b4029402380020104011842f15cd005e00b800f012201b400684af00fe018c24b882b005a285c01285fd002a1f740b189e8802f0244036807f01b62f544fb400d802e00cc00f800d1509005e018805b002e236a018ca7f0062238a019c03b006a238a016c03311ba00b453d40338206))) (q (ReplayFast.packedGroup 3 0x140c3a58043000a000400c4009802a006c1f68075001600fc02a8009092e2584041801d01f221aa00fc001002a006c1f6807506c612d425e80590a060234010874a803702340078091004a00a403a87291056008c035801f003600ba00fc06b078a007c20040238d7e1d8c011875c804b1d5c35f8763001e02443ae87290047102c23e844280430364017401f97921dbc064401b80d601d41e28c8f0152000416f8019801e008200bc091127e11f439f401381221b42008c2f503d500060408000801b021c000c003001a0174048800f001a00ac02f802500260004006802b008a27a44168011067201ec0d680b88023) (q (ReplayFast.packedGroup 2 0x60028001000d0016007800d0002002423e80050d6d002600080030e85001611e804c800300040028079001211f4267815500950026002800100061c82002c02900ca102c0aa80108003000c006802900be005400d83ed00ea007c04680090a061d2c00080c901f21daa000c01f00360fb404680750012) (ReplayFast.packedGroup 0 0x3c048800300021d1c0068069002e24fc0028b29193205f42e440058026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21647 : (runProg 6 (evenMask 217) (s21647,get4 s21647 0) p21647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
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
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h43 h64 h68 h76 h80 h84 h88 h90 h93 h102 h107 h116 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R (R (R (R Z4518 u38 38) u43 43) u102 102) u107 107)
  have u5 := (R (R (R (R Z4519 u38 38) u43 43) u102 102) u107 107)
  have u69 := (R (R (R (R Z4520 u38 38) u43 43) u102 102) u107 107)
  have u26 := (R (R (R (R (R Z5364 u38 38) u43 43) u90 90) u102 102) u107 107)
  have u29 := (R (R (R (R (R Z5533 u38 38) u43 43) u93 93) u102 102) u107 107)
  have u53 := (R (R (R (R (R Z5721 u38 38) u43 43) u102 102) u107 107) u117 117)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s21647 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6356,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1373,Z7548,Z1373,Z1373⟩,(R (R Z2503 u80 80) u128 128),Z3859⟩,⟨⟨(R u1 Z389 1),(R Z6735 u68 68),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1698 65),(R Z7748 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2839 53),(R (R (R (R Z5259 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨(R Z700 u80 80),(R Z6866 u68 68),(R Z700 u80 80),(R Z700 u80 80)⟩,(R u7 Z1990 7),(R u126 Z3207 126),Z5671⟩,⟨⟨(R u20 Z976 20),Z7145,(R u20 Z976 20),(R u20 Z976 20)⟩,(R u76 Z2283 76),Z3563,(R Z5976 u68 68)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6448,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u76 Z1430 76),(R Z7591 u28 28),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u116 Z2589 116),Z3881⟩,⟨⟨(R u76 Z470 76),(R Z6772 u68 68),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1762,Z7781,Z1762,Z1762⟩,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z5305⟩,⟨⟨(R u71 Z745 71),Z6895,(R u71 Z745 71),(R u71 Z745 71)⟩,Z2024,(R Z3258 u128 128),(R (R Z5716 u38 38) u102 102)⟩,⟨⟨(R Z1101 u30 30),(R (R Z7297 u28 28) u80 80),(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2332,Z3620,(R Z6044 u80 80)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R Z6524 u88 88),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨Z1578,(R (R Z7633 u28 28) u88 88),Z1578,Z1578⟩,(R u116 Z2648 116),Z4994⟩,⟨⟨(R u76 Z576 76),(R (R Z6808 u28 28) u68 68),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1822,Z7822,Z1822,Z1822⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5475 u43 43) u107 107)⟩,⟨⟨(R u65 Z847 65),(R Z6939 u80 80),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u121 Z2117 121),Z3355,(R (R Z5741 u38 38) u102 102)⟩,⟨⟨(R u7 Z1141 7),(R Z7418 u80 80),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 Z2380 126),Z3692,(R Z6192 u88 88)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6656,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z7696 u28 28) u88 88),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u53 Z2729 53),Z5210⟩,⟨⟨(R Z647 u69 69),(R (R Z6843 u28 28) u68 68),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u116 Z1858 116),Z3071,(R (R Z5601 u38 38) u102 102)⟩,⟨⟨(R Z913 u84 84),Z7064,(R Z913 u84 84),(R Z913 u84 84)⟩,Z2180,Z3430,(R (R Z5800 u43 43) u107 107)⟩,⟨⟨(R u20 Z1199 20),(R Z7491 u28 28),(R u20 Z1199 20),(R u20 Z1199 20)⟩,(R Z2448 u107 107),Z3778,Z6268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6392,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1379,Z7561,Z1379,Z1379⟩,Z2507,Z3863⟩,⟨⟨(R u65 Z418 65),(R Z6740 u68 68),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1704 65),(R Z7753 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u120 Z2859 120),(R (R Z5266 u38 38) u102 102)⟩,⟨⟨Z705,(R Z6880 u68 68),Z705,Z705⟩,(R u7 Z1996 7),Z3211,(R (R Z5679 u43 43) u107 107)⟩,⟨⟨(R u53 (R u29 Z1038 29) 53),Z7175,(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,(R u76 Z2288 76),Z3570,(R (R Z5992 u28 28) u68 68)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6464,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R Z7596 u28 28),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,(R u116 Z2602 116),Z4221⟩,⟨⟨(R u76 Z481 76),(R (R (R Z6782 u68 68) u80 80) u88 88),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1787 u43 43),Z7791,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u121 Z2953 121),Z5438⟩,⟨⟨(R u71 Z751 71),Z6900,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z2054 u38 38) u56 56),Z3318,(R (R (R (R Z5720 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨Z1119,(R Z7302 u80 80),Z1119,Z1119⟩,Z2342,Z3642,Z6108⟩⟩,⟨⟨⟨Z290,(R Z6548 u28 28),Z290,Z290⟩,⟨Z1588,(R Z7645 u28 28),Z1588,Z1588⟩,(R u120 (R u116 Z2693 116) 120),(R (R Z5004 u38 38) u102 102)⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u80 80),(R Z6814 u68 68),(R (R u76 (R Z594 u68 68) 76) u80 80),(R (R u76 (R Z594 u68 68) 76) u80 80)⟩,⟨Z1829,Z7831,Z1829,Z1829⟩,(R u57 Z3019 57),Z5486⟩,⟨⟨(R u65 Z854 65),(R Z6961 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2131 u107 107),Z3375,(R (R Z5752 u38 38) u102 102)⟩,⟨⟨(R u7 Z1148 7),(R (R Z7446 u28 28) u80 80),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 Z2393 126),Z3713,Z6212⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6688,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z7712 u88 88),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R (R u53 Z2740 53) u61 61),(R (R Z5238 u43 43) u107 107)⟩,⟨⟨Z652,(R Z6848 u68 68),Z652,Z652⟩,(R u53 Z1885 53),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z5610⟩,⟨⟨Z917,(R Z7074 u80 80),Z917,Z917⟩,Z2187,Z3446,Z5822⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R (R Z7512 u28 28) u88 88),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R Z2452 u107 107),Z3792,Z6292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6410 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1388,(R (R Z7578 u28 28) u88 88),Z1388,Z1388⟩,(R u121 Z2541 121),Z3873⟩,⟨⟨(R u65 Z427 65),(R (R Z6749 u68 68) u80 80),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1734 u38 38),(R Z7763 u28 28),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R Z2877 u117 117),(R (R Z5279 u43 43) u107 107)⟩,⟨⟨(R u7 Z714 7),Z6887,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u71 Z2012 71),(R (R Z3232 u61 61) u64 64),Z5692⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z7195 u80 80),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,Z2300,Z3589,(R Z6008 u68 68)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z6484,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u126 Z1542 126),Z7608,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2635 u52 52),Z4931⟩,⟨⟨(R Z514 u12 12),(R (R Z6787 u68 68) u80 80),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1813 u67 67) u107 107),Z7799,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R u121 Z2957 121),(R (R Z5454 u38 38) u102 102)⟩,⟨⟨(R Z779 u12 12),Z6924,(R Z779 u12 12),(R Z779 u12 12)⟩,(R u120 Z2064 120),Z3326,(R (R Z5726 u38 38) u102 102)⟩,⟨⟨(R Z1125 u88 88),(R Z7355 u28 28),(R Z1125 u88 88),(R Z1125 u88 88)⟩,Z2348,Z3661,(R Z6128 u88 88)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z6580,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R Z1600 u93 93),Z7659,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u116 Z2700 116),(R (R Z5010 u38 38) u102 102)⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R Z6831 u68 68) u88 88),(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R u76 (R Z598 u68 68) 76) u80 80)⟩,Z1845,(R u57 Z3031 57),Z5494⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z7016,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,(R Z2159 u58 58),Z3384,(R (R Z5760 u43 43) u107 107)⟩,⟨⟨(R u71 Z1171 71),(R Z7458 u80 80),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2427 u43 43),Z3735,(R Z6236 u80 80)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z6716 u68 68) u80 80),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1659,(R Z7717 u88 88),Z1659,Z1659⟩,(R u62 (R u53 Z2781 53) 62),Z5242⟩,⟨⟨Z663,(R Z6856 u68 68),Z663,Z663⟩,(R (R (R Z1921 u69 69) u102 102) u117 117),(R u126 (R u121 Z3151 121) 126),Z5630⟩,⟨⟨Z943,Z7082,Z943,Z943⟩,Z2254,Z3472,Z5845⟩,⟨⟨Z1341,(R Z7523 u28 28),Z1341,Z1341⟩,Z2461,Z3821,(R (R Z6308 u80 80) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6424,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1392,(R Z7587 u88 88),Z1392,Z1392⟩,Z2560,Z3877⟩,⟨⟨Z436,(R Z6757 u68 68),Z436,Z436⟩,⟨Z1758,Z7772,Z1758,Z1758⟩,(R (R u120 (R Z2928 u88 88) 120) u128 128),Z5296⟩,⟨⟨(R u7 Z722 7),(R Z6891 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u71 Z2019 71),Z3254,(R (R Z5710 u38 38) u102 102)⟩,⟨⟨Z1079,Z7267,Z1079,Z1079⟩,Z2313,Z3613,(R Z6028 u68 68)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6508 u88 88),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u29 Z1554 29),Z7615,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u116 Z2644 116),(R (R Z4957 u43 43) u107 107)⟩,⟨⟨(R u76 Z522 76),(R Z6799 u68 68),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1817 u67 67) u107 107),Z7809,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u121 Z2961 121),(R (R Z5462 u38 38) u102 102)⟩,⟨⟨(R u1 Z823 1),(R Z6932 u80 80),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z2078 u102 102),Z3341,(R (R Z5732 u38 38) u102 102)⟩,⟨⟨(R u7 Z1132 7),(R (R Z7400 u80 80) u88 88),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u62 Z2360 62),Z3670,(R Z6176 u80 80)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6632,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1604,(R (R Z7690 u28 28) u88 88),Z1604,Z1604⟩,(R u120 (R u116 Z2709 116) 120),(R (R Z5022 u43 43) u107 107)⟩,⟨⟨(R Z621 u5 5),(R (R Z6839 u28 28) u68 68),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u116 Z1850 116),(R u121 Z3048 121),Z5591⟩,⟨⟨Z897,(R Z7058 u28 28),Z897,Z897⟩,Z2167,Z3390,(R (R Z5794 u43 43) u107 107)⟩,⟨⟨(R Z1177 u88 88),(R Z7469 u80 80),(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2435,Z3762,(R Z6252 u88 88)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z6724 u68 68),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1689 65),(R Z7740 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z2816 126),(R (R Z5249 u43 43) u107 107)⟩,⟨⟨Z686,(R Z6862 u68 68),Z686,Z686⟩,(R u7 Z1981 7),(R u126 Z3197 126),(R (R (R (R Z5654 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z7121 u88 88),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R (R Z2267 u12 12) u43 43),Z3503,(R Z5960 u68 68)⟩,⟨⟨(R (R Z1364 u25 25) u28 28),(R Z7530 u28 28),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,Z2481,Z3833,(R Z6332 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z6360 u88 88),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1375,Z7549,Z1375,Z1375⟩,(R (R Z2504 u80 80) u128 128),Z3860⟩,⟨⟨(R u1 Z392 1),(R (R Z6737 u68 68) u88 88),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1700 65),(R Z7749 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2842,(R (R Z5260 u38 38) u102 102)⟩,⟨⟨(R Z701 u80 80),(R Z6868 u68 68),(R Z701 u80 80),(R Z701 u80 80)⟩,(R u7 Z1992 7),(R u126 Z3208 126),(R (R Z5673 u43 43) u107 107)⟩,⟨⟨(R u20 Z982 20),Z7147,(R u20 Z982 20),(R u20 Z982 20)⟩,(R u76 Z2284 76),Z3564,(R Z5980 u68 68)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6452 u88 88),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u76 Z1439 76),(R Z7592 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u116 Z2590 116),Z3882⟩,⟨⟨Z473,(R (R Z6779 u68 68) u80 80),Z473,Z473⟩,⟨(R Z1763 u102 102),Z7783,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u121 Z2949 121),Z5306⟩,⟨⟨(R u71 Z746 71),Z6896,(R u71 Z746 71),(R u71 Z746 71)⟩,Z2030,(R Z3259 u128 128),(R (R (R (R Z5717 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨Z1107,(R Z7298 u80 80),Z1107,Z1107⟩,Z2334,Z3633,Z6052⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R Z6532 u88 88),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨Z1584,(R Z7636 u88 88),Z1584,Z1584⟩,(R u116 Z2649 116),Z4997⟩,⟨⟨(R u76 Z582 76),(R Z6810 u68 68),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1823,Z7823,Z1823,Z1823⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z5476 u43 43) u107 107)⟩,⟨⟨(R u65 Z849 65),(R Z6941 u80 80),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2119 121),Z3359,(R (R Z5742 u38 38) u102 102)⟩,⟨⟨(R u7 Z1143 7),(R Z7427 u80 80),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u126 Z2384 126),Z3696,(R Z6196 u28 28)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6664,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7705 u88 88),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u53 Z2731 53),(R (R Z5211 u38 38) u102 102)⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R (R Z6844 u28 28) u68 68),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,(R u116 Z1861 116),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5602 u38 38) u102 102)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7068 u80 80),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2183,Z3441,(R (R Z5801 u43 43) u107 107)⟩,⟨⟨(R Z1206 u56 56),Z7494,(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R Z2449 u107 107),Z3780,Z6272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6400,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1381,Z7563,Z1381,Z1381⟩,(R u57 Z2509 57),Z3864⟩,⟨⟨(R u65 Z421 65),(R Z6741 u68 68),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1706,(R Z7755 u28 28),Z1706,Z1706⟩,(R u120 Z2860 120),(R (R Z5267 u38 38) u102 102)⟩,⟨⟨(R u7 Z707 7),Z6884,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u7 Z1997 7),Z3229,Z5680⟩,⟨⟨Z1050,Z7179,Z1050,Z1050⟩,(R Z2289 u107 107),Z3572,(R Z5996 u68 68)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6468,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z7601,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,Z2611,Z4245⟩,⟨⟨Z484,(R (R (R Z6783 u28 28) u68 68) u80 80),Z484,Z484⟩,⟨Z1788,Z7793,Z1788,Z1788⟩,(R u121 Z2954 121),Z5442⟩,⟨⟨(R Z754 u80 80),Z6918,(R Z754 u80 80),(R Z754 u80 80)⟩,(R Z2055 u56 56),Z3319,(R (R (R (R Z5723 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨Z1121,(R Z7303 u80 80),Z1121,Z1121⟩,Z2344,Z3645,(R Z6112 u80 80)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6560 u28 28),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1589,(R Z7648 u28 28),Z1589,Z1589⟩,(R u116 Z2694 116),(R (R Z5005 u38 38) u102 102)⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z6819 u28 28) u68 68),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1831,Z7834,Z1831,Z1831⟩,(R u57 Z3020 57),Z5487⟩,⟨⟨(R u65 Z856 65),Z6964,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2136,Z3376,(R (R Z5754 u43 43) u107 107)⟩,⟨⟨(R u7 Z1149 7),(R Z7454 u80 80),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2401,Z3715,Z6216⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6708,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z7713 u88 88),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,(R (R u53 Z2741 53) u61 61),Z5239⟩,⟨⟨Z653,(R Z6849 u68 68),Z653,Z653⟩,(R (R Z1893 u5 5) u38 38),(R u116 Z3106 116),Z5615⟩,⟨⟨(R u20 Z921 20),(R Z7075 u80 80),(R u20 Z921 20),(R u20 Z921 20)⟩,Z2188,Z3469,Z5830⟩,⟨⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z7515 u88 88),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,(R Z2453 u107 107),Z3801,(R Z6296 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6412 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1389,(R Z7581 u88 88),Z1389,Z1389⟩,(R u121 Z2542 121),Z3874⟩,⟨⟨(R u65 Z428 65),(R Z6751 u68 68),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1735 u38 38),(R Z7767 u28 28),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u120 (R u116 Z2905 116) 120),(R (R Z5283 u43 43) u107 107)⟩,⟨⟨(R u7 Z716 7),Z6888,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u71 Z2013 71),(R (R Z3233 u61 61) u64 64),Z5707⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z7217 u28 28),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,Z2304,Z3591,(R Z6012 u68 68)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6492,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u126 Z1546 126),Z7612,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u116 Z2640 116),Z4935⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R Z6788 u68 68) u80 80),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R Z1814 u67 67),Z7800,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u121 Z2958 121),(R (R (R (R Z5455 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨(R Z780 u12 12),Z6925,(R Z780 u12 12),(R Z780 u12 12)⟩,(R u120 Z2073 120),Z3328,(R (R Z5727 u38 38) u102 102)⟩,⟨⟨(R Z1126 u88 88),(R Z7358 u28 28),(R Z1126 u88 88),(R Z1126 u88 88)⟩,(R u62 Z2351 62),Z3663,Z6148⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z6584,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1601 u93 93),Z7672,(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R u120 (R u116 Z2703 116) 120),(R (R Z5011 u38 38) u102 102)⟩,⟨⟨Z599,(R (R Z6832 u68 68) u88 88),Z599,Z599⟩,Z1846,(R u57 Z3033 57),Z5502⟩,⟨⟨(R u20 Z877 20),Z7026,(R u20 Z877 20),(R u20 Z877 20)⟩,(R Z2162 u58 58),Z3385,Z5767⟩,⟨⟨(R u71 Z1172 71),(R Z7461 u80 80),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2429,Z3754,Z6240⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z6717 u68 68),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1663 1),(R Z7727 u88 88),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u62 Z2790 62),Z5245⟩,⟨⟨Z683,(R Z6858 u68 68),Z683,Z683⟩,(R (R (R Z1922 u69 69) u102 102) u117 117),(R u126 (R u121 Z3156 121) 126),Z5631⟩,⟨⟨Z956,(R Z7084 u88 88),Z956,Z956⟩,Z2256,Z3473,Z5846⟩,⟨⟨Z1358,(R Z7524 u28 28),Z1358,Z1358⟩,Z2463,Z3823,(R (R Z6312 u28 28) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6428,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1393,(R Z7588 u28 28),Z1393,Z1393⟩,(R (R Z2581 u52 52) u58 58),Z3878⟩,⟨⟨Z440,(R Z6759 u68 68),Z440,Z440⟩,⟨(R Z1759 u102 102),Z7777,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u57 Z2939 57),Z5297⟩,⟨⟨(R u7 Z723 7),Z6892,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u71 Z2021 71),Z3255,(R (R Z5711 u38 38) u102 102)⟩,⟨⟨Z1082,Z7273,Z1082,Z1082⟩,(R Z2318 u61 61),Z3615,Z6030⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z6512 u88 88),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u29 Z1557 29),Z7617,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u116 Z2645 116),Z4989⟩,⟨⟨(R u76 Z525 76),(R Z6801 u68 68),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1818,Z7814,Z1818,Z1818⟩,(R u121 Z2962 121),(R (R Z5463 u38 38) u102 102)⟩,⟨⟨(R u65 Z840 65),(R Z6933 u80 80),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2083,Z3351,(R (R Z5733 u38 38) u102 102)⟩,⟨⟨(R u7 Z1135 7),(R (R Z7412 u80 80) u88 88),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u62 Z2364 62),Z3689,Z6180⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6636,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1605 u93 93),(R (R Z7691 u28 28) u88 88),(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R u116 (R Z2716 u84 84) 116),(R (R Z5023 u43 43) u107 107)⟩,⟨⟨Z629,(R (R Z6840 u28 28) u68 68),Z629,Z629⟩,(R u116 Z1852 116),(R u121 Z3055 121),Z5596⟩,⟨⟨Z909,Z7060,Z909,Z909⟩,Z2169,Z3422,(R (R Z5795 u43 43) u107 107)⟩,⟨⟨(R u20 Z1183 20),(R Z7471 u80 80),(R u20 Z1183 20),(R u20 Z1183 20)⟩,Z2437,Z3763,(R Z6256 u28 28)⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z6732 u68 68),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1692 65),(R Z7741 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2825,Z5256⟩,⟨⟨Z695,(R Z6863 u68 68),Z695,Z695⟩,(R u7 Z1984 7),(R u126 Z3198 126),(R (R Z5656 u38 38) u102 102)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z7129 u28 28),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z2280,Z3531,(R Z5964 u68 68)⟩,⟨⟨Z1368,Z7535,Z1368,Z1368⟩,Z2482,Z3835,(R Z6340 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z6368,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1376,Z7551,Z1376,Z1376⟩,(R (R Z2505 u80 80) u128 128),Z3861⟩,⟨⟨(R u1 Z398 1),(R (R Z6738 u28 28) u68 68),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1701 65),(R Z7750 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2850 u56 56),(R (R Z5261 u38 38) u102 102)⟩,⟨⟨(R Z702 u80 80),(R Z6874 u68 68),(R Z702 u80 80),(R Z702 u80 80)⟩,(R u7 Z1993 7),(R u126 Z3209 126),(R (R Z5674 u43 43) u107 107)⟩,⟨⟨Z1023,Z7153,Z1023,Z1023⟩,(R u76 Z2286 76),Z3566,(R Z5984 u68 68)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6456 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z7593 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2596,Z3883⟩,⟨⟨(R u76 Z477 76),(R (R Z6780 u68 68) u80 80),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1764 u102 102),Z7787,(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u121 Z2951 121),Z5312⟩,⟨⟨(R u71 Z748 71),Z6897,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z2052 u38 38),(R Z3260 u128 128),(R (R (R (R Z5718 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨Z1108,(R Z7299 u80 80),Z1108,Z1108⟩,Z2336,Z3635,Z6056⟩⟩,⟨⟨⟨Z285,(R Z6536 u28 28),Z285,Z285⟩,⟨Z1585,(R Z7643 u28 28),Z1585,Z1585⟩,Z2658,(R (R Z5002 u38 38) u102 102)⟩,⟨⟨(R u76 Z588 76),(R Z6811 u68 68),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1825,Z7824,Z1825,Z1825⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5479 u43 43) u107 107)⟩,⟨⟨(R u65 Z851 65),(R Z6942 u80 80),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u121 Z2126 121),Z3372,(R (R Z5745 u38 38) u102 102)⟩,⟨⟨(R u7 Z1145 7),(R (R Z7437 u80 80) u88 88),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u126 Z2386 126),Z3708,Z6200⟩⟩,⟨⟨⟨Z334,Z6672,Z334,Z334⟩,⟨Z1633,(R Z7707 u88 88),Z1633,Z1633⟩,(R u53 Z2735 53),Z5216⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z6845 u28 28) u68 68),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,(R Z1866 u68 68),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5603 u38 38) u102 102)⟩,⟨⟨(R Z915 u90 90),(R Z7069 u80 80),(R Z915 u90 90),(R Z915 u90 90)⟩,Z2185,Z3443,(R (R Z5809 u43 43) u107 107)⟩,⟨⟨(R u121 Z1276 121),Z7497,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2450 u107 107),Z3787,Z6276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6404,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1384,(R Z7567 u88 88),Z1384,Z1384⟩,(R u57 (R u53 Z2512 53) 57),Z3866⟩,⟨⟨(R u65 Z422 65),(R Z6743 u68 68),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1712,(R Z7756 u28 28),Z1712,Z1712⟩,Z2868,(R (R Z5268 u43 43) u107 107)⟩,⟨⟨(R u7 Z710 7),Z6885,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u71 Z2007 71),Z3230,Z5685⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R Z7189 u80 80),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,Z2295,Z3575,(R Z6000 u68 68)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6472,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z7605,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,Z2613,(R (R Z4926 u38 38) u102 102)⟩,⟨⟨(R Z491 u90 90),(R (R Z6785 u68 68) u80 80),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1790 u43 43),Z7797,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u121 Z2955 121),(R (R Z5445 u43 43) u107 107)⟩,⟨⟨Z762,Z6919,Z762,Z762⟩,(R (R Z2056 u38 38) u56 56),Z3322,(R (R (R (R Z5724 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨(R Z1123 u88 88),Z7313,(R Z1123 u88 88),(R Z1123 u88 88)⟩,Z2345,Z3647,Z6120⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z6568 u28 28),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1597,(R Z7649 u28 28),Z1597,Z1597⟩,(R u120 (R u116 Z2697 116) 120),(R (R Z5006 u38 38) u102 102)⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z6822 u68 68),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,Z1833,(R u57 Z3022 57),Z5489⟩,⟨⟨Z859,(R Z6994 u28 28),Z859,Z859⟩,Z2145,Z3380,(R (R Z5755 u43 43) u107 107)⟩,⟨⟨(R u71 Z1167 71),(R Z7456 u80 80),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2404,Z3725,Z6224⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z6713 u68 68),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z7714 u88 88),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,Z2772,Z5240⟩,⟨⟨Z654,(R Z6851 u68 68),Z654,Z654⟩,(R (R Z1919 u69 69) u102 102),(R u116 Z3117 116),(R (R Z5618 u43 43) u107 107)⟩,⟨⟨(R u20 Z922 20),(R Z7077 u80 80),(R u20 Z922 20),(R u20 Z922 20)⟩,Z2242,Z3470,Z5831⟩,⟨⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z7518 u88 88),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,Z2454,Z3803,(R Z6300 u80 80)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6416,Z35,Z35⟩,⟨Z1390,(R Z7582 u88 88),Z1390,Z1390⟩,(R u121 Z2548 121),Z3875⟩,⟨⟨(R u65 Z430 65),(R Z6755 u68 68),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1746,Z7769,Z1746,Z1746⟩,(R u120 (R u116 Z2910 116) 120),(R (R Z5284 u43 43) u107 107)⟩,⟨⟨(R u7 Z719 7),Z6889,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u71 Z2016 71),(R (R Z3234 u61 61) u64 64),(R (R (R (R Z5708 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨Z1076,(R Z7241 u88 88),Z1076,Z1076⟩,Z2306,Z3596,(R Z6016 u68 68)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z6496 u28 28) u88 88),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1547 u90 90) u93 93),Z7613,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,(R u116 Z2642 116),Z4936⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R Z6796 u28 28) u68 68),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R (R Z1815 u67 67) u107 107),Z7802,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u121 Z2959 121),(R (R Z5457 u38 38) u102 102)⟩,⟨⟨Z782,Z6927,Z782,Z782⟩,(R u120 Z2075 120),Z3333,(R (R Z5730 u38 38) u102 102)⟩,⟨⟨(R Z1128 u88 88),(R Z7361 u28 28),(R Z1128 u88 88),(R Z1128 u88 88)⟩,(R u62 Z2354 62),Z3665,Z6168⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z6592,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R Z1602 u93 93),(R (R Z7688 u28 28) u88 88),(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R u120 (R u116 Z2704 116) 120),(R (R Z5012 u43 43) u107 107)⟩,⟨⟨(R u29 Z609 29),(R (R Z6834 u68 68) u88 88),(R u29 Z609 29),(R u29 Z609 29)⟩,(R u116 Z1847 116),(R u121 Z3045 121),Z5588⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z7054,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,Z2164,Z3386,Z5773⟩,⟨⟨(R u71 Z1174 71),(R Z7463 u80 80),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2430,Z3756,Z6244⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z6718 u68 68),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1666 1),(R Z7729 u88 88),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 (R u120 Z2809 120) 126),Z5246⟩,⟨⟨Z684,(R Z6859 u68 68),Z684,Z684⟩,(R (R Z1923 u69 69) u117 117),(R u62 Z3191 62),Z5636⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z7096 u88 88),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z2259,Z3475,Z5852⟩,⟨⟨Z1360,(R Z7526 u28 28),Z1360,Z1360⟩,Z2472,Z3824,(R Z6316 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6432,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u76 Z1426 76),(R Z7589 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R (R Z2582 u52 52) u58 58),Z3879⟩,⟨⟨(R u26 Z459 26),(R (R Z6764 u68 68) u80 80),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1760 u102 102),Z7778,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u57 Z2940 57),Z5301⟩,⟨⟨(R u7 Z725 7),Z6893,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u71 Z2022 71),Z3256,(R (R Z5712 u38 38) u102 102)⟩,⟨⟨Z1088,(R Z7293 u80 80),Z1088,Z1088⟩,Z2322,Z3616,Z6032⟩⟩,⟨⟨⟨Z247,(R Z6516 u88 88),Z247,Z247⟩,⟨Z1560,Z7623,Z1560,Z1560⟩,(R u116 Z2646 116),(R (R Z4991 u38 38) u102 102)⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z6802 u68 68),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1819,Z7818,Z1819,Z1819⟩,(R u121 Z2963 121),Z5468⟩,⟨⟨(R u65 Z843 65),(R (R Z6936 u28 28) u80 80),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u57 Z2089 57),Z3352,(R (R Z5736 u38 38) u102 102)⟩,⟨⟨(R u7 Z1137 7),(R (R Z7413 u28 28) u80 80),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u62 Z2367 62),Z3690,Z6184⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6644,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1606,(R (R Z7692 u28 28) u88 88),Z1606,Z1606⟩,(R u53 Z2722 53),(R (R Z5027 u43 43) u107 107)⟩,⟨⟨Z632,(R (R Z6841 u28 28) u68 68),Z632,Z632⟩,Z1855,(R u121 Z3057 121),(R (R Z5598 u38 38) u102 102)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z7061,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2171,Z3425,(R (R Z5796 u43 43) u107 107)⟩,⟨⟨(R u20 Z1187 20),(R Z7473 u80 80),(R u20 Z1187 20),(R u20 Z1187 20)⟩,Z2441,Z3775,Z6260⟩⟩,⟨⟨⟨(R (R (R Z386 u68 68) u80 80) u88 88),(R (R Z6733 u68 68) u80 80),(R (R (R Z386 u68 68) u80 80) u88 88),(R (R (R Z386 u68 68) u80 80) u88 88)⟩,⟨(R u65 Z1694 65),(R Z7743 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2836 53),Z5257⟩,⟨⟨Z696,(R Z6864 u68 68),Z696,Z696⟩,(R u7 Z1986 7),(R u126 Z3199 126),(R (R Z5661 u38 38) u102 102)⟩,⟨⟨(R u20 Z971 20),(R Z7130 u28 28),(R u20 Z971 20),(R u20 Z971 20)⟩,(R u76 Z2281 76),Z3546,(R Z5968 u68 68)⟩,⟨⟨Z1369,Z7539,Z1369,Z1369⟩,Z2485,Z3854,(R Z6348 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6380,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1377,Z7557,Z1377,Z1377⟩,(R (R Z2506 u80 80) u128 128),Z3862⟩,⟨⟨(R u65 Z415 65),(R Z6739 u68 68),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1703 65),(R Z7751 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u120 Z2856 120),(R (R Z5262 u38 38) u102 102)⟩,⟨⟨(R Z704 u80 80),(R Z6875 u68 68),(R Z704 u80 80),(R Z704 u80 80)⟩,(R u7 Z1995 7),(R (R u126 Z3210 126) u128 128),(R (R Z5678 u43 43) u107 107)⟩,⟨⟨(R u53 (R u29 Z1032 29) 53),(R Z7173 u80 80),(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,(R u76 Z2287 76),Z3568,(R (R Z5988 u68 68) u88 88)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6460,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1461 29),(R Z7594 u28 28),(R u29 Z1461 29),(R u29 Z1461 29)⟩,(R u116 Z2599 116),Z3886⟩,⟨⟨(R u76 Z479 76),(R (R Z6781 u68 68) u80 80),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1765,Z7788,Z1765,Z1765⟩,(R u121 Z2952 121),Z5435⟩,⟨⟨(R u71 Z749 71),Z6898,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z2053 u38 38) u56 56),(R Z3261 u128 128),(R (R (R (R Z5719 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨Z1110,(R Z7300 u80 80),Z1110,Z1110⟩,Z2339,Z3641,(R Z6060 u88 88)⟩⟩,⟨⟨⟨Z287,(R Z6544 u28 28),Z287,Z287⟩,⟨Z1586,(R Z7644 u28 28),Z1586,Z1586⟩,Z2665,(R (R (R (R Z5003 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u80 80),(R Z6813 u68 68),(R (R u76 (R Z593 u68 68) 76) u80 80),(R (R u76 (R Z593 u68 68) 76) u80 80)⟩,⟨Z1827,Z7829,Z1827,Z1827⟩,Z3018,(R (R Z5480 u43 43) u107 107)⟩,⟨⟨(R u65 Z853 65),Z6946,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u121 Z2128 121),Z3373,(R (R Z5746 u38 38) u102 102)⟩,⟨⟨(R u7 Z1146 7),(R (R Z7439 u80 80) u88 88),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u126 Z2390 126),Z3710,Z6208⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6680,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z7708 u88 88),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u53 Z2738 53),(R (R Z5236 u38 38) u102 102)⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R (R Z6847 u28 28) u68 68),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,Z1871,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5606 u38 38) u102 102)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z7072 u28 28) u80 80),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2186,Z3445,(R (R Z5816 u43 43) u107 107)⟩,⟨⟨(R u121 Z1277 121),(R Z7502 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2451,Z3789,Z6284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6408 u88 88),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1386,(R Z7568 u28 28),Z1386,Z1386⟩,(R u57 (R u53 Z2518 53) 57),Z3868⟩,⟨⟨(R u65 Z424 65),(R Z6748 u68 68),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1726,(R Z7758 u28 28),Z1726,Z1726⟩,Z2869,(R (R Z5278 u43 43) u107 107)⟩,⟨⟨(R u7 Z713 7),(R Z6886 u80 80),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u71 Z2010 71),Z3231,Z5686⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R Z7193 u80 80),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,Z2297,Z3579,(R Z6004 u68 68)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6476,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u126 Z1541 126),Z7607,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2632,Z4929⟩,⟨⟨Z493,(R (R Z6786 u68 68) u80 80),Z493,Z493⟩,⟨(R Z1791 u43 43),Z7798,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u121 Z2956 121),Z5449⟩,⟨⟨Z774,(R Z6922 u28 28),Z774,Z774⟩,(R u120 Z2062 120),Z3324,(R (R Z5725 u38 38) u102 102)⟩,⟨⟨(R Z1124 u88 88),(R Z7322 u28 28),(R Z1124 u88 88),(R Z1124 u88 88)⟩,Z2346,Z3651,Z6124⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z6576,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1598,Z7656,Z1598,Z1598⟩,(R u120 (R u116 Z2698 116) 120),(R (R Z5007 u38 38) u102 102)⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R (R Z6829 u28 28) u68 68) u88 88),(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R u76 (R Z597 u68 68) 76) u80 80)⟩,Z1836,(R u57 Z3029 57),Z5492⟩,⟨⟨Z864,(R Z6997 u28 28),Z864,Z864⟩,(R Z2157 u58 58),Z3382,(R (R Z5759 u43 43) u107 107)⟩,⟨⟨(R u71 Z1169 71),(R Z7457 u80 80),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2426 u43 43),Z3729,Z6232⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z6715 u68 68),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z7715 u88 88),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,(R u62 (R u53 Z2777 53) 62),Z5241⟩,⟨⟨Z657,(R Z6852 u68 68),Z657,Z657⟩,(R (R (R Z1920 u69 69) u102 102) u117 117),(R Z3120 u128 128),(R (R Z5623 u43 43) u107 107)⟩,⟨⟨(R u20 Z926 20),(R Z7078 u80 80),(R u20 Z926 20),(R u20 Z926 20)⟩,Z2253,Z3471,Z5837⟩,⟨⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z7522 u28 28),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,Z2459,Z3806,(R Z6304 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6420,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1391,(R Z7584 u88 88),Z1391,Z1391⟩,(R Z2556 u117 117),Z3876⟩,⟨⟨(R u65 Z431 65),(R Z6756 u68 68),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1752,Z7771,Z1752,Z1752⟩,(R u120 (R u116 Z2916 116) 120),Z5292⟩,⟨⟨(R u7 Z720 7),(R Z6890 u88 88),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u71 Z2018 71),(R (R Z3235 u61 61) u64 64),(R (R Z5709 u38 38) u102 102)⟩,⟨⟨Z1077,Z7265,Z1077,Z1077⟩,Z2310,Z3609,(R Z6020 u68 68)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6500 u88 88),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1553,Z7614,Z1553,Z1553⟩,(R u116 Z2643 116),(R (R Z4955 u38 38) u102 102)⟩,⟨⟨(R Z519 u43 43),(R Z6798 u68 68),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1816 u67 67) u107 107),Z7808,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R u121 Z2960 121),(R (R Z5458 u38 38) u102 102)⟩,⟨⟨(R Z783 u12 12),Z6928,(R Z783 u12 12),(R Z783 u12 12)⟩,(R u120 Z2076 120),Z3339,(R (R Z5731 u38 38) u102 102)⟩,⟨⟨Z1129,(R Z7398 u80 80),Z1129,Z1129⟩,(R u62 Z2358 62),Z3668,Z6172⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6600,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1603 u93 93),(R (R Z7689 u28 28) u88 88),(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R u116 Z2706 116),(R (R Z5021 u43 43) u107 107)⟩,⟨⟨(R u29 Z618 29),(R (R Z6835 u68 68) u88 88),(R u29 Z618 29),(R u29 Z618 29)⟩,Z1849,(R u121 Z3046 121),(R (R Z5589 u43 43) u107 107)⟩,⟨⟨(R u26 Z882 26),Z7055,(R u26 Z882 26),(R u26 Z882 26)⟩,Z2166,Z3388,Z5788⟩,⟨⟨(R u71 Z1175 71),(R Z7468 u80 80),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2431,Z3757,Z6248⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z6720 u68 68) u88 88),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u1 Z1672 1),(R Z7735 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 (R u120 Z2813 120) 126),(R (R Z5247 u38 38) u102 102)⟩,⟨⟨Z685,(R Z6860 u68 68),Z685,Z685⟩,Z1977,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z5646⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7097 u28 28),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R (R Z2264 u12 12) u43 43),Z3501,(R Z5956 u68 68)⟩,⟨⟨(R (R Z1363 u25 25) u28 28),(R Z7527 u28 28),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,(R Z2477 u64 64),Z3830,(R Z6328 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6440,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1427,(R Z7590 u28 28),Z1427,Z1427⟩,(R (R Z2584 u52 52) u58 58),Z3880⟩,⟨⟨(R u76 Z467 76),(R Z6766 u68 68),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1761 u102 102),Z7779,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u57 Z2945 57),Z5302⟩,⟨⟨(R u71 Z742 71),Z6894,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u71 Z2023 71),Z3257,(R (R Z5715 u38 38) u102 102)⟩,⟨⟨(R Z1098 u30 30),(R Z7294 u80 80),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2325,Z3619,Z6040⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6520 u88 88),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u29 Z1566 29),Z7629,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u116 Z2647 116),(R (R Z4993 u43 43) u107 107)⟩,⟨⟨(R u76 Z575 76),(R Z6803 u68 68),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1820,Z7820,Z1820,Z1820⟩,(R u121 Z2964 121),(R (R Z5474 u43 43) u107 107)⟩,⟨⟨(R u65 Z845 65),(R Z6938 u80 80),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 Z2115 121),Z3353,(R (R Z5738 u38 38) u102 102)⟩,⟨⟨(R u7 Z1139 7),(R Z7416 u80 80),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u126 Z2377 126),Z3691,Z6188⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6652,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1614,(R (R Z7693 u28 28) u88 88),Z1614,Z1614⟩,(R u53 Z2723 53),(R (R Z5028 u43 43) u107 107)⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R (R Z6842 u28 28) u68 68),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,(R u116 Z1856 116),(R u121 Z3059 121),(R (R (R (R Z5599 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z7063,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2177,Z3427,(R (R Z5797 u43 43) u107 107)⟩,⟨⟨(R u20 Z1193 20),(R Z7483 u80 80),(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2443,Z3776,Z6264⟩⟩,⟨⟨⟨Z387,(R Z6734 u68 68),Z387,Z387⟩,⟨(R u65 Z1695 65),(R Z7744 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u53 Z2837 53),(R (R Z5258 u38 38) u102 102)⟩,⟨⟨(R Z699 u80 80),(R Z6865 u68 68),(R Z699 u80 80),(R Z699 u80 80)⟩,(R u7 Z1987 7),(R u126 Z3204 126),(R (R Z5663 u43 43) u107 107)⟩,⟨⟨(R u20 Z973 20),(R Z7133 u28 28),(R u20 Z973 20),(R u20 Z973 20)⟩,Z2282,Z3550,(R (R Z5972 u68 68) u80 80)⟩,⟨⟨Z1372,Z7547,Z1372,Z1372⟩,Z2491,Z3858,Z6352⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21647 ok21647)
