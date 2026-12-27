import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s23156 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 819749693805658152) (lf 155653) (lf 155653)) (node (lf 96218878664867) (lf 9150611997831264501844) (lf 96218878664867) (lf 96218878664867)) (node (lf 16711885001) (lf 891813892295540772) (lf 16711885001) (lf 16711885001)) (lf 3293467)) (node (node (lf 1695889) (lf 900814488306352172) (lf 1695889) (lf 1695889)) (node (lf 864788446912544912) (lf 1130500274231050272) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 59930162520101) (lf 1044953874094161990) (lf 59930162520101) (lf 59930162520101)) (lf 3440993)) (node (node (lf 1515669) (lf 16643981364) (lf 1515669) (lf 1515669)) (node (lf 55531042021443) (lf 138001997496390) (lf 55531042021443) (lf 55531042021443)) (lf 13355929156955920744490) (lf 125351036780555)) (node (node (lf 106113677910173) (lf 12885606464) (lf 106113677910173) (lf 106113677910173)) (node (lf 14832722061) (lf 999917873928060940) (lf 14832722061) (lf 14832722061)) (lf 8121147495) (lf 94568469331996))) (node (node (node (lf 873787397950750852) (lf 5771788328) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11068532859376786292748) (lf 1130494775330652172) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1810525) (lf 909828290939273254) (lf 1810525) (lf 1810525)) (lf 3522861)) (node (node (lf 10805715085) (lf 105564659515436) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669463) (lf 134701180911652) (lf 135802102669463) (lf 135802102669463)) (lf 1099004218327990436) (lf 3457387)) (node (node (lf 711654513434574986) (lf 1035944469373550644) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15369674949) (lf 134705074339934) (lf 15369674949) (lf 15369674949)) (lf 7449927727) (lf 5771788295)) (node (node (lf 12013854883) (lf 126458065109076) (lf 12013854883) (lf 12013854883)) (node (lf 7449731143) (lf 1044936278552674324) (lf 7449731143) (lf 7449731143)) (lf 206716307161204) (lf 1026906483658752028))) (node (node (node (lf 13221798021) (lf 14630469672) (lf 13221798021) (lf 13221798021)) (node (lf 846773498580074636) (lf 1130534358286712852) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 778327) (lf 1044953872215113770) (lf 778327) (lf 778327)) (lf 3178821)) (node (node (lf 29139004465171) (lf 8633977040986658373676) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362526751) (lf 138003206160422) (lf 4362526751) (lf 4362526751)) (lf 9076870068535266394278) (lf 3506553)) (node (node (lf 121506572230797) (lf 125356540198966) (lf 121506572230797) (lf 121506572230797)) (node (lf 1035941177416278210) (lf 693631313797922828) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 974931) (lf 704523)) (node (node (lf 125905692565667) (lf 136355146301546) (lf 125905692565667) (lf 125905692565667)) (node (lf 5704933395) (lf 118757322784790) (lf 5704933395) (lf 5704933395)) (lf 1810621) (lf 119857237147676))) (node (node (node (lf 80999653353768227677749252) (lf 1035944469373550632) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 1130491477735243802) (lf 16040452263) (lf 16040452263)) (node (lf 1859683) (lf 999907981276201030) (lf 1859683) (lf 1859683)) (lf 3391829)) (node (node (lf 10256777031044682629126) (lf 864791188308672564) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1597507) (lf 1130514568956166192) (lf 1597507) (lf 1597507)) (lf 15638257893) (lf 3506559)) (node (node (lf 6375596055) (lf 8043735279319965663286) (lf 6375596055) (lf 6375596055)) (node (lf 15638012101) (lf 828759097855049740) (lf 15638012101) (lf 15638012101)) (lf 2056403) (lf 1053952271081603079)) (node (node (lf 100067236438178) (lf 8486457146985404858440) (lf 100067236438178) (lf 100067236438178)) (node (lf 119311307530389) (lf 972874287273082912) (lf 119311307530389) (lf 119311307530389)) (lf 3293453) (lf 8043735265026314502172)))) (node (node (node (node (lf 548883) (lf 954857684640038952) (lf 548883) (lf 548883)) (node (lf 8633859947400709554314) (lf 1117018059967332438) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 52232909840411) (lf 1044936279626416164) (lf 52232909840411) (lf 52232909840411)) (lf 3244321)) (node (node (lf 1433759) (lf 1026915279751774252) (lf 1433759) (lf 1433759)) (node (lf 3557187603) (lf 1130514567882424352) (lf 3557187603) (lf 3557187603)) (node (lf 59930162274341) (lf 127557845188688) (lf 59930162274341) (lf 59930162274341)) (lf 3375461)) (node (node (lf 1777825) (lf 981890277923356724) (lf 1777825) (lf 1777825)) (node (lf 11953940559313576148996) (lf 1103512763877933126) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1126030764498763978) (lf 11543085067)) (node (node (lf 106113677893777) (lf 128655746220096) (lf 106113677893777) (lf 106113677893777)) (node (lf 14765605004) (lf 972859992816402452) (lf 14765605004) (lf 14765605004)) (lf 974935) (lf 774704903586414620))) (node (node (node (lf 4630618117) (lf 136347495333928) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511147) (lf 1130514566540247052) (lf 103915728511147) (lf 103915728511147)) (node (lf 761941) (lf 1044936279760633894) (lf 761941) (lf 761941)) (lf 3391797)) (node (node (lf 11879587985) (lf 119858310889516) (lf 11879587985) (lf 11879587985)) (node (lf 9076626847213796245654) (lf 1130525563267301412) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 61029942616103) (lf 3285391)) (node (node (lf 981871590588432522) (lf 126450683002932) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412670170696942895236) (lf 1130531064717836382) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040943791) (lf 12214255627)) (node (node (lf 8338730055520019054755) (lf 15301640278) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040714443) (lf 972865490508840982) (lf 16040714443) (lf 16040714443)) (lf 1121531563521933528) (lf 7379517370382741323804))) (node (node (node (lf 1187973) (lf 16643981352) (lf 1187973) (lf 1187973)) (node (lf 7449485359) (lf 1130494776001740822) (lf 7449485359) (lf 7449485359)) (node (lf 6376087639) (lf 1071957878195994672) (lf 6376087639) (lf 6376087639)) (lf 3227975)) (node (node (lf 10182836931262867980292) (lf 8634031084182186917932) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 450607) (lf 1130500274902138922) (lf 450607) (lf 450607)) (lf 9076870067985174806694) (lf 3375485)) (node (node (lf 8117288054694580748428) (lf 7379562420672666271798) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1646665) (lf 828750301761896460) (lf 1646665) (lf 1646665)) (lf 679987) (lf 15301640199)) (node (node (lf 1026915284114751620) (lf 8043735284817523802176) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107586579) (lf 972865490777276442) (lf 6107586579) (lf 6107586579)) (lf 3162371) (lf 136349911810076))) (node (node (node (lf 11611021453) (lf 125351037157416) (lf 11611021453) (lf 11611021453)) (node (lf 35737416572945) (lf 1130500273828397082) (lf 35737416572945) (lf 35737416572945)) (node (lf 6778806307) (lf 14497022032) (lf 6778806307) (lf 6778806307)) (lf 3539285)) (node (node (lf 12282159251) (lf 981884780365135924) (lf 12282159251) (lf 12282159251)) (node (lf 13356277955) (lf 134703329247300) (lf 13356277955) (lf 13356277955)) (lf 15638257865) (lf 10470121500)) (node (node (lf 14966595743) (lf 9150539923744552026166) (lf 14966595743) (lf 14966595743)) (node (lf 58829979639883) (lf 118759604977676) (lf 58829979639883) (lf 58829979639883)) (lf 1728691) (lf 819740897712603164)) (node (node (lf 1035927981531652258) (lf 9150611991234194735176) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 9003002017000365523092) (lf 1044936279357980704) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244303) (lf 9150539909450900865052)))) (node (node (node (node (lf 1204357) (lf 1035922479140667432) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 9150621008329054142554) (lf 1417261) (lf 1417261)) (node (lf 12765561280206010400794) (lf 999917875538673700) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3260711)) (node (node (lf 1187857) (lf 7084369473998944649260) (lf 1187857) (lf 1187857)) (node (lf 1387172460461703188) (lf 1130525562998865952) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 107598678076771388835266596) (lf 3506533)) (node (node (lf 1269787) (lf 954873077803057204) (lf 1269787) (lf 1269787)) (node (lf 14295802051) (lf 1130525565817438282) (lf 14295802051) (lf 14295802051)) (lf 7315742821) (lf 1035922481624170540)) (node (node (lf 2885984291) (lf 119860189937736) (lf 2885984291) (lf 2885984291)) (node (lf 5436465227) (lf 972865490374623252) (lf 5436465227) (lf 5436465227)) (lf 7986667575) (lf 8633850931400998748188))) (node (node (node (lf 1220741) (lf 981884780365135912) (lf 1220741) (lf 1220741)) (node (lf 103915728511141) (lf 1130534357749841932) (lf 103915728511141) (lf 103915728511141)) (node (lf 1810651) (lf 999917875672891430) (lf 1810651) (lf 1810651)) (lf 3522869)) (node (node (lf 1812127763) (lf 136350985551916) (lf 1812127763) (lf 1812127763)) (node (lf 136902151184567) (lf 101166210785318) (lf 136902151184567) (lf 136902151184567)) (lf 108203214782563847118798886) (lf 3391859)) (node (node (lf 15944730714125) (lf 1117012562409111604) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687899719) (lf 972858892767887372) (lf 56630687899719) (lf 56630687899719)) (lf 1076488969238724782) (lf 12885426187)) (node (node (lf 55528894275619) (lf 125358956118106) (lf 55528894275619) (lf 55528894275619)) (node (lf 1071978770998051014) (lf 972867689532129302) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2056427) (lf 8412535038512355262492))) (node (node (node (lf 221195) (lf 1035933474257109032) (lf 221195) (lf 221195)) (node (lf 385063) (lf 1130512368188047382) (lf 385063) (lf 385063)) (node (lf 122610177917086) (lf 1044953872617766960) (lf 122610177917086) (lf 122610177917086)) (lf 3195211)) (node (node (lf 117108525670547) (lf 1116987273641639980) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362477601) (lf 1130514568553513002) (lf 4362477601) (lf 4362477601)) (lf 57731273498665) (lf 3473789)) (node (node (lf 8117414157133615890572) (lf 7822320307239519846454) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57729796874309) (lf 7305649320498383061004) (lf 57729796874309) (lf 57729796874309)) (lf 2007267) (lf 15436177510)) (node (node (lf 56627600613411) (lf 1026926274868330560) (lf 56627600613411) (lf 56627600613411)) (node (lf 14698569923) (lf 8191120065332397817882) (lf 14698569923) (lf 14698569923)) (lf 3285391) (lf 8043645193033766928412))) (node (node (node (lf 11611119757) (lf 1117012562409111592) (lf 11611119757) (lf 11611119757)) (node (lf 11215908654132681310224) (lf 137999044706330) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15369789635) (lf 1044957171689521246) (lf 15369789635) (lf 15369789635)) (lf 3490135)) (node (node (lf 12416376981) (lf 12885426228) (lf 12416376981) (lf 12416376981)) (node (lf 13624729795) (lf 16845832272) (lf 13624729795) (lf 13624729795)) (lf 136904835899593) (lf 100059182333963)) (node (node (lf 999887088878043286) (lf 8412697182392592056374) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 14698537163) (lf 7453376395475658784780) (lf 14698537163) (lf 14698537163)) (lf 958565) (lf 85767678656540)) (node (node (lf 57727649128485) (lf 1026937269984608340) (lf 57727649128485) (lf 57727649128485)) (node (lf 12618104422856248672326) (lf 118757993873440) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3227925) (lf 1053928081825906716)))) (node (node (node (node (lf 1597579) (lf 426024) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 9150639028225121796196) (lf 26941055082509) (lf 26941055082509)) (node (lf 9224371956933029675162) (lf 828759099599880230) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244331)) (node (node (lf 3288604689) (lf 8043600165833586163756) (lf 3288604689) (lf 3288604689)) (node (lf 30239992635415) (lf 1103473179177041956) (lf 30239992635415) (lf 30239992635415)) (lf 125909316706469) (lf 3457383)) (node (node (lf 10404368998033136959498) (lf 1035937872303685684) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15369576645) (lf 16846094416) (lf 15369576645) (lf 15369576645)) (lf 1957999) (lf 425991)) (node (node (lf 11476967587) (lf 136352864600136) (lf 11476967587) (lf 11476967587)) (node (lf 5302214727) (lf 828753600833699860) (lf 5302214727) (lf 5302214727)) (lf 136356019617974) (lf 864776894657495068))) (node (node (node (lf 11074117765) (lf 12885426216) (lf 11074117765) (lf 11074117765)) (node (lf 846773498580123812) (lf 1130514567077117972) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1810589) (lf 118759605223466) (lf 1810589) (lf 1810589)) (lf 3350935)) (node (node (lf 12013756563) (lf 8412580083304722071596) (lf 12013756563) (lf 12013756563)) (node (lf 12953559213) (lf 1130512369261789222) (lf 12953559213) (lf 12953559213)) (lf 128108608413863) (lf 3408249)) (node (node (lf 10478164980977407000588) (lf 109963377180726) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 98531217785703672605851654) (lf 5903651734897633214476) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1949872) (lf 13422911560)) (node (node (lf 55528894308389) (lf 128658162139236) (lf 55528894308389) (lf 55528894308389)) (node (lf 1728595) (lf 118759605059606) (lf 1728595) (lf 1728595)) (lf 2056413) (lf 105563585773596))) (node (node (node (lf 1269899) (lf 1035937872303685672) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 138003206029334) (lf 11879702695) (lf 11879702695)) (node (lf 6241787937) (lf 999906881764573252) (lf 6241787937) (lf 6241787937)) (lf 3211601)) (node (node (lf 117108525670533) (lf 9150611975841031946284) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115490054304) (lf 1130525563669954602) (lf 106115490054304) (lf 106115490054304)) (lf 66527500738633) (lf 3383707)) (node (node (lf 270367) (lf 8486403093894271664182) (lf 270367) (lf 270367)) (node (lf 13490512069) (lf 972868788372684812) (lf 13490512069) (lf 13490512069)) (lf 2023651) (lf 16643981323)) (node (node (lf 88859811084653856798556166) (lf 8486529200181396406336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12544308438262509879364) (lf 7305649331493499338784) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3178765) (lf 7822320292945868685340))) (node (node (node (lf 81605370723245044590002182) (lf 1117019159478976552) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 1130534358689366042) (lf 106114751766673) (lf 106114751766673)) (node (lf 15504007331) (lf 118760409792580) (lf 15504007331) (lf 15504007331)) (lf 3490139)) (node (node (lf 1777815) (lf 14630469684) (lf 1777815) (lf 1777815)) (node (lf 15235375299) (lf 134705745166440) (lf 15235375299) (lf 15235375299)) (lf 61030211084363) (lf 116553870016519)) (node (node (lf 4362346525) (lf 8634103147273783115830) (lf 4362346525) (lf 4362346525)) (node (lf 15772377291) (lf 972888579582279692) (lf 15772377291) (lf 15772377291)) (lf 2007269) (lf 1053928081825529884)) (node (node (lf 1400875) (lf 8486484175180238897236) (lf 1400875) (lf 1400875)) (node (lf 103367511432038389123694614) (lf 8560036937906308562980) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3277079) (lf 9150566931048665137180))))) (node (node (node (node (node (lf 155659) (lf 11543085096) (lf 155659) (lf 155659)) (node (lf 129204361732267) (lf 8634112170965712289876) (lf 129204361732267) (lf 129204361732267)) (node (lf 136354006204616) (lf 101166076264484) (lf 136354006204616) (lf 136354006204616)) (lf 3391773)) (node (node (lf 1302667) (lf 954857684640104492) (lf 1302667) (lf 1302667)) (node (lf 1466419) (lf 134702523744288) (lf 1466419) (lf 1466419)) (node (lf 59930430971973) (lf 8560289158177139441734) (lf 59930430971973) (lf 59930430971973)) (lf 3490145)) (node (node (lf 1777813) (lf 900825483422728244) (lf 1777813) (lf 1777813)) (node (lf 55531042054213) (lf 134704671539270) (lf 55531042054213) (lf 55531042054213)) (lf 13355938164155175485482) (lf 94561490010123)) (node (node (lf 12953329823) (lf 119859653066816) (lf 12953329823) (lf 12953329823)) (node (lf 14832672909) (lf 1044953870201847820) (lf 14832672909) (lf 14832672909)) (lf 8121147479) (lf 7084324429206577840156))) (node (node (node (lf 1089541) (lf 119852807651368) (lf 1089541) (lf 1089541)) (node (lf 11068532857727317475340) (lf 1130496974353940492) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 761947) (lf 101166210482214) (lf 761947) (lf 761947)) (lf 3178801)) (node (node (lf 11879456909) (lf 109962706092076) (lf 11879456909) (lf 11879456909)) (node (lf 828762948696850582) (lf 137999715794980) (lf 828762948696850582) (lf 828762948696850582)) (lf 1099005867796758692) (lf 3178861)) (node (node (lf 8043492070650799079562) (lf 1117009263874179124) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14295801989) (lf 138003609223262) (lf 14295801989) (lf 14295801989)) (lf 13503516619794991923246) (lf 119852807651339)) (node (node (lf 15235080355) (lf 128657088397396) (lf 15235080355) (lf 15235080355)) (node (lf 7449862223) (lf 972885281584218132) (lf 7449862223) (lf 7449862223)) (lf 136905775456441) (lf 1035913683047710748))) (node (node (node (lf 188423) (lf 15301640232) (lf 188423) (lf 188423)) (node (lf 1433647) (lf 1130488178931875862) (lf 1433647) (lf 1433647)) (node (lf 6376054815) (lf 101166881570864) (lf 6376054815) (lf 6376054815)) (lf 3195205)) (node (node (lf 46731190509587) (lf 8043735273822407524396) (lf 46731190509587) (lf 46731190509587)) (node (lf 532535) (lf 1130525563401519142) (lf 532535) (lf 532535)) (lf 8781695141208057757862) (lf 3539321)) (node (node (lf 88521223348365) (lf 126456051843126) (lf 88521223348365) (lf 88521223348365)) (node (lf 126457260597442) (lf 972862191302819852) (lf 126457260597442) (lf 126457260597442)) (lf 974899) (lf 1138774)) (node (node (lf 125905692565637) (lf 7822320312737077985344) (lf 125905692565637) (lf 125905692565637)) (node (lf 6107619411) (lf 1044953870872936470) (lf 6107619411) (lf 6107619411)) (lf 137455329837244) (lf 125354795368476))) (node (node (node (lf 9887580933094851559428) (lf 1053958868151468072) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1450033) (lf 1130493676758532122) (lf 1450033) (lf 1450033)) (node (lf 6913040483) (lf 1044943977549987910) (lf 6913040483) (lf 6913040483)) (lf 3424597)) (node (node (lf 10256777044239291965446) (lf 900819985864507444) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4765294659) (lf 138000521101360) (lf 4765294659) (lf 4765294659)) (lf 136904835916005) (lf 774704900767711239)) (node (node (lf 778271) (lf 8412670160794827784246) (lf 778271) (lf 778271)) (node (lf 15638143177) (lf 972874285930905612) (lf 15638143177) (lf 15638143177)) (lf 2056371) (lf 116554004594699)) (node (node (lf 126455515504802) (lf 8634031099575349706824) (lf 126455515504802) (lf 126455515504802)) (node (lf 9003002018649834406084) (lf 891813892027105312) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3326221) (lf 8412670146501176623132)))) (node (node (node (node (lf 548899) (lf 94563771711528) (lf 548899) (lf 548899)) (node (lf 1053937981860438154) (lf 1117019159478976598) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12765570287955625001034) (lf 1071957877390688292) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3277089)) (node (node (lf 1695903) (lf 1035922479140732972) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 137999447359520) (lf 12282388643) (lf 12282388643)) (node (lf 107598678076773038304280644) (lf 130856380121168) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391845)) (node (node (lf 14564139169) (lf 1026926274868150324) (lf 14564139169) (lf 14564139169)) (node (lf 13490495683) (lf 1130534361642156102) (lf 13490495683) (lf 13490495683)) (lf 1126030764498763946) (lf 11543863340)) (node (node (lf 864779649745649808) (lf 136352327729216) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 120959836651660) (lf 828747003763834900) (lf 120959836651660) (lf 120959836651660)) (lf 974903) (lf 8043555121041219354652))) (node (node (node (lf 2483200005) (lf 12214255656) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292621) (lf 137998105182220) (lf 97318390292621) (lf 97318390292621)) (node (lf 761885) (lf 1071957877524906022) (lf 761885) (lf 761885)) (lf 3424565)) (node (node (lf 1204243) (lf 125355869110316) (lf 1204243) (lf 1204243)) (node (lf 1107986675685179542) (lf 1103509463061299236) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 57731273252903) (lf 3309935)) (node (node (lf 1286173) (lf 136347495612468) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 1130534363252768862) (lf 1630279) (lf 1630279)) (lf 16040911055) (lf 12214951990)) (node (node (lf 1351717) (lf 15435874390) (lf 1351717) (lf 1351717)) (node (lf 14966972615) (lf 8560009908611962896406) (lf 14966972615) (lf 14966972615)) (lf 1121531563521933496) (lf 7822239228152575868956))) (node (node (node (lf 13422952580) (lf 900825483422728232) (lf 13422952580) (lf 13422952580)) (node (lf 3154468903) (lf 1130496975025029142) (lf 3154468903) (lf 3154468903)) (node (lf 14967062734) (lf 972885283463266352) (lf 14967062734) (lf 14967062734)) (lf 3260743)) (node (node (lf 10182981046450943836164) (lf 9150539918246993887276) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 450591) (lf 134702523826218) (lf 450591) (lf 450591)) (lf 1908841) (lf 3391869)) (node (node (lf 8117414157133615939732) (lf 7822284278442500816950) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 44535120453701) (lf 972865489837752332) (lf 44535120453701) (lf 44535120453701)) (lf 13651122103079349665842) (lf 15301640203)) (node (node (lf 125355399856260) (lf 8412670166292385923136) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698586323) (lf 828753601236353050) (lf 14698586323) (lf 14698586323)) (lf 3187075) (lf 7379562406379015110684))) (node (node (node (lf 95118293049477) (lf 126450683002920) (lf 95118293049477) (lf 95118293049477)) (node (lf 91880723694654925561987088) (lf 138001058578458) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 7181492323) (lf 127555697705040) (lf 7181492323) (lf 7181492323)) (lf 3359063)) (node (node (lf 12282224791) (lf 1026920777309929524) (lf 12282224791) (lf 12282224791)) (node (lf 13624713411) (lf 134703463465030) (lf 13624713411) (lf 13624713411)) (lf 136904835915977) (lf 94567328481320)) (node (node (lf 10671579287) (lf 1026920777310191670) (lf 10671579287) (lf 10671579287)) (node (lf 58829979607107) (lf 1044936278015803404) (lf 58829979607107) (lf 58829979607107)) (lf 9224480056518695862450) (lf 10469310492)) (node (node (lf 26940786663461) (lf 8634112164368642523208) (lf 26940786663461) (lf 26940786663461)) (node (lf 9003002018649834291348) (lf 972885282389524512) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3260687) (lf 981870486714236956)))) (node (node (node (node (lf 1335429) (lf 1053936877918584872) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 9150639022727563657306) (lf 26941055131685) (lf 26941055131685)) (node (lf 122610245001371) (lf 1044953871812460580) (lf 122610245001371) (lf 122610245001371)) (lf 3309863)) (node (node (lf 2214731789) (lf 7379517379178834346028) (lf 2214731789) (lf 2214731789)) (node (lf 11363716796102272647188) (lf 1103509462792863776) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 107598678076773038304034852) (lf 3539301)) (node (node (lf 10404098780955983101962) (lf 109956934729780) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 15369543875) (lf 1103509465611436106) (lf 15369543875) (lf 15369543875)) (lf 7315742765) (lf 1053936880133685292)) (node (node (lf 2886000675) (lf 125357748158536) (lf 2886000675) (lf 2886000675)) (node (lf 5436465223) (lf 828752501322055700) (lf 5436465223) (lf 5436465223)) (lf 16712130791) (lf 9150359765465805717532))) (node (node (node (lf 1351813) (lf 1026920777309929512) (lf 1351813) (lf 1351813)) (node (lf 97318390243469) (lf 1130488178797658132) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832853149) (lf 8560289140584953397286) (lf 14832853149) (lf 14832853149)) (lf 3359031)) (node (node (lf 10403094675) (lf 7379562415175108132908) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 134702523793446) (lf 16711622839) (lf 16711622839)) (lf 108203214755541699262988326) (lf 3506547)) (node (node (lf 18143888187405) (lf 1035953265466703924) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687883331) (lf 7453160222693544607756) (lf 56630687883331) (lf 56630687883331)) (lf 16040927409) (lf 12886040640)) (node (node (lf 29140078370853) (lf 128657491050586) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436465225) (lf 972874286601994262) (lf 5436465225) (lf 5436465225)) (lf 2056411) (lf 8486322014807327686684))) (node (node (node (lf 352267) (lf 1053947873035026472) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 1130514567211335702) (lf 7449468967) (lf 7449468967)) (node (lf 14966964382) (lf 1071975470382039088) (lf 14966964382) (lf 14966964382)) (lf 3293515)) (node (node (lf 10537312389) (lf 8634058105779951190060) (lf 10537312389) (lf 10537312389)) (node (lf 175926222913568) (lf 138000118448170) (lf 175926222913568) (lf 175926222913568)) (lf 66527500755017) (lf 3506557)) (node (node (lf 1302559) (lf 900819986804178998) (lf 1302559) (lf 1302559)) (node (lf 1477237857281687620) (lf 972867688861040652) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 2007251) (lf 15704342535)) (node (node (lf 56628003282983) (lf 1053947873035206720) (lf 56628003282983) (lf 56628003282983)) (node (lf 14698569875) (lf 909828290133966874) (lf 14698569875) (lf 14698569875)) (lf 3318163) (lf 8412580074508629049372))) (node (node (node (lf 6346382602072256233604) (lf 1035953265466703912) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751783085) (lf 138003206062106) (lf 106114751783085) (lf 106114751783085)) (node (lf 15369789603) (lf 1071978769453793374) (lf 15369789603) (lf 15369789603)) (lf 3359067)) (node (node (lf 1319063) (lf 13422362676) (lf 1319063) (lf 1319063)) (node (lf 14161600707) (lf 16443441336) (lf 14161600707) (lf 14161600707)) (lf 16712016073) (lf 327691)) (node (node (lf 1318945) (lf 8634058111277509328950) (lf 1318945) (lf 1318945)) (node (lf 15772278987) (lf 972886380558991372) (lf 15772278987) (lf 15772278987)) (lf 958549) (lf 981870486713860124)) (node (node (lf 10920940892388331929636) (lf 1035944469373567060) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12618104422856248672278) (lf 1071975469308297248) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162391) (lf 1116978477548617756)))) (node (node (node (node (lf 1335443) (lf 105557411659816) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 1130484879725854732) (lf 59926672416805) (lf 59926672416805)) (node (lf 9224371956933029609626) (lf 972874287675736102) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260715)) (node (node (lf 5436088337) (lf 8412535047308448284716) (lf 5436088337) (lf 5436088337)) (node (lf 3691307031) (lf 134702523777060) (lf 3691307031) (lf 3691307031)) (lf 128108474179749) (lf 3359083)) (node (node (lf 87421711769747) (lf 116554004594740) (lf 87421711769747) (lf 87421711769747)) (node (lf 13490495621) (lf 138003608223824) (lf 13490495621) (lf 13490495621)) (lf 7449960551) (lf 425995)) (node (node (lf 12013838499) (lf 14227783764) (lf 12013838499) (lf 12013838499)) (node (lf 6375989323) (lf 972868788909555732) (lf 6375989323) (lf 6375989323)) (lf 2039929) (lf 900805692213329948))) (node (node (node (lf 13221601413) (lf 13422362664) (lf 13221601413) (lf 13221601413)) (node (lf 792728653582860428) (lf 134704671129620) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1826911) (lf 1044936280029069354) (lf 1826911) (lf 1826911)) (lf 3440961)) (node (node (lf 14161240211) (lf 9150449846254446313516) (lf 14161240211) (lf 14161240211)) (node (lf 12953559197) (lf 1130514568285077542) (lf 12953559197) (lf 12953559197)) (lf 135805726941383) (lf 3424633)) (node (node (lf 88521223397517) (lf 116560447045686) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217821735768159698950) (lf 6272586616372495335436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15973810352) (lf 14227767307)) (node (node (lf 55528894341157) (lf 136354743648356) (lf 55528894341157) (lf 55528894341157)) (node (lf 5839167571) (lf 1044936278686892054) (lf 5839167571) (lf 5839167571)) (lf 2056381) (lf 109961632350236))) (node (node (node (lf 1400971) (lf 1117002666804314152) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 1130525562327777302) (lf 16040468655) (lf 16040468655)) (node (lf 193520355475536) (lf 1044942878038360132) (lf 193520355475536) (lf 193520355475536)) (lf 3244369)) (node (node (lf 954848892909928580) (lf 9150620983040286703660) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115489988768) (lf 1103509463463952426) (lf 106115489988768) (lf 106115489988768)) (lf 66527500738601) (lf 3408255)) (node (node (lf 6375612447) (lf 8633977046484216512566) (lf 6375612447) (lf 6375612447)) (node (lf 14564270279) (lf 8191102043237306908684) (lf 14564270279) (lf 14564270279)) (lf 2023635) (lf 16644137080)) (node (node (lf 88859811120685952352403462) (lf 8634103152771341254720) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12544308438262509879316) (lf 972867690203217952) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3195149) (lf 8486403079600620503068))) (node (node (node (lf 1187979) (lf 819749693805723692) (lf 1187979) (lf 1187979)) (node (lf 12953460909) (lf 1130493677161185312) (lf 12953460909) (lf 12953460909)) (node (lf 15772442819) (lf 1044953873959944260) (lf 15772442819) (lf 15772442819)) (lf 3318163)) (node (node (lf 14564139159) (lf 15301640244) (lf 14564139159) (lf 14564139159)) (node (lf 8338874188302428700867) (lf 138004280049768) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 61030076604459) (lf 116553870016523)) (node (node (lf 4362346513) (lf 8634112154473037873206) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 8191264172823892541452) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2007253) (lf 1116978477548240924)) (node (node (lf 10994466657705893576714) (lf 9150566961834990714964) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 136903762026697) (lf 972870989006585892) (lf 136903762026697) (lf 136903762026697)) (lf 3162395) (lf 8486529180390187106332))))) (node (node (node (node (node (lf 286731) (lf 864785690750451752) (lf 286731) (lf 286731)) (node (lf 129204227498147) (lf 1026940568519524438) (lf 129204227498147) (lf 129204227498147)) (node (lf 1794139) (lf 118759605174308) (lf 1794139) (lf 1794139)) (lf 3522845)) (node (node (lf 1433739) (lf 94563771777068) (lf 1433739) (lf 1433739)) (node (lf 3691421747) (lf 138001058627616) (lf 3691421747) (lf 3691421747)) (node (lf 59930430971941) (lf 8781650087062056714310) (lf 59930430971941) (lf 59930430971941)) (lf 3514795)) (node (node (lf 14564139157) (lf 954868679756480564) (lf 14564139157) (lf 14564139157)) (node (lf 55531042021381) (lf 1130525565549002822) (lf 55531042021381) (lf 55531042021381)) (lf 131407411765419) (lf 94567328546860)) (node (node (lf 10805813393) (lf 125357211287616) (lf 10805813393) (lf 10805813393)) (node (lf 14765605060) (lf 1071975467966119948) (lf 14765605060) (lf 14765605060)) (lf 8121147447) (lf 7379472334386467536924))) (node (node (node (lf 1409392645) (lf 125351036878888) (lf 1409392645) (lf 1409392645)) (node (lf 11068532859376786243596) (lf 1130500272888872972) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6241869909) (lf 118759605190694) (lf 6241869909) (lf 6241869909)) (lf 3309873)) (node (node (lf 1319057) (lf 116559775957036) (lf 1319057) (lf 1319057)) (node (lf 1107986675685277862) (lf 134704671260708) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 1892455) (lf 3195245)) (node (node (lf 981871590655615114) (lf 119852807929908) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 15369543813) (lf 134705745428584) (lf 15369543813) (lf 15369543813)) (lf 16040943847) (lf 119856096297012)) (node (node (lf 12013887651) (lf 136353669906516) (lf 12013887651) (lf 12013887651)) (node (lf 13893198023) (lf 972886381095862292) (lf 13893198023) (lf 13893198023)) (lf 136905775325369) (lf 100066027552796))) (node (node (node (lf 319495) (lf 15435874344) (lf 319495) (lf 319495)) (node (lf 3288719399) (lf 1130491477466808342) (lf 3288719399) (lf 3288719399)) (node (lf 778319) (lf 118759605272624) (lf 778319) (lf 778319)) (lf 3227973)) (node (node (lf 29139004465157) (lf 8412670155297269645356) (lf 29139004465157) (lf 29139004465157)) (node (lf 532527) (lf 1103512761730449446) (lf 532527) (lf 532527)) (lf 9076843046387410583718) (lf 3187075)) (node (node (lf 103914654638221) (lf 128655075131446) (lf 103914654638221) (lf 103914654638221)) (node (lf 126457663258823) (lf 8191048000041778364428) (lf 126457663258823) (lf 126457663258823)) (lf 811091) (lf 14630469643)) (node (node (lf 94569074278532) (lf 8486403099391829803072) (lf 94569074278532) (lf 94569074278532)) (node (lf 5839151171) (lf 6272613645666841002010) (lf 5839151171) (lf 5839151171)) (lf 909407) (lf 126454307012636))) (node (node (node (lf 9887652990688889487364) (lf 1117009263874179112) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416622121) (lf 1130494776270176282) (lf 35737416622121) (lf 35737416622121)) (node (lf 7181475939) (lf 1071965575314260038) (lf 7181475939) (lf 7181475939)) (lf 3473749)) (node (node (lf 84023517546408279781031942) (lf 954863182198259764) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5033730115) (lf 138003206242352) (lf 5033730115) (lf 5033730115)) (lf 128108608659657) (lf 85765396856843)) (node (node (lf 10805829787) (lf 8486457137089800208438) (lf 10805829787) (lf 10805829787)) (node (lf 1044953874296258756) (lf 909828289194442764) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 1859795) (lf 774704900767809564)) (node (node (lf 126456052375714) (lf 8486484168583169130568) (lf 126456052375714) (lf 126456052375714)) (node (lf 9003002018649834406036) (lf 101165807829024) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3162383) (lf 8486457122796149047324)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981879282806915112) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053936882281627786) (lf 8634103167064992415834) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12765570287955625000986) (lf 972886382169604132) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3178789)) (node (node (lf 1695919) (lf 1116987273641361452) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 134704671227936) (lf 12282388627) (lf 12282388627)) (node (lf 107598678076773038304280612) (lf 1044957173837004894) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424613)) (node (node (lf 1777849) (lf 1035933474257109044) (lf 1777849) (lf 1777849)) (node (lf 117111478853827) (lf 138002265931850) (lf 117111478853827) (lf 117111478853827)) (lf 1126030764498567338) (lf 900814488306286599)) (node (node (lf 1335331) (lf 116561655005256) (lf 1335331) (lf 1335331)) (node (lf 14765555852) (lf 972862191839690772) (lf 14765555852) (lf 14765555852)) (lf 7986798679) (lf 8412490002516081475612))) (node (node (node (lf 4630683653) (lf 900819985864507432) (lf 4630683653) (lf 4630683653)) (node (lf 103915460059301) (lf 134704671064076) (lf 103915460059301) (lf 103915460059301)) (node (lf 6241820701) (lf 972886382303821862) (lf 6241820701) (lf 6241820701)) (lf 3473717)) (node (node (lf 1543675923) (lf 126455380754476) (lf 1543675923) (lf 1543675923)) (node (lf 1107986125593821334) (lf 1130496976098770982) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 61029808136231) (lf 3482023)) (node (node (lf 18143888236565) (lf 1026940568519524404) (lf 18143888236565) (lf 18143888236565)) (node (lf 47833655337027) (lf 1130534363923857512) (lf 47833655337027) (lf 47833655337027)) (lf 16040911023) (lf 900819990360948790)) (node (node (lf 24741763391523) (lf 15704342614) (lf 24741763391523) (lf 24741763391523)) (node (lf 16040714439) (lf 828752501456273430) (lf 16040714439) (lf 16040714439)) (lf 1121531563521802424) (lf 819740899860201500))) (node (node (node (lf 1138699) (lf 954868679756480552) (lf 1138699) (lf 1138699)) (node (lf 385067) (lf 134702523662358) (lf 385067) (lf 385067)) (node (lf 122610177917086) (lf 118759067615280) (lf 122610177917086) (lf 122610177917086)) (lf 3424585)) (node (node (lf 10537312403) (lf 981879282807259180) (lf 10537312403) (lf 10537312403)) (node (lf 1432179869500162078) (lf 138001058709546) (lf 1432179869500162078) (lf 1432179869500162078)) (lf 66527500755045) (lf 3416479)) (node (node (lf 8117414157133615939724) (lf 864791189785149494) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 57729259987013) (lf 6125057699778824273932) (lf 57729259987013) (lf 57729259987013)) (lf 2023669) (lf 15301959780)) (node (node (lf 125355869642884) (lf 8486457142587358347328) (lf 125355869642884) (lf 125355869642884)) (node (lf 14295916739) (lf 828755800259641370) (lf 14295916739) (lf 14295916739)) (lf 3195139) (lf 7822284264148849655836))) (node (node (node (lf 10537246853) (lf 136347495612456) (lf 10537246853) (lf 10537246853)) (node (lf 11215841098488869093392) (lf 1130512368456482842) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15504023779) (lf 122060287705182) (lf 15504023779) (lf 15504023779)) (lf 3408215)) (node (node (lf 100066162565266) (lf 1035927976698888244) (lf 100066162565266) (lf 100066162565266)) (node (lf 14161584323) (lf 138002266783818) (lf 14161584323) (lf 14161584323)) (lf 16712016101) (lf 3489988619)) (node (node (lf 14966579355) (lf 1053942375477067830) (lf 14966579355) (lf 14966579355)) (node (lf 12175256455500754599946) (lf 1071957875780075532) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2007157) (lf 900805692213231644)) (node (node (lf 57727112241189) (lf 9150620998433449492552) (lf 57727112241189) (lf 57727112241189)) (node (lf 47834326425623) (lf 972886381901168672) (lf 47834326425623) (lf 47834326425623)) (lf 3293455) (lf 1026906483659030556)))) (node (node (node (node (lf 1597573) (lf 1116987273641295912) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 8634112179761805312100) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410684874907) (lf 1071975469576732708) (lf 120410684874907) (lf 120410684874907)) (lf 3457321)) (node (node (lf 3288473613) (lf 7822239236948668891180) (lf 3288473613) (lf 3288473613)) (node (lf 1387172460461588500) (lf 1130531060557086752) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 128108474425541) (lf 3359079)) (node (node (lf 85232590831888008332066826) (lf 981894675969933364) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377182403) (lf 1130534361910591562) (lf 125908377182403) (lf 125908377182403)) (lf 7315693613) (lf 100059182432263)) (node (node (lf 3422871587) (lf 126457259802696) (lf 3422871587) (lf 3422871587)) (node (lf 6376005711) (lf 7305649324896429572116) (lf 6376005711) (lf 6376005711)) (lf 16712130743) (lf 819740897712701468))) (node (node (node (lf 1613957) (lf 1035927976698888232) (lf 1613957) (lf 1613957)) (node (lf 103915728511117) (lf 1130491477332590612) (lf 103915728511117) (lf 103915728511117)) (node (lf 1810645) (lf 8781650069469870669862) (lf 1810645) (lf 1810645)) (lf 3244351)) (node (node (lf 10403111059) (lf 7822284272944942678060) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 138001058676774) (lf 16711688377) (lf 16711688377)) (lf 131407277777095) (lf 3252619)) (node (node (lf 10478164982626875818004) (lf 1117018059967332404) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 56630687948871) (lf 972859992279531532) (lf 56630687948871) (lf 56630687948871)) (lf 1949928) (lf 13422362631)) (node (node (lf 24741763391493) (lf 136354072559706) (lf 24741763391493) (lf 24741763391493)) (node (lf 5436416017) (lf 882806692101259286) (lf 5436416017) (lf 5436416017)) (lf 893021) (lf 8633895967397272535068))) (node (node (node (lf 614411) (lf 954873077803057192) (lf 614411) (lf 614411)) (node (lf 909359) (lf 137998776270870) (lf 909359) (lf 909359)) (node (lf 122610177917086) (lf 107764488208452) (lf 122610177917086) (lf 122610177917086)) (lf 3342667)) (node (node (lf 14295474325) (lf 9150566939844758159404) (lf 14295474325) (lf 14295474325)) (node (lf 106115288670369) (lf 134704671309866) (lf 106115288670369) (lf 106115288670369)) (lf 66527500754985) (lf 3539325)) (node (node (lf 2214846491) (lf 8043681236124437119030) (lf 2214846491) (lf 2214846491)) (node (lf 119310502125765) (lf 828753600296828940) (lf 119310502125765) (lf 119310502125765)) (lf 2007219) (lf 15704342539)) (node (node (lf 56628540153895) (lf 8412697187890150195264) (lf 56628540153895) (lf 56628540153895)) (node (lf 1744981) (lf 1044936278955327514) (lf 1744981) (lf 1744981)) (lf 3326211) (lf 8486367050803601473564))) (node (node (node (lf 253963) (lf 1053967664244621352) (lf 253963) (lf 253963)) (node (lf 11879702701) (lf 1130525562596212762) (lf 11879702701) (lf 11879702701)) (node (lf 15772475619) (lf 1071984267011932264) (lf 15772475619) (lf 15772475619)) (lf 3391835)) (node (node (lf 12416458903) (lf 14227767348) (lf 12416458903) (lf 12416458903)) (node (lf 15235342531) (lf 134705074077790) (lf 15235342531) (lf 15235342531)) (lf 1117020816129425608) (lf 1138728)) (node (node (lf 2214846493) (lf 9150566945342316298294) (lf 2214846493) (lf 2214846493)) (node (lf 14698504387) (lf 8191246158425383026700) (lf 14698504387) (lf 14698504387)) (lf 958517) (lf 1026906483658653724)) (node (node (lf 1333122667527872550) (lf 1117009263874195540) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 12618104419007622332438) (lf 828753601907441700) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3211543) (lf 8412697168098940895260)))) (node (node (node (node (lf 1597587) (lf 109955995041832) (lf 1597587) (lf 1597587)) (node (lf 59926672416781) (lf 1130488178260787212) (lf 59926672416781) (lf 59926672416781)) (node (lf 9224362949183415074970) (lf 882806693175001126) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3309867)) (node (node (lf 5436219409) (lf 8486322023603420708908) (lf 5436219409) (lf 5436219409)) (node (lf 11437512780695877238806) (lf 1103490771363348516) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1099005867797004484) (lf 3391851)) (node (node (lf 120407194837147) (lf 981901273039798324) (lf 120407194837147) (lf 120407194837147)) (node (lf 125908377215173) (lf 134705744511056) (lf 125908377215173) (lf 125908377215173)) (lf 61030076833871) (lf 1138740)) (node (node (lf 15235063971) (lf 119860995244116) (lf 15235063971) (lf 15235063971)) (node (lf 7449731147) (lf 972874286467776532) (lf 7449731147) (lf 7449731147)) (lf 1693419988264583272) (lf 954848888547082268))) (node (node (node (lf 11074183301) (lf 14227767336) (lf 11074183301) (lf 11074183301)) (node (lf 846773498580123788) (lf 138003206012948) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6376087639) (lf 1071957877793341482) (lf 6376087639) (lf 6376087639)) (lf 3522881)) (node (node (lf 7748434236364146507923) (lf 7822320301741961707564) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992669) (lf 137999850012710) (lf 12684992669) (lf 12684992669)) (lf 131407143297191) (lf 3449251)) (node (node (lf 86322065875085) (lf 12214517814) (lf 86322065875085) (lf 86322065875085)) (node (lf 127007486189767) (lf 828747003226963980) (lf 127007486189767) (lf 127007486189767)) (lf 1900720) (lf 14228217940)) (node (node (lf 55528894275589) (lf 128658296356966) (lf 55528894275589) (lf 55528894275589)) (node (lf 6107603027) (lf 972886381230080022) (lf 6107603027) (lf 6107603027)) (lf 2007261) (lf 116558702215196))) (node (node (node (lf 1663115) (lf 981901273039798312) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 1130531059885998102) (lf 11745452199) (lf 11745452199)) (node (lf 193520355475488) (lf 108863999836230) (lf 193520355475488) (lf 193520355475488)) (lf 3342673)) (node (node (lf 1237015) (lf 9150638997438796218412) (lf 1237015) (lf 1237015)) (node (lf 106115221553312) (lf 1103512761998884906) (lf 106115221553312) (lf 106115221553312)) (lf 57731139051561) (lf 3441023)) (node (node (lf 253979) (lf 9150485880549023481910) (lf 253979) (lf 253979)) (node (lf 15638012103) (lf 972870987395973132) (lf 15638012103) (lf 15638012103)) (lf 2023603) (lf 954868679756480523)) (node (node (lf 127005875298467) (lf 9150620994035402981440) (lf 127005875298467) (lf 127005875298467)) (node (lf 102762974726246480931749908) (lf 828753601639006240) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3244301) (lf 8633977032190565351452))) (node (node (node (lf 1302673) (lf 11543150636) (lf 1302673) (lf 1302673)) (node (lf 11879686289) (lf 1130494776672829472) (lf 11879686289) (lf 11879686289)) (node (lf 15772442787) (lf 118760544010310) (lf 15772442787) (lf 15772442787)) (lf 3375457)) (node (node (lf 1319061) (lf 15435874356) (lf 1319061) (lf 1319061)) (node (lf 1613893) (lf 138004682702958) (lf 1613893) (lf 1613893)) (lf 13355938164705535475786) (lf 5771689995)) (node (node (lf 10625612834976808796176) (lf 109964048269376) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14832722117) (lf 8781559983183671934988) (lf 14832722117) (lf 14832722117)) (lf 2023543) (lf 774704901304713244)) (node (node (lf 90068884478223274941366282) (lf 8486529211176512684116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564368585) (lf 972874287541518372) (lf 14564368585) (lf 14564368585)) (lf 3195163) (lf 8634103132980131954716))))) (node (node (node (node (node (lf 286739) (lf 900814488306286632) (lf 286739) (lf 286739)) (node (lf 783720904639398026) (lf 1035953265466703958) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 52233044189259) (lf 999900283352629284) (lf 52233044189259) (lf 52233044189259)) (lf 3178785)) (node (node (lf 1695883) (lf 981879282806980652) (lf 1695883) (lf 1695883)) (node (lf 3557187619) (lf 1130512368859136032) (lf 3557187619) (lf 3557187619)) (node (lf 57731139018789) (lf 1044953874362597450) (lf 57731139018789) (lf 57731139018789)) (lf 3539297)) (node (node (lf 1515681) (lf 105558888153140) (lf 1515681) (lf 1515681)) (node (lf 11953868501719538221060) (lf 1103509465343000646) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 129207851638955) (lf 819749693805658123)) (node (node (lf 12953329821) (lf 126456722931776) (lf 12953329821) (lf 12953329821)) (node (lf 13557596300) (lf 8781650055176219508748) (lf 13557596300) (lf 13557596300)) (lf 974951) (lf 7822194192156302082076))) (node (node (node (lf 2483134469) (lf 126450682724392) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 134702523580428) (lf 97318390292645) (lf 97318390292645)) (node (lf 6241869853) (lf 999900283486847014) (lf 6241869853) (lf 6241869853)) (lf 3375413)) (node (node (lf 1450129) (lf 11543429164) (lf 1450129) (lf 1450129)) (node (lf 1107986675685277846) (lf 1103503965503078436) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 61029942616135) (lf 3342701)) (node (node (lf 981870491076804746) (lf 125351037157428) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125908377182341) (lf 134706148081774) (lf 125908377182341) (lf 125908377182341)) (lf 16040943823) (lf 126453166161972)) (node (node (lf 15235113123) (lf 14630469718) (lf 15235113123) (lf 15235113123)) (node (lf 14966972619) (lf 118757188567060) (lf 14966972619) (lf 14966972619)) (lf 136904835801273) (lf 7084369465202851627036))) (node (node (node (lf 581639) (lf 15704342568) (lf 581639) (lf 581639)) (node (lf 401455) (lf 1130493676490096662) (lf 401455) (lf 401455)) (node (lf 778271) (lf 1044936280431722544) (lf 778271) (lf 778271)) (lf 3211591)) (node (node (lf 46732801187861) (lf 8486457131592242069548) (lf 46732801187861) (lf 46732801187861)) (node (lf 532511) (lf 1130534359494672422) (lf 532511) (lf 532511)) (lf 9076870068535266164902) (lf 3219847)) (node (node (lf 6936696433977169445004) (lf 136351656640566) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 126457663250626) (lf 8781343810401557757964) (lf 126457663250626) (lf 126457663250626)) (lf 811059) (lf 14630871130)) (node (node (lf 125355869642914) (lf 954868679890862144) (lf 125355869642914) (lf 125355869642914)) (node (lf 6107586627) (lf 828750302701420570) (lf 6107586627) (lf 6107586627)) (lf 210014640652382) (lf 128653330300956))) (node (node (node (lf 10537279629) (lf 119852807929896) (lf 10537279629) (lf 10537279629)) (node (lf 35737416605737) (lf 1130496975293464602) (lf 35737416605737) (lf 35737416605737)) (node (lf 6778806339) (lf 1044946176573243466) (lf 6778806339) (lf 6778806339)) (lf 3490133)) (node (node (lf 10671546515) (lf 100061329932340) (lf 10671546515) (lf 10671546515)) (node (lf 5033746499) (lf 1130525564072607792) (lf 5033746499) (lf 5033746499)) (lf 16712016103) (lf 10469212171)) (node (node (lf 10805829783) (lf 8634031089679745056822) (lf 10805829783) (lf 10805829783)) (node (lf 1663051) (lf 101164465651724) (lf 1663051) (lf 1663051)) (lf 1859763) (lf 85765396955164)) (node (node (lf 126456052433063) (lf 8486529204579442917448) (lf 126456052433063) (lf 126456052433063)) (node (lf 9002984002601856041108) (lf 118759605141536) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3211535) (lf 8634031075386093895708)))) (node (node (node (node (lf 1138821) (lf 1026915279751708712) (lf 1138821) (lf 1138821)) (node (lf 1053937981793255562) (lf 9150612001129799385178) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12765570287955624935450) (lf 8560181053094384680996) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3227943)) (node (node (lf 927837191354318986) (lf 100067101294636) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1387172460461703204) (lf 138003206111264) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 107598678058756990325784612) (lf 8781695136252470034526) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3457381)) (node (node (lf 972878685320429716) (lf 1053947873035026484) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 125907571876035) (lf 138003206455370) (lf 125907571876035) (lf 125907571876035)) (lf 1126029114627145898) (lf 954857684640038919)) (node (node (lf 2617548835) (lf 13422477384) (lf 2617548835) (lf 2617548835)) (node (lf 1695823) (lf 828750302298767380) (lf 1695823) (lf 1695823)) (lf 7986798647) (lf 8486276978811053899804))) (node (node (node (lf 1155205) (lf 954863182198259752) (lf 1155205) (lf 1155205)) (node (lf 95119232770189) (lf 1130525561656688652) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832853205) (lf 8191246172719034187814) (lf 14832853205) (lf 14832853205)) (lf 3506485)) (node (node (lf 1812111379) (lf 128654404042796) (lf 1812111379) (lf 1812111379)) (node (lf 12953526455) (lf 1130500274633703462) (lf 12953526455) (lf 12953526455)) (lf 108203214782563847118798918) (lf 3359091)) (node (node (lf 18143888236557) (lf 1035947767908483124) (lf 18143888236557) (lf 18143888236557)) (node (lf 47834058006599) (lf 828743704692031500) (lf 47834058006599) (lf 47834058006599)) (lf 131407411994831) (lf 12885426183)) (node (node (lf 55528088969251) (lf 16643981398) (lf 55528088969251) (lf 55528088969251)) (node (lf 16040845519) (lf 7305649325995941199894) (lf 16040845519) (lf 16040845519)) (lf 1121530463204868280) (lf 8043600157037493141532))) (node (node (node (lf 106507) (lf 1026926274868150312) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 138001058545686) (lf 7449468971) (lf 7449468971)) (node (lf 14967062686) (lf 999917876343980080) (lf 14967062686) (lf 14967062686)) (lf 3162443)) (node (node (lf 14295408787) (lf 1026915279752052780) (lf 14295408787) (lf 14295408787)) (node (lf 1581121) (lf 1130512369530224682) (lf 1581121) (lf 1581121)) (lf 57731273498697) (lf 3441021)) (node (node (lf 8117414155484147122316) (lf 8412580088802280210486) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729796874311) (lf 828752500785184780) (lf 57729796874311) (lf 57729796874311)) (lf 2056437) (lf 15435874315)) (node (node (lf 1368103) (lf 8634031095177303195712) (lf 1368103) (lf 1368103)) (node (lf 14295916691) (lf 765696604417376282) (lf 14295916691) (lf 14295916691)) (lf 3227907) (lf 864776896133988380))) (node (node (node (lf 11610988677) (lf 1053962166686400552) (lf 11610988677) (lf 11610988677)) (node (lf 11215908654132681342992) (lf 1130514567479771162) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15772459235) (lf 127557845844072) (lf 15772459235) (lf 15772459235)) (lf 3424599)) (node (node (lf 1237141) (lf 1116992771199516724) (lf 1237141) (lf 1237141)) (node (lf 15235326147) (lf 16443179088) (lf 15235326147) (lf 15235326147)) (lf 15638241481) (lf 9328558120)) (node (node (lf 14966579351) (lf 1116992771199778870) (lf 14966579351) (lf 14966579351)) (node (lf 12175328513094792527882) (lf 972885281047347212) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 991349) (lf 954848888546983964)) (node (node (lf 57727649128487) (lf 981901273039814740) (lf 57727649128487) (lf 57727649128487)) (node (lf 52232641372183) (lf 8560181050895361425440) (lf 52232641372183) (lf 52232641372183)) (lf 3326223) (lf 1035913683047989276)))) (node (node (node (node (lf 1335435) (lf 100059182432296) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 9150621013826612281444) (lf 24741897609229) (lf 24741897609229)) (node (lf 9224371956933029675210) (lf 828755801064947750) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195179)) (node (node (lf 5435957261) (lf 819749695953223724) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 1130534359092019232) (lf 1499191) (lf 1499191)) (lf 128108474425509) (lf 3408231)) (node (node (lf 10404368998033204142090) (lf 1026930672914726964) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 14295834821) (lf 16443441232) (lf 14295834821) (lf 14295834821)) (lf 1639370194860933164) (lf 100059182432267)) (node (node (lf 11208532131) (lf 128656283091016) (lf 11208532131) (lf 11208532131)) (node (lf 7449747535) (lf 972867689397911572) (lf 7449747535) (lf 7449747535)) (lf 16577781943) (lf 10469408796))) (node (node (node (lf 10000375941) (lf 1053942375476805672) (lf 10000375941) (lf 10000375941)) (node (lf 103915460010125) (lf 134702523645972) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832803997) (lf 972874287944171562) (lf 14832803997) (lf 14832803997)) (lf 3277119)) (node (node (lf 14161207443) (lf 864785692227010604) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 1103490771497566246) (lf 136352328261814) (lf 136352328261814)) (lf 131407277777063) (lf 3375481)) (node (node (lf 10478164982626875817996) (lf 105565330604086) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 98530627489893313900199942) (lf 8781325796003048243212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15973810352) (lf 13422362635)) (node (node (lf 55528357437477) (lf 126459138850916) (lf 55528357437477) (lf 55528357437477)) (node (lf 1513254010252492816) (lf 101165136740374) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 208914994790492) (lf 9150404801462079504412))) (node (node (node (lf 1155211) (lf 1026930672914726952) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 134704671146006) (lf 11879702699) (lf 11879702699)) (node (lf 6376005665) (lf 118760410644548) (lf 6376005665) (lf 6376005665)) (lf 3178833)) (node (node (lf 14295408773) (lf 8486529189186280128556) (lf 14295408773) (lf 14295408773)) (node (lf 106115490054320) (lf 138003206193194) (lf 106115490054320) (lf 106115490054320)) (lf 57731273269289) (lf 3359103)) (node (node (lf 2214846487) (lf 8412616117599299239990) (lf 2214846487) (lf 2214846487)) (node (lf 128106595147973) (lf 7453232280287582666764) (lf 128106595147973) (lf 128106595147973)) (lf 2056439) (lf 15704612970)) (node (node (lf 88858040197222780681601030) (lf 9150566950839874437184) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 46734814781461) (lf 828752502127362080) (lf 46734814781461) (lf 46734814781461)) (lf 3514795) (lf 8633941003393546321948))) (node (node (node (lf 385035) (lf 1117018059967332392) (lf 385035) (lf 385035)) (node (lf 12953460911) (lf 1130531060154433562) (lf 12953460911) (lf 12953460911)) (node (lf 15504007363) (lf 972886384317087812) (lf 15504007363) (lf 15504007363)) (lf 3440987)) (node (node (lf 1515671) (lf 704564) (lf 1515671) (lf 1515671)) (node (lf 14161633475) (lf 138003608961118) (lf 14161633475) (lf 14161633475)) (lf 1925227) (lf 109960491499560)) (node (node (lf 2214830097) (lf 8486529194683838267446) (lf 2214830097) (lf 2214830097)) (node (lf 15772246211) (lf 8781541968785162420236) (lf 15772246211) (lf 15772246211)) (lf 2040053) (lf 1035913683047612444)) (node (node (lf 1333122667527872548) (lf 8412697198885266473044) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 12618104422856248573974) (lf 972868789983297572) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3227927) (lf 8486484144393913319452)))) (node (node (node (node (lf 1597603) (lf 116553870114856) (lf 1597603) (lf 1597603)) (node (lf 11068262641749675245580) (lf 1130491476795719692) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 9224371956382669815962) (lf 891813892429758502) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3391789)) (node (node (lf 1187981) (lf 8633895976193365557292) (lf 1187981) (lf 1187981)) (node (lf 101717107859607) (lf 1130514568150859812) (lf 101717107859607) (lf 101717107859607)) (lf 1099005867797004452) (lf 3441003)) (node (node (lf 120407060603027) (lf 1026937269984591924) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907571875973) (lf 138004682096720) (lf 125907571875973) (lf 125907571875973)) (lf 7449927759) (lf 116553870114827)) (node (node (lf 11476983971) (lf 125358553464916) (lf 11476983971) (lf 11476983971)) (node (lf 6375989319) (lf 101165002522644) (lf 6375989319) (lf 6375989319)) (lf 1693419988264583272) (lf 981870486713958428))) (node (node (node (lf 13221666949) (lf 704552) (lf 13221666949) (lf 13221666949)) (node (lf 846771849111306380) (lf 1130525562193559572) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 778331) (lf 8560199070791429079082) (lf 778331) (lf 778331)) (lf 3547567)) (node (node (lf 1220629) (lf 8486403088396713525292) (lf 1220629) (lf 1220629)) (node (lf 4362526767) (lf 134704671277094) (lf 4362526767) (lf 4362526767)) (lf 9076870068535266394310) (lf 3473785)) (node (node (lf 103914386186381) (lf 119858981978166) (lf 103914386186381) (lf 103914386186381)) (node (lf 113263121064130) (lf 7453178237092054122508) (lf 113263121064130) (lf 113263121064130)) (lf 974947) (lf 704519)) (node (node (lf 88255274378863047984037892) (lf 136354877866086) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5704933443) (lf 8560181045397803286550) (lf 5704933443) (lf 5704933443)) (lf 2007229) (lf 10469687324))) (node (node (node (lf 1155085) (lf 1026937269984591912) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 1130534358420930582) (lf 16040452267) (lf 16040452267)) (node (lf 193520221159456) (lf 118760544862278) (lf 193520221159456) (lf 193520221159456)) (lf 3375445)) (node (node (lf 10256632915856606773254) (lf 12214255668) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 869298094524989600) (lf 1130534359763107882) (lf 869298094524989600) (lf 869298094524989600)) (lf 66527500509225) (lf 3473791)) (node (node (lf 253975) (lf 954863182332723254) (lf 253975) (lf 253975)) (node (lf 14564270277) (lf 8191120057635816423436) (lf 14564270277) (lf 14564270277)) (lf 2056419) (lf 1026926274868150279)) (node (node (lf 127005875364007) (lf 9150639008433912496192) (lf 127005875364007) (lf 127005875364007)) (node (lf 12544308438262509764628) (lf 972868789714862112) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3260685) (lf 954848888681562140))) (node (node (node (lf 1433745) (lf 864785690750517292) (lf 1433745) (lf 1433745)) (node (lf 12953460881) (lf 1130496975696117792) (lf 12953460881) (lf 12953460881)) (node (lf 1876069) (lf 999917877820375110) (lf 1876069) (lf 1876069)) (lf 3408225)) (node (node (lf 12416458901) (lf 15704342580) (lf 12416458901) (lf 12416458901)) (node (lf 55530236715075) (lf 1130514570432561222) (lf 55530236715075) (lf 55530236715075)) (lf 13355938164705535475754) (lf 119852807553035)) (node (node (lf 10805829789) (lf 116561118134336) (lf 10805829789) (lf 10805829789)) (node (lf 13624713357) (lf 118756651696140) (lf 13624713357) (lf 13624713357)) (lf 991351) (lf 6715389547731715719196)) (node (node (lf 10994736874783047434250) (lf 8634103163766457532500) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16711885013) (lf 882806693040783396) (lf 16711885013) (lf 16711885013)) (lf 3277083) (lf 94561490010152))))))
set_option maxRecDepth 524288 in
private def p23156 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x179c529839d00f118d635a8635059936e66dc893e8d631b34358854a9b7729d40b48a609b73112449e4db7858624f26d1c2c31b4536d62d989829b6711244c04db19586115c55e4daf95ce115c5714af195ee115c5784dad84f60b6a6d5c4a50a6136a622b8ad29b4f022c04485b107320e745828b2b1b4b12f42984da184aa2b7a138c2d104e12a566d08a949b4716cc49f4da18a662a5a6cfc39b00f136766ae89889a37003403c8d1b0b99366e12d85309b0f06646c346458d6a19126ccc1c70396365e0cc823c9b2b015c2d8822b041534de69b80789b2706640e24d918d8e363e2f380789b1b096c29a4d4d8b66353406f80590156049a68fc05b1a3d362e31d82d29b13028c1404d878b62016c113820c9b0b09ec11e4d8388460f0c21e840c9b0302a40b28cff0036073402c85630aae0ab412c81e31af6023a6bfc071047d35f602981fa9ad715bc6b54d7b8a5614d2092c0590b7616e42d98259050201f405181251af333fc05981509aef099c1694d5f80b216ec2dc85b3002200f401c8127025205940a84d1f8b6235da519c65d0c72178a0feca7303fa28cc0828a6a94370ba419f47d7814608cc14041fd94d607f430dc10b14e507f653081590fae29a42dd85b9017e052c53585a1055e35e450d8d3f14c6028c02b82970c360a7c12c8a431a3e0a040218d4d14ce348c10885f9049a064435481fc8c3729ac07b8d5e83fb186c0fe4d798b621f1a3ebc5bb0b7202fc0a58a610b4229ac15785b11af20b443eb4d7994c216e405f85a114d60abc2a785b10ac235ec1f281791af2243a6bdc10d14d535e606389ce9a7f015c05182331a7d18ee35d863a9aef067c12e820e9aeb16cc2254d7384b207822cfc59f1ae316dc35c86cd0d95185635686149acf00440178151024d03f62dd80fd1ac3040416c45a18b6225142c587571aba35846b382b511fe27042ba85b30b6226cc4d685a10786112435c86751935359e2dd85b314d6359c16c45d78bae199a6b7c2591a0935b6661845c9ad715fc2cf4d6980b216cc09481250b7616e400d80110166071411981508ceb1b3433a4d6782ca061c09246bb8d7a1aea2f6c5ed00f1359615782d89ac719c434286e08cc31b343304d5d8b6235726b0c5b11311357e53285630aae16c452182ad053625126aec2c31289356e02c85b1041a082c00d808919fd35666a68a42839b05ac0e64d5780b216cc059813d024d050e05081429aab299c27d8a6e9aa70ebc2284a35813e34d250dca351aa6286c0968a1c9aa704cc0978a32946b28d45308131143d34a62d88d290a613546544815714a5353e0a98a7f02aa055c53381cd1495353606f80b1015a28ca6a5c0991515352603c8d1b0c2d351e0c984ad03b5351604c810714f9039602180790c4a03926a1cabb095a2bfa2edc6c70bb53436686826c8d93152c2db86c90d5d35065808d3b163534562a58d150d1134fe01c80729a7b1b1c30b4d3b875634b269cc155025e01e40318d378bca1b142ec4d3580ae00bc0394d3381de052a1d0c39d07422bfa698c5e900f134be35a8648957301140238ab886770b9c1f7833a9a5b16cc22a41cd80b20732695ccbd160934a61c7826e9a4f189403c45d18ba201e2692c6b50bed18962fb86b50bd117462e885ea84df01e42f6826f0ba7174c3124d2380a2014c5334d2180720712683c51b1115050e02b81431a0d17ce36285f28bff1aa42ff4d1f8b62067c10745d18ba217e406f413b8276346268ec6c70bf9346e36385e69a1705f403c8d0b0c0d34662d98d0980b20492518cd09025e015c5184d1780fa0a02308c5f90d52184268ac6d90d5d184e2e986129a271b6c34ec6cd0d39343e30980790ba617b20e6c5b31a1d071e0e380130399344602c8d0f816a04a2135c26b1a1b01e43118d0b8d8a1792684c12b025a04bc5208a311a0f00dc0394d05832e0782681cc990b393406174834299ff16cc67ec059025133ee1d5845499f3132c29a41a38af60c5c21a83e2834306840d1856a8baf175c3604cf7857615ec2e14cf585fa0e32679c6b90c531b3431445cb8b96195c1db4cf18b1a0cc41f84cef8aee0acc2d64ced8b2a15dc15885ac99b315dc66c419d833a0082319c6d90c6533ae21b85c299d302342294ce788023352672c4f30a69338e21985c299c31984366867e99730a44315c5b7197218aa66fc56f0b41337621885c28cc71af433146738db219ca66dc6730db21ada66cc4e70b51335e054828099ab15dc27985a899a70fc432f866b8db219aa668c6bd0c55333e13f8277011d333629985a89953157c2a88ca899970aec2e14cc984ba0822320c43506420e12183c307001a190436285c8998f10c41bc8384998b116c661c6bb0d7a1a02660c579093932fe2b983bb07b132f602e83a505e20dea65dc08700411a362db868d19731af4367419d833606742b54cb7874a0cfa65ac5a90b260d1a659c5350a7a096c1d7808e8b5f15dc2d74cb1814e012a227c3610095112e227808b089532be21c8cad857a170a655c5610aa632a615d8ca78872170a652c40b0b6e19cc364c6d90d91328e12f820a9943067c1034c9f8ade167c2468c9d8d721a2e366868a9937108c2064c998d6e1b5e36c86d6992f15bc2c285a0992b0f341e7802083d3067c12e81e89927108c21e8c918786102a2cec56f0b39) (q (ReplayFast.packedGroup 6 0x59e0b78ddc81cb04640458dfd1b86155c2af84c907422ae402881530ac6059c15683b102d237a402f8d9501ca26f45808aff144126f62d88e09137903962ab855f09920e8402885b9158e297c58f8b0b152e0a6c058809b128603942558331165a24e422ac36107090ec60b38119011637f42dc8a5b1c1a374a0b3c119011637f46e183a1157201442dd85630aae059c0b78a411ba6361c07b82a505b2368c2048aa916362a446ca8a2f012e009c69c436b86ba012a08cc1191b2a37a2195cd3700c9046608c832b02ba07f2195c15d1b6a34ec71941199a4604641b581fd150e2b3c2d9832b162a171467d8b1086570cac2b18557055a16cc2d88b23076211544d98e2509f60a6c563445586562c8c2d984551a550ec62b18557055a0cac1d583b11a5637046d185c505aa2bf2695c4091bb60a6c5614b238b6616c449f8945081213ec7018b2a959f155c1b5855f0992158c08c82ad159e2aec5298b151a862b7e14d8942959f2a1c1b581fd0ac6155c08c82ad1c3e348c52d8acf1a591ee63d282c30f712b3e56f8acf0aae157c26485b116022b1c27d8d5d156a0b544c44b018b620a6c5288a5f1c4a37b256fc3a115722b3c56f8ac715ff2af46c88a7c95bf2ae40c9829b14a2291452a8a5f1c4a12b404d8dbc959f02042ab855f099216e42d88945128613ec5638b0b09560e241c28b2d005e113a52dc5630aae0ab452d84091c7a2caa543c36b0ac6155c08c82ad0b662ab45258adf053626f467d8dcc94eb0e141ac804a937b157c2ab8acf0992388c4a1436b8ac6155c08c82ad04b60dac05389bd075a38824deca6514860a6c7198a6d160229d21b5c119137a0eb412d85b9014e0daa4dec5630aae0ab470f8d231c6637f44de8a5b1bb62a1c55d8aff16220a6c580c3ef12792a1e2048109164526f61c78ab914b6376c4de80b115762bfc5888e3b1b95296e2d9893f1c222b0c14d8a5a937b0e3c2048ddb15862a4470e80b10536026c2e8436b9bf2023a08cc0f31b4a04640fe89bd150e387c69d832b03fa348c5808d2b1a760cac2d985b1073a13ec3a989b308120dac54886c70bce01e404d8d40960334ec5184a8781e616cc5438b150b8a38aa543c5b308aa290651884fb0b8a37c2518cb2b1c1e2c7a0fecd5503f926f607989bd01ee2bb24dec1191a4636941d88d3b0876387c4de8def1a8126f62ab855f09922ae41c785b1146213ec1b589bd0d8e179c03c809b14fa12b45434a31871e02045638a970326026c03c85e70d8e17f430b81fb042228c408980af01de29021d8c3b10656378c1c78e1f16022b0c5958a91163601146c8c09b1b220daa580c4091c1e2c0271ec4fb1be10466079825b1c3e38f45388a61014e026c08c8e219c42023a71ece3d1bfa34ec71f80f715ed38fe70884091bd737ac5864e3d9c3e0ebc08c8e3b1c6e2a4404d8e1c9c772c3404d8a889c6f10247084da581f22b5a08cc3af1a4638d471b81191b4938e62048af682330e3c1d68ab900f2179c36386170bfa0ebc040825b050208440fd80070326046455d8409158538de2dd80f705b138d65698e1915b138ce1d78dfc9c630ebc22b8a749c5f0e445384e2d875e3802715c455162137661ce8dd89c530b440be4e259c4a297a713c24d048e2b22695c5c51a55389627d8a4a9c472b7c2568aac9c4316e470d4da594ea36945304e1f849a09445564df980ae0e226e5c29b1b9536d60af816314b6073453a4da39b4636d2695c5b30b6234aa6fac38f1bce37d46fc4e07997a1322700c5b11c012c067038b011c3e17146e04e1f963e2c061d68b009c3b0ebc58d4dc18b6616c45828ad9165632f46e08b109c1f10ec2e28e0e9c37015c02e83889c2316cc7084e1988ae29fa70bc2e706d938561268a7e9c270e3c1c98d2d1c25194636386509c2716cc2d88395072234aa708c441134d28865568d951441383e5958457152d38366ca83888c4b01e431280e09c1716cc2d8837b80ba0dea704c4fb1289381e1d58b009c0b09640474def961a2c7c27d8dee9bfb157c2ab85b11bf90dae2fe86170ca20daa6f7c32b0abe155c2d88def157938061308e00801709840054e0388aa0eac1d78b0a86d70574028836a9c0314c46ffc4b70a7937f612d85310a6613126fccdf915fe37ee1c88b009bf30e641c98b0c9bef091c1288aae9beb16c412f8531096a14f26f9c5b31aa537c65618b2b0abe155c2d88b051bdf13246f6c4ad1379365612b8d9481eb0ab407a82a48b9701e42e585e49bd7115c5444a29945208f46e3c2151b8d37a62dc83889bcf016c2d8825f041e007c2d983a906f537960058b009bc7377458a4de194a202c408c4ddf8232001c0fd45ef8bde01e26eec5c51621376e52d840914a537661c88b1e86d700241b54dd780162c141ca8b009bab2c1454384571601374e6e68ade9ba313840e54dcf83ce0a0414b82cf059935566aa8a789b4309346d042e1876e16cc2d8865b0cba1ad431c86490bde0ce403c82e105ce09341bd8ad09b4b115c538436b89f60dba005c5b11b4900261268009001604641b581fe9b9b171456c4dcb87de03921d0c3a116160e6458a4dc98bca01e26e3c2d111413716534853314ed36c66d88a7c9b8709541288ac69a5734ac5884dc189f626ca6dfcd0f03b136f652f85b30abe155c2d881ff137a185c26486c7197a) (ReplayFast.packedGroup 6 0x2453781fd001629b41cc814303de347c6918a6102b2002c536804714ce0934534809900f217a435a85f705a216ec16d82610ac6155c0f8819703f6078415380f914e507c6534800b14da011c1308d1f14ce348c2dd8a630472084c4028d2903e212dc53b41fb801629b40238261032e078408080f7052e35620a1c00914de039468f81fd001629b4173839904c2299c1268d230a6629c453b834f028607bc5304143808e16c40ac809b00f217a435a86490672129471885308013050c0fd800901ca158c2ab833d020e03cc153840904d62bf2204c2610ac6155c1538dff03cd0cf60048a3103f700242b185570bfa050c0798107054e2bf40fd826b84d62bb20fdc009020e2bb407280091a3e050c2b185570b76179c204823f005e03cc0548107054e35cc0c6825903ce012c02b81831c0a0e3c19e81fa881302a412c85630aae0a0430082d5002610246b945e7820e179a300c2d5015209642b1855701e60a9c0c18d7303ce005c5208d7b1c0917f60048a4301ca14cc0058009015209642b18557022e050c6f4805701e6041c1538d7303ce06340fd8da31af6023c0b48e3883f70024083824d02ba039468f8d230b66061c2258d35042207ec30e867b0c02194c71c8e171bc1179e2b185571ade102607982a6828703940048d1f020e2b32004c5bb00120b6c0728d1f0b62050c5708a8914520b44017809f131228fc7168b150a36261c520853684df065c0e541ff81d202f20a1c0090a72039400485bb05b6347c2dc8e0101020ebc0a1802f0a7a059e22a804a801335d4004411982322a2c04b8a1e8233026c0498a2a822f0e646fd4009801237ac588400982ba039412c8d1f1a4600240538d1f022e14d401981971482078a08bc11902ce2a4404d8391022d04660b38b1a822f36842d8826f02ce2cac56c84fb03221d4c6a481fe8013039468f8d23001618dc004853304b2029c14082111a3e046408b815d0c3601e42f285e70d8a1b1c32b85fd0c2e287458d8ad30812377a50ece3716522c141a783b68013347c08c86370016045c30d80088233093408c8e148c6f09641c783991bad186e30d8e371635186e04d8e371521045e0238dd480170eb400540098b760b6408b80a702ba347c691854f0b66157c03c85e70d8e185c299827b093e002458d8ad3154610240c889b1108206dc0fd40098abe153c24f80790bd61aa431b85e90d6a19242f386c70c2e17f468f85b304de0024204861b1081002612c8d1f15b22ca40048dcf094a12f4582834f0671186e2d984091c3206440fd81b7136109be554845714f5045e1578d6e81cb039408b81ef8c3629aa072c11714de03946fb8a690b760b6c530853914ca38bc02a809902b2011403c85eb0d5218dc2f286c50c460b442d8827104de08440f78a67059b016c65141ef83de29dc10a82cd143a075404f8a75130d0ec612f8530874300cc025426b8b620e820ebc4fb1655045e072853903ae045c1358a42822f16ec07285b1022e016c12f820b041e066412081d701422882135c5bb01ca16c408b805b04be082c10781990482075c050808f075e041c71c83b083af045c12f85b100b6083c0cc820b042203946fb815d00a2075c55d8ae1153e2a2402281eb05a202646fa826a83af03942d8811700b6097c10781d700fa288604585310026296a0ebc5bb0b62016c12f820b041e0664120818d03ae0ebc04f808e83af297c04f808f075a2ae46d8805102ba37dc51085e90d6a183c2dd82db0ac6155c54082ad1b4610246958aa903d6075a540c05102ba37dc51085e50d8a188c540840901ee0ec2540ca91155202640f5827094bf36bc54041178b62045c04580890a6201f40728a5f1bd129d60178a4094bf00bc52dc53d148313a4025411781ca045c5208a43820e2bb2520cae10b7616cc16d8a8905a2354c51fc5b3130636cc5884a2995a22b842dd8a28946316ec08382d6945f17ac03c4a2581ee0ab20a1c5bb0b7208f40a68143144a28c42048a911b8e28ba518c5b3130622a41688215143d28962d98a81144a2b9c09784090f81050e2d98ac9144629fc56c812f05a210243e84117822e050c0838ab48287045c0728aaf0b7616cc16d8a7d05a2260c2048d531585045e07281171be601146fb815d1bd229040c98a3116360e44052805115ce027403c85e70d8e17f430b81fb042234d40a1812b147e02bc0894a4195b228c62048107076316ec2b18557054a0b5c6d1411781ca37dc2d98de91aa6027c022815d00a238d40c98a210bce1b1c2fe861703f6084469a83b10256045c08980b11bb528864de8ae315162c6c04c8d9e937b0e4403c809d01362a021d8c09f0b7616e46998d34823336a456c40e58b620464041808902a603945378a6500aa011412883b103fa29e46c38d9504160e745318a1d0422009c19580930b8a36ea1d8ca6504a20114537805502a6022c044808304c616c42988dc514e212941c883b11b0e36541078a63143a06340f689bc876329bc53883910112022c2d88531094a37f402a8a6502a6288404b83b114392886533819304a2011403c85e914d61ad430780f703b60a6c52149bd812e36fa1d8c02f00fa16e453a43a189f636720b3c5c5146103960728119011616e41c28359143503962ab8119011637f42af84c90ac6039455d8b151a86059c1568adf14a5))) (q (ReplayFast.packedGroup 6 0xdba19bc047066d076e02281da83b301140ec40e180860382071c04301c5037e02180de86db01541b64063809e018a149c57505250a462ba8290852b15d414a43df8ae60f7a1eec57307b90f6e2b983da851f15d414743d98ae60f62249c5710925122e2b8848a891b15c424645f78d7a19ba2f8c6bd0c99115636684548bd71b3430f45e98d9a180a1f4c6b507d1179e35a85f08bcb1b146e443e58d8a0f922eac6c50c9d173e31f863c8b9b18fc31845c98c7e18822dbc63f0c0916b634286828b571a1433c45a98d0a19c22d0c6850ccd153e35686a08a971ab434c45178d5a1a3a20cc6d90831143e36c869a8a1b1b6434a44098c721022285c6390cb9142633d86aa89471aa430543eb8d8e0faa1f3c6c707cd12863638642893f1b542db449d8da616da22ac6cb0b6d107e36885b6883b1b3c2db441b8d66152a20cc6af0a95105e351851688131a9c28b43eb8d4a145a006c5d500190fa62e7800c87cf173400643e58b920032092c15502490f8e02d8cc8873715e424f43698b62142a107c05b041d081e02d82068413016c104420b80b6082a1b0c05b1941083602d820c86b315dc2d4433d8af60f9219dc5b308310cae2d8850e85f716cc20d42e18b661072168c5b3082d01ce02b807284db15e4251426b8af212820fec57b07d507ee2bd83e683df15ec1f141d78af60fa20e6c5b10a19064e2d8850882cf15dc2d541498aee16b2091c0590245048602c8120824f016409341478b66107a0a1c59319b104ee1788cb6825300cc658412580a202bc0968112823311ec0104117829217040a340fd83d609b2072c5c105ad01e622088cc801318e432a40078d8a17ea000c009000e00240fe8001039a16e403c807d009637a46ab8143021d01e600481fd0002073402c85bb0b7216cc68c812901660544087809f032500060838117000203f468f8e270012040408680e5023202240b68125151e057c572809905a201e2092c39b1b4d01e6021805500b216cc03c81270256342a03cc043003602ac0f0829700f2037a08cc0090b7601642dc8d1902a2027c0928119151d01e62fc86a90bd601e2092c38f011e09846ec41198012346409580011a3e389c072815f0086015408c809905a2342a08cc00115c90396072800881fb03f408bc10d161d03f60048001039a158c2ab82ad0b760b6c6d181110b420da4080810d039a07bc6fb80e502be01e42f486b50bee045c09580fd015a28f208bc15f039a07bc6a6829b158101e602a89bd00f2352c57140fd82be17942f486c50d6a181c2fb80df05362abc53e8d451c5103960e68a58801702b406f40018002096400480590b66002c0b280a90252006c0088d7303c629046c0400b800200240e685630aae002c1538d73003633fc0b68af11509002e004800101ca35cc00d8cff02da04442d0801300fa04340a9808b04b2079c2528b0f1a3e045c02a81cd00960d2468f8059001618dc52c804301fa2a445828b1b01360b8207ec0fd151d03960008d1f0012073414b810101ca35445688a531472093402180ad01be17e435485eb039a294c0218d1f15a2014c6a88e3b161a01e41ca8e1302da2c42072c0a7001207f402585b901ca07ea08bc5350996045c07e8a7f09f62a5208bc1d715b103f622b8b1881cb0024000810d055e040414b81110b66112c6da80e50002043468f824d15ad03962d981cd0016112c08b805504b2049407280fd0116296403880430016045c02a8d4d0bf21aa42f5864b00f2046404d8a8e8233010c2d88531094a002c08b8de506762c6a07ec0711a3103960e685bb0b72054408c8a590086349c6a6400180120004003c165027637a2000c009039a158c2ab82ad03fa001c6e180a70222168402c85bb0b7216cc2d8804b069203946ad8d9504ae083c108801b024e054407e810100022bb2072c009039a158c2ab82ad000e370c07281670abe158c0d48535014e07f402581cd00b2157c2b0836b06c60d8408782fb016600820fec03103f9059e05385b90066059c29a41fd80b216ec2dc85b31acd039608080e5014e00bc02585b903f7115429a40e58b7616e40a88d1902da054c08885a1039a01642dd85b90b6604640a881270156378c0f780551c4a376403c85e90d6a17dc06f829b155a13ec56340078b723834003400180aa0002003c25b001207342b18557055a029c2dd85b91c3e039400382d9050208fc6ab802f021e064e025814386be0e12003c54f0aae04340038ccd056d001e0868b0f059e157c2b181a9014e096c0038053039a07bc08885b91bd200bc02583490a660e141ac830b1bfa38cc08b8cbb1b6a02ac0c9814303f60a6c53e809b157907ee0f780df0c6a17da0c9c05303de292452a8a45148e29745288193013607b42558dbe83e306e464f40e5801207342b18557055a029c12d8e1f000e014c08885a10b7600cc658834901ca0b6414087d704222bb4000c1191b4607bc1b48a4f02be01e40a185e500021b141958657076e28aa072c0331962155c08680e519aa0ada0f7c043008a29220a1c0790bca17a436286b50cae17dc1db80df05362af2072c0331962153c2af8d69011614cc6fe835904f612740e34007839a2b445568a7f1a9e292c5698055008a0a6c1c8809b00f217a435a85f70c1e037c02285b10156001c67f81db011636aa004c0e51a3e) (q (ReplayFast.packedGroup 6 0x82681c57f1a06171a6aac2e506d9354625a865287c7067c1f140bb8176105467e4d4f874e353620984509a9711ec1bb81928efb352c6a6877d03721e326a6c1b3036e1e826a5c7650eea06ec3b34d4984b2078a01dc03b00e5337666e859c9a8f10e40a84061826601826a2c43503ad350e21283bd07b132662e38c9919bd350611482809a77104c0914d39838a09aa5a1c133025a2d0a69bc16107de0382030c21900c134d621883889a6704cc04980628197009404980ca9a5b3304695c56503ad349e1908d269a5310e40eb4d2788da3302691c5cd052934661988c2c9a17160c66f4cff8b3a33cc1484cfb884a2b5a67bc543052133d635c86291501337620c86b699b3175c2ce4cd588ca14442464ccd88da0e6a664c4630915131e31482948987131c2ac84c2819704cc0654cbb8a92150c1f84b2b965635aa65bc57f0b8d32d61bc819299630a6c12880e2995b0b9c1b64ca38d723286314828e8c6306ec28a84928197018c31880ca991f1a2c3364c858cc219fc214845c964714545914c73877633c261ac5950562059a619c42907b130be573828e97eb0aec5c7c5b319b92e2e5c58c33185e129c61a4b8b9716320c2548c84971712ac2568c8e96970af4038824094e30af453846018b1a18046784653875a0d02291c08100fe14c2284c36f0a4614243294b2f85f215aa596c09f00952cae35c868b09152c661fd81a2961b2b9c1484ae38a8e0a4a569c3031583119424545418a82150c569475786f20e2a272c46d09c91d0e211843f08150c7e15e807104790c3e187831f00411cf65608085810a1d6c2b7872b0e162b8c64b8d710852108c39e86e9959a1d1a0e4c56f08561a6a0a3cc3b16d6085462340858e161cac374800f002e2c64042816709ce1d44276874d03921bd40db81d517e9021604380850b26051c586844b0e861d4422087570a62146c6394b298cd60fca586c05d00b62c32272c4e519812c8e0db8492963f017402c843305f52c6e2c981669633021400b81e0828f021c041805d00b2156c229814694ff29fc22e441b88362c562d083d8962310dc67b4b0f88720e22586c5590655287622a8a1c9617149429b4b0586323302580c4550d7235aa57fcb8f171604bc5974afd80ae003c02d8017039608fa578c48d15cf145c31646e98dd21c2c560c2b915812a0614282908dd30ad43ad872b0dd20aec64b8ae50d722a0439e4ae580ae016421b80d5029d2a06571856f08521152374cae30ade1ba42158a8095c7017402d85130a2a1d5c31a874c95c315e42e14adf88ca123256bc3bd07b52b3602e8059085e2b32569c3db15a30a44567c5cd0cd12b361e582e09593003c00b81c4958f107c28b848a9587003c00b81ca9583015c02d8d84956b173455a4abd830e0b62363c6c708392aee52583d89573170416f4ab58d861672557c13116952ab612e819f03c52aa612c8a9e954714fc2a283f0834b06940d3856a953f065c0f14a97808a063c1f24a9581522a460b4808e951f0eb41a24a8b84ae089c544c199040d2a1e64e859c950b11942484a819ae2325a006c009001929fe2d6849c94fb02e467e46258086189253dc47714ef165c2b54a75811a02040f18a738026012a05ac16b016a03b252ac3a514a9038e0ab8d2701c529c621c807102a129ae0b9845c94d3118c2464a6387760f6a530c50d0d11297e2d686e094bb02cc0904a5b8796068a52cc3cb03dd2956178834094a716cc2e14a518aee32b2527c2850b9a0a3a525c5a10939292621f8a4788461172522c42f07960cf2350c5110d41290e2b78454947f0f2c0eb4a3d8b62170a51cc4ef198128c6038838c94570f2c19081d69453110422e4a21863a07f250fc41f0a9e140250ec6b90d8926f6190826a919b10ec19d47d78d9a0f6a3a9c46f03251b66218837905a11b5623980208da715fc66f86b70dae1b462e386cf8a3214d2207c43f081d1b362d086c119bd1b2e1de86770d8f198c1ed46c58afe337a35ec6b919bd1ad617e848a8d6703640eb46af88e611c4010469988561a62356ccf507b11aae1e582d08cf7109433d46a981aa0cf209cc0c702710416082814a8d4f11bc1cd46a584f614e2351c3fb19a91a8602a80530d051a6e6b88cde8d330144027813782f204da34acd830d0b1a1433b468f82e60b62342c6bb19bd1a0e23285008cf70ef4208467980220712338c43105c10ba61748355067d19be2ed86468ccf009402180930cba002c2f9c5f30bb1197609980608caf15e40e5465588ea064a308c16b016a0482227c0a705eb00d42274065812e00a4032411988fa0462179c2f505e615aa06fc61101bd193e31582928c9b11bc660464b88461072324c25b0501190e1cb85ca8c7f0b8c19b463d8a4e023a31cc3ab068d18de1d583448c6b11bc19546318bce1772310c3ab067d187e21a833c8c3b007c0e5461b8aee170a30bc2e9068d183e21a85c28c170eb4174834086730b8c19c460785d20d5c1944145828a01ca302c68d0921180e18c8ca9198118062d4841a85df0ba419442ed85de0bb42b5455d893a16b422d42ab887205142e142a3854615741554271848e09c22fec0471a8d17ee2bb8cb48017055c00545f9807a0712247c571091d12462b88490822701440894065809e019208ac05102290ce6023833880c3013c030436f80aa) (ReplayFast.packedGroup 6 0x326a706c5711c193b0e660804103891a562c186949d831154368c6db0da13afe33b86631a851b462c484410da13a862008ea09d7b0cc4600430f861e3302755ceab05c1041608581049d7702042294eb988aa1b6c2e34cd98b06336465f4d7d850a32e230cc19107d218646be4ea583323a92662ccc519bd326e1de8c9a94ef15e42368a7690ab3ae426984d510a93ae64f084df10c13ade2c2858112c93ad623981c49b3b10e40368d9c9d670dc41c24eb1889631b2757c42907bd3ab621189fa9d570e9c2294db19b621a02754c441087e2492580c56f16013a9e02c8057029d32e62ba8cb89d4b095c1044ea387fe3a8615a85ae9d3f10dc06a83fd03f9398606a8e609bd30ee42a48de89d3b160c70a4e9b83660a3a74cc449196d101e2038e5c9d2f131426083ad067d3a562208d029bd337a40eb4e938372204a748c1b3165d3a3e6b58c9f0d72151c6504e8d8a8630ba01bc03700e537266e48d6a826b10ac09a4a4f8a2a293a6fbc43f1bed366e6cd85349d1716541ff8cee95c733445714a4f8376293a744c59708f215aa743c1bb03722052742c42308561fe2741c43500da37c23cfc42308561e7a740c56f0d3539fe2a487429cfb06ec40647d188461f4273dc4351cf303540eb459f8ade167a31dc1790c7539de6b68cde9ceb134c34f8d389ce702fc5404a1d8ade2872738c46d09c23302261c13b0985395e2888e569c9702347254e6f875214ea176c59705d939b6020803d03ad378e6f18742949f15d45274e6b8846230a3f0c42308561f82689c5131a2539a66628d6a9ccf14445438ac09c67098c7194e65878627d2689cd391a26397258ac51508a91a465608b150d2120160dd81b91009398e2e0838c9c0338042ce468d8d1a2b02730c18702a1397e18183d89cbb146c2c385c68d7b0a1435886bc9cb706dc64f4e5989e616ba72bc513117112fe2a68551097d39561bd8e53875214d2728c1b310bd393e27984010b5d2b4656883de9c9b11042e34e4b81020a0429d4e478662134c7238cde9c93143435b4e478d7e152c2574e45850a163c20c4e438a22144c4444e418b0223b26ddc46b0a3636ea36ac26d07360c9436a4e3f885611526c6cd8d0a79366e6cd853c9b8b16b42d485a10b120eec2208dc49c7b36945334abb8ae62aea71dc5951c59380e7018c96994715fc0dd82851946337a71cc4291ba938de0dd8515018e0a542168e358ae618aa719c17305a538c60bc82d295a713645694e2f89ce38b615981669c57031c2168dd49c4f146429c4e2589d214d2711c1bb165f0a1414742f785ee2cba691cd23093d3886276853485f3007c00a82f89a7311ac28d84fc949f293c24f42f985f20bac69c4e1f818e375270ecae7052537562a08dd49c3332746b54e1788da13841cd4a69837229a26a7cd4f07b938562ba869a990b11046428a669497292c1ef4e13888229fa708c3a90a61383e28884549c1b11942888e098d1a1232701c28519452d1e5a385c51689380635c8675192537fe26f84d310e537f66e48cde94bf297c22d4cc388ba330c2ce4dfb845e0e326fcc01d06f537de2208a048d6710d419186b29beb0ae430d4df38ade15c449a4df186460e326f7c01b003a083c046837a9bb302240458dd89bdb1ab46b54deb830e0b6a6f4c0bf0521379e14282929bcb0c645184d8b9b16337a341c5110d05378e2a4828e9bc305fc04746ad88721ae433086ac99bb11ac2c08cdc9bbf0ea412f8dd89bbb069c0cc839a9bb70ae413d82af05ad3766107801f06f51a162bf86851b8d139618c84e49baf0bf46604dd599be355635c86290cc235526b4cca31ad51a7e2bf8d690d3d33de22a841d0d72334467b859c9b9f138c2368dce8d971b2c6e34dd394960f726e7c593097d3736313828e9b9710fc22089ee9b93131c35c4dc7877a1d0a66dc3bd0e8615fc66d4dc587b20fc41a5845a9b8702742e541f189b607c231dc2d30c76167233ec6730cf9370600a81ca99b7336c2ce4dbf8a9a170a6dec3a90a711f5e1dd87d69b770cc42574db589da0e6a6d9c46b0a36140a6d8c5f707e136be0638a669b570c0c65f4da9863209aa3ebc5830fad369e020838c99eb33d464b4da58cd217345404da3838609aa6d0c56f0ae6248a6cfc165011d3676192838c81c7010c0714d958afe327a6c8c0c71b0f0f7c5678294826b05e409a4d85818e05e45c84d75856e043a50fc5710a22287a6aac3db1a9f15241484a1f88ca287a69dcb1716432a3422b8b208a130adc579439d873a1422030c09900c12d0e2c18b4295a71444569475788621d5a699c09700c51976012865c881f108c2074d1f849a35f2138c09904e117f612785fc9a130e446aa4a8582da353a53cc16d1a7529be0128d32946310e45184a6d8a222a12533c42914c5002e021800a86d7029c1b54a6580a216c42d9805514de32f4536805314ce347c5328de714f2157c2ab8d74824f16cc093801d0b623424045837b00012cb60178b2c86c309741b04d81875e35ee12f808e9aeb12b4264874e9ae30eac1744d6f8376088a6b4c6bb0b39359e0db86ec98eb13440db851514d130ee12c81e6828b006c00881ca814302840a24bc9832e079227dcc6718ea13ec61d4b4387760fd2557cb43155e2f226aec59708da12fa6acc3cb067529760b68a5c85db15ac1768d5788f2)))) (q (q (ReplayFast.packedGroup 6 0x15aa459c5291e7214e2425c315079a075a365c3211ce11a6e29283688bf30ea472540b3816610e425dcb2d04270c841c6419b8b622b82059c439165a0e340cd80b305fa22c425d821289fb10a44d244bb909206cc48042139b4226942148f1f0a92084c14789008427173478e849e8167066c23780b31e320e6c66083790082364c1b48525137e266442489b50806112c26b843f191902ce21c8b2d071222cc237826b033613840598b2d06ce01741bc8373097613f429c85290a0a061408b80bf0bf2100c10945f99196235421486ca89fb0bf468b8f390a66114466b8117017e22c420189a508520f7c32f86d70ce62fcc6e385c5126221c40d98c1089770de4237826b05fa044464d89a485f330e4622821516d10bb6291853a842f0174796419b89fa30cc79780b308722cb417c8e171d860e2470b8e71064a07140cb8017033619e4189846d0af2085c26185b31e4a14641768a770ad6326415b84bb0806058c61c8c2518be31145b48c6900a609340228393069e02542e542f9986617e417c885508521a6a2fccc3309fa3cbc59685f90876212c78a45f989fa30cc7978b2d080632342fc8cda9097100c2fccc511706086410a8c131d86310217cc8db1e4e3ca210bc2f91cde0dea109c213186e2d8c10b8bfc89fb3cbc27e843b1c4e326227ec439165a0e2421c8b2d09fa0e32109c5f9042608645ae45f996a608545fd44fd8bf20dc427082f906ce10e47778b1f109602cc61984cb1e5e2cb419284950936008445d84fd1e26100c48785c5170a0ec478b8530921f30445c08219189d13f66b586b90d3a3c1416185c5128a13f44a148bb8a720ec4298826110a23c4c0d448518586223a2fcc439165a0e246198f2f0bf1212e21c8b2d07122cb40598439186622ec270805d05f20dc4645843b1dde212c1d88531071a36741308495093600840d4828b10a1212e5968439109622ce24d838c909702cc61984e106ce132c6b586c10806243c42588b5116622dc7a38dc4921f322c2e28c1490a33d2479e484b909606cc487890313ae2432425c85310a2275c4254f49914220e40d988f09177132c27088bb06ce0e227a3c429116930ce797853d08722cb41c48379099635ac35c86611e5e10e459685390a3232641c682fd1866372c6a183bb134d3d16214845e9e8710e45704f3d91e2380c49b469b8d8a1b042bf856f0d36144c4cb8dc513593cbe79781291c2d0bb617682b7080631ba797c0b31e7a3cbc29a8439165a113c1c64eef823e3bba7a0c257041535e62e18d7902993cfe22982fa9a6702346994f3d816611bc79c8f3b814e0a0279cc25704b60da279bc46f1c2e149454583689e6b095c1034f1988de0e6c78c8f3380823302798c4e11615345e0448d169e5f148c3244deb8a661d4a699c081050117e66de82f906f500a60148d3281670aec5968579016610e42e185f904f637aa2fcc1870bf13b0e0cc820c8bf30aec0a681511e1a17e20cdc56703363b0a33cc01b0cf102ce15d8b2d0af210e42e1855f04d6061c0a6815100b23c34059803f00023cb6175802081c302b40704f2b84f6090278dc26b06fe0002786c01f003616cc67e808b1c17382c0004e79886e0f2c73c4e758282170a6d0c5751b41344e220898e99b7110445348bb99b622ea4efc46f0ea60cac0cc8f1a89fb11ac28984fc93bb0dd41c249d78a2639d245dc8bb13ae277c68989dc9e0f194c29d4c8b9e0e32625f9cbf31e1a115c6454f2991b6201a793c4d5117d3c962ad8e969e47165c789856a9dcf3b9c4c54f11888226ba784cf1110553c167828f089e4306cc133821e9e3f2aec78ec513138130ce6b586b90cc2326421f8c331339236e46d84df09a6204246dc8db09ae205278dc32b0a52081a78cc46f0656364c1cd4f159e2a326278bc26103513c4e1458f129e2b22b428d88ae99bb15bc66e4f13851a0082788c2c310713c3e13081e29e1b171c2c389be993315fc64c4ef388763bca785c11f05c13c266818f079312146c4c34f059ad61adc16186d7128a39744a14f039382146c4df411d823a05fc0a54f01878611246784db99b72171a77fc437192a0084068833c9dfb134c40e4efb82a2053c0bf8cfc9df310ec6814db9858636e264dc9b5087e326a0b8c17f02e13bde0388b0e9dcf0b0c4a349d7887e275a1acc40106b137862bf8ee6830b06146f04ef588720e2a779c43305a13bc62bc82bd194f16c46534cdb9306336c4bf4eef87a60cea776c9070586239a775c1bb1d1d14060fc83670a013ba623284fc98a7165c2604b8598a62e1410c8c149ac716246b185c68b9317241124ee78b12162c4b74ee589d60d62746c697095d39961de8e649aaf3a34246447788ee355a771c31707093b8618881d69ac7358c1f94edf9da6360a72dc4650a22396a76ec09b0b9530be214885c96532ca435b4a6d985e29b276cc5111db1396e26d8e5a91bb145428888dc9db717542ec4adf95be35aa35ec5850d793b662ce8adf993a2b7a76bc59309ce059a76ac06d1a8d39f60dc8e7c9d4313cc7504ed38222052a55ec2b5157938be2c98e2e9da310e430d4e6b885239aa03cc43f00f113fe23284fe9d9306e476445c98b921a4a767c429084627da766c42908462472765c3031a853b265978ae715bd3b1e0ea84b09d8b0c5c74f42f787520bdc1bd4c9b9d7e) (q (ReplayFast.packedGroup 6 0x26c1c982e3049a346a017c1ed020600bc12581ed021a0a7c2df85fd033e35cc5268a9b146e08fc565818d008602b4005802b165a014c2fa835b06be0f9c57582e315d117f60f6810d053e0dae2a68555054d0aa601a838c849700cc125429f81f207b65798101147604042bb827b005e0adc14f821114ae07b4005822b046617d456a8aa51a7a064468f424b8af209ba017c54d0aaa15dc13d802f1566289415b402f805e03e4505402f842200bc12582a9021a29343338103021a28da154c10d144d092e017827b042215342aa850903da040415441ed945a295c3338a3a805f00bc0f68b2d06b62bca0f6c5550a9a15dc13d8ac4805f00bc2aa82330a9a15dc13d8ac50a9a154426285550552350455b8a9b03da20d206dc36315e500be125822b0a66036c017836a81b7036c2bc85510a9a15dc26484f506c617f256ec0ad0ba117f60228ad516062c5c52b80530bfa0e4c04d81571a1d092e2998b2d06c62c9a06dc24b04a62b7201fc03f01b52a662558a988a1315dc2844ac5855a0ada55bc577056e2bac2558ab2941703dc579486b9416136c4354a33946612a42558b0894672b142538ab6876f28cc1db4d418aee0adc57c484f8b261d462928ef48e5730ec0cf869a88a31144041808e817302e4090444d858624e2089c81b100a213a00cc019198e112a00cc5350a4e363429e8019022605b404780a3150a1132089c44b086214d422583790a4e363429e85b10e56186a058c2b30545001e05885d9000e044a226cd3508a1006600780191b461134194474d814e1ce601a804a86a30d4463e472b85c2114c2ad856500fa059c19582b51a811bde009801f06511bd637a872b0e9a1bdc26f87388e27166c39e80b28def1cac26a874d09a61cf437b471180b6144428a87130d361c423a6c72b0e9a136c37a47398e7213943a84cb988820fc2598c0c719712abe5578b309c5b10d41908b628e7b017402b8319070d020e043808300ba016479f472b8eb61cac2ca8e2c889b021c0418acd08991cae39584cb186a1cf2399c629165d1cae39982c30e553df602e805b065538b62658e2c9ef710d41908c389d9314447644f79885610a43de4f77803a0f4470ec6711c3a0b427bac42b0f992a1e26c8a869ee716d47a7c4db1e9d3dc6211842b0f811f4621587d09edf0c441ba838a9b47016c02e8634864f0c9c6d14f6d88e607044de4f6b851203041484f69993a123a7b3c37303253d9606387689ec71a2c650cca10a8e123a0cace050981063e0c78195051d3d865758ab587260eda1d7c3a7075e064a30ec585156a2cba020c0410c3a0ca27afc48f1ebb151c1474f5b85b60ada7acc5790066072c0cc81c70b7e2cb4094823c86d716fc1ae836b1eaf2cb411e4d159c4e171a537cd15091507660c7824503b1176e2ed8a6e9eab118c563468d8a221a327a9c08b19653b1e2c78ec69ea33a3c61d8536997310b465c4ceb8af60af46754a5d8ce229741684f4f8372355a7a6c435064207ba54ac3af15293bae2bf85151dd53d2e2bd85b3085e170a65bc43f196d3d262e0823c9e8f22ac569c87d0372200a175ce0b05d60002543ca8715a53cbe01f81ee99a732fc59ec3bb19a51a6e23a869a82633cbc0988b3c9e7b149432a414b8b7e16f40a54f2f82662cf22f7c159013617ba5e3c25f041d2e3621a81fc969315cc216845496632cc45c6812f17212cf65a4812d167904c60988bc6902b21dc41481bb102924d60d981b712693cb679688eb0366226a796c1b9036e21ea679c58309be16746798e9a9e5310140914f2786ce0b4270ec16d02412cee0298051167518c670e863084bb00cc66081ca833f067c12e81e09e4b0e94178834687470e8c1cb845a853b010c022829c9e3f0de43384e8f84c2079a6abce8f0a7e355a523c43d148d175e2eb8d0a8d7b15d435e4f1d885629fa78bc5810a36171a6eec5b31bb93c562d8861a9e0b10d41c64ef588ea1302777cdbd0a4e064a36fc54b0dbd153e28c86a489ff119428b854f09fe12326d6c2b91b593ba60208216989f313c3624ee387320b9c19b41a78416081c0d381928be729bc2f9800a9d8711bc1b44d59885e356275fcacf14cd39de04e82d29cdf0d9c0c946a9886e1aa2725c431067537ce0638a809bbf0eec1f84ddd8866186a6e3c31d147134ae15d812099b710a473b4cb1885a0f7a64dc1ab1b9113fe27f81ab03f208e2645c27b0a79314613d8536989f1ae4620c661197d30e6695826a986f06941074061804a0182619c0711de930562888ee889ff144427f4bfd886a3b8a3f0c4290fc12fee2828dde95831444560465d8126197252cc42f14b12fce2ba8df2970b011465845d180861742070c15701c12c56019819c949715c458a42798ae6292a139c27904e6023a54ac25b15292e0e0bc842b08b92e061b4836109912d8e02b805d07152d7602c805d05c10c56238831519812c7e2b38559054d275e4eb823c879f0f2c1e78cfc94ef11cc0e0839a8763377410740b381660af459683b11c2e13840e08a77047a14ec4ebc5250a5a083a0b2c16519f90ec65968439071a02cc59682bd14ee08f44eb849b1dee14ec7378505076129de0598b2d0252275e15e8241121e09f4192804a921f08fc120826b04ea11cc237820e91b708fc1208275041d1576220855c91773afc6e342a18542) (ReplayFast.packedGroup 6 0xcf240ec42b0f75201e403881c9f6306ac7194fad965e2a040d580bf1c653eae17e8de90d79201e0dd8806944f1acc5134ca39272228c65188f29c6729c47198b4a95bf2b7c47f4d7f857a35fa179c5650ad20bca78ac43d1a153bd609d84c89da30aec7684dcd8372118c1428e451b9938d624484831ad1374e79e84f49ba3145428888c0970311d45c04a2b88723c5242cc4db099a216217dc42f1455048621883790db20bec65583d3024107c60f8883a82cb0c4477a406587de019202cc071169609d413e843914e2053c02c8ef706e60dc446d801b02c9314e0ee8c529b3f0eec3634d818356380a696c0c71c7933365eb8c0708ae300a56bc429087e2b5a51fc42f147d2a8e1428faa942f118c56a45d78bae10b465f49ed8b2605224f4ccb50aca1b6243cc5f71545216e42d8879142e13744f6487989ae13444f4485b90b621dc26788789913132c6454c7b864210d46964b619c6a0a442a48dd283f70ff40fd4a1b88720e3225ccb2d070d016602c8d9e812b02545b3809d16c1025604a8097188509be5b5813317d10976666832883c300cc0cb826f009601fc0408a9f03c212e450d825c86a30d341a849d798f632041a58c8883c300cc0cb826f009601fc54f81e10252072c0e28b2d1f62275a0f0c03304de012c03f8a9f032e07847d6803304de012c03f8a9f032e374259fc04f00aa2cfa150c09b0541128625085f49a9332540eb426f84de36040cb825d032e3522137c4ef04dd3ece2d9856b07a30f4c1e8802084bb00cc0e5846d04b935266a48f0f0a753eb60cb8d5d039536060cb80330632072a5d5c033039509be019826e8cdf00e40e5447d88fa08141b445e383d20da205ec3d3017901962f1866f00c9286602d8d808c1f118c0dc8fac82c315ec307415b82b605845d541e183c2012a4eec93510910c2e18589dc8b93145413381b70b9100ee1c4803b0709237646e88d90a2628627d8ce1709c208c429e4faf86f21952179c2f309913eb6268848e8c030f0c21e860083ff0a340ff4a4d87fa2932567cacf19f51a362b8868c989b012c0538c4c9f57161467f4cf78ade33da565cacb0a713ea605283a09dfb3bf448c84df104d3e9e2c084d50b393e966028c4503d630923b6c7db09aa1db27d1c46b1d8d3bf626a8efc80af015c11d4fa18afe33fa7cfc8df0f4a031c49d4f9d8586237a5dac42b0f91121e5dd8bad090e2ed27bac4291ee93e6e47f87c71f33031c4d14f97815a032a7cac5070ad5305e128824d182d233608888cc9f2714442cf4f7f878611241f84f77819e035c0104f6f8b0e3dfa72fc4291cbd39362c48e4c9e9310bc7b7437586ea3dda09cc42d027104de2158136995b0e646564b098aa22c22770c5b11be9178e1c985e2909f139c4274d11886a3b82355c42f0d552cee0278b3a82d705ac688441b8ae6106a348c5110d2135be28a8d6e93bb10c44ee4f2b85723caa08ec43302393ace2188eb29d130a2c7444dff89b237fa6bdc19306560eb46bd4199838e072c0cc8f48926315bc2ba8930833b00f40ce45ed8086057c2f64b098ab2159c2af8b089f2303640688476944310dc06a80b307fa288258cc40b06ce03ca351cb190ab61a8a278c4f1063233042ac83588da711043694f8f89da30d27c6c27f09de14f27c5c4e7056a2c6a7c4c3311adb11046694d0b9ada342a7c3c42b08393e161fe8a5a9e970aec7a54dc5885237127c1c1dd03513b4e18681ee96532ca42ce4ad7877a2b5c20680bf1da532c62318ec695670ae45594c3d818e32c210acc3d16da08546244f8188620dd4189838a9eff11ac28d84b0978f2f1c11d4f6188de02cc79fc31914713bd621a81ee9d5b10ac3c246c78ae61b1a725c1b9083f15d420f849f0a2e17347254e8f8a2a06ec34586291c973d742464e15885238520b7c16f08a50f3e1e781169b23333c4a14d8d82320caa187c567051a0a2c1874d4b87960de452e81d6945b11bc51b863f0eae066401c822f1459350625b8e8e9a7b0c6413642f385e60cfa68fc42d1b21343e1c6843106f60e1a5c6c4ef0d4d2c9e15c8f4a96130bcc1a1467d88ba19f42054aff803e081c106825f1a952b560dc8ad505292bae23e8a368b931724246463d925a208c4438c75125d14a6294863c95d30c8c6a24ae78a4a389256acae7091d2b2e11d82410b822fec1c44a9180ba0e9c5484ac58b820b6255bc55b0ad20a9a559c27b05ad293618b8b8c83f70c740fd8565147118ae3158e90946f0de41954a2d80e601fc6638208944f008464a83111a51282e2148eac8bcb0e540b185e492870aec16d485186e619520f0c07f03c106860d081e289730d7425c8a7506890ce61c9834b067118fe237826a8bfb392c1bd42a1872e095469840b7851a02dc15045e3869618fa285c4b903c5128625083088a13056412385e486d70eb429a413182622bfa14fc98504970b0c4a041ed930e0b0c4a1419190a22282079c439070900be017857704f603cc15b8a8302121422079c02f01e6041c0868a8c81e700bc54180f306d500be13d802f052e06440818508832309ec2bb802f052e0adc51b82110322289c577865d0bc6142c0498577056e15ec284840306b60d247b0419184f615dc0178297056e28dc1158233165a2b2c54d8053032200ac28480f906b60d7c5268aef15d62ba40218157015a))) (q (ReplayFast.packedGroup 6 0x1ae43148e231396242c0ae8b2f1cae06ac02c4e238b0a167435c869d0c52144476c815d1c45242633080bf19ea241453389068a3b147413c85850b3a1ae433a80d506423dec73d8a3f03560ee47018909120e10f458c451d84f2035414f84370b0a14447d58e671d020bf4211851ca00f07041355005850a23c2801c3490b953ff64238e91115d27fe4ff88631f0f06e4597476d9ad61aec2b78f8716021db47fe887f0ed140066f280b29fff11946ca8fc515813ff62328511037236527fbc46b03aa0cc42594fed8c522cbc42d8a809fbb13bc69e40d181b203443574fd99462085c77b487f88562c02402c805022606dc43f4d3f84f215bc44d84550eda34fc7758f869c47272c45a8e2312093b662888ed89f9723944b18eeb11290a661dd858505312d0e1988b429db33b642328e671f8b06ac17e84669f8314445a4429988d6337419884b305322d0a7c3cf870f293dfe2898e3e8a3b28fc484433588d6147419a84ae90b706ac05f8f7a80b30af402c485790ae216a7a9c5891efd314e23c8c5286eb10c41ba4c33810230ca238c4711fd92cfe0288b3e9a230f346884b1988462c626f6c4291bd91ab621486ac8cfb108c33e415d8852167a003c15d000d352e2188d4a8a1302642844e458aea3912619c0871ea51406775888e88cf35fc2808c3285ff0bfc233848a9f5735ac35c86290d1611947d58ac09dfb316c631834b18d53b4e65f88a69d6b19847e54e41853e14540c84e1f884610ac3fa4d8b8852258a69fc42b0efd349e21484231339343605f8a3e99f3258c4758e1f0f6105c61fe833d07fa3b4c7bb411b899a07b2073c11b01ce05c252dcb2f128109e652d82790996322c18781ed09aa3c2266fcd3d06323cfc29e8d3f08e2343a435c5851c8109e667c886b04f2132c69e8ccb9b3a3ad479f4cb99972210c26688449973136c26a89b695a310d418b8a35071921ae52d8279099614f46cd853507521464568886a85db00e41764ad19a7a0c6469f838694b709e42728cf8948b15e4665418980fa02040c48d9092f310a421587aa913725e444d8511113d25e6289851512f121561dd8cb88edb10ac3d8452d862e2ff452d8fd88767256c289889284f309e47ee876c84f3215429682790765244e21680c715a114b629688558b3602cc3b6c27910ad14b613c8efd04f2215413c830f09be134c41a858519be1ae43148df30eed0ece77e88551f82387c3b642c194ba291215fcc970d8216b42c2817908560afc1608d8b08be0ed41d98d0c84f3132c7e28d271f8a385c0d58279061e3fdc36284df0d7218a4489427984f23f1470b81ab1ce20bf42cd80b3061e3ff426f8fc10afe1b1429686b90a9218a414789030586238a7fec30f085215fc362852d0d721524314828f1ff7206c16188169ff3252c3d58fe112bd3fde40f8e03105d3fd6701888084f33fd464482791319244e4a88b2f122109e67e28e171ce23fd40d582fd0b3602cc1878fc104f2380c62789129feb3fd426f883c9feb32247fa427984f225127fac4df061e3f142cd80b31ce20bf470b81ab1fee3fd213cc88f0a263e7c13c4ff79c0620627fac83710021da4289842d04f2031c40b4ff38c523a427e2c30f03e2137c7e24ff1864209b27f7c5830b0224a27f6c31319813fae034838882a300e401e8150830b06140a84fe9885210ac3ce45f99e7e0c6423885f89fcf0c846604fe588c2375a793cd3908763c9a7ecccbd06c91bd62378f3e8d9b27ac28988be8a5b1b341ec430f9fb20c3c67c41df8b2e14b40ef84c08bf30e1c2fc8d0e85db01cc69f82ec861f3cfc2ac84cb1a7a1bd418781e105493f8e6878e539ca60e1a36ac26d06261b527ecc4cb1fc63f627efc55b05593f6667c8fdf064a3f6426586a70096029c1764fe3825214f27efccf909963304238864d1fbe012c04f80811a1d3f862208b829fbf33e4265803304d93ace75984529fbb1bd42658fdb862a0c8463d8cc108e63dda7ecc59719f239c470b84cb08da0c4c7ebc1e11d2d3f5675d803a953f2ab454f823893cf281c53389fc90d7279c64c886a93cf32644f34e61857639826ffcab70341279e43484d5140d21ae2cd84cd10d521660c082d890af37fc42c8dff13ce215a0d3c1a703993f167e2883a94bb0f2c2178a5c9fa739f44114ebb80fa3aea7e8c57b0b660f2c2b54fcf8af632547914c4198821b6a7e6c4750a4a32d27e5c2fd197d33e667c851919323f2a512c5250a690a9651282a49f9726a426d883e9f9310d41e68c951eee0c8c0fe42e188a605b41704fc782f21eea337c2390cde08f27e2c4d910853f0e0178d169c87390c47f4f2f9e5e0cf2662c57f084610fc6624a2781aa289a78ac4231e2902f608f80bc9933110464c4fc1885210ac3ec4fbf83e226624a9c5b119d507c60f8865512a61b1436085ad0d72264c40e8a4b11462c9c4c88fbd94923bd60b98dac99b70ae451e41f18caa07c44a94ca38ac205820f8c2bb086e15ec51e8993132e1194288857f03e1254e32a89530b0a264c66d8dad1945336e4c681731a26336a27fc51109fd254e32a895712a21b1421486b91496224c6d681730afe254466d844112a5130e0cf84c28cab11344be420d9dea19520d2c1a504192b1e2b88ac69f7709fc29c41f183e223ca7dcc2b902c13ede215859e93cf13544f34fb5992a) (q (ReplayFast.packedGroup 6 0x195419881ec92f31e144498df3110125366d480b292970eec3b849099e723622483c429101123362c18b28841b11d4106400d85ce0034656489b836e1c5a1f0c0bf05f70bec1f043b38766109c216885c9123132c326827890a7004c039484b8b12161c50346058ae2181235ac4610d691e6e08c879b00411fc63f88f7c9037160c2c08a068ffb14fc38b47f18aca2d723f4c42912fd1f7e2b88f548fb30c5c78245d78f721db41a885d71dcd182e52a860b03251f5e21a8a3c8fab2a3c29a47cb8b66338a3d3c47b0f372bfc38a43519b6e26021a7c9d706a231e41a78c76884b10944fd84270fd11db64bf82c312751c5e2b88e088ca70d043298a55011a069a38ac377065519f61e1867c86773aac19d42eb8b720bac1c647078a26167a35ec01d0651130e2928f3d09861a6a356c52517011906239826a8957067c6a08ec2894f129c25484ab18c9129e60f84a7185517e634d8ec309e90be61b481cd00ba0462032c2f9177231b45b48c5f18d2019462b4501844e3a92235c4e31635109621684250ff1110e724859c87c33dec7168321086a212c1c680391a923db4039808106f619021d9c773084a1dba19ac3751e25095e53d84771e4505765a58d7f04ae30da061c5b51a7239741b38ef28183047c010409d8b06167a015c09d0056251204ec09d005603040618135885224ea061c27900560c8406180cf035610ac21187950f5e035e6868dc8819f38b47bd89bd019e035c35740c38642035451f8423127d0306060809d005609e46b586b90d7634fc21180c308523f2a061c0d512821a2c2808ac102ba23a2060c09d005609e42da876d018603046b586c30b9e1ae431485b501aa15fc719879b0356296c47540c39ad61ae434e868b0b6a25e47ff8d8a818335ac35c869d0d1616d44a7842b08ca36545608fc50f4d02760608135005609e4580809d0a2600ac447409d9ad61b0c2e786c10b5a1adc33586b90cc20cd439983b30e2a1c5c47288e70f2a298c65f81791706030c17e8f4505a60e542218e71048e027447685d11686172a1d9c7330766257c71587ac87671ccc6b586c10b5a3fe47cf87d6866b23844a5894d1c560eec72b87a6826b030401582790ade35ac35c86c30c5211542e785111136253c4758cf912c6395c6ea8549017e3ec414740c184f200ac6b586c10b5a1adc33586bf0a961ae431486ad1602144c19084350b36030443d889711221c1c5108e711bd2160c2fc877f113a18ec1d981791ed62e0c23583351c8e0cc4124845f08860fd41da85d0818309e40158d6b0d8216b435c85e91c5a0c8421a8f6d01821af43ea83e1017e033c06b81350d5e239c64d89bc87c31f2c61c41358b0638b421a80bf019e035c1f086af137a06ac6fe879502f204d478a88e88fab00ac49b46bd864228c2356c02b04f22c04288889b129e25ac6b586c10b5a1ab47f087b08d5b01c406a82bd1a8e05cc514418f8f22031c464402b8056063c47f858504f2167435c86291ff914b67488778831f1614015827911fe0a1467f818f0a5a3e6401586ad11fe063c29687e7085209e42c2859d0d72198430e81ab0d79063e01588ff050a1ab42c282790faa167467f86b90c52063c3ec80c713fd1f663fe858504f2167435c86290fb223fa0c7c58504f223fc1428cff017e29343ef88ff050a161413c859d0d6e18cc14e86b90c5217a4108859b1f7e26e47c3818e8fbf09e42c2859d0d7218a43fe87d99f0e1de23eac8ff13b6161413c859d0d7218a47c388528f9f2cb412046bd8d7a1fc21eec54507b91ab6015858504f21ab42ce86b90d8618a42e78fad11fd1af61dd86bd197d1f367bd83211eda1f2e0e18d488d5b00ac4e9802b0b0a09e42ce80710f96273c1dd86ac8f97035402c8d8111fd1af635e82fd08c209aa3cdc59d0d721a74345879988ca399c7e28cd48d07144c580461988d6146c763424f8d423054341824f0c3117e62778f3f1fba11cc69085f88ebb1f7c3f283310fb11cce2cd851d8a3a02ca306c4291105147679f8fdd08e6367480081c4878b2cb42278240826b2e0c466813480570b0c01542bf885223d214cc42b0ef907ee1e28d1a834710ac3cd418f8d320afa0aec2fd147d03067168f6d1f923d32015c1a302ba09e40fd860d1eea16142ce86b70cd61afc2a586b90cc200ac4838903120a147465f402b88fe16142ce86b70cd61afc2a586b90c5215bc5408b2f08aa06ac01585131c2e0a646f980c11386271c3ae89cd08d60cc40c78e4485331f2c3e787cd05321f52306c1fb04f216142ce86bf0a9614b44838903064239c44868ff7103514b613c81bf8b0a16747f686b8831f12cc1e281d5152e063c30681be83f709e42c2859d0d7207ec296890312162a1c48241fb84f216140fd8799121610ac7c941fb84f210d47d58984834705742c282790ade068c27781fb0b3a1ae47ba8d3d03561ccc4838905200a24220fdc4ef07fa07ec0808c6e834705742c282790346167435c852d0f32242c7e089048a5b3dd44e5856f1c1d068e13c83fd034614b41dc84e9200a33740f649cb939638ac3e949098cc20eec65f8fe50d61147617e82991ce224320aec15d1212166c059415d921209e42c2851d1c4605746f285131141388e7ee81ab1c062412484c2790b0a14742ce86b91212388a72bc0711bd9388e13c85850b3a) (ReplayFast.packedGroup 6 0x377226cc1b91c1913363478e12883710a441e431b8852106c0db831a8837241c0dc860c879b3f4c73e81b7110d0c6e0dd881e854716542bb8dff054501b618d806d0ead0ece15d885886470c0c19440d982ca3bfc19180d903f90dce28a837287233104726437383761c5a1aac3bb0b1a106a194c5871f110c2e1dd844119e103a621780e885df1b6465a8a371e3e3aec0b68a1881d30f2c19d40bd81d202f2154c4230e490a760968d8281e706ec07941a786e6069a079c57101e50626214818884bb1ab479e424d88fe2012110c5b114a9080e59682a9009507e6596838c80d701ac4e741539e1e2aa429c405b886a0f341888377045e0e2a02bc05b00ad0476042811d023600ac2d8847f02a601c415e8b4b03f236620a9c02f195d047608e815283030b0c41a415382a60214015818103230de45968d3482a7046c7628191010a35ac35c802b08ea149465a8152832302140158d6b0d721a2c0c0847f198e0bf40f68e4119910606042847f1c8206445808eeb0301054e042847f1c82054a0fcc43900da369a0f8c203063d06a62b28119023e3c7a0c9c3770041062621189c88303108c47c415389fe39ac7758ecc810b021408ec27909b211fc0f88ae7197104160b28efe81e71074571871681cf37e467e4085810a046c15d81611956000406a89cd06fe3512042c11b030e36b408d80e719520212073c1870235021608d82bb0872062407380850112082c0a9808b0302041423f81c7128604740c98533035213146b9801f1c160dec2e180f315262c7456d8b13160e097404d8053049a0e440239002835310e465e800101e6170c17783551649064e08d8439031211fc71281931ae6007c1bd83290709064e2608193099106262ab8dbe823b046c15d811d05b1021608d8181010a062415d81051b2214ac5208534832732f430380f28303046c07384390576166c23f819305b20aec0828181023b040408e4181838e02144a18d911e8230ec0c041938afe167435c868b03f206a40c94181995610e41b8818105a213d461941f999aa23fc77588ae835306e414e8ecd1601064e33a86610236210456b883c830332ac1b8867117ea0c2c08f855503520082082c0d31da9039e08d8ca91efa0624073894304ee04145488a950325041608d8ca901ce3df40c48cab09b605b478f844a81cf046c6548f7d0312250c0c0811b195213344a1872b04c601b402f8f7d031211fc0e38439057628f42aa8cab05b2136c073879b035207e436c811b087234ec0828d6b0d72198433a8e8f11522b5c45241059ad61ae434586d908fe046c21c810502220884573863d0d2a1f5a110c6610bd611fc0f883b30a2a088226dcca91efa14a47b38d90899b046c6548f7d0312250c2668181830214a47b38cce899b046c15d8d611a8d0b0600f8dc085433bac452429d8a2a21f214cc379058107ee28a889a82e30ae44e94137886a0ff47e48170823704dc26c847f03e20a640158ae70532046c09bc299026e122c14c857f1ad61adc36086d70b5a0a740fd8db8853b35ac36085ad0d6e18cc36b86b90c5215fc14c85710fa22c043dc8f6b126e2a8c30e8285053a03140d884810d62260c65b83c71492331416587310541122e7ce88f083f71ee42e28b82826f0a642cd802b08fe10c41bc8f3d0afe167435c868b0bd213341e58b1b1a961aac78f8e1d03e20bf421d811102da02ac2cc8453138e0e3c23083890916123c02f85b509b606f40d8857f0b3a1adc33586b90bd2340c0f683510f7209547348137198633c41da87310e5e05640fd44db91e204dc3dc44cd8532166c0158cc705fa175a1d9c8831d96221a14cc2990996322c14c84d908fe0ecc56881f087670a641d9829904f2132c1bc84310a7a09fc01d43b384f2136c265847f144a203c1d984cc93a710c41bc8b8f0aa615441688671196a05b47f5852889ff15c422a42999ad60a644e982b90d7e09ec27f4299853223fc6b586b90c5225147c3884693a70a644e98d6b0d7215c459488af0a2238fa594cd6b0d7215c428a8e3e93a70a646b586b90d1611fc3be8cd511fe3bac3c84743996e274c3a146b588561ad258dc37907960c5c3558f1f02da3aca537c42308561e2a35ac4230f5d0a6614c82b90d6a16c40b08d6b0d7218a45378b1b1f0e20f46f9876a963709ec6b586b70dae276c5694aff8d6e1b5c4ed4ad392c238ac3d74a6f85721ad413d8d6b0d6e1b5c4ed88f88d6b2e3c2a9855114f50a666b586b90ae211fc53784550d6a0a646ab46b59ad61ae4345879f1fd20f2c53d86b51a9529be28a8a6f111e2b4c30e4a6f8a2a29bc43d4a87879629ee65a86d90a323be2537cad30c3a21f223cc51908f1296e1b3874285430fa41504489818e0a542448d4e94ab11d479147d79042221463a89288e2b031c67b447989a232c21f1c47907c511ee2bd87d6879b11ec38a4165879a0592527c57114dd06167538184944315d46e649ff850a20aa27fc6a50a3213fa4edce27196d1ff63fe859e8d5b04ec35644cd899a209c5278834901f203c26688109287061c4a149d7821a3bf24e9c5191cdd03462b280d11a51271e1e5842f138e3f424e7c4370022036477d49cd886e39821f1c28b1f050bce2cb83e304160b340d2808d05e5272e0ea8b4c8a83031c2a08d550b39087610e8b52938f02e419d49c386a2))))) (q (q (q (ReplayFast.packedGroup 6 0x3ae29e81290735039e0818c24812f025c1db80628107115c611406d9d76308c6138457014a2f72033c067031208fa033c1351a4e01b40338e3a80db01b418784fc80db04141088f7900da02cc6658fdc80db0bac27e81051dd60afa033cf7901ce05fc20d806703ba05c2033c0e71ef205fc2108083020a08443d3837906263cf427a806d1a6a3634789811900ce0d8465a852905de03ac7ef41dd820a13f42bf8e5b05d505fe27780b281cf132c27384ed03ba106c08281890fd20afc0bf82eb08c631d407385c8819b062406640cb84ce06cc2da86b90d8617ac31480cb044906266938f79057604141088189063e1f2c0e381dd055e2a6a0eec10504220c6c21481dc831306240428f791a4e16cc15d8f4305d50c7e7bc8d270b66108452241c18b663b420c4c4211ef20aec69385b30c3613f20bfc429134105c621489a2820b07040b88a0b020a3de40bf831f07a63b3a0b8cf7902e204140bf842101060abc15d83b305ae09cc1b88ef682e305fc0828421078a06240418170878b04147bc817f063e070450580851d9d06260e081050312021427e4189820a3de40bf831f03820f146c5827903110bae214899e831307040828f7902fe0c7c1e2818714e202fc5518429123d04160e084fd038205fc1758f7900e2062415e8421020a06ac5a5802f14a60f4e2da83d2820b16d46ab8ecd1ad6327408243d39d9a3d3c27f41058b6a124c31e810485d710a417543c5885228020c4c18909f90ea61e88f0b004106267bc842104f20ea40c4807106f20e221d4c30f1ef2030408e82c31b150c4e08f83d31e3d0bae7bc80c1133d08fe16187e8838315dc7bc8421038208fc52885b31a4d08fe7bc87cb1cd507067bc82bd02ff10a4452414f884216d47938f1681cf1a4c2e680cb9d360a5414485cf1aee10a406540cd88522412006c04700aa0032000c0cd08e216cc2d88e55000103362dc80cd01ce126c6fd40e78b76157c1358319078903362af85bb019a3c6c11f40cd8b72126c1c6855f1e7e2cb2060c579057a01c40608caf0d1e022c17540c19de201c421c82bd02fe36745878e1b019a053c02c81c101820ea4710851c819b28c418984391c3603344ab81c28183039c7c080c0863f0c7c4abc4ed0a390ec60388f2a863f0ec413d831e87633bc41d8825f18a124d615e8a3c922f0a3c1b38e7e92170f2c3c948d98ae62d8245cc4ef19151b5605984ef0da9223613d894290ef0ae423d43dd8b420f722d5c43d0846127453f85ab02e63b7a402c173100900e6277831919be00e47294815823a0a7a403c44114be3932388cedb00c51bae202844a8c1b183444646079816312410c8b6c8b33071c55585678ace20520a8c1510389159e2b389351d0e22322b3c877126a2362005c9570e5a002c271cfdb12a1098623684e30b263a5c682808d04c20cfc6e7452b8cc218a45a48489885a1222264c30f1dd511de1f78bc287c715c42ba891685ef029417a42f38c3223fa126ca8b0a6d0886277822104d6113c29c4221825214e2089c24d0226242c0d988b8841b05e445c41dd918a394448f406b93a6007603580bd0b2e0072082cd5715bd02f6042802a803b01ac2bd801d0b660f2c7a58acd0d6600ac05e81051e4502f600e8acd00d63d2c01583cb0d66159c23b8f9101790076252801d0aca11840ee8f911a8a0bf4106805903563da46b5420d80d6083428a8b2a841b3864560848f1d2623fa0eec43716c62b9417e82bd0e2208345634105862239ea00ec22100d60474082801d0001041621b8e1b04421acc23f806b023a07742bd856b1e460a0c1468d111fb202fc6b586b90d1618a414888ff1c86335458084230799007621b8e1b0d660774082801d05e612dc29c844f1cf50bce0868afa803b32f40ee84371c361324295837b003a289a154c599100d07762bd801f1d120774000837b197a14ac264422180d610dc2bd847f0ac215a47418e1b023a32540ee82a917fa0882154c2f71c0d088674184371c3632542b0857b1dee0bcc0e383e2841b0aa47758f4f0dd501ae08e84751efa149479e869b196a0ddc303806b06c20884274820c844315ec359822080d711d42d8847d00d5181e79e837708ea149465a8f7d0b62181c629806b857a01ac7e7420d8ab608324e9c30f0239273e508897503aa21c2250c27916010cce27084c280b7070421a805b1eee1f32005c3bb0b0e10a42208e4d0722358c36d86dd0dc219842fb85ad14ce0fc422e802d00160ccc25049cd827634041c249c98aea348a4e3c6b90d6e19d436b8742896b12d4547493786962ad2483c40116591af600886bc91770d0c62f45318a0a14c244dc1791e891b5618e80d11981070e53b802103861b5242cc473200d0c9e2b283271929203e2d984311be920165248ce119f51d4622087508d5f19e4357407386f23c6201cc073002200e436a47d189de15e47ee8f3f08e219e42b2855f0ab22c523cdc51b0a263ae23c9c43106f238723a8c5891cba1b7c6dd472f85fa2c62392c51908de32d2356cb091a023302355c3a51af51a3e21c8d78864b0c4c1928f12832f085c1c44153832e054a338c3c3194914d629485348c7b0bf43ab4633818e2192306c8cb018e1e4a303c5970d360d843a840f38a2a03ca2ebca311dee0bf41b388ba8b3306e40db888089ff108c61744db857a) (q (ReplayFast.packedGroup 6 0x39427180a113da0b5e4d080c70f89085605080bf13da085432889f2842b27b40508929018e138c3f740e5829202fc31e40b5889e0bdc16f40a1829202fc2ad861f0c5602d467685af13da039409580a1004a075441e40a19a8207a45e481e51876043c009801b05ba0ae405082f91f36146c30388a481cb02d40a480bf0ab627b42d78ced09c60b5c6a081e903ca30ec087801300360b7407282b901420be419e87870fce146c10a42d789c602d43158149017e156c01281d50c3e1dba087cc3b05ad01960a4855713da16bc67681d5004a07a40f381e5187601fc044808d0026006c00f82dd01ca0b5c17a8453068e03b46fa80a100c902d61ea862b029216bc26585590ab627b46768067016a043c41081d509e613b44c7892706060fcc17588ff0cb235042f1465998620bbc22543f3924e10ec75487df0a221b6447f410f818e02d431585af021e138c27687ec821f27b467680dd09c61dc206ec1d5037200945e48c04816b16bc27980b50c560eec2d780dd107613b4510899281bb0f54033844106520c2c17e85f70d0211740b98ac503f102d61ea806708820eec3158149017e15f42ac89ed19da037428c851b11fe19641f985f70d0211740b9810f05b202d415d82b90f2e28d4098465985363094556836881bb11047268d630dc203742d68a6b021d18ae05f81490ab6187c3154651829218f62ad861e8c5705242ab8ced1da23e7a311c8eb018e1ec2302c4f50a4a17e2301c5b51aad0f4e17d80bf07a60a522fac73d0fa10b9e1738786893f127c30285cd1eb9179e47f827919a9176e23882c086e7118c1b945c98b263b9214ec29d148d16ee6a780bf00b206ac7af45a9861e16722aec4631f0e06e42688af08a83031c1eec1b9052a2b541ee862e8a6f0de403686d88a5f1a2c0dc8ca0838b0f2c17741678b06167436085ad14523a5422081590a42147c76e845a819b11bc7f340178b2a33bc00b80671c5e100441d8843107a0c0c1948844802f13b471d83ff09da005c03386d10cc2033465f82fd198215640868166819b20bc161884c802f13c47c782cf09da20ec08a84410b12005c4138331056a0ffc0b380cd103e15646eb8cd2802f15d42c484411f1e045427682b507fe059c64580670ab615643688cc107360dc431486610cea0bf46c981c50cf232fc00b835710121e6c4318d8d05de0d9c649885c8a3b2b3c540413582b204d20c5c169031514262c18e0081b310dc06c44ff9b6a25321e2ce2d07890ce67168fda82a314bc4284127824e16ec2dc8f0d02a2357c19c81ca869f275c1a744e385762af20bfc5110f310066715898c8017264c00584cb09da05fc4ae87a91ad638ac35c86b712a218a433a86d7019e06ac24b849b051e0a5406b8549017e25543a182fa8017264c27184ff022a263c22089591ea21f54005895b003214245c5400b8a36002a284c519001513fe4a4882d12ba02cc15b802b0f521a9c261817912b213547d48be889c71cb427f895d01661ea471584e289ff0ad47518167131e254403385590da23ad466044fd9566071a253cb2d1e55093612686a6893b126c1c18f2a8933019c20e411589ce045470b44938aee32ba234c4e7144911662688c7514c21862221c17f0c0602ca1d9c3b3016504f61e58a3f0eae352c09e8f1e838711c40e1441b861e35aa1e9c1ab019d0f1621a87cc876f139c292884f0e5614da1d9c46f1b8d0a6621a8165068631fc22583cb05de3cbc0d48298872f031c46c43719e660e6a1afc51309410d5e4b2886112423a44463433984620c7e0008ae0849b0934761431b9e6e3cc2189c5870f350bae72e86df1edd0b9e0bc88b485c33cb440b8801037620ca166c56715350afe2e28c0684e31df40bc811284c3159c604425b885a150211fc58908820eec2b98e131b3e157424e8eb902b2026c2d4839704aa2b741f9417b82f639dc7a24209877a271a08cc3cb06262a1c359811883bb075401241d795ce130a0cac59519cd06262b2849903ad05c62c08443096105567a88bf8822b11c413040e78aea18aa064c3571a01025e41081b71109020e4ff829080bf01fc12d8194804b00940ee8bdc804b020c6128c27004a025c02f40af84e21424311405f965a2d52012c35f00be0d8c60e80251842308c04d8349183e30a40578bcb02da24dc32d86591a5e194419c8d09094e10146a940af804a3084611809b01ce2e645588937025a0554057802d05ce011c02a865b0cb234bc2f3864507d23474771833901920c241438469022a0f0c2c6848308b21b2202fc35b00bd01b6170844a80bf0eac19f80e71ae200941c38d11120e100a012c0e7173207745ee802500be2d52012c025183e30941ad813a804b07745ee8c23004a30740b88bcb00a205540c4823f00da090c12a8c17048e30ac60c85050456214c104423f83ba2f740b88bcb02aa01446118025183a28c40c48255182e30ac112c505059906261a58393008e3b720b8c171031205b46a64189984607740c44171984607745ee83a702e107760848c24804b30940738b9906fe2d54012813302122f7204bc0e71732017e0998025984a308c02f8025183e025c0848d7103132f740b8c457184d025e1ad813b070d009661180e7173200941c98171183a0d2c04b417180da0d7c39c40e181c2176c2fa4135813238a2082c0ad1a6d) (ReplayFast.packedGroup 6 0x140768b2702431d2c2f5804f00a61c246b785151ace088a076c74b0e76000c042869d0d421d5418780ed17ea154c2a88a7b000503b6001808500ea1b942168a4b055e2acc38140758bd201440278074800b1ae434e800301761d2c3508755000a021205dc67500a2015405d873a800b16c4588847b00060c3c2f5804f00a60ae43848d6f0a2a001458040df8af21ae433a85e900a20154027871b01da1c6c31485eb0bd2000c2cd8051009e014c38481150de606cc11182950a2602fc3aa8f7b1ec2037a08ac7090cea18a42f5805100aa013c02981ab04460a3c2da85130a921d5420889df06f21d12076c40f0e8a2c9c5fa80df80ea1cea05dc67b0e8901de1e2873a80eb04e437340058e46109c3724003800a000c34c85b70d0e3f843a04005822a1cc2001c6e70eb204540e080030566014402a804f15da2d940028bd280070704001807506c201dc1d3816f016101d63988077150a0484028805300e901de02980bb01da01dc0278b5f02822b6406f40ed88821d0205dc077000615dc0278d5b06c2089405d820b0532022408f8415034a16542c980ed1e4a1d3c09f82a90b8a2ddc59b83ef06a104fe00182990866356c06fc13f0c3502ee2838077000608944598539040e006c68b89e919f901de0018077044a000c03b80bb1e8214e205dc0770006014402785070176037c5a240bb80ee141c0018051009e02ec5a080df921214e205dc0770a0e000c028804f08ae14e44598d8919ae2ce203bc05100a62f442bb8b3b14ca01440298bcf08ae0aac5e2407585662f32002c577027e39d2001c0550176013c038800316fa05a42e28b7a800701c4027805501762cfc26d816b166605a45bd874107de2dc45bc800308022a3a001c04f00aa0014001807500ee129425e8b570536037c0ed40bb80e202ec02780531446124a05dc16909b601c40278bfb017616542c9874f1e4a07a417582a902d60afa05dc4db17f615dc16e82eb14fa02ec14c85b11f290bae0b4807100a2013c5a342dd89b6376415e8a2a857f1d0402785c516ee0fbc59b416989b6112a074c433029a35640b480e885532d6c5c384ad16e90a666ec8def19f90706398812185861ca208ac1150eb21d1403283ff08020ad409086770bee198c39d87410e6e0ef421e8e5f18e61d2c235874e8243014402a867b19261d8a08ac759022a203c2bb8bf508620de401d807d1faa048208ac1c100aa014c373871b0eaa10ac2ba8a1f0e963e3c27687290b163a8408a874119161d3c220879b0e1106de36a8066825735ac35b866b1d2a09547a985091e02030e196839c813b274c2bf859d0d6e1b5c35c869d0a2a167c775809d0256108c035871d11f223f408c83cb018623fa04ec09d023613243cb41a7811a069a095c0670a2a287204ec12b02360c3c28a8eeb053206dc187842b013a208214cc12b02360c3c28a842b0ff908566cb8240832739b40e5405d80ba064a0fdc46309a207ea0e7c1fd006a3ed20ccc1990c41019615a806483330eac31c84eb0bf5043e0d98f4681e710d4651833c81cb16342c8883481bb0c0c2a040b59aa21a92050c2410066066204bc10f03b9019605a85af00ca13b4050892708c6208467688e703aa132c0a4855913da2acc0e38885012e1f5c22c868911fe1434763851906d207a45fb40a18b5e13cc2768065016a028426589ed01ba20ec37788250662138c559876708821d443ff842b11fe145414c8d9f103d03762d784f309da019405a84cb029215642ad89ed19da138c2208ab3038e0374072846301e6075443d87951e5a1454215871681e730c45fb86371a320aa2072c8eb132607541988c2d0c6e30c206ec10f0b82132c0e78d4103d207940f383690036022447f8d2b05d60cec75440658b5e13b427980b5099603744c980e501e62acc03240f3842a21a2072c5af09da03740a4855b0ab22acc032886908820bbc75840658b5e13b40e380b519da039403282e081cb16bc27684f301ba02d44f68ced00ca264c1a3896a81bb05242ad80e5057e16bc27684f3016a0284265855913da33b416e8ab3038e0be407981b901ba224c44b834786621104606863718210be61a38575050a132c079883f09e620ec2318ab30c020bbc40642dd85f205242d784cb014202d4279855b01ca0afc16e84cb01e62acc405875110250d1e2658ab301e6200217ccced13da05242d784cb014202d4279855b01ca0afc16e8557037203740798e0d12da0c8c44f8fb912cd0b7641d84d901e62acc46042158ea221d2072c5af089e0bdc16e40b58b5e13b40a4855b016a0afc07280a113da16bc67682150422071c26585590ab603cc503897710e611040d980e7180e144c22582ef14290afe21081ef00cd08564f682151566204210ac9ed19da0854559889c842b039417c81b90142131c36d8de70c5e16841a38a67016a27b47268ab3038e231c10a82be868f27b44d542f981ca02d405089ed140e1104636844b14b236944f3421594b2112a05ac0e50b5e27b405a84ed038e085446b88110372301210ac5af09da0bf407280a1099627b4676821501ca02d42d784ed038e06cc6024215906a21cc14281bb0c6102d615c80b50b5d03964f688fc814302844f680e505f2248410a85af099613cc2768827123224cc18184e30f4610b465f86650a2e2c8c559888a85f3))) (q (ReplayFast.packedGroup 6 0x10b41cb426f861e395a136c25b0f1e1e246398784800f04340034261838e0982121c8ff0a261ffc11bc27911fe087c7d1887a845f144c74d88fe844b200c28988ff0ef230f443142218b0a160475b886b04b61eca105c0671601066e3e385130f0105b626a84df117d048627684f1041614f202dc16d19650006090805b0336126c0008029844e08bc01485388003016c000819b092e15e41b486350a66170c1c0823c8243066c24d85c1046e0e3202dc19b093613bc02d843103f1016e09084e1033606ac02d841b0d7218a406086b70dae19d424d84ef0996077403381df04420a3c14a80310a923e6c21f8cb709f2102a110c41b0d6e1b5c47f8ea91cba23f20eec43503f1048627684e1137e13bc265899913821d444d7405b89da088c121805b044613840f6405b8446066c09084ed018206ac2658da309c22f2415b802503ba016c3d2893b04b6237a0eec61d03aa2062090c0c10336126c516822309c22f2427682b7004a06ac4df89cf040207740908285128d07760cd8da300b5048611081dd0f6e04844b442218ef60484432420191de0754414419b89c209b411086410336113c120823b0b82080429c8e110711088613682211cc6243a110c26d092a066c1128220833713bc276826f07120de40cd8acb0a6608a42fc426f8b820df46f5824084db13bc59642678446090e0158ee6847f033c20142258a662f1a111cc8b04461a92024c8710092208a111c2b9063e127445c827b0446138425c825f1b7a14c2111c27b11720ae47ab400b8016238a10fc8ff1116144c2cd84a10e4e019c21586d50f4508667458067041f06ec076413582b2091c09a84a30271082e094874d04d9081e3c8825b119107d676988a483d31384272846d0b2e0e6c2ed8fd683bf106c52186b883b7076c4cf40c9914603240ef88b081930c0c23f81c71e8e0acc7178e3b17fe229c45680c91d79077e18183d500ce313c45341d783ae228a0edc2a111e9075e4cc8993099223ca0e9c8491086027440140038006190a0b3c00302cd02be00180ae8383000c56e41af800608fa0d2c0031b8505f6001830682eb000c2f64171800617920b7c0030bdd05ae0018b8482d3000c2e8415b80062a5a071c00301c5051e00186248283000c2e5413f80060f9a09ec00307c904e60018a2e8247000c6c74121818e2b3c149411782120d9208aca5d147d04161ff806481db145420f40a1965a028206fc2950b6a18b428b80388177230c3c580c71f41018e1f0829480631f04018899c8093217471587728063031c6e440298a0a0e1a003c007020631ba003c007009202945f480a7188e2cb45b58ba1005209bc32e85df094604d2014cc4716d6084410c81471b263022003c003165a2dac02583a1006230245d0800718e200a4631839f01be17743048c6f01f204245dd815b17d209bc05683ef0126018432e817d0c4a311c10882cf04860a02014cc6f009600c45d08739002a004c596810904de02ec19f4007965a1ce40258011006200a40038c6f0212045c21c816d19fa104c1c54029974203b41374007809600540148007067e318a003c04b0e72316c0118011165a2dac17180ed17d2024c0038bd502da048c53c840518ce0e64388836c800f2cb45b5804b01da2fa4049802318de03e45dd800700c503b60848c6e80530eac631802918d5037e6928c6f01f204145dd402980061ce462d82e3008e012c0188ba1074230240118b2d16d600a41a585dd10761914637830901f2121c0d780ad07d102ee1c7808d18b62dac1d283ad18ce31ac17280290bb217541b784f7041e13ea03bc215175501d6319882880ab3afc14a40539c3a1594195403989a229a2002cd6b0d6e1b5c35c86750cc20144002803880a3111428f8d02809f10ac0ba844708b9013602281f48073000c6988039123a1d0c1e383c907d100e600183d907820efc68d40059ad61adc36b86b90cc2074c2908171196e15141ec891c8007000c02686b9083600e437882c3000900e6001804d0d723e9c3a7803915ce03b2026c71b009a17ac01c804f00a601443848d6f0e9611bc08a89bc80a3013401c8051035601543a583210c7d0156026807500a3000c1ea86750c521a2c01c805100aa0a541478b2f017e151c2a485430e5201dc187874b091e327c17e85b5027a10443a2407583721bca026c73b009a02ec01c83790e363bdc03a404d8242013438481ab0bd600140278053043e099c08a86ec809b1c242f58005009e014c026871f1e421bea026c03908de13fc03a871a807300e400182790eaa1a7c35040398eaa000c13c869f00060014167802b01be1d3c01c853f0a8e16a435c86290e96385c0d5828f0e3500e606f874f00aa014c28185190e96000c00282cf0056165c026857908da385c2708e7103be0dc42608c531aba0c947d980390a0214ea06fc05500a636ca01cc00304f201540298cbd0a1630fa002c7310072037c0018085000a35ac265827903ae1d3c26a8700807300e400280031f4e1d3c738831901d900e601c800300a21bfc34a86fc81db000c2bf841b027100e60028003083600e4002800301da15fc0028139800616747d384cb04f2130c3a740ed8006325c37840398b661cc4001804d086200e406f80850e95037e002841b000500e67c684ef1e7e2914645846f0071001639886b901be) (q (ReplayFast.packedGroup 6 0xbc6b2801d00e600e427481e680e700741b18af3003a0d8c1ae805b00e60564546407380b6007407b83630202017e52b8a8d162e2afc5818a3b0536026c1288393038100e613b802f807209640178f3a807315342aa802f054a00e202dc05f00b60964039854d0aaa03d202fc2d501b6007202dc02f19ad0076053808f00be15e42a8854d0aee028c02d801d005e071c2b380d1153a028439584c501510076047801c815315dc4df8f511531016e04780a30aee00bc2bc805a8147023c02f85771f8600740178d330c92381425f8a33137d0076017801c811f029c051830f011e2be4054810d018902a67e185348147029c02f80a305fa16f42a885bf06ca045c0868af915062bbc13c84571e722bd406b845105b23f0a051c0a30af615e408e8067189e26a2051c57b0af2047436989f0814316fc15780a104e6060c16c408f855e2be202fc05f01a216f45128f250c2e0e1202fc05f04f20d6c592405f8af215dc02f802f00b7237402d808f0af200bc2bb857b0146282449589f51c6e2342051c57b00ce15dc2bc802f11ba15b4760408f8af6019c2bb856d1d821fca02dc5790aee00bc2b381c704fe061c480808f0296016c7888aa6811f02fc2bd80670aee15e446e89c880bf0dac02f80a3011e0bc468782e90af215dc01780a9038e02f2054c0a91d762c82047c5bd0711017e1b58fc30aa21534047805f1b35035e2a883ae81a3022c0408534818b09e459240bd8ace2a82050c5790aee071c16640978b7a080a039c02f007315dc15b8579038e2a6c08982c305c100762bc85770b3100660818109165a04c2005c019003a38bc00540198032265200ec00b003a3e2c32a401d8032256400e82c31389007600e89930032256401c801913c2246400580730fb638dc06388bf0a3a203c4f240738032002c2bb8bf513ca10fc22582b515ee3b4201cc1050015006601c8019001604844c9883b09a223cc005883b0242264c26c899680c7129404b403980c601cc4c8800b101e00e2039c8f30016048401c80630b6237d413d883b132615dc6578435131a002c01c82b9077a288449c87bb0562031c40282de80c701cc031897c80e701cc2d8803912fa002c0908df5057209ec05040739076002c09089930b6200e42bb88f3037232bc689800b00e60acc2264073859e301c75d818b1f8e2f5a031c83b001604840a280630356002c090899307c6161c01c80190b820af4118822d131e23cc3dd873500e611241e180c50c523dac05e40c58db6345205ec4630d1619d429584c70d62183c20580c5050e0b940be407393220de40294063801616c401c8577195e1eec23d898d02f2263c64280c711e500e641d801d132600e4440801903f500e641d800b024200644c984d106e6228a00ec1210015006647980190b6a002c0908993114620ec01c86890dae143c40e800b084216d42bb8a51126a16cc4cb8991080e34e200cc01911e6002c09089931076134410c8938803320ec00580190242264a00cc5b50aba23ca005c01d1326018c00580190182068a00cc01d132602cc4cc801904f200744c9806300ce002c17d8e2d1eda02fc1938dc9017a3d32005c019003a264c03180671332002c20d86b90d7618a403980d11d5a0bec05f82930529034603385b504f215bc3258e2d064203444de81ab01ae2642039c06300ce00744c981a308460c8473c89148017006400e899300c6266413c800b0b0a167435c86290166019c0d18e7305f5018e4cc801900e600744c982790ade050420d86b9016618a422a80630a261e1438688811c5622f436586cd02ce263a031c99311fe23043ee8e2b1076278c0d980628283266400c899304f202cc00585850b3e167435c86290282144c47f8e91107505064408979165e2a0442d88bc817b06ac11f4073803a05b44c9401d803226642b780bd08361adc36086bb0dae16b4039841d1ba214443b0801d0fba263c2208e4d1452013c22d83a304aa05dc0a0401d817a23fc20d86b90cc218a4345827900e200744f18e39042a37b200ec76104f200744c7816713d501ce4cc8019017a11fc0eb8999003202f420d86b904f2263c2c18073055223fa039c69d0d1605fc40e40198032264c4cc811d00320a6403982ab0f76266420d86c10b5a25f40bc8a29131d0aae4cc899303460aa67b9883a834b091c0d2407380e60aa421080670af6336a154c99900e6263c2208ef51a1501ce4cc801900e6228a14cc019030a075a10ac3d70b7507c61de843f0e5e350a0c2c43901a70af4038893503e200bc2a88b4b042a3bbc0c280d30cad07c613a81f080e702744c9401980e60a64479821113320aa433c80b30556242c00c42ab9332106c35c862910763a6c2a4846f138e2642154c0b308de26644de801980321eea14cc8a302db02cc4cc8223131e25f43dd8fc7088210ac6854073889a01cc0b68903044622020b6c99908de0a644de81ab00e611fc005861d02da088c32a416d899620ec261816c853301cc23f800b133202cc14c82a903561a9c00088810f0a38ac45e42a993323fd41118e0312050a6623f82c3001501ce039899908fe002c2c284cb1076167435c86291d2223ca039c9990532084423f800b08de0a844888073192e082448a42a188de36041cd429988fe002c23789bd03563f9c265861d11e50a4e0d9883a8503) (ReplayFast.packedGroup 6 0xf642a4822f009e031c10380bb8f1e18643bf404f8b36099c47f8d07048500c635f854b0d7218a413c856f06ae013401882f2809b259c3d58f7f112900c635f854b0d7218a413c81d519ea3a447b7818e801302842cd846f0012088c0008cc106660adc018860b1386318a004c0a1018a1384004863f0b3600dc0598a2d002e132c110859d0d6e1b5c65b85190bf200cc6c94009814200dc00580670b3602cc23780c509961384110859d0d7e185436085ad05fa064435c8661002e350c31483570ade1aec32586750d6e1b5c06b8009000a034428c875306fe0d9c24d84ab081e271c52485491ad21e7405d812f1395002644a88830e1e0022002c017043606cc0d681b5009a1e74524804f02ee001206bc0171a861be440f882f0013002467a40d1996e005a062c0a108de03aa05ec6b70dae32da01bc0a1006e031423789bd0936077201bc0a1017a166c05980d1086a0bec01b821281a300ac05080c509c2148c7dd40c5803a028418a859b017a02cc7f88ac90cf2033406285650abe15640ce82fa818b3f9c05040bd8142166c1338001019902ee03388e519b2239a05ac8011efe1da2054c6c10b5a082421f8b830edd028608e808f811e0a7a04bc01d17e90026211843f196e331452482cb05920e8c1da816f027200242ff8125081e103427c83c706dd023e0428097011e028414280a9010a26a2054c00b0b3622ac67981d2814302144a0408f803a0ae404786c50d8216b47de4097810a23ea047cb8f002d01e600e808e80931a14524840f025a1f8a018c00b0062134c26b88488063132c35381ab001626fc18784df106a380c41340178062005c4c140318092138c018401791f20b0c04b8049127e3a2c00b8e3b0996019c0dc820f08960acc23f80a1038e01e460340a1803a00c40248439012e24fc74580171c76132c03384d9126a26ca04bc0a9009301240508031136a025c0158f61016a2752050c9b5023a025e4da80a1013a025c0508513136a00c40ef8747036e26c2050c0311152028406089b0814300c44548097136a106c35c869d0d160c3c2bf817e812f025c45489b5006226cc7b0809d1361025e018809712a626ca04bc0971362019c4da841b0d721984314868b061e15fc01888f9133a16ec70a826f0a9238d204bc0c10061012600e80310576329c02489b5012e021420d86b90d3a1a2c187857f006205fc4d94049803a26d404b808500620aec653841b0d721a2c187847f079a335402485e6812f26c42218030811f0aec65340638606002a018c03100c6025c474406380c60484018892d0f3e16547458e2f19ce247449789250646002a018c03100c6048405087f5011e02d61618970811f04840bc8e8b13ee023c051c0c71909028603180a10b2a3a2c7178e3b19ce019c265800b002e028c4ce83030a820ca43fb40a393de03743f54017802e219a050c031058624fa04bc2c3006300c44c140638062260c4da87c11ee205e436286c10b5a28a44d3405f80020ce2024c8d309922832018c0630062025c4da80491152017c04b89b5099226c2024c887013a24b2018c05f012e26d420d86b70cd60c3c0f480730142012405180310366230c03c826c8147025c4da805f08361b0449280a31239028621a84ba812f017c1588ea1020a002c050810500ce3a84005805f186a132c15880a908fe112c76b820f012e27bc6e5885d13f2230c0dc8331180e318416080b4812f017c0828ea1001602a40338c3509960ac418180970a822102054c1211361018e6ed805f80be23e40318931015202ec3fc8975141e10944fd8285018a235405e828500162cc429585110d2e284c57386a510e211e44df40c5818e14540dd864e817b0c0c48940bb8152017c47c811b0fea38ac4fb40a980be02a408d89b08153017c47c806312ea283c05482b9141e24c44388e85017611ec50940bb9f0e3344288841c8153018c46a89751d0a1454073887080bf018c4da857f11f2018c4988223015209e405e82850c3a06fc6b580bb0366017c35c40bd84f21ad444c870712e502a6111806301520c8444881bf127d02a636286b90cc202a42658ad3050a187405d81b3009102a632682a105fa1ebc61e89608147088c6e285f50015018e750800b020a0ad403180a1924a247403381211dae24b4191892e80c7048403180a1140a25c469687f48143041409089f680c7041403382b51d42002c05089611dae27e4267837311860ae4031885c8143041403382b51d42002c18180971a3e244c0dc82851061025e3f583291dae1fda047c121140901ce2778fdd1e7e139418c847108de0bb47f1405f8ee620347bf886e80b713dc1af4039852e046c1618984803b016c039801d020203dc08381e10a9a155415680a0803b028c00e803906c614f201cc039011e025c05f80a300e600742bc85bf0aee2a94592835d0ace08e408380f704be2a3452b815700be12dc54f4039899600e204bc073021a025a051c01d0b7e3d643e78073021a2a9404785790aee159a047c073020e023c28c843b0146340a050c07301ee043400e85bf0aee0282051c073003a16fc2bb830f1eb5028616d8d74812f040451d408f80e6043469d4073803a01cc06d853c80e715dc2bd840315e5016e00e85388073007429e402f8c46258a00ec01d014e025a00ec01d0b7a386a00ec5bf00b6)))) (q (q (ReplayFast.packedGroup 6 0x3400b811900161a2c66a8603018626b2011c435057a01c40118efb071a006c17e88db03563d8a011c071086a1a2c05f84c7071a0bf45608096803b047420d86b90cc2046400580171d96003434e868b061e01ac4d185110afe05fc3f084a0801b0234006811d061e106c35c81ab1ec60bf408c801d0b8207e200ec06b023a0234006841b0d720c3c0d58f6305fa00a408c806b08fe003400e807d0741007656181290cde08f423e80690a5100461a1813b1e79003608c847f0b360034008801d0c0a14f200ec59b00d60464006801108fe08140958057086a0de41bb8acb1eee01bc1bf8d48802301ac08e84350b62386c008869b1e7a11d4115820506ee02147e7401180d6047408c827d00160c3c23f859b09ea273439c834e801b04b4035800d030a04640058263023a106c36185cf0d721984035847f0022005c765897f05a605e409740118b6210c41bc811b0fe23cf400e801100a608a405d400d825a0464046811d08361adc187806b0b3615bc5a5805700ce02a45858131080a0dd41bc811b003a3c1c2bf84030022008c2cf8c131902321c3c981b1090200341dc8289083104c608e830f026230240868c128263047420d86b90cc2046400580171d9602340dc883c81530464005808d023a106c35c86750cc218a423f859b09ea3cf423a836706f2005c765897f1bc606e4054412d8b620464035847f0b360ae413d8f2b01760e04095cdd30a79046608c806b025a023408e841b0d720c3c0958f6305fa331c098801715fe106a098c22b002e106c35b86d70d7219d43148cb7051e14642a48a5b039904ae018808d037204ac41e411982620464018808d023a106c35c868b061e33547cd84c682630464018808d023a106c35c86bb0ade06e40988511093104c6431852b0ef104b6035811d1bb604b4046811d08361ae433a8629061e1704218801702623d8c17e8917070d04c608c8031011a047420d86c30b9e01ac0d581b90482098c095876f1c6225fa095c11d0836046404681b9025504b608e830f08361ae4046838d05fa14bc08c8031107a04ae35c852b0ed50466046811d08361ae4345830f00d6046402c81ab14620bf4650411980d600c4046811d08361ae403882bd0d86173c33080bf098e06ac5a58263023204b4062411982e6061c16980671302298c4bf409d898e025e0dc8846811b046404e811d00d61c7404b837902363cf400e806f006a1d5a00ec4310b620cd41e88f1f05de14dc3088559011a00741564097823a027400b841b0d8216b435b866b0dae32dc12a809708ea271c1e188f6812f005c65b8ea91fde025c5248cc502b2026c0018043008e0fdc390411b840a2baa08cc06b030a027608e830f08361ae434588ff15820bf42f381ab0d3a1444035846508ce21fc3cb4097802e23f478088f6810b10d46f8406b813a0464457847f1e8e21f403580850232106c35c830f098e200c05f852f05fa046c04b88a500622a1c095800a812f031c1048781012e005a08dc06b010a106c35c86610c520c3c2b28ca91a8a1e0409888a4823315fc08c801700d6021420d85110d7615bc325411980d60214187841b0d721a2c66a851108fe025c7db877c81930b4400b406b80d6046c20d809d11421e040bc842b0d8216b451488a680d7032404e814100d604fc2b7806708a901ae04e806b0192047420d86b70dae1aec09f856f02820464325801682831444457411987961a742b78455115e053c45640c9827e19d433080c90062019c04e88a503e2005c66382fd03e9032604e84f7023a0c3c005870b0192229408c812b802e04ac453413f8d72106c08e40c38d6e19ac36b86b90cea3a642248255018504e65378017026e340c12a80c30f122e0c45b40c387863d4c67880c3192104de21f8016826312242168714825f002c3de8ecb0f85049e09383b0825b16e42d888db1e1a0532093c5b90576061c4a18233024e0532026c2bb0099049621186b90d6e19d422a86d7192613e472641178492094c0f94113827e191a07ac03100cd03be00b85b3018903ae51f80e7938e005a06ec41b0011007600e81a081b700740ae40d7803a095a05bc01d016d034600e8f22818b007465740bd803a3a2205dc01d0b8500e600e856a806f39743e240318d4600dc0188f85086a0c5c5b1813710b23b1405d80bd1dce047401c40bd803a336a05dc317086a0e143ec8f8507fa07bc0b2837b0ac2058411a8dbc807300e470f8df70f6225ac4a781791a15013e05e841a809b007451e4037862e3a7c568403187fa0c5c21a81ef149a04040778ab6801302842cd803700ce02cc004827904ce35ac35f854b009a11b401888ff1602144c027403184f235ac35f854b0d7218a403380bb04b600c44318683101102ee13c8b0101761ed429682068177144c05d8764816b10c400b404d8142013427080ea809b02842cd800904ce09e401b80b30ade15fc2ce86b90d7e152c062826b0356013447f821f016a03447bf8d07046d034605986190f2902d63ff8f7f0ecd013613c857f0b3a1ae4314856f009a2cbc05a8836809b09e42bf859d0d7e152c0268207017600c67158030809b09e42bf859d0d7218a4033856f1d220a540268b01018e144c3da40c5814200dc004859b01660bf42cd826704f215fc2ce86bf0a961ae4330862900ce2c0411280311d5e) (q (ReplayFast.packedGroup 6 0xdc0158a0712d61354551806f009100ae002802b0a9e326201cc099026900de0158037000621dc0024037801a00243e1841b0d721984006899f001a36bc4d4402b902a106c36085ad061e003400e881b000a084400184f7005627643e9875f13a20724028842b088232642048a291cd209540b7402b883600343e186c10b5a00342158179011900a6596812900ed0026004800d11f5002600180050002002464c88f6801314641264005801a002447d80290006002400e805308de35ac35c86bf0d82198430a85ad005618fc4de82fd00ce00e458080370076246c49080050e4a326201dcd4307b2005c1dc82ee8073000c0158b8d08de26f403380290b3635ac35f861500a62c0401b823f165a00e201bc009000600ac5c6846f001626f4014801d1ad61adc335888b11060c2c442402b805235ac35b86d70006277c1bc801708de32dc28c8ec311662a22014c009003a014c006830f09aa00a44994009803a014c0068009005600dc26a87fb1c5627f201bc053006e06cc0158009001a019c6b5861d1b921ae435f86c10c5218542d68e9b0a9200ec0ac8049193211044668117074639a404d81c080931fb406389f0807700ac033800d0012023201cc21d03ed00de0158009003a014c00688d70f1a231426a825a8057000c004801d001a166c018800b10ae13d4050802b11ae1e343d38653119e0cc46318c81055e042c1068bee805700240e3803101ba1ae4314859b003a13d442b800d0006014c0d98295017e3444018800b0ca626dc60783311351002600480530366000c014841b0d7218a4147854908de271c00b8379086200ec04f8388801300ac001846f0012106c35c86290cea00dc4de84350642277c5168de9026e0d9c00b8a6f081500de015800908361b04039800b00ae00dc3c38dc50f1100de12d88a48057015c001846f09ee3cfc0058d6b0d721adc36086750cd616b40158321145a04e2015c01d1ad61b042d6800309ee014c00680670056231c3c388b50e1e0b9c2c08b830c762c0422f82c504d205c420b402b803a35ac36185cf0d8216b400184f7001a38ac3c787830dc62c04028817b07d60b141638122803b00ac00e800d00062b9c047402b803a106c35c86290056000c34d85251f5e005c01b828d05163cf402e8367050615a436085ad0cea003401c822700920a4447d4049801a02fc02c8ae9009100e600185250a7100de00185251f5e005c015828b0d36106c35b86d71e6a276a015c00308ea165c2d880390772106c7e680e6803b0c6c001c003006e07a40018097005601ac00e80030446005c01b841b0d7218a4015800305f6033c05f81ab052a013c47f851b043d00f618e8a39007a1aba015c02b006f00740018223001300240148ca91e7d00ae0158003003a088c20d86b900ce00dc2b780cb08a900de2cd844280570074001822308361b04033859b11fe016c4418705005601cc0058dc5110900ae059895701390076001802b08361b0404280a9006e030c02f88f50f2e1c64478801d1b8a23da061c8ff0a2621f201bc003010a02a406180010672000c054802b08361adc36b80eb0f8e07a401b84410f7d03ae04285b50056106c36085ad1c5625fc0bc8a291335030e06180cb84f2066c12d88a50a26268a061c02b08361ae431483d28153000c04bc9570b3602cc3898097013b3f7458284710cf211cc6ce8020812f030400140858056077c015841b0d7615bc033864b00d6005a037c031001101ae0018031064210bc0fc4003800601ac00687c280d701ac13c800d00de21fa035c00d137201ac04280170b6609e404b82b9086202ea04bcd6b0d8216b400689a9001a11045c18984810b09e46b5800d0ade04944d4406b801a1f0c001c0030142002c035800d04f202140d58439012e019c2118017135216cc1e589b90ea2064c05e89b6812f0034050841b0d8216b435c862911f60a5405f8a7102e6023651489a8810b01ac0068059017e23ec71c80d5133d000e035800d000600c4038805908723cac1c680bf00560bf420d86b90cc23abc4cf400380d6014c04280ef08361b042d686b70dae1afc30a81ab069209e40068cb71492331408b815901361d240014085911a00aa035c06b001a09e4037820a80d700340358031011d01ae006856f08361aec0358f4b002e01bc325406b88360034035806f9372144c455406b8d72014c2b7845500d3003445588fb001a032c4c24057861e00a2029c00d10862064399805700a6002420d86b90c5201a40d58295017e0a3c2a4843506420bec0c480ea80d3033c029c73300a5015e399803100a720643b58e2b107900a603980088047049c675401d8d86173c36085ad02f22e0c44d82d3072a058c0d2400d8232002c046811d08361adc33586b90d3a18a4345830f00d6084400e8431004616d417f8d57035606f4006846515820bf42338029147e04546f480bf06ce0a442a18289049e010c02383f50e7d00a60338022801b0474187808d001a008c2da80971aad008e0298023001a26b2011c08d0046144474e4023801a023408e841b0d72027408e841b0d72198408c800b1b560074006808d061e02fc4d18097147e0bf47b1401d811a00a40dc801d00d60474187841b0d7200340118057108e014e288805280af005c213876a80a7077c08e4029823a0c3c20d86b9011a) (ReplayFast.packedGroup 6 0xf6031803d197e199428b804f08820132027c063103203a4591404d91161624045403d904226ac0fd88848033000415a80370076018c05a86eb003210fc62c4019800200ec032803700c602d46a1865f0ce6199428b86eb056a3b5c23f802300820e0c79587d7087a360c0888c0700321df201dc00100461e7421582b51dae2484559888303f6207a01bcea1000100ae76b80008047041400040218906361a00bc441135500462738000801f050c000400d800201944e18c5e801713cc0004003824200060018001064200c40ee4003802201bc026802b000610fc01083c30b1236c47f0400380ba003c0088001006210d401080030ae20274026806b00de047c7f085891e3a19fc34085110c5217c42fb800d07e2005c79e8de910ae0bf4005401180ba00dc0118001002200f429381a6802300040188023006e1e9c00880210dd610fc630810d0d52156c12e885709ea320a01bc02312a60002011c001001a008c001851108ca00842b8800100de015c054809d006e001473d82fd14da12446478cba806f192c2fb8f528057003c035402180760084000843701a6008a010c0030076017400780570a2a06ec035802b00aa000403780dd0132013c16180530846035c0028e7b0d6602f4188803700423e4404281fe80ab107c073811680770004018800300aa03a401d4055800200c4007808f00d601bc06e809900b2003479e811f00aa02741b3867c80b3017400184d9007501560a8803c806f001437480d0801f015401b80010d96000c28a8bf3001e003479e807906ce005c047806f087e19c2007c001011a00dc3658097000600c4007803b01d23832007c001011e108c007403d886a001400b806d002e014201bc071006e0004190805b1592016401e81dc80b700dc067800080b3000401b8f7b000200dc02c849b09de077202cc03718f60002028c005023100de001809900020f5401b84d100be215a01bc037000202340754037806e000404680310132000c2318097091a1a4c2e681c709ea02643ea8155181e02ac06e8b2f00e500de000808d055e00c427a8857014100ae0188000803b022467440018246014415d802b00ba048c00e8051055e02cc0338da100e2000420e8cd1051e06ac04b84ff08c201da015c0d701b602ea00ec05d00ce00740288071000200ac0d98059006e026c6be80c0806f0144038809700ce368400089571d8200da015c02b00ce000404389c88057019c6d0805100020aec266806e803b007401583bb00a2368400080670d8e133415d805a80a301ac028800100de0b0c066412380a2368402e808f00021074331808714ce01ba060c0cd006d0006060800101d7000c28a8056818300040018511001a01c409180511dee175c00b40018002003428980eb0182015a075c0eb024701740378051009a031c533866100d619fc7f040eb80020034289805580e2015a000c05100023d84037805d010e015402b81b30075000600086f506361ab42018099007603ac64080dd00dd047e0bc804c823b03a472540779bc201dc364411b816a005c1c2408b81ba334a043c04d018e014203ac08b0102021c3554069827a176202dc07500d1016602d80590366007208cc0d90191045e2b8849e822b001406c833c8217042c00480eb1065042e41a80e912ed03fe1a4833680170d4c00540f3865e002a077c34b001503ae26b800a81d3137400540e7869a002a06ec3310015005e1bc801681b710cc00b40d9885e005a06bc5b3002d03560f581d8819b10a40d740cb88520e42061cbe30b4e2fb205bc35b0c6d02ce142805280530ae41118029094d02365598dad057203fc08580f280e336b40838ab280bf00c400e402380be0af457e802300062fcc038808c810b047c00b407180e210dc15e800d0a2201bc05986db1c9a02142cb80b7002e16cc1e58f4901d202f406d86b31cf6047c77483a8816f10dc06a85aa816700c40058071057a144434584550846005c2d983cb1e9203a43598e7b1e26047c17e80d71582133c04c4003800626ea055c003040102a600189dc8143000c130409d80063c4203ac00300e9026e001860c8133000c4df40978006159a047c003176902360018ee6810b000c781407780063992039c00312dd01be00189ae80d7000c4c5406980061dea02ec0031201016e001892280b3000c4654057800622c2029c003128d014600189a4809f000c3ad404d80061f2201dc003109100de00188d08057000c436401d80062192007cf4b002d003600189c08013133c00540058796005a001c005001206140014009801e007400689b7001200ac0078053001a3e9c35c8ff311f500260078009001a2502015c00f001a22aa007c59b000a3d840014009800a000c2cd8f61001a000c0028439009a002420d830f003a014c4db874900d2076c4d4841b0d820c3c6e2816680130014004800f00260c3c00e80030b360ecc01880d909ea001a004c003000a166c1d9830f0062002456681a903890026006801d0b3613d46fb844b000e3232002c003001211bc79f8009000a000400480050446014c00584df00060024066801d1ad61b042d686b90cc2019c6d18005038602ac237864d0c160bf42d8859b007615fc201897f190231bc3ae82b7016e05e431d8b831786117c134826502c60e5423b81468013002400e8053001a))) (q (ReplayFast.packedGroup 6 0xfe40294005807a0ee40298005078603640068bbf006a001c08a4009858600dc14285870082010c03b805300c6002423183bb06aa16d45274043806e01040048463050a15d42c384a500a6037425986970d620ee41e180d9001a00fc64040418a320262002c05307860eec03b8079022a001401a8c8107da2f0a01ec07700770eec029403780060a5c055400781f6001a01ac0f1000d00ae07b8006804f04040034025820e001a00fc095000d00760468006802b022c003401380d2001e0158007002603e458f808f165a021c05082a7156e29d45568563051602cc787807f0112007439c804b002a0da41c38a1b017217f2003c013007e001c0478003165a0142003c013007e000c033802b004e001c00f8057004a38f4019c2c300a5009601e88fb00c60f7c32f866b00760b0c220804d00e5007e012806700aa042c00f88e70f2a01b40bc8c84803f013c00f802f92d601ac0bc80a2804b019c02c884300c60f7c33485cd01060112003c0270056019c019800700b2009401780c7103100be3b887770eea164406e80631ad900967b28816800f0094009802f006a042c003402f80ce132c01a8055005e018c01c8041006e239a020c063018e14bc3d6866d01ba162442a403991da031c3d9403583aa0b5c47e403383ce079403f8a72804f023c009401f8fda38f43d8401b874200cc00081ca8027003c0018049012e01940438013188a14e425a8d41004e317c1c9804701de315c17a803505ee00040e58be71f4a02ba009c049004e029c3a6804b18ae005407788ba801b04ec31b80c88003007c03f808101220294053809f001e14f41a0804103ce003408080f70036004c01c8000803700340808041013e029403e801b0c3e04541e78f29155e02c2006c00f0102010400f834100190106043809500c900e601c8b89166a2ef40618bb28073010c01c8c1b17362d640608c2c80730a6c01c8b730be62e9201cc29b04a205640778393019a05d40b581c10082184c06e8b9701aa2e72000c00117c22e445d48bdf0726091c0af80ad053605a2009c0a517e2027c5bf805d002604cc0678c7d189a03cc0238038819f03845e040cd98f22e8c63b8c4b17d62dbc061c04701830e4c0998038817b00a43f240bb810a026a000c0c3000102de2348000816b0edc00040b38546000200cc0191e1102c600c87b88157006414f40a9803207b2050c0b1000102761ac80008137339c000409999ca000204bc5af000102561598000811f1004000408d8b4a0002045c5a30001021e2ca8000810b164c000407987f6000203bc01912fd01ce00c890c80e300644c4406f80322762036c01911c101ae00c894e80d3169c000406582920002030c0191071017e00c89868043121401040418936010202ec027021a2e9a02dc0290fc50166014876e80af0064161897e80ab00a43d5405380322602022c0191ff500b600c848a804f00047278027005a02041d0402d800204840008053004a01140138c6907fe010416081c718aa0cfc1088c5d05c603e40818b2d021200cc5db8b9f16ce2f940e580ad005a19740c6806880a700040138ed702a5009e00081211806009c000801918d20ffc596810917ca09c4028ca1b006a1af437b8217161d009e6018c690422009c6218b2d16ce025411d80f9020604245db8b9f17ca199c03082970bc2067c2e98025048a03f2013c027165a2d9a013c0010422300c63480271dae09f413a80f9020604243a6804b176e2e7c5f28c5500260054056865d03c60d0c2ec802518ba0b8c0ad40058002036400281ef061a17240cc8f2500a1012672c8000807f0ffc000403b80323bb2014c02900321db2014c83d003200044cd802912fe04847178441170619fc34086290bee267c47a81b9051e268406e8cba80530654000402392ce1364472401980020ad4014883f000200a401180671d4200ac00c803b10c20484559885f101200241b9403b800200a401180671d4200ec01f8121009100fe000803f0b2200a4750802b0076006432f86690cd617346f987770882013606e8dde807f000401f80291d4200ac01d80190046013441788350ed2039422080dd167a36ba026c0010242000461a84cb0052008c0338ea1005600ec00c804d0776012432f866b007a110402983f1041e0374439405380522acc401404d800200ac61a84cb003200a4011806710c2217c5598373101101260268018807f20fc014c001024200040148ea1005600ec00c802309fa129c029805505fa340435e8c01007e2e4c02480dd0ff6347c4fe4055800213f40158ea100ca2ffc0848c0301de300405b8ccc80a7043c00c402980023a840148001003206e47508053004601945ff86bd0dee04243a68035165a2ae40cb405380023a84032806300a604240818b2d01f22f5c5c98b4f1f2e2eb2029c0011d4200a601481c6809f018c1ee40498032008c024404d997e36bc0318774807b161c2c489aa8077138c00040378b1200ea00cc00109c600dc00c8f8b0001006603880010032008c01e8121123d00f60008019007a0bf409089270f4224cc444884b01ba10b41dd85730882377c189866d0bee23fc33086750d020f6c14e811a807b000400c84290242249c499884b0077110404540198002008c03382b51dae00dc01d8063003200f46448ee11bea23fc06b83bd0d21) (q (ReplayFast.packedGroup 5 0x6c005801f001200042b980150586003404e8085003a155c2be8025004e005c75c8d850a2a00643d94009803e002400180128013000c00440018036000c0038005000202ec0074001800e001401580010a2a008405d8022804316c405b8029018a0082015c511000300ac00a857508aa0b0c016801f000100b6003800b0da10066062889c800f000c003801f015500261618010800f002400882c3000d002600f80110496007c004801b002200640dc80e90586005400d800501da383444e818512f5006600f8018800300044af402b800201da014c0010179008e0008a0280430004463400f800227f2004c0090f86007c000800900b60044161802f0035002600880090002019c00280bd0036007c00c800f058600e200cc0050301002600080b70036019c00c80090a22047402c40198002019c05b801b00c6006401180290ef2031c010828080530004031806700361444140894b1575008e00080670d1a006c3bc8913050a007c41b40198002018c03380e90a8213643e340118032021404d80110032006c03080b701d201c47648007803e001a00cc00500bd0046002806f0022000400d800500de007c035858b050a021403b8575013a00340298067077611043688e4d0196201c35886dd01de21e2002c0030032001400f8940803300dc002c001000a01dc1618001003e24ea002c01f000200a40118f9f0036006401184d1127a001404d80f50aae083c062888e800b00142c384d108c6018c06e852f1d1900a600d8019005613440dc84c708c6285c007829506020c14313862f0b42161c0168a63005100b62ba828907821062015c1b901bd00a636d8697000a171c25784b1073e011c0e8811301fd006600f80188047118c00d8023077600ca011c0050b1e0a142ba86b105861b6c72680528037007c01640158002019a007c0e9009d0006018803f001e10d4013873900f600040e7400f886a009c0fe400d801a0044367400d800a02a2003c8df001e00fc0088085013602d44158067037203a40118e0d00c625b429786d0800b1b3c00584a50a36001400f8007001a2512003c01f0032000c00f8005000e004e125806a800f004c00f800680271b3c00a800b0d9e004c001801a802b1b3c00a80050a3e148404d8013004e00940158b2d005203745ed8bb116a6024c0714029972a2f645d78b51015a024c0ab8168801b0d145848074801300a43f34007837200b2002c005052e00b2002c2c3006e00145108297003100160028013006e0a141dc803b00ee10d419e81ef017e0bf4586860f00c100161618009095a12a401b8463050a15d42c384a50b8a0a6c00286b10cda) (ReplayFast.packedGroup 0 0x140018011000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23156 : (runProg 6 (evenMask 217) (s23156,get4 s23156 0) p23156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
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
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h31 h44 h48 h63 h64 h68 h76 h84 h90 h93 h102 h104 h107 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s23156 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5058 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1050,Z5777,Z1050,Z1050⟩,⟨(R u76 Z2288 76),(R Z7524 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3447⟩,⟨⟨(R u71 Z322 71),(R Z5196 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1229 u84 84),Z6308,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2567,(R Z7828 u44 44),Z2567,Z2567⟩,Z3760⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R (R (R Z5338 u29 29) u90 90) u93 93),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨Z1720,(R Z6636 u104 104),Z1720,Z1720⟩,(R Z2744 u61 61),(R Z4167 u84 84)⟩,⟨⟨Z787,(R (R (R Z5512 u29 29) u93 93) u107 107),Z787,Z787⟩,⟨(R u102 Z1959 102),(R Z7031 u44 44),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u57 Z3020 57),(R (R Z4923 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z5079 u84 84) u90 90) u107 107),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1100 u30 30),Z6052,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2348,(R Z7591 u28 28),Z2348,Z2348⟩,Z3534⟩,⟨⟨(R u71 Z362 71),(R (R Z5222 u29 29) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1377,(R Z6382 u104 104),Z1377,Z1377⟩,(R Z2611 u118 118),Z3806⟩,⟨⟨(R Z646 u93 93),(R Z5377 u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u102 Z1755 102),(R Z6690 u44 44),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u63 Z2843 63),(R (R Z4277 u90 90) u107 107)⟩,⟨⟨(R u65 Z851 65),(R (R Z5546 u29 29) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1996 7),(R Z7135 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4946 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5107 u29 29) u84 84) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1128 u118 118),Z6168,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z7683 u44 44),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3632⟩,⟨⟨Z446,Z5254,Z446,Z446⟩,⟨(R u31 Z1559 31),(R Z6436 u44 44),(R u31 Z1559 31),(R u31 Z1559 31)⟩,Z2661,Z3863⟩,⟨⟨Z687,(R (R Z5425 u29 29) u93 93),Z687,Z687⟩,⟨(R Z1814 u67 67),(R Z6927 u104 104),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u57 Z2940 57),(R (R (R Z4387 u29 29) u93 93) u107 107)⟩,⟨⟨Z897,(R (R Z5582 u29 29) u93 93),Z897,Z897⟩,⟨(R u57 Z2093 57),(R (R Z7283 u44 44) u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u126 Z3209 126),(R (R Z4971 u29 29) u93 93)⟩⟩,⟨⟨⟨Z268,(R Z5152 u84 84),Z268,Z268⟩,⟨(R u71 Z1174 71),Z6236,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2507,(R Z7751 u28 28),Z2507,Z2507⟩,Z3708⟩,⟨⟨(R Z515 u12 12),(R Z5314 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1659,Z6512,Z1659,Z1659⟩,(R u120 Z2693 120),Z3885⟩,⟨⟨(R u7 Z723 7),Z5465,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u68 Z1860 68),(R Z6982 u28 28),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2959 121),Z4497⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5667,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z2166,(R Z7440 u44 44),Z2166,Z2166⟩,Z3378,Z5013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5063 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1072,(R Z5805 u107 107),Z1072,Z1072⟩,⟨Z2310,(R Z7529 u28 28),Z2310,Z2310⟩,Z3471⟩,⟨⟨(R u71 Z330 71),(R Z5202 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1245 57),Z6328,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2579,(R (R Z7844 u44 44) u104 104),Z2579,Z2579⟩,Z3775⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R Z5344 u90 90),(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨(R Z1735 u38 38),Z6650,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R Z2766 u118 118),(R (R Z4199 u29 29) u93 93)⟩,⟨⟨Z798,(R (R Z5517 u29 29) u93 93),Z798,Z798⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R Z7049 u44 44),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4928 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5086 u84 84) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1104,Z6080,Z1104,Z1104⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z7595 u28 28),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3564⟩,⟨⟨(R u71 Z368 71),(R (R Z5227 u29 29) u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1391,Z6392,Z1391,Z1391⟩,Z2620,Z3823⟩,⟨⟨(R Z651 u93 93),(R (R Z5385 u90 90) u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1762,Z6704,Z1762,Z1762⟩,(R u120 Z2855 120),(R (R Z4315 u29 29) u93 93)⟩,⟨⟨Z859,(R (R (R Z5553 u29 29) u93 93) u107 107),Z859,Z859⟩,⟨(R u71 Z2019 71),(R Z7198 u44 44),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z3118 u128 128),Z4954⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),(R (R (R Z5113 u29 29) u84 84) u93 93),(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨(R u7 Z1139 7),Z6184,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u63 Z2413 63),(R Z7696 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3645⟩,⟨⟨(R Z461 u12 12),Z5273,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z6452,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,Z2665,Z3873⟩,⟨⟨Z700,Z5431,Z700,Z700⟩,⟨Z1818,(R Z6936 u28 28),Z1818,Z1818⟩,(R u57 Z2947 57),(R (R Z4397 u29 29) u93 93)⟩,⟨⟨(R Z913 u84 84),Z5609,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2102 57),(R Z7303 u44 44),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3317,(R (R Z4977 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R Z5159 u84 84) u107 107),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1199,Z6252,Z1199,Z1199⟩,⟨(R u57 Z2516 57),(R (R (R Z7759 u28 28) u44 44) u104 104),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3715⟩,⟨⟨(R u76 Z522 76),(R Z5319 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1689 65),(R Z6538 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u120 Z2698 120),(R (R Z4068 u29 29) u93 93)⟩,⟨⟨(R u71 Z740 71),Z5471,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1885,(R (R Z6997 u28 28) u44 44),Z1885,Z1885⟩,(R u121 Z2963 121),(R Z4906 u84 84)⟩,⟨⟨(R Z969 u67 67),Z5696,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z2187,(R Z7451 u28 28),Z2187,Z2187⟩,Z3385,Z5019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5068 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,Z5830,Z1076,Z1076⟩,⟨(R Z2320 u61 61),(R Z7561 u44 44),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3503⟩,⟨⟨Z334,Z5209,Z334,Z334⟩,⟨(R (R Z1311 u28 28) u30 30),Z6340,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2585,Z3782⟩,⟨⟨Z599,(R Z5353 u90 90),Z599,Z599⟩,⟨(R u102 Z1743 102),Z6664,(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R u62 Z2777 62),Z4236⟩,⟨⟨(R u1 Z817 1),(R (R Z5524 u29 29) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1981 7),(R Z7078 u44 44),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3034 57),Z4933⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5094 u84 84),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1113,Z6100,Z1113,Z1113⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z7627 u44 44),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3570⟩,⟨⟨(R u1 Z398 1),(R (R Z5233 u29 29) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1427,(R Z6409 u28 28),Z1427,Z1427⟩,Z2635,Z3835⟩,⟨⟨Z657,(R Z5395 u90 90),Z657,Z657⟩,⟨Z1773,(R Z6897 u44 44),Z1773,Z1773⟩,(R Z2877 u127 127),(R (R Z4371 u29 29) u93 93)⟩,⟨⟨Z873,(R (R Z5560 u29 29) u93 93),Z873,Z873⟩,⟨(R Z2024 u104 104),(R Z7211 u44 44),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u126 (R u121 Z3155 121) 126),Z4960⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5122 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z6208,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7728 u44 44),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3663⟩,⟨⟨Z473,(R Z5283 u107 107),Z473,Z473⟩,⟨(R u31 Z1614 31),Z6472,(R u31 Z1614 31),(R u31 Z1614 31)⟩,Z2670,Z3877⟩,⟨⟨Z704,Z5444,Z704,Z704⟩,⟨Z1830,Z6952,Z1830,Z1830⟩,(R u121 Z2951 121),(R (R Z4404 u29 29) u93 93)⟩,⟨⟨Z921,(R Z5619 u107 107),Z921,Z921⟩,⟨(R u121 Z2126 121),Z7340,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3324,Z4983⟩⟩,⟨⟨⟨(R u102 Z293 102),(R Z5170 u84 84),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1207 u56 56),(R Z6276 u104 104),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2541 121),(R Z7766 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3722⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5327 u29 29) u90 90) u93 93),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u65 Z1698 65),(R (R Z6552 u28 28) u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2706,(R Z4131 u84 84)⟩,⟨⟨(R Z754 u95 95),Z5482,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u102 Z1899 102),Z7016,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4912 u84 84) u107 107)⟩,⟨⟨Z983,(R Z5755 u107 107),Z983,Z983⟩,⟨(R Z2210 u44 44),(R (R Z7479 u44 44) u104 104),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3415,(R Z5025 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z5074 u29 29) u84 84) u90 90) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,Z5858,Z1088,Z1088⟩,⟨Z2344,(R Z7578 u28 28),Z2344,Z2344⟩,Z3521⟩,⟨⟨(R u7 Z342 7),Z5214,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1355,Z6350,Z1355,Z1355⟩,Z2596,Z3789⟩,⟨⟨(R Z625 u29 29),(R Z5358 u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u102 Z1750 102),(R (R Z6676 u44 44) u104 104),(R u102 Z1750 102),(R u102 Z1750 102)⟩,Z2825,(R (R (R Z4257 u29 29) u90 90) u93 93)⟩,⟨⟨(R u65 Z843 65),(R (R Z5530 u29 29) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1990 7),(R Z7097 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3069 u107 107) u127 127),(R Z4939 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5102 u29 29) u84 84) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1124 u118 118),Z6148,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R (R Z7648 u28 28) u44 44),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3613⟩,⟨⟨(R u65 Z430 65),Z5241,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1541 126),Z6424,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2649,Z3859⟩,⟨⟨(R Z677 u30 30),(R (R Z5419 u29 29) u93 93),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1788,Z6917,Z1788,Z1788⟩,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R Z4376 u29 29) u93 93)⟩,⟨⟨Z879,(R (R Z5573 u29 29) u93 93),Z879,Z879⟩,⟨Z2083,(R (R Z7253 u28 28) u44 44),Z2083,Z2083⟩,(R u126 Z3198 126),(R (R Z4966 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5133 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R Z6220 u44 44),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u48 Z2469 48),(R Z7745 u28 28),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3690⟩,⟨⟨Z484,Z5301,Z484,Z484⟩,⟨(R (R Z1655 u95 95) u128 128),Z6484,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,Z2680,Z3881⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z5449,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u68 Z1848 68),(R Z6967 u44 44),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 Z2955 121),(R (R Z4415 u29 29) u93 93)⟩,⟨⟨Z940,Z5638,Z940,Z940⟩,⟨(R Z2157 u44 44),Z7404,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3372,Z4992⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5185 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1222,Z6292,Z1222,Z1222⟩,⟨(R u121 Z2548 121),(R (R Z7808 u44 44) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3739⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R (R (R Z5332 u29 29) u90 90) u93 93),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨(R u65 Z1704 65),(R Z6562 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2722,(R Z4149 u84 84)⟩,⟨⟨(R u48 Z774 48),Z5495,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u102 Z1905 102),(R Z7023 u44 44),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4917 u84 84)⟩,⟨⟨Z1023,Z5763,Z1023,Z1023⟩,⟨Z2215,Z7499,Z2215,Z2215⟩,Z3427,Z5034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5059 u29 29) u84 84) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1053,Z5779,Z1053,Z1053⟩,⟨(R (R Z2289 u107 107) u112 112),(R (R Z7526 u28 28) u104 104),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3452⟩,⟨⟨(R u71 Z324 71),(R Z5198 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1235,(R Z6310 u28 28),Z1235,Z1235⟩,⟨Z2572,Z7830,Z2572,Z2572⟩,Z3762⟩,⟨⟨(R u76 (R u68 Z587 68) 76),(R Z5340 u90 90),(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨Z1726,(R Z6638 u44 44),Z1726,Z1726⟩,(R Z2745 u61 61),(R Z4191 u90 90)⟩,⟨⟨(R u76 Z790 76),(R (R Z5513 u29 29) u93 93),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u102 Z1968 102),(R Z7032 u44 44),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u57 Z3021 57),Z4924⟩⟩,⟨⟨⟨Z35,(R (R Z5080 u84 84) u90 90),Z35,Z35⟩,⟨(R Z1101 u30 30),Z6056,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u62 (R u48 Z2351 48) 62),(R (R Z7592 u28 28) u104 104),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3545⟩,⟨⟨(R u71 Z363 71),(R (R Z5223 u29 29) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1388 u95 95),(R Z6384 u104 104),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R Z2612 u118 118),Z3810⟩,⟨⟨Z647,(R Z5380 u90 90),Z647,Z647⟩,⟨(R u102 Z1756 102),(R Z6692 u44 44),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R Z2848 u56 56),(R Z4283 u90 90)⟩,⟨⟨(R u65 Z853 65),(R (R Z5547 u29 29) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1997 7),(R Z7148 u44 44),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3106,(R Z4947 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5109 u29 29) u84 84) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,Z6172,Z1129,Z1129⟩,⟨(R u48 Z2408 48),(R (R Z7692 u28 28) u104 104),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3633⟩,⟨⟨Z447,Z5269,Z447,Z447⟩,⟨(R u63 (R u31 Z1560 31) 63),Z6440,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,Z2662,Z3864⟩,⟨⟨Z689,(R (R Z5426 u29 29) u93 93),Z689,Z689⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z6928 u44 44),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u57 Z2941 57),(R (R (R Z4388 u29 29) u93 93) u107 107)⟩,⟨⟨Z909,Z5588,Z909,Z909⟩,⟨(R u57 Z2095 57),(R Z7288 u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R Z4973 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z5153 u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1182,Z6240,Z1182,Z1182⟩,⟨(R u57 Z2509 57),(R Z7752 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3710⟩,⟨⟨(R Z518 u12 12),(R Z5315 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u1 Z1663 1),(R Z6516 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2694,Z4053⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z5467,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u68 Z1864 68),(R Z6988 u44 44),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2960 121),(R Z4555 u107 107)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5668,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2183,(R Z7446 u28 28),Z2183,Z2183⟩,Z3380,Z5015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5064 u84 84) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1073 u93 93),(R Z5809 u107 107),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z2316 u61 61),(R Z7530 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3472⟩,⟨⟨(R u71 Z331 71),(R Z5203 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),(R Z6332 u104 104),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2581,(R (R Z7845 u44 44) u104 104),Z2581,Z2581⟩,Z3776⟩,⟨⟨(R u76 Z591 76),(R Z5346 u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u102 Z1739 102),Z6652,(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R Z2767 u118 118),(R (R Z4200 u29 29) u93 93)⟩,⟨⟨(R Z808 u112 112),(R (R Z5519 u29 29) u93 93),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z7058 u28 28),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,(R u63 (R u57 Z3031 57) 63),Z4929⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5088 u29 29) u84 84) u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1105,(R Z6084 u104 104),Z1105,Z1105⟩,⟨(R u62 (R u48 Z2364 48) 62),(R Z7596 u28 28),(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3566⟩,⟨⟨Z387,(R (R Z5229 u29 29) u93 93),Z387,Z387⟩,⟨(R Z1392 u95 95),Z6394,(R Z1392 u95 95),(R Z1392 u95 95)⟩,Z2623,Z3824⟩,⟨⟨Z652,(R (R Z5388 u90 90) u107 107),Z652,Z652⟩,⟨Z1765,Z6708,Z1765,Z1765⟩,(R u120 Z2857 120),(R (R Z4316 u29 29) u93 93)⟩,⟨⟨Z864,(R (R (R Z5554 u29 29) u93 93) u107 107),Z864,Z864⟩,⟨(R u71 Z2021 71),Z7200,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z3119 u128 128),Z4956⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R Z5115 u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u7 Z1141 7),Z6188,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z7708 u44 44),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3647⟩,⟨⟨(R Z462 u12 12),Z5275,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u63 (R u31 Z1572 31) 63),(R Z6454 u28 28),(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,Z2666,Z3874⟩,⟨⟨Z701,Z5433,Z701,Z701⟩,⟨Z1819,(R Z6942 u44 44),Z1819,Z1819⟩,(R (R u57 Z2948 57) u61 61),(R (R Z4399 u29 29) u93 93)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5611,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 Z2115 121),(R Z7322 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3318,Z4979⟩⟩,⟨⟨⟨Z290,(R (R Z5160 u84 84) u107 107),Z290,Z290⟩,⟨Z1203,(R Z6256 u28 28),Z1203,Z1203⟩,⟨(R u57 Z2518 57),(R (R Z7761 u28 28) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3716⟩,⟨⟨(R u76 Z525 76),(R Z5321 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u65 Z1692 65),(R Z6542 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2700,(R Z4124 u84 84)⟩,⟨⟨(R u71 Z742 71),(R Z5475 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1888,(R Z6999 u28 28),Z1888,Z1888⟩,(R u121 Z2964 121),(R (R (R Z4907 u29 29) u84 84) u93 93)⟩,⟨⟨Z971,Z5698,Z971,Z971⟩,⟨Z2188,(R Z7464 u44 44),Z2188,Z2188⟩,Z3386,(R Z5021 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5069 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,Z5833,Z1077,Z1077⟩,⟨Z2336,(R Z7562 u44 44),Z2336,Z2336⟩,Z3505⟩,⟨⟨(R u7 Z336 7),Z5210,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1312 u28 28),Z6342,(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2586,Z3783⟩,⟨⟨(R Z620 u29 29),(R (R Z5354 u90 90) u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u102 Z1744 102),Z6666,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u62 Z2781 62),Z4240⟩,⟨⟨(R u1 Z823 1),(R (R Z5526 u29 29) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1984 7),(R Z7085 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3046 121),Z4935⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5096 u84 84),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1114,Z6108,Z1114,Z1114⟩,⟨(R u126 Z2384 126),Z7630,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3572⟩,⟨⟨(R u65 Z418 65),Z5235,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u76 Z1430 76),(R Z6410 u28 28),(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2637,Z3840⟩,⟨⟨Z663,(R Z5403 u90 90),Z663,Z663⟩,⟨Z1779,Z6911,Z1779,Z1779⟩,(R u120 Z2911 120),(R (R Z4372 u29 29) u93 93)⟩,⟨⟨Z875,(R (R Z5562 u29 29) u93 93),Z875,Z875⟩,⟨(R u48 Z2035 48),(R Z7244 u44 44),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u126 (R u121 Z3156 121) 126),Z4961⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5123 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),Z6212,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z7729 u44 44),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3668⟩,⟨⟨(R u76 Z477 76),Z5288,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6476 u104 104),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2674,Z3878⟩,⟨⟨Z705,(R Z5445 u107 107),Z705,Z705⟩,⟨(R (R Z1842 u4 4) u44 44),(R Z6955 u44 44),(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,(R u121 Z2952 121),(R (R Z4405 u29 29) u93 93)⟩,⟨⟨Z924,(R Z5621 u107 107),Z924,Z924⟩,⟨(R u121 Z2128 121),(R Z7356 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3326,Z4985⟩⟩,⟨⟨⟨Z294,(R Z5178 u84 84),Z294,Z294⟩,⟨Z1210,(R Z6280 u44 44),Z1210,Z1210⟩,⟨(R u121 Z2542 121),(R Z7767 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3733⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R (R (R Z5328 u29 29) u90 90) u93 93),(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨(R u65 Z1700 65),(R (R Z6554 u28 28) u44 44),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u120 Z2709 120),(R (R (R Z4135 u29 29) u84 84) u93 93)⟩,⟨⟨Z758,Z5484,Z758,Z758⟩,⟨(R u102 Z1900 102),(R Z7018 u44 44),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4913 u84 84)⟩,⟨⟨(R Z992 u28 28),(R Z5756 u107 107),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z2212 u44 44),(R Z7485 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3422,(R Z5027 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5075 u84 84) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1089,Z6032,Z1089,Z1089⟩,⟨Z2345,(R Z7584 u44 44),Z2345,Z2345⟩,Z3522⟩,⟨⟨(R u7 Z343 7),Z5216,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u31 Z1358 31),(R Z6362 u28 28),(R u31 Z1358 31),(R u31 Z1358 31)⟩,Z2602,Z3801⟩,⟨⟨Z626,(R (R Z5373 u90 90) u107 107),Z626,Z626⟩,⟨(R u102 Z1751 102),(R Z6680 u104 104),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u63 Z2836 63),(R (R (R Z4259 u29 29) u90 90) u93 93)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5542 u29 29) u93 93) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1992 7),(R Z7103 u44 44),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3071,(R Z4940 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5103 u29 29) u84 84) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1125 u118 118),(R Z6154 u44 44),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2401,(R Z7650 u28 28),Z2401,Z2401⟩,Z3616⟩,⟨⟨(R u65 Z431 65),Z5245,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1542 126),Z6428,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2656,Z3860⟩,⟨⟨Z680,(R (R Z5421 u29 29) u93 93),Z680,Z680⟩,⟨Z1791,Z6920,Z1791,Z1791⟩,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R Z4383 u29 29) u93 93)⟩,⟨⟨Z882,(R (R Z5575 u29 29) u93 93),Z882,Z882⟩,⟨(R u57 Z2086 57),(R Z7255 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3199 126),(R (R Z4967 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5136 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),Z6224,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u48 (R Z2475 u44 44) 48) u64 64),(R Z7746 u28 28),(R (R u48 (R Z2475 u44 44) 48) u64 64),(R (R u48 (R Z2475 u44 44) 48) u64 64)⟩,Z3691⟩,⟨⟨(R Z491 u90 90),Z5305,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1656 u95 95) u128 128),Z6486,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,Z2681,Z3882⟩,⟨⟨(R u7 Z714 7),Z5450,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u68 Z1853 68),Z6968,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u121 Z2956 121),(R (R Z4416 u29 29) u93 93)⟩,⟨⟨Z943,Z5639,Z943,Z943⟩,⟨(R Z2159 u44 44),(R Z7407 u44 44),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3373,Z4997⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5193 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1223 120),Z6296,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2550 121),(R Z7813 u44 44),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3756⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5334 u29 29) u90 90) u93 93),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1706,(R Z6564 u28 28),Z1706,Z1706⟩,Z2735,(R Z4151 u84 84)⟩,⟨⟨(R u48 Z778 48),Z5499,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1923,Z7024,Z1923,Z1923⟩,(R u126 (R u121 Z2997 121) 126),(R Z4919 u84 84)⟩,⟨⟨(R Z1044 u29 29),Z5766,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2282,(R Z7508 u44 44),Z2282,Z2282⟩,Z3441,Z5042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5060 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1056,(R Z5790 u107 107),Z1056,Z1056⟩,⟨Z2295,(R (R Z7527 u28 28) u44 44),Z2295,Z2295⟩,Z3458⟩,⟨⟨(R u71 Z325 71),(R (R Z5199 u90 90) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1239 57),(R Z6312 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2573,Z7831,Z2573,Z2573⟩,Z3763⟩,⟨⟨(R u76 Z588 76),(R Z5342 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1732,Z6644,Z1732,Z1732⟩,Z2761,(R Z4192 u90 90)⟩,⟨⟨(R u76 Z795 76),(R (R Z5515 u29 29) u93 93),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z7033 u44 44),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,(R u57 Z3022 57),Z4925⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5082 u84 84) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1102 u30 30),Z6060,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u62 Z2354 62),(R (R Z7593 u28 28) u44 44),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3550⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z5225 u29 29) u93 93),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R Z1389 u95 95),(R Z6386 u44 44),(R Z1389 u95 95),(R Z1389 u95 95)⟩,Z2613,Z3811⟩,⟨⟨(R Z649 u93 93),(R (R Z5382 u90 90) u107 107),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u102 Z1757 102),(R Z6694 u44 44),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u120 Z2852 120),(R Z4284 u90 90)⟩,⟨⟨(R u65 Z854 65),(R (R Z5549 u29 29) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2016 71),(R Z7154 u44 44),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3107,(R (R Z4952 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5110 u29 29) u84 84) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),Z6176,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u63 (R u48 Z2409 48) 63),(R (R Z7693 u28 28) u44 44),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3635⟩,⟨⟨Z457,Z5271,Z457,Z457⟩,⟨(R u63 (R u31 Z1562 31) 63),Z6446,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,Z2663,Z3866⟩,⟨⟨Z692,(R (R Z5427 u29 29) u93 93),Z692,Z692⟩,⟨(R (R Z1816 u67 67) u107 107),Z6929,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R u57 Z2945 57),(R (R Z4391 u29 29) u93 93)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5593,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2097 57),Z7295,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u63 (R u31 Z3231 31) 63),(R (R Z4974 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5155 u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1187,Z6244,Z1187,Z1187⟩,⟨(R u57 Z2512 57),(R Z7753 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3712⟩,⟨⟨Z519,(R Z5317 u90 90),Z519,Z519⟩,⟨(R u1 Z1666 1),(R Z6520 u44 44),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2695,(R Z4059 u90 90)⟩,⟨⟨(R u71 Z733 71),Z5468,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1865 u104 104),(R Z6995 u28 28),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u121 Z2961 121),(R Z4904 u84 84)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5682,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2185,(R (R Z7448 u28 28) u104 104),Z2185,Z2185⟩,Z3382,Z5016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5065 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1074 u93 93),Z5824,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z2318 u61 61),(R Z7548 u44 44),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3488⟩,⟨⟨(R u71 Z332 71),(R Z5206 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R Z6334 u44 44),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2582,(R Z7849 u44 44),Z2582,Z2582⟩,Z3778⟩,⟨⟨(R u76 (R u68 Z592 68) 76),(R Z5347 u90 90),(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨Z1740,(R Z6656 u104 104),Z1740,Z1740⟩,(R Z2769 u118 118),Z4205⟩,⟨⟨Z811,(R (R Z5522 u29 29) u93 93),Z811,Z811⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z7064 u44 44),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,(R u57 Z3032 57),Z4931⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5090 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1107,(R Z6086 u44 44),Z1107,Z1107⟩,⟨(R u62 Z2367 62),(R Z7614 u44 44),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3568⟩,⟨⟨(R u1 Z389 1),(R (R Z5230 u29 29) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1393 u95 95),Z6404,(R Z1393 u95 95),(R Z1393 u95 95)⟩,Z2632,Z3830⟩,⟨⟨Z653,(R Z5391 u90 90),Z653,Z653⟩,⟨Z1767,Z6712,Z1767,Z1767⟩,(R u120 Z2858 120),Z4324⟩,⟨⟨Z865,(R (R (R Z5555 u29 29) u93 93) u107 107),Z865,Z865⟩,⟨(R u71 Z2022 71),(R Z7205 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z3120 u128 128),(R Z4957 u107 107)⟩⟩,⟨⟨⟨Z194,(R Z5117 u84 84),Z194,Z194⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z6194 u28 28),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R (R Z2449 u107 107) u112 112),(R (R Z7723 u44 44) u104 104),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3654⟩,⟨⟨(R u76 Z467 76),(R Z5277 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u31 (R Z1574 u29 29) 31),(R Z6456 u28 28),(R u31 (R Z1574 u29 29) 31),(R u31 (R Z1574 u29 29) 31)⟩,Z2668,Z3875⟩,⟨⟨Z702,(R Z5434 u107 107),Z702,Z702⟩,⟨Z1821,Z6946,Z1821,Z1821⟩,(R u121 Z2949 121),(R (R Z4400 u29 29) u93 93)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5612,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2117 121),(R Z7333 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3319,Z4981⟩⟩,⟨⟨⟨(R u102 Z291 102),(R (R Z5163 u84 84) u107 107),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1205 u56 56),Z6268,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2535 121),(R (R Z7763 u28 28) u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3718⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z5322 u90 90),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u65 Z1694 65),(R Z6548 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u120 Z2703 120),(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u71 Z746 71),(R Z5477 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1893 u38 38),(R Z7000 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z2965,(R Z4909 u84 84)⟩,⟨⟨Z974,Z5700,Z974,Z974⟩,⟨Z2204,(R Z7470 u44 44),Z2204,Z2204⟩,Z3388,(R Z5023 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5071 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1079,Z5853,Z1079,Z1079⟩,⟨Z2339,(R Z7563 u44 44),Z2339,Z2339⟩,Z3512⟩,⟨⟨(R u7 Z337 7),Z5212,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6344,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2589,Z3784⟩,⟨⟨Z621,(R Z5355 u90 90),Z621,Z621⟩,⟨Z1746,Z6672,Z1746,Z1746⟩,(R u62 Z2790 62),(R Z4253 u90 90)⟩,⟨⟨(R u1 Z825 1),(R (R Z5527 u29 29) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1986 7),Z7088,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3048 121),(R Z4937 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5097 u84 84),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1116,Z6112,Z1116,Z1116⟩,⟨(R u126 (R u102 Z2391 102) 126),Z7631,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3609⟩,⟨⟨(R u65 Z424 65),Z5237,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u76 Z1439 76),(R Z6412 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2645,Z3854⟩,⟨⟨(R Z675 u30 30),(R Z5406 u90 90),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1782,(R Z6913 u44 44),Z1782,Z1782⟩,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R Z4373 u29 29) u93 93)⟩,⟨⟨Z876,(R (R Z5564 u29 29) u93 93),Z876,Z876⟩,⟨(R u48 Z2048 48),(R Z7249 u28 28),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u62 Z3191 62),Z4962⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5128 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z6216 u104 104),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z7743 u28 28) u104 104),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3670⟩,⟨⟨(R u76 Z479 76),Z5290,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1649,(R Z6478 u44 44),Z1649,Z1649⟩,Z2675,Z3879⟩,⟨⟨(R u7 Z707 7),Z5446,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1846,(R Z6961 u28 28),Z1846,Z1846⟩,(R u121 Z2953 121),(R (R Z4407 u29 29) u93 93)⟩,⟨⟨Z926,Z5626,Z926,Z926⟩,⟨Z2136,(R Z7360 u28 28),Z2136,Z2136⟩,Z3327,Z4986⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z5179 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u120 Z1212 120),Z6284,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2544 121),(R Z7768 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3735⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5330 u29 29) u90 90) u93 93),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u65 Z1701 65),(R Z6558 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2716 u84 84),(R (R (R Z4136 u29 29) u84 84) u93 93)⟩,⟨⟨(R u48 Z762 48),Z5486,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R u102 Z1902 102),Z7019,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4915 u84 84)⟩,⟨⟨(R (R Z995 u4 4) u28 28),(R Z5759 u107 107),(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨(R Z2213 u44 44),(R Z7491 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3424,Z5030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5076 u84 84) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1092,Z6040,Z1092,Z1092⟩,⟨Z2346,(R Z7589 u28 28),Z2346,Z2346⟩,Z3524⟩,⟨⟨(R u7 Z344 7),Z5217,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1365 u28 28),Z6374,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R Z2607 u118 118),Z3803⟩,⟨⟨Z629,(R Z5374 u90 90),Z629,Z629⟩,⟨Z1752,(R Z6682 u104 104),Z1752,Z1752⟩,Z2837,(R (R (R Z4260 u29 29) u90 90) u93 93)⟩,⟨⟨(R u65 Z847 65),(R (R Z5543 u29 29) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1993 7),(R Z7124 u44 44),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3092 u44 44) u64 64),(R Z4942 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5105 u29 29) u84 84) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1126 u118 118),(R Z6156 u44 44),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u48 Z2402 48),(R Z7651 u28 28),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3619⟩,⟨⟨Z436,Z5248,Z436,Z436⟩,⟨(R u126 Z1546 126),(R Z6432 u104 104),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2658,Z3861⟩,⟨⟨Z683,(R (R (R Z5422 u29 29) u93 93) u107 107),Z683,Z683⟩,⟨Z1797,(R Z6922 u28 28),Z1797,Z1797⟩,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R Z4384 u29 29) u93 93)⟩,⟨⟨Z884,(R (R Z5577 u29 29) u93 93),Z884,Z884⟩,⟨(R u57 Z2089 57),(R Z7274 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3205 126),(R (R Z4969 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5149 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),Z6228,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u48 (R Z2477 u44 44) 48) u64 64),(R (R Z7749 u28 28) u104 104),(R (R u48 (R Z2477 u44 44) 48) u64 64),(R (R u48 (R Z2477 u44 44) 48) u64 64)⟩,Z3696⟩,⟨⟨Z493,Z5308,Z493,Z493⟩,⟨(R (R Z1657 u95 95) u128 128),Z6490,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,Z2682,Z3883⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z5452,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u68 Z1854 68),(R Z6978 u44 44),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z2957 121),Z4431⟩,⟨⟨Z958,Z5645,Z958,Z958⟩,⟨Z2161,(R Z7413 u28 28),Z2161,Z2161⟩,Z3375,Z4998⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R (R Z5194 u29 29) u90 90) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1224 120),Z6300,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2551 121),(R (R Z7823 u44 44) u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3758⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R (R (R Z5335 u29 29) u90 90) u93 93),(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨Z1712,(R Z6568 u28 28),Z1712,Z1712⟩,(R Z2740 u61 61),(R (R Z4155 u84 84) u107 107)⟩,⟨⟨(R Z779 u12 12),(R (R Z5509 u29 29) u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u102 Z1955 102),Z7026,(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z3018,(R Z4921 u90 90)⟩,⟨⟨Z1046,Z5774,Z1046,Z1046⟩,⟨(R u76 Z2283 76),(R Z7518 u44 44),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3443,Z5043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5061 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1070 u93 93),(R Z5802 u107 107),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2297,(R Z7528 u28 28),Z2297,Z2297⟩,Z3469⟩,⟨⟨(R u71 Z326 71),(R Z5200 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1244 57),Z6324,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2576,(R Z7838 u44 44),Z2576,Z2576⟩,Z3764⟩,⟨⟨(R u76 (R u68 Z589 68) 76),(R (R Z5343 u90 90) u107 107),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨(R Z1734 u38 38),Z6646,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2764,Z4195⟩,⟨⟨(R u76 Z796 76),(R (R Z5516 u29 29) u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z7035,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,(R u63 (R u57 Z3029 57) 63),Z4927⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5083 u84 84) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,(R Z6062 u28 28),Z1103,Z1103⟩,⟨(R u62 Z2358 62),(R Z7594 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3563⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R (R Z5226 u29 29) u93 93) u107 107),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R Z1390 u95 95),Z6390,(R Z1390 u95 95),(R Z1390 u95 95)⟩,Z2619,Z3817⟩,⟨⟨(R Z650 u93 93),(R (R Z5384 u90 90) u107 107),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1758,(R Z6698 u44 44),Z1758,Z1758⟩,(R u120 Z2854 120),(R Z4296 u90 90)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5551 u29 29) u93 93) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2018 71),(R (R Z7163 u44 44) u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3117,Z4953⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5111 u29 29) u84 84) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z6180,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u63 (R u48 Z2411 48) 63),(R Z7695 u28 28),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3644⟩,⟨⟨Z459,Z5272,Z459,Z459⟩,⟨(R u63 (R u31 Z1563 31) 63),Z6448,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,Z2664,Z3868⟩,⟨⟨Z699,(R (R Z5429 u29 29) u93 93),Z699,Z699⟩,⟨(R (R Z1817 u67 67) u107 107),Z6931,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u57 Z2946 57),(R (R Z4392 u29 29) u93 93)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5608 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z2100 57),(R Z7297 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4975 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R (R Z5157 u84 84) u107 107),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1193,Z6248,Z1193,Z1193⟩,⟨(R u57 Z2515 57),(R Z7757 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3713⟩,⟨⟨(R u76 Z520 76),(R (R Z5318 u90 90) u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u1 Z1672 1),Z6524,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u120 Z2697 120),(R (R Z4067 u29 29) u93 93)⟩,⟨⟨(R u71 Z736 71),Z5469,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1871,(R (R Z6996 u28 28) u104 104),Z1871,Z1871⟩,(R u121 Z2962 121),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5693,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z2186,(R (R Z7449 u28 28) u44 44),Z2186,Z2186⟩,Z3384,Z5017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5067 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1075 u93 93),Z5826,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2319 u61 61),Z7550,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3501⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5208 u29 29) u93 93),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6336 u44 44),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2584,Z7852,Z2584,Z2584⟩,Z3780⟩,⟨⟨(R u76 Z595 76),(R Z5348 u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1741,(R Z6660 u44 44),Z1741,Z1741⟩,(R Z2770 u118 118),Z4213⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5523 u29 29) u93 93) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1977,(R Z7072 u28 28),Z1977,Z1977⟩,(R u57 Z3033 57),Z4932⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5092 u84 84),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1108,Z6092,Z1108,Z1108⟩,⟨(R u126 Z2380 126),Z7615,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3569⟩,⟨⟨(R u1 Z392 1),(R (R Z5231 u29 29) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u76 Z1426 76),Z6408,(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2634,Z3833⟩,⟨⟨Z654,(R Z5392 u90 90),Z654,Z654⟩,⟨Z1770,(R Z6891 u28 28),Z1770,Z1770⟩,Z2863,(R (R Z4369 u29 29) u93 93)⟩,⟨⟨Z868,(R (R (R Z5557 u29 29) u93 93) u107 107),Z868,Z868⟩,⟨(R u71 Z2023 71),Z7208,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z3123 u128 128),Z4958⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5121 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R Z6196 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z7727 u44 44),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3661⟩,⟨⟨(R u76 Z470 76),(R Z5279 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1606,Z6468,Z1606,Z1606⟩,Z2669,Z3876⟩,⟨⟨Z703,Z5437,Z703,Z703⟩,⟨Z1824,(R Z6949 u28 28),Z1824,Z1824⟩,(R u121 Z2950 121),(R (R Z4403 u29 29) u93 93)⟩,⟨⟨Z917,Z5613,Z917,Z917⟩,⟨(R u121 Z2119 121),(R Z7338 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3321,(R Z4982 u107 107)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z5168 u84 84),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1206 u56 56),Z6272,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2538 121),(R (R Z7764 u28 28) u44 44),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3719⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R Z5325 u90 90),(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨(R u65 Z1695 65),(R (R Z6550 u28 28) u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u120 Z2704 120),(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R u71 Z749 71),(R Z5479 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1894 u38 38),(R Z7012 u44 44),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4911 u84 84)⟩,⟨⟨Z977,(R Z5753 u107 107),Z977,Z977⟩,⟨Z2207,Z7472,Z2207,Z2207⟩,Z3390,(R Z5024 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5073 u84 84) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,Z5855,Z1082,Z1082⟩,⟨Z2342,(R Z7568 u28 28),Z2342,Z2342⟩,Z3519⟩,⟨⟨(R u7 Z338 7),(R Z5213 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,Z6348,Z1341,Z1341⟩,Z2590,Z3786⟩,⟨⟨(R Z623 u29 29),(R Z5357 u90 90),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u102 Z1749 102),(R (R Z6674 u44 44) u104 104),(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R (R Z2795 u38 38) u56 56),(R Z4255 u90 90)⟩,⟨⟨(R u65 Z840 65),(R (R Z5528 u29 29) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1987 7),(R Z7091 u44 44),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3059 121),(R (R (R Z4938 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5098 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1119,(R Z6130 u28 28),Z1119,Z1119⟩,⟨(R u126 Z2393 126),(R Z7639 u44 44),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3610⟩,⟨⟨(R u65 Z428 65),(R Z5238 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6422,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2646,Z3858⟩,⟨⟨(R Z676 u30 30),(R (R Z5418 u29 29) u93 93),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1787,Z6916,Z1787,Z1787⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R Z4375 u29 29) u93 93)⟩,⟨⟨Z877,(R (R Z5572 u29 29) u93 93),Z877,Z877⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z7252 u28 28) u104 104),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z4964⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5132 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),(R Z6218 u44 44),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u48 Z2463 48),(R (R Z7744 u28 28) u44 44),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3689⟩,⟨⟨(R u76 Z481 76),Z5298,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1654 u95 95) u128 128),(R Z6480 u44 44),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,Z2676,Z3880⟩,⟨⟨(R u7 Z710 7),Z5448,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1847,Z6965,Z1847,Z1847⟩,(R u121 Z2954 121),(R (R Z4408 u29 29) u93 93)⟩,⟨⟨Z938,Z5630,Z938,Z938⟩,⟨Z2145,(R Z7401 u28 28),Z2145,Z2145⟩,Z3337,Z4987⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z5181 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 Z1217 120),Z6288,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2547 121),(R Z7799 u44 44),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3737⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R (R (R (R Z5331 u29 29) u90 90) u93 93) u107 107),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨(R u65 Z1703 65),(R Z6560 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2719,(R Z4144 u84 84)⟩,⟨⟨(R u48 Z773 48),Z5494,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u102 Z1903 102),Z7021,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4916 u84 84)⟩,⟨⟨(R (R Z996 u4 4) u28 28),Z5762,(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R Z2214 u44 44),(R Z7497 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3425,Z5031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5078 u84 84) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1097 u30 30),Z6044,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2347,(R Z7590 u28 28),Z2347,Z2347⟩,Z3528⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z5218,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1375,Z6380,Z1375,Z1375⟩,(R Z2608 u118 118),Z3805⟩,⟨⟨Z632,(R Z5376 u90 90),Z632,Z632⟩,⟨Z1754,(R Z6688 u104 104),Z1754,Z1754⟩,(R u63 Z2842 63),(R Z4275 u90 90)⟩,⟨⟨(R u65 Z849 65),(R (R Z5545 u29 29) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1995 7),(R (R Z7132 u28 28) u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3093 u28 28) u64 64),(R Z4944 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5106 u29 29) u84 84) u93 93) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1127 u118 118),Z6160,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z7676,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3620⟩,⟨⟨Z440,Z5253,Z440,Z440⟩,⟨(R u31 Z1558 31),(R Z6434 u44 44),(R u31 Z1558 31),(R u31 Z1558 31)⟩,Z2660,Z3862⟩,⟨⟨Z686,(R (R Z5423 u29 29) u93 93),Z686,Z686⟩,⟨(R (R Z1813 u67 67) u107 107),Z6926,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R u57 Z2939 57),(R (R (R Z4385 u29 29) u93 93) u107 107)⟩,⟨⟨Z887,(R (R Z5579 u29 29) u93 93),Z887,Z887⟩,⟨(R u57 Z2091 57),Z7276,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u126 Z3206 126),(R (R (R Z4970 u29 29) u93 93) u107 107)⟩⟩,⟨⟨⟨Z247,(R Z5151 u84 84),Z247,Z247⟩,⟨(R u71 Z1171 71),Z6232,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u48 (R Z2480 u44 44) 48) u64 64),(R (R Z7750 u28 28) u44 44),(R (R u48 (R Z2480 u44 44) 48) u64 64),(R (R u48 (R Z2480 u44 44) 48) u64 64)⟩,Z3707⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5313 u29 29) u90 90) u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1658 u128 128),Z6492,(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2686,Z3884⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z5464 u107 107),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R u68 Z1859 68),Z6979,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2958 121),Z4445⟩,⟨⟨Z961,Z5648,Z961,Z961⟩,⟨(R Z2162 u44 44),(R Z7419 u44 44),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3376,(R Z5012 u107 107)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5195 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1228 120),Z6304,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2560,(R Z7827 u44 44),Z2560,Z2560⟩,Z3759⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5336 u29 29) u90 90) u93 93),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1715,Z6632,Z1715,Z1715⟩,(R Z2741 u61 61),(R Z4159 u84 84)⟩,⟨⟨(R u76 Z785 76),(R (R Z5511 u29 29) u93 93),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u102 Z1957 102),(R (R Z7027 u44 44) u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u63 (R u57 Z3019 57) 63),Z4922⟩,⟨⟨(R Z1049 u29 29),Z5775,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u76 Z2284 76),(R Z7523 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3446,(R (R Z5057 u84 84) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23156 ok23156)
