import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s35574 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116557561364532) (lf 127556637884486) (lf 155653)) (node (lf 90067113590792198824411146) (lf 954873077803057204) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040730831) (lf 16442785800) (lf 16040730831) (lf 16040730831)) (node (lf 2023651) (lf 972878683709308936) (lf 2023651) (lf 2023651))) (node (node (lf 42334217805837) (lf 15033171975) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550856883) (lf 8043735279319965663286) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769429) (lf 16846225430) (lf 66526963769429) (lf 66526963769429)) (node (lf 1810621) (lf 118757188632596) (lf 1810621) (lf 1810621))) (node (node (lf 10182981046450943836164) (lf 7822320292945868685340) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105565935550622) (lf 126456320278586) (lf 105565935550622) (lf 105565935550622)) (node (lf 123710025179345) (lf 1130534359494672422) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473717) (lf 118758262374436) (lf 3473717) (lf 3473717))) (node (node (lf 6375596059) (lf 105564659515436) (lf 6375596059) (lf 6375596059)) (node (lf 128107668971721) (lf 1026932872340865100) (lf 128107668971721) (lf 128107668971721)) (node (lf 136355080093896) (lf 1130517868967493702) (lf 136355080093896) (lf 136355080093896)) (node (lf 3424615) (lf 972878685588357156) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1335435) (lf 918834384642424843) (lf 1071971067906097220) (lf 1335435)) (node (lf 11068532857727317475340) (lf 14227767348) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123709085573325) (lf 1130517864806744072) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007269) (lf 1071984263790706696) (lf 2007269) (lf 2007269))) (node (node (lf 7527046286980775231620) (lf 868363) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015777091751) (lf 123157516910646) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564368585) (lf 16845668388) (lf 14564368585) (lf 14564368585)) (node (lf 3547567) (lf 11811553302) (lf 3547567) (lf 3547567))) (node (node (lf 14564139157) (lf 8412697168098940895260) (lf 14564139157) (lf 14564139157)) (node (lf 1597507) (lf 116561118134336) (lf 1597507) (lf 1597507)) (node (lf 6913024035) (lf 1103486374122078256) (lf 6913024035) (lf 6913024035)) (node (lf 3375425) (lf 108863462883376) (lf 3375425) (lf 3375425))) (node (node (lf 87650737709102135901454371) (lf 954857686116761644) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 99739700883462732043010058) (lf 123159530176596) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 893005) (lf 1103512764549021776) (lf 893005) (lf 893005)) (node (lf 3359091) (lf 127555698212902) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630814725) (lf 981886982677020730) (lf 4630814725) (lf 4630814725)) (node (lf 6936768500368374268044) (lf 15435874356) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916691) (lf 1130507969470382092) (lf 14295916691) (lf 14295916691)) (node (lf 206716307144792) (lf 104463000387596) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1187857) (lf 1035913683047710748) (lf 1187857) (lf 1187857)) (node (lf 11585104751532957909018) (lf 105565599039546) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224371956933029675210) (lf 1130494776941264932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195157) (lf 1071967769371164694) (lf 3195157) (lf 3195157))) (node (node (lf 85232590957989897477251082) (lf 126454307012636) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55531042086981) (lf 1116998268758081600) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474425509) (lf 1130534360165761072) (lf 128108474425509) (lf 128108474425509)) (node (lf 3375437) (lf 13556596804) (lf 3375437) (lf 3375437))) (node (node (lf 3557072901) (lf 11543593004) (lf 3557072901) (lf 3557072901)) (node (lf 59928551710789) (lf 1035947768177016922) (lf 59928551710789) (lf 59928551710789)) (node (lf 1958118) (lf 972852292208476168) (lf 1958118) (lf 1958118)) (node (lf 3416479) (lf 8781541985277836836906) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122313) (lf 981896878281670732) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 105565330604086) (lf 1450033) (lf 1450033)) (node (lf 1098997070630109332) (lf 138004279754772) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2056379) (lf 972878683977744396) (lf 2056379) (lf 2056379))) (node (node (lf 1812111379) (lf 7527109337371195686940) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 9150539925943575281722) (lf 1564735) (lf 1564735)) (node (lf 53332690034719) (lf 1130500274633703462) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227943) (lf 6494019610548032061466) (lf 3227943) (lf 3227943))) (node (node (lf 156132597514260) (lf 7379517379178834346028) (lf 156132597514260) (lf 156132597514260)) (node (lf 1646665) (lf 9150611991234194735176) (lf 1646665) (lf 1646665)) (node (lf 135805324288199) (lf 1130522266477199422) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490139) (lf 15571026008) (lf 3490139) (lf 3490139))) (node (node (lf 127005875298467) (lf 1008908577555300404) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062970472097464460) (lf 15301689444) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 974947) (lf 7453223270889304653832) (lf 974947) (lf 974947)) (node (lf 94567328546860) (lf 8781541988576371720240) (lf 94567328546860) (lf 94567328546860))))) (node (node (node (node (lf 548899) (lf 9329000500) (lf 127557845844056) (lf 548899)) (node (lf 102815948431523) (lf 109958276907060) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972615) (lf 1130496974085505032) (lf 14966972615) (lf 14966972615)) (node (lf 2056403) (lf 7674701293364533772296) (lf 2056403) (lf 2056403))) (node (node (lf 81000834017453136196747268) (lf 15301927012) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12550824083) (lf 954863183674900534) (lf 12550824083) (lf 12550824083)) (node (lf 14564368585) (lf 1130494776270176282) (lf 14564368585) (lf 14564368585)) (node (lf 17248821441) (lf 7969759133148945661972) (lf 17248821441) (lf 17248821441))) (node (node (lf 10537312389) (lf 9150485866255372320796) (lf 10537312389) (lf 10537312389)) (node (lf 21475369022) (lf 7822320312737077985344) (lf 21475369022) (lf 21475369022)) (node (lf 9445746397716005191888) (lf 1130507971483648042) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3408183) (lf 111061815083046) (lf 3408183) (lf 3408183))) (node (node (lf 12819095707) (lf 8265042159511796252716) (lf 12819095707) (lf 12819095707)) (node (lf 1044953874766045382) (lf 126457528238156) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 61030076801067) (lf 138004280164422) (lf 61030076801067) (lf 61030076801067)) (node (lf 3441003) (lf 7674755351953225105444) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597603) (lf 1026920779927552054) (lf 130857453862980) (lf 1597603)) (node (lf 103915460059301) (lf 119853881704500) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709085556881) (lf 134705744773128) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147447) (lf 127552744243212) (lf 8121147447) (lf 8121147447))) (node (node (lf 647215) (lf 16644137080) (lf 647215) (lf 647215)) (node (lf 1107989974287311026) (lf 1035927976967716918) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 16711950553) (lf 2007224) (lf 16711950553) (lf 16711950553)) (node (lf 3260681) (lf 765702099425329174) (lf 3260681) (lf 3260681))) (node (node (lf 14497022100) (lf 119857237147676) (lf 14497022100) (lf 14497022100)) (node (lf 5570617411) (lf 119859653066816) (lf 5570617411) (lf 5570617411)) (node (lf 15369789635) (lf 1103490772168654896) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 15570698288) (lf 3522881) (lf 3522881))) (node (node (lf 15235063971) (lf 8486484153190006341676) (lf 15235063971) (lf 15235063971)) (node (lf 113813212455107) (lf 1035944469642133588) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315497005) (lf 134705745477726) (lf 7315497005) (lf 7315497005)) (node (lf 3252619) (lf 972868784883269670) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000375941) (lf 102263641948218) (lf 10000375941) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 7084387493895012302902) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569923) (lf 1103500665357533196) (lf 14698569923) (lf 14698569923)) (node (lf 141303956185273) (lf 118756651761676) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3288473609) (lf 7379517370382741323804) (lf 3288473609) (lf 3288473609)) (node (lf 102816351084699) (lf 8412616119798322495546) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305051) (lf 1130500274499485732) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 91269800181786) (lf 3277079) (lf 3277079))) (node (node (lf 120407194837147) (lf 819749693805723692) (lf 120407194837147) (lf 120407194837147)) (node (lf 12027628456416746422278) (lf 918844282260521032) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1099005867797004452) (lf 138001998348358) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3178833) (lf 1900612) (lf 3178833) (lf 3178833))) (node (node (lf 125905692565667) (lf 954863182198259764) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 136354072559706) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040902862) (lf 91268592222216) (lf 16040902862) (lf 16040902862)) (node (lf 3539325) (lf 972878686393663536) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13490069641) (lf 1117004867103031372) (lf 13490069641) (lf 13490069641)) (node (lf 4362477585) (lf 8265042165009354391606) (lf 4362477585) (lf 4362477585)) (node (lf 14564352199) (lf 137999849668630) (lf 14564352199) (lf 14564352199)) (node (lf 2056429) (lf 1071984264059142156) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 8412553052910864777244) (lf 14161191059) (lf 14161191059)) (node (lf 35738356211743) (lf 8486484160886587736122) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025195679) (lf 137999849914406) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522857) (lf 909811792090791962) (lf 3522857) (lf 3522857))) (node (node (lf 86322065875085) (lf 8412535047308448284716) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933703852103) (lf 13422641224) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805189808295) (lf 134703462531140) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408225) (lf 7010510435711887654948) (lf 3408225) (lf 3408225))) (node (node (lf 126456052375686) (lf 12482723892) (lf 126456052375686) (lf 126456052375686)) (node (lf 5436465223) (lf 16643981418) (lf 5436465223) (lf 5436465223)) (node (lf 1007699) (lf 828753600028393480) (lf 1007699) (lf 1007699)) (node (lf 918828891312324652) (lf 8191327243009885143088) (lf 918828891312324652) (lf 918828891312324652))))) (node (node (node (node (lf 1204357) (lf 1105972) (lf 7969930293024530235454) (lf 1204357)) (node (lf 102266058326154) (lf 981896874993221684) (lf 102266058326154) (lf 102266058326154)) (node (lf 1712209) (lf 138001058430984) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 127552476184584) (lf 1728691) (lf 1728691))) (node (node (lf 95118293049477) (lf 1117019160485757030) (lf 95118293049477) (lf 95118293049477)) (node (lf 1387172460461703188) (lf 8412697182392592056374) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16711950553) (lf 138001058578458) (lf 16711950553) (lf 16711950553)) (node (lf 3252619) (lf 891794094777991188) (lf 3252619) (lf 3252619))) (node (node (lf 954848892909928580) (lf 112160655638556) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115557171377) (lf 8265060184905422045248) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153045214564909264) (lf 1130522265135022122) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3391803) (lf 96768432144426) (lf 3391803) (lf 3391803))) (node (node (lf 1335331) (lf 7822338316140471222316) (lf 1335331) (lf 1335331)) (node (lf 8560262142083443769480) (lf 8265123246295321624660) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 109412288176133265261412394) (lf 1130522267282505802) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3211631) (lf 6494019617145101828134) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1409359877) (lf 100064887128118) (lf 8191327260602071187536) (lf 1409359877)) (node (lf 130303739125901) (lf 1035951066443415604) (lf 130303739125901) (lf 130303739125901)) (node (lf 1008921229322190992) (lf 137998104707084) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712130743) (lf 6125012663782550487052) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302673) (lf 774704904928591900) (lf 1302673) (lf 1302673)) (node (lf 12953526455) (lf 7379562422871689527354) (lf 12953526455) (lf 12953526455)) (node (lf 50033349713947) (lf 16845946950) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293453) (lf 1071953475719790614) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 9150593952646429409308) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 9150593972437638709312) (lf 14161633475) (lf 14161633475)) (node (lf 1035953273856082082) (lf 936845487771353136) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162439) (lf 13960151120) (lf 3162439) (lf 3162439))) (node (node (lf 12013887651) (lf 9150593961442522431532) (lf 12013887651) (lf 12013887651)) (node (lf 8043708269824413548682) (lf 136353669906516) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130307430383788) (lf 7969624018563054534664) (lf 130307430383788) (lf 130307430383788)) (node (lf 3449251) (lf 7674755353052736733222) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 12483387450) (lf 1105927) (lf 1105927)) (node (lf 4228259887) (lf 8264979114614571089974) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 1130534357749841932) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445854497302812360888) (lf 1044925282898968588) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11879456909) (lf 8264961085922410414108) (lf 11879456909) (lf 11879456909)) (node (lf 9224218816401005428890) (lf 918836585679126586) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101305045) (lf 1130514568150859812) (lf 15101305045) (lf 15101305045)) (node (lf 3244315) (lf 111061009776666) (lf 3244315) (lf 3244315))) (node (node (lf 102815008776339) (lf 954857684640104492) (lf 102815008776339) (lf 102815008776339)) (node (lf 12027736546106338197510) (lf 9150539933640156676168) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 65428391780423) (lf 138003608961118) (lf 65428391780423) (lf 65428391780423)) (node (lf 3424597) (lf 118760544075846) (lf 3424597) (lf 3424597))) (node (node (lf 1026915284114751620) (lf 1035927976698888244) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249124496039062568972) (lf 1035951066711900256) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315529777) (lf 108860778528776) (lf 7315529777) (lf 7315529777)) (node (lf 819740903148535836) (lf 7305766433879904206896) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 352267) (lf 14227767303) (lf 352267) (lf 352267)) (node (lf 12886352044) (lf 7822338321638029361206) (lf 12886352044) (lf 12886352044)) (node (lf 1108007568621060294) (lf 12349038614) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2105581) (lf 6493947549655459119124) (lf 2105581) (lf 2105581))) (node (node (lf 1220629) (lf 7379562406379015110684) (lf 1220629) (lf 1220629)) (node (lf 11732417495893667069982) (lf 8412724206189379584058) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14967070879) (lf 1103496269055787046) (lf 14967070879) (lf 14967070879)) (node (lf 3260715) (lf 7969930273233320935450) (lf 3260715) (lf 3260715))) (node (node (lf 990878240020267148) (lf 7084387488397454164012) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535120437257) (lf 9150539935839179931724) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870067985174806694) (lf 138002668585028) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539297) (lf 828759099465662500) (lf 3539297) (lf 3539297))) (node (node (lf 3288653833) (lf 981890277923356724) (lf 3288653833) (lf 3288653833)) (node (lf 6375989323) (lf 138002266234954) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 7969759126551875895304) (lf 679987) (lf 679987)) (node (lf 94565113888779) (lf 108863999754308) (lf 94565113888779) (lf 94565113888779))))) (node (node (node (node (lf 1204359) (lf 837769595577647158) (lf 936859778536783940) (lf 1204359)) (node (lf 24741897609229) (lf 13690830900) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223433) (lf 1130512367248523272) (lf 6510223433) (lf 6510223433)) (node (lf 958565) (lf 7969930263337716285448) (lf 958565) (lf 958565))) (node (node (lf 6346382602072256233604) (lf 15436177510) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34638307581975) (lf 8412724203990356328502) (lf 34638307581975) (lf 34638307581975)) (node (lf 2040025) (lf 1130514567479771162) (lf 2040025) (lf 2040025)) (node (lf 3416479) (lf 1044943975133790228) (lf 3416479) (lf 3416479))) (node (node (lf 1252030385236402182) (lf 954848890023739420) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 1153027620231151800) (lf 8265096213702441074752) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7181475939) (lf 1130534359763107882) (lf 7181475939) (lf 7181475939)) (node (lf 3244351) (lf 130853293113386) (lf 3244351) (lf 3244351))) (node (node (lf 3422871587) (lf 918828889097732140) (lf 3422871587) (lf 3422871587)) (node (lf 50032947060803) (lf 119860995244116) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315742821) (lf 972891876976427088) (lf 7315742821) (lf 7315742821)) (node (lf 3441009) (lf 8781442903887011250214) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2483134469) (lf 12214951990) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511117) (lf 1035953265466703924) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107603027) (lf 1130494775330652172) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 7453178237092054122508) (lf 2039929) (lf 2039929))) (node (node (lf 1302663) (lf 864776894657495068) (lf 1302663) (lf 1302663)) (node (lf 136352328261814) (lf 8412580091001303466042) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765696388194831515674) (lf 16443441240) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244303) (lf 1071961172301299734) (lf 3244303) (lf 3244303))) (node (node (lf 50031738740763) (lf 9150611967044938924060) (lf 50031738740763) (lf 50031738740763)) (node (lf 46734412128323) (lf 9150611986836148224064) (lf 46734412128323) (lf 46734412128323)) (node (lf 13134604257418382426148) (lf 134705745100848) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3342663) (lf 108864402407486) (lf 3342663) (lf 3342663))) (node (node (lf 3557072931) (lf 125355869110316) (lf 3557072931) (lf 3557072931)) (node (lf 981897982089117834) (lf 9150593986731289870426) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449927759) (lf 7305577260705321746440) (lf 7449927759) (lf 7449927759)) (node (lf 3187075) (lf 7305703380186586021930) (lf 3187075) (lf 3187075)))) (node (node (node (lf 581639) (lf 109960491778120) (lf 581639) (lf 581639)) (node (lf 7449468971) (lf 9150422830154240180278) (lf 7449468971) (lf 7449468971)) (node (lf 12544308436063486509076) (lf 1103490770289606676) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1007723) (lf 101164465553420) (lf 1007723) (lf 1007723))) (node (node (lf 14027202705) (lf 9150404801462079504412) (lf 14027202705) (lf 14027202705)) (node (lf 12685107357) (lf 8265096210403906191418) (lf 12685107357) (lf 12685107357)) (node (lf 14832803997) (lf 1103512761596231716) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 7453223280784909303834) (lf 3440925) (lf 3440925))) (node (node (lf 8043618171440365453450) (lf 94565113954348) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15503794375) (lf 119860189937736) (lf 15503794375) (lf 15503794375)) (node (lf 128108608643271) (lf 138001460527166) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359067) (lf 15570911306) (lf 3359067) (lf 3359067))) (node (node (lf 1368103) (lf 864793387331960884) (lf 1368103) (lf 1368103)) (node (lf 1062970472298815690) (lf 136354475212896) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 202317387923504) (lf 15570370568) (lf 202317387923504) (lf 202317387923504)) (node (lf 1008892084880637963) (lf 972874282441408560) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 1400971) (lf 14630838362) (lf 1400971) (lf 1400971)) (node (lf 3691421747) (lf 8486421108292781178934) (lf 3691421747) (lf 3691421747)) (node (lf 135254830153926) (lf 138002265882646) (lf 135254830153926) (lf 135254830153926)) (node (lf 2007261) (lf 9932668948) (lf 2007261) (lf 2007261))) (node (node (lf 29139004465157) (lf 8486367050803601473564) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115691372703) (lf 1026922976736215098) (lf 106115691372703) (lf 106115691372703)) (node (lf 193520556818520) (lf 134705745018918) (lf 193520556818520) (lf 193520556818520)) (node (lf 3522861) (lf 11006410788) (lf 3522861) (lf 3522861))) (node (node (lf 990895282651824268) (lf 102266124582956) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 128107132035271) (lf 119860458373196) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899593) (lf 16443572292) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506533) (lf 7969786163542802956324) (lf 3506533) (lf 3506533))) (node (node (lf 162730942431240) (lf 105560230330420) (lf 162730942431240) (lf 162730942431240)) (node (lf 7449862223) (lf 134699301388296) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 1044931879700398088) (lf 2007267) (lf 2007267)) (node (lf 100064618266676) (lf 122058139484228) (lf 100064618266676) (lf 100064618266676)))))) (node (node (node (node (node (lf 548869) (lf 119856096297012) (lf 936859785516154954) (lf 548869)) (node (lf 90068884478223274941366282) (lf 981894675969933364) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 16845438984) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 999900281473581064) (lf 2023635) (lf 2023635))) (node (node (lf 80999653353768227677749252) (lf 15033491552) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282388643) (lf 8265096208204882935862) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865737) (lf 138004682096662) (lf 66526426865737) (lf 66526426865737)) (node (lf 9445858999802391134396) (lf 130851816718356) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 10537312403) (lf 8265042150715703230492) (lf 10537312403) (lf 10537312403)) (node (lf 105015844192414) (lf 1116994970223198266) (lf 105015844192414) (lf 105015844192414)) (node (lf 141302345490641) (lf 1130500274902138922) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506485) (lf 96768163708966) (lf 3506485) (lf 3506485))) (node (node (lf 4228112407) (lf 7527172396562072010796) (lf 4228112407) (lf 4228112407)) (node (lf 119311039013001) (lf 9150611993433217990732) (lf 119311039013001) (lf 119311039013001)) (node (lf 136355080077512) (lf 1103500669249847366) (lf 136355080077512) (lf 136355080077512)) (node (lf 3457383) (lf 127555698196516) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597579) (lf 918834388870463542) (lf 999917870841004100) (lf 1597579)) (node (lf 11068532859376786243596) (lf 1008926169741606964) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 123709085573321) (lf 1103500665089097736) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007253) (lf 81373255860236) (lf 2007253) (lf 2007253))) (node (node (lf 385041) (lf 1138794) (lf 385041) (lf 385041)) (node (lf 105015642841255) (lf 1026920777712959542) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885013) (lf 16845684774) (lf 16711885013) (lf 16711885013)) (node (lf 3383707) (lf 13288128534) (lf 3383707) (lf 3383707))) (node (node (lf 14564139145) (lf 8486484144393913319452) (lf 14564139145) (lf 14564139145)) (node (lf 4765294659) (lf 8265123235300205346880) (lf 4765294659) (lf 4765294659)) (node (lf 7181459523) (lf 1130507971886301232) (lf 7181459523) (lf 7181459523)) (node (lf 3408193) (lf 111062486171696) (lf 3408193) (lf 3408193))) (node (node (lf 11208532131) (lf 9150539918246993887276) (lf 11208532131) (lf 11208532131)) (node (lf 99740291179273090748661770) (lf 1026937270387376212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 892973) (lf 1130534362313244752) (lf 892973) (lf 892973)) (node (lf 3391859) (lf 1071957877524906022) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9463472261) (lf 1008908580441292858) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488486564) (lf 136347495776308) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1794259) (lf 1130512367516958732) (lf 1794259) (lf 1794259)) (node (lf 141303956300009) (lf 9395798028) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1140957193) (lf 1116978477548339228) (lf 1140957193) (lf 1140957193)) (node (lf 11585104749883086422042) (lf 7822320309438543102010) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9224371956933029675162) (lf 1130496975964553252) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162391) (lf 972891874627551254) (lf 3162391) (lf 3162391))) (node (node (lf 85232590957989897410068490) (lf 1116978477548781596) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412128261) (lf 12885770304) (lf 46734412128261) (lf 46734412128261)) (node (lf 130307766132901) (lf 138001461477438) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440973) (lf 13959299140) (lf 3440973) (lf 3440973))) (node (node (lf 6778429477) (lf 136350985551916) (lf 6778429477) (lf 6778429477)) (node (lf 42336231399437) (lf 126458467762266) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040902862) (lf 7674539163777948139528) (lf 16040902862) (lf 16040902862)) (node (lf 3441021) (lf 855785096081817648) (lf 3441021) (lf 3441021)))) (node (node (node (lf 4899086345) (lf 1008918476045942860) (lf 4899086345) (lf 4899086345)) (node (lf 4362477613) (lf 7527172402059630149686) (lf 4362477613) (lf 4362477613)) (node (lf 1098999269653364884) (lf 137999044263958) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1007725) (lf 1044939576550342668) (lf 1007725) (lf 1007725))) (node (node (lf 1812127763) (lf 7822257242551085383708) (lf 1812127763) (lf 1812127763)) (node (lf 35738356244535) (lf 116560715481146) (lf 35738356244535) (lf 35738356244535)) (node (lf 1576312102422429726) (lf 138001058676774) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3260711) (lf 7674611231267590848538) (lf 3260711) (lf 3260711))) (node (node (lf 156132597514252) (lf 7527091331768779194412) (lf 156132597514252) (lf 156132597514252)) (node (lf 44535120453701) (lf 125357748158536) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608413863) (lf 1130525565012131902) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539291) (lf 130856380121176) (lf 3539291) (lf 3539291))) (node (node (lf 100066766635142) (lf 1026922976333217844) (lf 100066766635142) (lf 100066766635142)) (node (lf 1062970472298815628) (lf 136354743648356) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 974931) (lf 7674584199774221926408) (lf 974931) (lf 974931)) (node (lf 819749699241558060) (lf 7674755358550294872112) (lf 819749699241558060) (lf 819749699241558060))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348502523956) (lf 1071975470918910040) (lf 77978150488493595035746308)) (node (lf 94569476931722) (lf 1117002666804314164) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040714439) (lf 1103478674856214536) (lf 16040714439) (lf 16040714439)) (node (lf 2056371) (lf 891787497708224520) (lf 2056371) (lf 2056371))) (node (node (lf 95118293082253) (lf 15301640203) (lf 95118293082253) (lf 95118293082253)) (node (lf 837769598262853778) (lf 9150539923744552026166) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16711885013) (lf 1130496975293464602) (lf 16711885013) (lf 16711885013)) (node (lf 141303889002688) (lf 828759098391920660) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14295474325) (lf 109961632350236) (lf 14295474325) (lf 14295474325)) (node (lf 21475369008) (lf 8265042170506912530496) (lf 21475369008) (lf 21475369008)) (node (lf 1013431976714764496) (lf 1130512369530224682) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3424567) (lf 114360350015526) (lf 3424567) (lf 3424567))) (node (node (lf 14966579355) (lf 900814490588217388) (lf 14966579355) (lf 14966579355)) (node (lf 972891882211819656) (lf 1117004865827848268) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 61030076604459) (lf 1103512763877933126) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457387) (lf 7969930278730879074340) (lf 3457387) (lf 3457387)))) (node (node (node (lf 7158066364012550996100) (lf 1035927978913873974) (lf 7969930297422576746566) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 1117012562409111604) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085524113) (lf 138004279656456) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986798647) (lf 1071933684510277644) (lf 7986798647) (lf 7986798647))) (node (node (lf 81605370723245044590002182) (lf 6715389547731715719196) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1107986675685277862) (lf 126456051843126) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16711885001) (lf 2056376) (lf 16711885001) (lf 16711885001)) (node (lf 3178765) (lf 101166075904022) (lf 3178765) (lf 3178765))) (node (node (lf 118759605043336) (lf 8412724189696705167388) (lf 118759605043336) (lf 118759605043336)) (node (lf 13624729795) (lf 8412724209487914467392) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 1130512369932877872) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 130853695766576) (lf 3547567) (lf 3547567))) (node (node (lf 11476983971) (lf 981879283881033772) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 126458065109076) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676941) (lf 1130534363252768862) (lf 15906676941) (lf 15906676941)) (node (lf 3375481) (lf 7674737338654227218470) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074117765) (lf 102263910383674) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488437388) (lf 7379535399074901999670) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569875) (lf 1130525561656688652) (lf 14698569875) (lf 14698569875)) (node (lf 141303956054201) (lf 130851279847436) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5435957257) (lf 7527091322972686172188) (lf 5435957257) (lf 5435957257)) (node (lf 9224227824150620029098) (lf 900822187169611834) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853205) (lf 138001058660388) (lf 14832853205) (lf 14832853205)) (node (lf 3293463) (lf 93468823470106) (lf 3293463) (lf 3293463))) (node (node (lf 102814874558611) (lf 864785690750517292) (lf 102814874558611) (lf 102814874558611)) (node (lf 98531217785703672605851654) (lf 9150503904843137646664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099008066820260004) (lf 138002266783818) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3342673) (lf 15972810820) (lf 3342673) (lf 3342673))) (node (node (lf 125905692565637) (lf 981884780365135924) (lf 125905692565637) (lf 125905692565637)) (node (lf 59928551661581) (lf 8486529217773582450784) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976913) (lf 96766150443016) (lf 7449976913) (lf 7449976913)) (node (lf 3383707) (lf 127555698294832) (lf 3383707) (lf 3383707)))) (node (node (node (lf 900799099506311300) (lf 13690830859) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 532529) (lf 900819988146356278) (lf 532529) (lf 532529)) (node (lf 14967054535) (lf 138000118136854) (lf 14967054535) (lf 14967054535)) (node (lf 2056413) (lf 9932292116) (lf 2056413) (lf 2056413))) (node (node (lf 12013756563) (lf 837755299711893532) (lf 12013756563) (lf 12013756563)) (node (lf 34638576148527) (lf 981886980462428218) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321423) (lf 1103490771497566246) (lf 15101321423) (lf 15101321423)) (node (lf 3162411) (lf 936833390257668122) (lf 3162411) (lf 3162411))) (node (node (lf 121506572230805) (lf 819749697295401004) (lf 121506572230805) (lf 121506572230805)) (node (lf 44535120453641) (lf 136352864600136) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266394310) (lf 138001997414468) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440993) (lf 1044926384021225508) (lf 3440993) (lf 3440993))) (node (node (lf 1035927981061849222) (lf 900825483422728244) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6376005711) (lf 137999045009434) (lf 6376005711) (lf 6376005711)) (node (lf 1007667) (lf 7305658325498614562824) (lf 1007667) (lf 1007667)) (node (lf 954857688331354156) (lf 1044953872617635888) (lf 954857688331354156) (lf 954857688331354156))))) (node (node (node (node (lf 1335429) (lf 425995) (lf 936857579513495620) (lf 1335429)) (node (lf 1417261) (lf 1008918473160097844) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 1130507969201946632) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224480056518695862450) (lf 7674737322161552801800) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112710479093893) (lf 1117019160754192486) (lf 112710479093893) (lf 112710479093893)) (node (lf 11363716796102272647188) (lf 8486484158687564480566) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1843417) (lf 1130507970409906202) (lf 1843417) (lf 1843417)) (node (lf 3260675) (lf 936830091722784788) (lf 3260675) (lf 3260675))) (node (node (lf 10256632915856606773254) (lf 8265096193911231774748) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 141300197695665) (lf 8486421113790339317824) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214430691536) (lf 1130525563669954602) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3440955) (lf 12349423658) (lf 3440955) (lf 3440955))) (node (node (lf 2885984291) (lf 8265060173910305767468) (lf 2885984291) (lf 2885984291)) (node (lf 1044953874766045320) (lf 8412697198885266473044) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 109412288167125515646877738) (lf 1130525565817438282) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3285391) (lf 828759099599880230) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 1116992772206690358) (lf 1044953874765119568) (lf 2483101701)) (node (lf 103915728511141) (lf 123152416636980) (lf 103915728511141) (lf 103915728511141)) (node (lf 1008921229322158224) (lf 1130488178260787212) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023655) (lf 6272586616372495335436) (lf 2023655) (lf 2023655))) (node (node (lf 1695889) (lf 9150359765465805717532) (lf 1695889) (lf 1695889)) (node (lf 136902151184567) (lf 7822284280641524072506) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765696389844703002698) (lf 16845979722) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326221) (lf 108863999754262) (lf 3326221) (lf 3326221))) (node (node (lf 50029859676187) (lf 123155772080156) (lf 50029859676187) (lf 50029859676187)) (node (lf 15235375299) (lf 123158187999296) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 1130517867491098672) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 14497022040) (lf 3211591) (lf 3211591))) (node (node (lf 15235113123) (lf 123156845821996) (lf 15235113123) (lf 15235113123)) (node (lf 927853687049044106) (lf 8412724223781565628506) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1957999) (lf 1044912088490803208) (lf 1957999) (lf 1957999)) (node (lf 3473785) (lf 7969930279830390702118) (lf 3473785) (lf 3473785)))) (node (node (node (lf 73735) (lf 12886007872) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 8412553067204515938358) (lf 7449485359) (lf 7449485359)) (node (lf 12544308436063486623812) (lf 16845537300) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9445854497302812229816) (lf 1044926382410612748) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14026940557) (lf 8412535038512355262492) (lf 14026940557) (lf 14026940557)) (node (lf 9224227823600260169882) (lf 9150503897146556252218) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305037) (lf 1130517866685792292) (lf 15101305037) (lf 15101305037)) (node (lf 3277083) (lf 118757591285786) (lf 3277083) (lf 3277083))) (node (node (lf 6862900449933387776138) (lf 981879282806980652) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13490512067) (lf 116561655005256) (lf 13490512067) (lf 13490512067)) (node (lf 61029808136231) (lf 16443572408) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473749) (lf 130855172161606) (lf 3473749) (lf 3473749))) (node (node (lf 125355399856260) (lf 100062672109620) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724082829) (lf 126458870415456) (lf 114912724082829) (lf 114912724082829)) (node (lf 202317522370640) (lf 111059801817096) (lf 202317522370640) (lf 202317522370640)) (node (lf 819740903416971292) (lf 7969849220534656024624) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 614411) (lf 14228185172) (lf 614411) (lf 614411)) (node (lf 11879678096) (lf 8043699250522946633782) (lf 11879678096) (lf 11879678096)) (node (lf 122060287918278) (lf 16845832214) (lf 122060287918278) (lf 122060287918278)) (node (lf 2105565) (lf 93468420816916) (lf 2105565) (lf 2105565))) (node (node (lf 29139004465171) (lf 8043645193033766928412) (lf 29139004465171) (lf 29139004465171)) (node (lf 11732412989545260630046) (lf 1008908578226700346) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1008928926708908190) (lf 1130517866820010022) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309867) (lf 1044949473094664218) (lf 3309867) (lf 3309867))) (node (node (lf 990895282651873428) (lf 8043618180232095678508) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 48933166948361) (lf 116561923440716) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835916005) (lf 134704670638148) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391845) (lf 7010555471708161441828) (lf 3391845) (lf 3391845))) (node (node (lf 3288637449) (lf 1008911876090232884) (lf 3288637449) (lf 3288637449)) (node (lf 7449731147) (lf 16443572347) (lf 7449731147) (lf 7449731147)) (node (lf 111830139851395718072385586) (lf 828759097586614280) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 94567328989228) (lf 111063023042628) (lf 94567328989228) (lf 94567328989228))))) (node (node (node (node (lf 1335431) (lf 900819990092513334) (lf 127556905418820) (lf 1335431)) (node (lf 26941055082509) (lf 1008922871206674484) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416017) (lf 1130514566271811592) (lf 5436416017) (lf 5436416017)) (node (lf 958549) (lf 1044949471886704648) (lf 958549) (lf 958549))) (node (node (lf 7526974222789667537028) (lf 136348502524010) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 65425170161687) (lf 8486511180285328752694) (lf 65425170161687) (lf 65425170161687)) (node (lf 123709622493385) (lf 1130517866014703642) (lf 123709622493385) (lf 123709622493385)) (node (lf 3449251) (lf 8191327227616722354196) (lf 3449251) (lf 3449251))) (node (node (lf 10256632915856606773254) (lf 9150539909450900865052) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1153027620231151792) (lf 8412670166292385923136) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6778806339) (lf 101166881873968) (lf 6778806339) (lf 6778806339)) (node (lf 3277119) (lf 12349472816) (lf 3277119) (lf 3277119))) (node (node (lf 6644097059) (lf 9150503889449974857772) (lf 6644097059) (lf 6644097059)) (node (lf 58829979623499) (lf 8486511196778003169364) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742797) (lf 1130522267685158992) (lf 7315742797) (lf 7315742797)) (node (lf 3457393) (lf 101166210383910) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630618117) (lf 900822189384204346) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577741) (lf 1117018059967332404) (lf 130304007577741) (lf 130304007577741)) (node (lf 1745107) (lf 1130496974353940492) (lf 1745107) (lf 1745107)) (node (lf 1693419988264583256) (lf 1044919785340747788) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695879) (lf 981870486713958428) (lf 1695879) (lf 1695879)) (node (lf 1531963) (lf 8486367067296275890234) (lf 1531963) (lf 1531963)) (node (lf 122610379350171) (lf 16846143582) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260687) (lf 114354578554902) (lf 3260687) (lf 3260687))) (node (node (lf 50031738707987) (lf 125354795368476) (lf 50031738707987) (lf 50031738707987)) (node (lf 46734412161093) (lf 125357211287616) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134604253569890156580) (lf 127555160989744) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3195211) (lf 111063425695806) (lf 3195211) (lf 3195211))) (node (node (lf 29140078338083) (lf 1035922479409578028) (lf 29140078338083) (lf 29140078338083)) (node (lf 1679437) (lf 123159932829786) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 7674512142180183867400) (lf 7449927727) (lf 7449927727)) (node (lf 3219847) (lf 1044931881982099498) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122439) (lf 13422878792) (lf 1122439) (lf 1122439)) (node (lf 4228243495) (lf 102266795671606) (lf 4228243495) (lf 4228243495)) (node (lf 121510599237781) (lf 1130514567077117972) (lf 121510599237781) (lf 121510599237781)) (node (lf 1007707) (lf 891813890684928012) (lf 1007707) (lf 1007707))) (node (node (lf 936845489248239752) (lf 100066027552796) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12953559213) (lf 8412670162993851039802) (lf 12953559213) (lf 12953559213)) (node (lf 14832738461) (lf 1130534359360454692) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 7969732114849716273178) (lf 3490077) (lf 3490077))) (node (node (lf 8043618172539877081226) (lf 1116987273641361452) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15503777987) (lf 1008916274808094792) (lf 15503777987) (lf 15503777987)) (node (lf 128108608643239) (lf 1130512370872401982) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391835) (lf 130855440597066) (lf 3391835) (lf 3391835))) (node (node (lf 6912532515) (lf 900822184887795764) (lf 6912532515) (lf 6912532515)) (node (lf 990906280989769868) (lf 1035953265735155812) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 958563) (lf 130851011411976) (lf 958563) (lf 958563)) (node (lf 85771235967004) (lf 7674737344151785357360) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 1663115) (lf 14630469643) (lf 1663115) (lf 1663115)) (node (lf 3959857203) (lf 918834386655871030) (lf 3959857203) (lf 3959857203)) (node (lf 135254830104774) (lf 138002668584982) (lf 135254830104774) (lf 135254830104774)) (node (lf 2007229) (lf 108861583835156) (lf 2007229) (lf 2007229))) (node (node (lf 46731190509573) (lf 864776897476165660) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015911309471) (lf 9150611983537613340730) (lf 105015911309471) (lf 105015911309471)) (node (lf 193520556818512) (lf 127554489901094) (lf 193520556818512) (lf 193520556818512)) (node (lf 3375413) (lf 108862657576996) (lf 3375413) (lf 3375413))) (node (node (lf 1302559) (lf 8412580083304722071596) (lf 1302559) (lf 1302559)) (node (lf 114912455614601) (lf 1008918473831350348) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117020816129425608) (lf 134706147213380) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3539301) (lf 1044931881579446308) (lf 3539301) (lf 3539301))) (node (node (lf 1400875) (lf 1116998268757737524) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 137997836271624) (lf 14027448523) (lf 14027448523)) (node (lf 2007251) (lf 101164197117960) (lf 2007251) (lf 2007251)) (node (lf 100064886702132) (lf 936857586492899398) (lf 100064886702132) (lf 100064886702132)))))) (node (node (node (node (node (lf 286739) (lf 123154631229492) (lf 127556906319946) (lf 286739)) (node (lf 90068884532267570048622602) (lf 1008916274136809524) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972619) (lf 1130493675550572552) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 127555697967112) (lf 2023603) (lf 2023603))) (node (node (lf 81000833945388945089052676) (lf 15033171979) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282388627) (lf 8412670160794827784246) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769417) (lf 16845586458) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018081) (lf 7969732111551181389844) (lf 17249018081) (lf 17249018081))) (node (node (lf 14295408787) (lf 8412616103305648078876) (lf 14295408787) (lf 14295408787)) (node (lf 1581121) (lf 12483117114) (lf 1581121) (lf 1581121)) (node (lf 123709890961617) (lf 101166479269930) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522869) (lf 12349390886) (lf 3522869) (lf 3522869))) (node (node (lf 6375596055) (lf 7822320301741961707564) (lf 6375596055) (lf 6375596055)) (node (lf 128107132035209) (lf 125358016593996) (lf 128107132035209) (lf 128107132035209)) (node (lf 61030211084331) (lf 1130525565549002822) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359083) (lf 936838887815807012) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1335443) (lf 981884783653765174) (lf 127557845057604) (lf 1335443)) (node (lf 97318390292645) (lf 1026940568519524404) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085556937) (lf 1130522262853320712) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023543) (lf 693631310174011404) (lf 2023543) (lf 2023543))) (node (node (lf 647185) (lf 16644104312) (lf 647185) (lf 647185)) (node (lf 855785096552530086) (lf 9150611981338590085174) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 136904298930377) (lf 16845717546) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178761) (lf 13556596758) (lf 3178761) (lf 3178761))) (node (node (lf 12349243528) (lf 981870487788011548) (lf 12349243528) (lf 12349243528)) (node (lf 5033730115) (lf 8412697187890150195264) (lf 5033730115) (lf 5033730115)) (node (lf 7181459491) (lf 134701986119728) (lf 7181459491) (lf 7181459491)) (node (lf 3440961) (lf 114361021104176) (lf 3440961) (lf 3440961))) (node (node (lf 11476967587) (lf 116559775957036) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385855918090) (lf 9150611997831264501844) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315693645) (lf 134705745428568) (lf 7315693645) (lf 7315693645)) (node (lf 3424627) (lf 891803990382641190) (lf 3424627) (lf 3424627)))) (node (node (node (lf 10000343173) (lf 1026922978950807610) (lf 10000343173) (lf 10000343173)) (node (lf 8707655931444491223180) (lf 868404) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728707) (lf 1130514566540247052) (lf 1728707) (lf 1728707)) (node (lf 136905775456441) (lf 108861046964236) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3288473613) (lf 10469408796) (lf 3288473613) (lf 3288473613)) (node (lf 105015911276699) (lf 8043681238323460374586) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029609626) (lf 1103478676735262756) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211543) (lf 1071971067906097174) (lf 3211543) (lf 3211543))) (node (node (lf 87421711769747) (lf 10469851164) (lf 87421711769747) (lf 87421711769747)) (node (lf 97926681079912863791333380) (lf 136352327729216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099008067021611234) (lf 16443179076) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3457357) (lf 14496235588) (lf 3457357) (lf 3457357))) (node (node (lf 55528894341157) (lf 900819985864507444) (lf 55528894341157) (lf 55528894341157)) (node (lf 59928551710733) (lf 1117012562409242714) (lf 59928551710733) (lf 59928551710733)) (node (lf 1958094) (lf 7969687068957837836296) (lf 1958094) (lf 1958094)) (node (lf 3473789) (lf 101166881472560) (lf 3473789) (lf 3473789)))) (node (node (node (lf 9740205138888510980100) (lf 112157300195339) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 401453) (lf 7822320307239519846454) (lf 401453) (lf 401453)) (node (lf 1098999269854716052) (lf 2056214) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 208915397509228) (lf 7969885229540465754124) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10403094675) (lf 8043618171436002656284) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244527) (lf 8265123232001670463546) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101321435) (lf 1130507971215212582) (lf 15101321435) (lf 15101321435)) (node (lf 3408169) (lf 909828290133966874) (lf 3408169) (lf 3408169))) (node (node (lf 1279038238836817932) (lf 7822239236948668891180) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 48933166964805) (lf 126457259802696) (lf 48933166964805) (lf 48933166964805)) (node (lf 127008828350631) (lf 138004280098878) (lf 127008828350631) (lf 127008828350631)) (node (lf 3277151) (lf 6272640672762163413028) (lf 3277151) (lf 3277151))) (node (node (lf 126455045701766) (lf 1035930175722176564) (lf 126455045701766) (lf 126455045701766)) (node (lf 1695823) (lf 15435907174) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 7969732104954111623176) (lf 974899) (lf 974899)) (node (lf 819749699509993516) (lf 7969930285327948841008) (lf 819749699509993516) (lf 819749699509993516))))) (node (node (node (node (lf 1106053) (lf 136348770959412) (lf 130857454469230) (lf 1106053)) (node (lf 102266125508746) (lf 13422362676) (lf 102266125508746) (lf 102266125508746)) (node (lf 16040845519) (lf 1130500272620437512) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 936823494653018120) (lf 1859795) (lf 1859795))) (node (node (lf 112710479126669) (lf 15301959780) (lf 112710479126669) (lf 112710479126669)) (node (lf 29140480991253) (lf 116560447045686) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777877) (lf 1130500273828397082) (lf 1777877) (lf 1777877)) (node (lf 3195139) (lf 7305703368091958116372) (lf 3195139) (lf 3195139))) (node (node (lf 14295408773) (lf 918820093004709916) (lf 14295408773) (lf 14295408773)) (node (lf 106115691421881) (lf 9150485886046581620800) (lf 106115691421881) (lf 106115691421881)) (node (lf 1153045214564942040) (lf 1130514568553513002) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522871) (lf 118758396592166) (lf 3522871) (lf 3522871))) (node (node (lf 14966841503) (lf 9150485875051465343020) (lf 14966841503) (lf 14966841503)) (node (lf 1044949476249747592) (lf 13691076684) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 109412288176133265261609034) (lf 1130534361642156102) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3506539) (lf 1044949473765752868) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1089541) (lf 1035927979182309430) (lf 8191327255104513048646) (lf 1089541)) (node (lf 130303739125925) (lf 14630469684) (lf 130303739125925) (lf 130303739125925)) (node (lf 1008921229322191048) (lf 1103512759717183496) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712130791) (lf 84671790792716) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187979) (lf 7084324429206577840156) (lf 1187979) (lf 1187979)) (node (lf 1107989974287311014) (lf 12214681654) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1794139) (lf 16845881406) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 101166881308694) (lf 3195149) (lf 3195149))) (node (node (lf 14497022088) (lf 8486511165991677591580) (lf 14497022088) (lf 14497022088)) (node (lf 14161600707) (lf 8486511185782886891584) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 1130514568956166192) (lf 15504007363) (lf 15504007363)) (node (lf 3178821) (lf 13289062470) (lf 3178821) (lf 3178821))) (node (node (lf 12013854883) (lf 119858310889516) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 1117009263874359380) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676909) (lf 134706148212846) (lf 15906676909) (lf 15906676909)) (node (lf 3408249) (lf 7969885243834116915238) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074183301) (lf 1116994971498381370) (lf 11074183301) (lf 11074183301)) (node (lf 3288719403) (lf 7527109351664846848054) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 127552745070604) (lf 1744981) (lf 1744981)) (node (lf 136904835801273) (lf 828752500785184780) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5436219409) (lf 7822239228152575868956) (lf 5436219409) (lf 5436219409)) (node (lf 9224227824150620029082) (lf 9150485882748046737466) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853197) (lf 1130507971080994852) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 104463939911706) (lf 3326231) (lf 3326231))) (node (node (lf 120407060603027) (lf 900814488306352172) (lf 120407060603027) (lf 120407060603027)) (node (lf 12027736542807803314182) (lf 112163608428616) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1099008067021611172) (lf 138002669437008) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3375445) (lf 111063962566726) (lf 3375445) (lf 3375445))) (node (node (lf 94569074278532) (lf 1008906378532012084) (lf 94569074278532) (lf 94569074278532)) (node (lf 12249124497688531386436) (lf 1026943867457142880) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449976881) (lf 12349145096) (lf 7449976881) (lf 7449976881)) (node (lf 774704907143184412) (lf 1071957878195994672) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 106507) (lf 116557561544788) (lf 106507) (lf 106507)) (node (lf 106114751766673) (lf 9150485880549023481910) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967005383) (lf 134701985955862) (lf 14967005383) (lf 14967005383)) (node (lf 2056381) (lf 972858889278242836) (lf 2056381) (lf 2056381))) (node (node (lf 14161240211) (lf 9150422815860589019164) (lf 14161240211) (lf 14161240211)) (node (lf 96111964126363120197550110) (lf 9150566947541339553850) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321375) (lf 1130512369261789222) (lf 15101321375) (lf 15101321375)) (node (lf 3195179) (lf 127553684144154) (lf 3195179) (lf 3195179))) (node (node (lf 121506572181645) (lf 9150404810258172526636) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933166964745) (lf 8486457149184428113996) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266394278) (lf 134704133701700) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490145) (lf 7010528450110397169700) (lf 3490145) (lf 3490145))) (node (node (lf 3288653861) (lf 918839882200645684) (lf 3288653861) (lf 3288653861)) (node (lf 7449747535) (lf 134701181263908) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 7674593206973476683784) (lf 811091) (lf 811091)) (node (lf 981879286095626284) (lf 8781623053369664536624) (lf 981879286095626284) (lf 981879286095626284))))) (node (node (node (node (lf 1597573) (lf 1138740) (lf 972886377069330500) (lf 1597573)) (node (lf 26941055131685) (lf 112157300195380) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436448841) (lf 134699301765128) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 7969885227341442498568) (lf 2007157) (lf 2007157))) (node (node (lf 112711552835717) (lf 15436144742) (lf 112711552835717) (lf 112711552835717)) (node (lf 1387172460461588500) (lf 981884781439172662) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16711885001) (lf 137999044608026) (lf 16711885001) (lf 16711885001)) (node (lf 3293443) (lf 7674737328758622568468) (lf 3293443) (lf 3293443))) (node (node (lf 1252017190627065862) (lf 8412670146501176623132) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 869299194305118384) (lf 9150503900445091135552) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1859683) (lf 134705745051690) (lf 1859683) (lf 1859683)) (node (lf 3506491) (lf 108863060230186) (lf 3506491) (lf 3506491))) (node (node (lf 6644080675) (lf 8412634126500250615852) (lf 6644080675) (lf 6644080675)) (node (lf 1663051) (lf 8486484175180238897236) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 138004280197194) (lf 1941613) (lf 1941613)) (node (lf 3375473) (lf 7453277330577507614758) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4630585349) (lf 1116992772475125814) (lf 1071984268622544976) (lf 4630585349)) (node (lf 97318390243469) (lf 1117015860944044084) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229187940496) (lf 16845471756) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577781943) (lf 6493947545257412608012) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302667) (lf 819740897712701468) (lf 1302667) (lf 1302667)) (node (lf 16711622839) (lf 8043645209526441345082) (lf 16711622839) (lf 16711622839)) (node (lf 12765696389844703002650) (lf 16846028880) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3162383) (lf 114361557975062) (lf 3162383) (lf 3162383))) (node (node (lf 50029725442067) (lf 8486529180390187106332) (lf 50029725442067) (lf 50029725442067)) (node (lf 1017928978064261315) (lf 8486529200181396406336) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 59930162274341) (lf 972874284790382640) (lf 59930162274341) (lf 59930162274341)) (node (lf 3227975) (lf 1900728) (lf 3227975) (lf 3227975))) (node (node (lf 8338730055520019054755) (lf 1026915280154820652) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981897982156300426) (lf 8486511200076538052698) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7449960551) (lf 81372987424776) (lf 7449960551) (lf 7449960551)) (node (lf 3506553) (lf 8191327237512327004198) (lf 3506553) (lf 3506553)))) (node (node (node (lf 188423) (lf 12885426187) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 8486340043499488362550) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486623764) (lf 1130494775867523092) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9187586568371679461560) (lf 1044928581433901068) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11879456905) (lf 8486322014807327686684) (lf 11879456905) (lf 11879456905)) (node (lf 12953559227) (lf 112162668904506) (lf 12953559227) (lf 12953559227)) (node (lf 15101304989) (lf 1130525563267301412) (lf 15101304989) (lf 15101304989)) (node (lf 3375389) (lf 6272631660065350516762) (lf 3375389) (lf 3375389))) (node (node (lf 8043492070650799079562) (lf 1008900880973856812) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13893181639) (lf 8265123239698251857992) (lf 13893181639) (lf 13893181639)) (node (lf 13208400242012121219110) (lf 16846225592) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490133) (lf 114362765934666) (lf 3490133) (lf 3490133))) (node (node (lf 1026915284114751620) (lf 1116992771199516724) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510062301325) (lf 1117015860944126048) (lf 121510062301325) (lf 121510062301325)) (node (lf 202317522370608) (lf 114358336749576) (lf 202317522370608) (lf 202317522370608)) (node (lf 837755301926486044) (lf 891809487940780080) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 1155211) (lf 14227767307) (lf 1155211) (lf 1155211)) (node (lf 12886352016) (lf 8265060179407863906358) (lf 12886352016) (lf 12886352016)) (node (lf 135254830153938) (lf 138001460477974) (lf 135254830153938) (lf 135254830153938)) (node (lf 2105533) (lf 12349243412) (lf 2105533) (lf 2105533))) (node (node (lf 46731190509587) (lf 8265006121918684200988) (lf 46731190509587) (lf 46731190509587)) (node (lf 106115691405495) (lf 9150593969139103825978) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843297) (lf 1130522264866586662) (lf 1843297) (lf 1843297)) (node (lf 3440941) (lf 91270471270436) (lf 3440941) (lf 3440941))) (node (node (lf 990895282651873420) (lf 837764095804915756) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 48933703852041) (lf 8486484170782192386124) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108608659657) (lf 138003205521476) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424613) (lf 7453277329477995986980) (lf 3424613) (lf 3424613))) (node (node (lf 162730942447652) (lf 1026926274868150324) (lf 162730942447652) (lf 162730942447652)) (node (lf 6375989319) (lf 1130480481410842632) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 7305703361494888349704) (lf 2023669) (lf 2023669)) (node (lf 1116987274916986924) (lf 114361557975108) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 1597575) (lf 918834384642424839) (lf 972891874627551300) (lf 1597575)) (node (lf 11068532859376786292772) (lf 1035944469373550644) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 101553310987325458780586000) (lf 1103496267042521096) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958517) (lf 8781587002582412951560) (lf 958517) (lf 958517))) (node (node (lf 7527046280383705464964) (lf 136348770959466) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11437512784544503578662) (lf 1008906379203444790) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101272277) (lf 138004279803930) (lf 15101272277) (lf 15101272277)) (node (lf 3482023) (lf 10334978070) (lf 3482023) (lf 3482023))) (node (node (lf 12416360585) (lf 116558702215196) (lf 12416360585) (lf 12416360585)) (node (lf 1153027620231119024) (lf 954868681233039424) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7181492323) (lf 134702523875376) (lf 7181492323) (lf 7181492323)) (node (lf 3309887) (lf 104465416306736) (lf 3309887) (lf 3309887))) (node (node (lf 3422904355) (lf 112161729380396) (lf 3422904355) (lf 3422904355)) (node (lf 58829979639883) (lf 1008922871877861460) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742765) (lf 1130525566220091472) (lf 7315742765) (lf 7315742765)) (node (lf 3482023) (lf 891813892429758502) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 918836587893719098) (lf 2483200005) (lf 2483200005)) (node (lf 103915460010125) (lf 15301640244) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698586323) (lf 1103478675124649996) (lf 14698586323) (lf 14698586323)) (node (lf 206716307161204) (lf 93467883945996) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1695903) (lf 1008892084880834588) (lf 1695903) (lf 1695903)) (node (lf 34638576050203) (lf 864793390150582330) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 2007272) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 130849266237462) (lf 3293455) (lf 3293455))) (node (node (lf 85231410240267290920763402) (lf 1035913683316555804) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55530505183301) (lf 1035933474525855808) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076771388835266596) (lf 138004279984176) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244363) (lf 114361960628286) (lf 3244363) (lf 3244363))) (node (node (lf 3557138469) (lf 126455380754476) (lf 3557138469) (lf 3557138469)) (node (lf 44535388921925) (lf 1026940568922259546) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076833871) (lf 9126985736) (lf 61030076833871) (lf 61030076833871)) (node (lf 3375485) (lf 972878685991010346) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1368199) (lf 13422362635) (lf 1368199) (lf 1368199)) (node (lf 7449468967) (lf 7527136373262611120182) (lf 7449468967) (lf 7449468967)) (node (lf 1098999269854716114) (lf 1130517865612050452) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1007675) (lf 909828289194442764) (lf 1007675) (lf 1007675))) (node (node (lf 1204243) (lf 7084387479601361141788) (lf 1204243) (lf 1204243)) (node (lf 12953559197) (lf 8486457139288823463994) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 1130496976098770982) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 828753601236353050) (lf 3522845) (lf 3522845))) (node (node (lf 1286173) (lf 11543150636) (lf 1286173) (lf 1286173)) (node (lf 15503843527) (lf 9150593976835685220424) (lf 15503843527) (lf 15503843527)) (node (lf 131407277777095) (lf 1130514569895690302) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440987) (lf 118761215164496) (lf 3440987) (lf 3440987))) (node (node (lf 6912663591) (lf 954865381221548084) (lf 6912663591) (lf 6912663591)) (node (lf 1062963875027697804) (lf 126459138850916) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 958547) (lf 7010501413119470108680) (lf 958547) (lf 958547)) (node (lf 1116978478823964700) (lf 7969885249331675054128) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 1155085) (lf 14630871130) (lf 1155085) (lf 1155085)) (node (lf 3557187603) (lf 9150503894947532996662) (lf 3557187603) (lf 3557187603)) (node (lf 1777753) (lf 138003608223766) (lf 1777753) (lf 1777753)) (node (lf 1941725) (lf 111060607123476) (lf 1941725) (lf 1941725))) (node (node (lf 46732801187861) (lf 9150449837458353291292) (lf 46732801187861) (lf 46732801187861)) (node (lf 105565935583414) (lf 125356808634426) (lf 105565935583414) (lf 105565935583414)) (node (lf 193520556769360) (lf 138004279902246) (lf 193520556769360) (lf 193520556769360)) (node (lf 3391797) (lf 111061680865316) (lf 3391797) (lf 3391797))) (node (node (lf 2080595991) (lf 864785693569187884) (lf 2080595991) (lf 2080595991)) (node (lf 128107668906183) (lf 9150593979034708475980) (lf 128107668906183) (lf 128107668906183)) (node (lf 136355080093924) (lf 1130514570432561222) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359079) (lf 855785095276511268) (lf 3359079) (lf 3359079))) (node (node (lf 58826892337187) (lf 12885426228) (lf 58826892337187) (lf 58826892337187)) (node (lf 14027448519) (lf 1103466580228128776) (lf 14027448519) (lf 14027448519)) (node (lf 2007219) (lf 891813890416492552) (lf 2007219) (lf 2007219)) (node (lf 102263909990452) (lf 972886383511928902) (lf 102263909990452) (lf 102263909990452)))))) (node (node (node (node (node (lf 548883) (lf 126453166161972) (lf 972891881070067792) (lf 548883)) (node (lf 90068884532267569981440010) (lf 1026930672914726964) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 1130494775062216712) (lf 16040714443) (lf 16040714443)) (node (lf 2056419) (lf 1071957875511640072) (lf 2056419) (lf 2056419))) (node (node (lf 81000834017446539126980612) (lf 1117018061242564708) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824099) (lf 8486457137089800208438) (lf 12550824099) (lf 12550824099)) (node (lf 15101272277) (lf 1130493676758532122) (lf 15101272277) (lf 15101272277)) (node (lf 17249018049) (lf 7305658332095684329492) (lf 17249018049) (lf 17249018049))) (node (node (lf 117108525670547) (lf 8486403079600620503068) (lf 117108525670547) (lf 117108525670547)) (node (lf 175926223028272) (lf 136351925076026) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345441489) (lf 138001058709546) (lf 141302345441489) (lf 141302345441489)) (node (lf 3359031) (lf 108862791794726) (lf 3359031) (lf 3359031))) (node (node (lf 6375858207) (lf 8043681230626878980140) (lf 6375858207) (lf 6375858207)) (node (lf 128107668906121) (lf 1035940071595622476) (lf 128107668906121) (lf 128107668906121)) (node (lf 59930564976683) (lf 134705745281094) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391851) (lf 7969885242734605287460) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597587) (lf 1026920779659116598) (lf 127558247759940) (lf 1597587)) (node (lf 97318390292621) (lf 1035947767908483124) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724066449) (lf 1130525561388253192) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121147495) (lf 9395421196) (lf 8121147495) (lf 8121147495))) (node (node (lf 385055) (lf 16643981323) (lf 385055) (lf 385055)) (node (lf 9076653869361651925158) (lf 125356540198966) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272265) (lf 16845766704) (lf 15101272265) (lf 15101272265)) (node (lf 3227913) (lf 14496235542) (lf 3227913) (lf 3227913))) (node (node (lf 14496727176) (lf 9150566931048665137180) (lf 14496727176) (lf 14496727176)) (node (lf 5033746499) (lf 9150566950839874437184) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 138000521003056) (lf 15504023779) (lf 15504023779)) (node (lf 3506497) (lf 118759067680816) (lf 3506497) (lf 3506497))) (node (node (lf 12013838499) (lf 8265123224305089069100) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 125358553464916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315693613) (lf 1130534362850115672) (lf 7315693613) (lf 7315693613)) (node (lf 3473779) (lf 936839987327434790) (lf 3473779) (lf 3473779)))) (node (node (node (lf 11074084997) (lf 1035930178205564986) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486540) (lf 16643981364) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728659) (lf 1130517865075179532) (lf 1728659) (lf 1728659)) (node (lf 141303956185305) (lf 111060070252556) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5435957261) (lf 7084369465202851627036) (lf 5435957261) (lf 5435957261)) (node (lf 105015911211163) (lf 8265042167208377647162) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224362949183415074970) (lf 792723702625468452) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227927) (lf 1071975465952673814) (lf 3227927) (lf 3227927))) (node (node (lf 102815008792731) (lf 136349911810076) (lf 102815008792731) (lf 102815008792731)) (node (lf 1630279) (lf 8486421118188385828936) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229092) (lf 134703463465030) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3490125) (lf 14898937924) (lf 3490125) (lf 3490125))) (node (node (lf 55528357404677) (lf 918834384642424884) (lf 55528357404677) (lf 55528357404677)) (node (lf 59928820162629) (lf 14630600794) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040902862) (lf 90169080578056) (lf 16040902862) (lf 16040902862)) (node (lf 3506557) (lf 891813893100847152) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13490004101) (lf 112159515033676) (lf 13490004101) (lf 13490004101)) (node (lf 4362477613) (lf 8043681236124437119030) (lf 4362477613) (lf 4362477613)) (node (lf 14967054547) (lf 137999715434518) (lf 14967054547) (lf 14967054547)) (node (lf 2105595) (lf 7969930265536739541004) (lf 2105595) (lf 2105595))) (node (node (lf 12013707411) (lf 8264979100320919928860) (lf 12013707411) (lf 12013707411)) (node (lf 35738356244511) (lf 8412697184591615311930) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025195727) (lf 134701315031078) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457321) (lf 936849887898239002) (lf 3457321) (lf 3457321))) (node (node (lf 156132597465100) (lf 8264961094718503436332) (lf 156132597465100) (lf 156132597465100)) (node (lf 40136939708425) (lf 1117002666804592712) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143297191) (lf 1130534361105285182) (lf 131407143297191) (lf 131407143297191)) (node (lf 3318163) (lf 828753601907441700) (lf 3318163) (lf 3318163))) (node (node (lf 1035927981061849222) (lf 1116994970222805044) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465227) (lf 136354877866086) (lf 5436465227) (lf 5436465227)) (node (lf 1007715) (lf 1044925282630533128) (lf 1007715) (lf 1007715)) (node (lf 837764098019508268) (lf 8781587024572645507120) (lf 837764098019508268) (lf 837764098019508268))))) (node (node (node (node (lf 1138821) (lf 425991) (lf 936853181466968126) (lf 1138821)) (node (lf 837764100167843978) (lf 954875276826345524) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8781650092566125297862) (lf 134702523547656) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859763) (lf 972852292208853000) (lf 1859763) (lf 1859763))) (node (node (lf 112711552868493) (lf 126453166194790) (lf 112711552868493) (lf 112711552868493)) (node (lf 1387172460461703204) (lf 8265123229802647207990) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101272265) (lf 101165405528090) (lf 15101272265) (lf 15101272265)) (node (lf 3227907) (lf 891813891221798932) (lf 3227907) (lf 3227907))) (node (node (lf 117108525670533) (lf 9150503880653881835548) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691389105) (lf 109964048269376) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214564942032) (lf 1130517867088445482) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359035) (lf 15570616358) (lf 3359035) (lf 3359035))) (node (node (lf 122058542669978) (lf 109962706092076) (lf 122058542669978) (lf 122058542669978)) (node (lf 1044953874296258696) (lf 136353133035596) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 109412288176133265261609002) (lf 1130517869235929162) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539307) (lf 1071984265669754916) (lf 3539307) (lf 3539307)))) (node (node (node (lf 872488965) (lf 100064618692662) (lf 1071984268219891786) (lf 872488965)) (node (lf 103915460059277) (lf 1026943867054456884) (lf 103915460059277) (lf 103915460059277)) (node (lf 941365585509941392) (lf 1130534357481406472) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2040055) (lf 6051225687487578062860) (lf 2040055) (lf 2040055))) (node (node (lf 1187975) (lf 7822194192156302082076) (lf 1187975) (lf 1187975)) (node (lf 1107989974220161190) (lf 136351656640566) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232909840411) (lf 2056260) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 855780690384781334) (lf 3244301) (lf 3244301))) (node (node (lf 118759605043336) (lf 1008892085552283676) (lf 118759605043336) (lf 118759605043336)) (node (lf 15235342531) (lf 1008911876761583680) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 1103496269726875696) (lf 15504007331) (lf 15504007331)) (node (lf 3227973) (lf 13557497930) (lf 3227973) (lf 3227973))) (node (node (lf 15235080355) (lf 1008900881645305900) (lf 15235080355) (lf 15235080355)) (node (lf 981897982156300482) (lf 14227947604) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15906480301) (lf 138004683096174) (lf 15906480301) (lf 15906480301)) (node (lf 3424633) (lf 8191246172719034187814) (lf 3424633) (lf 3424633)))) (node (node (node (lf 738671712145571973) (lf 12482723851) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 3288719399) (lf 8043618185729653817398) (lf 3288719399) (lf 3288719399)) (node (lf 48933972369429) (lf 1103512759985618956) (lf 48933972369429) (lf 48933972369429)) (node (lf 9445854497302812360920) (lf 7674584201973245181964) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 9731940489) (lf 8043600157037493141532) (lf 9731940489) (lf 9731940489)) (node (lf 9224227824150619963546) (lf 109963645616186) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853149) (lf 1130512369127571492) (lf 14832853149) (lf 14832853149)) (node (lf 3195163) (lf 108861986488346) (lf 3195163) (lf 3195163))) (node (node (lf 120409073885339) (lf 918828887084269612) (lf 120409073885339) (lf 120409073885339)) (node (lf 12027736546106405347334) (lf 954873079279550536) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1892455) (lf 118759604838488) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 114362497499206) (lf 3391829) (lf 3391829))) (node (node (lf 125355869642914) (lf 1026920777309929524) (lf 125355869642914) (lf 125355869642914)) (node (lf 12249124497688531386380) (lf 125359358771296) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449747505) (lf 9127362568) (lf 7449747505) (lf 7449747505)) (node (lf 85771235524636) (lf 855780690787549232) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 221195) (lf 1117009264881107028) (lf 221195) (lf 221195)) (node (lf 105564995944592) (lf 109963377180726) (lf 105564995944592) (lf 105564995944592)) (node (lf 16577716423) (lf 138000520839190) (lf 16577716423) (lf 16577716423)) (node (lf 2105589) (lf 6051225691885624573972) (lf 2105589) (lf 2105589))) (node (node (lf 945853788618653843) (lf 102265050841116) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 11732417495893935505438) (lf 119859250413626) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14967070927) (lf 1130514568285077542) (lf 14967070927) (lf 14967070927)) (node (lf 3244331) (lf 7674755346455666966554) (lf 3244331) (lf 3244331))) (node (node (lf 846763051944411276) (lf 100067101294636) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 48933703852101) (lf 954875278302806092) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076843046387410583718) (lf 114357464334404) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3514795) (lf 1044928583044513828) (lf 3514795) (lf 3514795))) (node (node (lf 2617548809) (lf 954868679756480564) (lf 2617548809) (lf 2617548809)) (node (lf 5302214727) (lf 137999850315814) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 1044926382142177288) (lf 811059) (lf 811059)) (node (lf 1008900883859898412) (lf 1071984266475061296) (lf 1008900883859898412) (lf 1008900883859898412))))) (node (node (node (node (lf 1138823) (lf 837769590141796359) (lf 999907975236206660) (lf 1138823)) (node (lf 26941055131661) (lf 1117004865827602484) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223437) (lf 1103490769484300296) (lf 6510223437) (lf 6510223437)) (node (lf 991349) (lf 7969903241739952013320) (lf 991349) (lf 991349))) (node (node (lf 112711552966797) (lf 15435874315) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499191) (lf 119858981978166) (lf 1499191) (lf 1499191)) (node (lf 1777865) (lf 1130512368456482842) (lf 1777865) (lf 1777865)) (node (lf 3350935) (lf 8191246162823429537812) (lf 3350935) (lf 3350935))) (node (node (lf 1252030384766599174) (lf 8486457122796149047324) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 9445602264933595545776) (lf 112163071557696) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6913040483) (lf 138004279935018) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 111062083518506) (lf 3522875) (lf 3522875))) (node (node (lf 2886000675) (lf 8486421102795223040044) (lf 2886000675) (lf 2886000675)) (node (lf 50033081294923) (lf 981901274113589332) (lf 50033081294923) (lf 50033081294923)) (node (lf 893035) (lf 1130534361910591562) (lf 893035) (lf 893035)) (node (lf 3408241) (lf 1044931881713664038) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1409392645) (lf 12214255623) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577765) (lf 15033172020) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728595) (lf 1130493675819008012) (lf 1728595) (lf 1728595)) (node (lf 2023607) (lf 7010456379322219577356) (lf 2023607) (lf 2023607))) (node (node (lf 1695883) (lf 837755296490618908) (lf 1695883) (lf 1695883)) (node (lf 16711688377) (lf 8265006138411358617658) (lf 16711688377) (lf 16711688377)) (node (lf 12765696389844702937114) (lf 14496473176) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3211535) (lf 130854232637462) (lf 3211535) (lf 3211535))) (node (node (lf 50031738724379) (lf 1026906484061798428) (lf 50031738724379) (lf 50031738724379)) (node (lf 42336097181763) (lf 1026926275271098432) (lf 42336097181763) (lf 42336097181763)) (node (lf 13134604257418382426180) (lf 1130525564072607792) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3260743) (lf 12751241278) (lf 3260743) (lf 3260743))) (node (node (lf 1351717) (lf 9150611975841031946284) (lf 1351717) (lf 1351717)) (node (lf 981896882577490058) (lf 1008926170412744794) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7449960527) (lf 666607516205088776) (lf 7449960527) (lf 7449960527)) (node (lf 3539321) (lf 1071984265803972646) (lf 3539321) (lf 3539321)))) (node (node (node (lf 319495) (lf 954873081225707592) (lf 319495) (lf 319495)) (node (lf 4228243499) (lf 837769593363054646) (lf 4228243499) (lf 4228243499)) (node (lf 12544308434414017740820) (lf 1130507970007253012) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056315) (lf 1044931879968833548) (lf 2056315) (lf 2056315))) (node (node (lf 14026940553) (lf 819740901202378780) (lf 14026940553) (lf 14026940553)) (node (lf 12685107373) (lf 8043735281518988918842) (lf 12685107373) (lf 12685107373)) (node (lf 14832804045) (lf 134705745002532) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 6493992588950267789338) (lf 3391773) (lf 3391773))) (node (node (lf 8043618172539944263818) (lf 1035922479140732972) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 127007486189767) (lf 981894677043822664) (lf 127007486189767) (lf 127007486189767)) (node (lf 13208400238163494748198) (lf 134706147819630) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3539285) (lf 118760812511306) (lf 3539285) (lf 3539285))) (node (node (lf 125355869642884) (lf 12214255668) (lf 125355869642884) (lf 125355869642884)) (node (lf 130306155323533) (lf 15033253984) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657385143260282928) (lf 118756383326216) (lf 1657385143260282928) (lf 1657385143260282928)) (node (lf 1008892084880637959) (lf 936845484885573680) (lf 1008892084880637959) (lf 1008892084880637959)))) (node (node (node (lf 1269899) (lf 119856096428122) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 8412634131997808754742) (lf 1466419) (lf 1466419)) (node (lf 135254427451590) (lf 138001997414422) (lf 135254427451590) (lf 135254427451590)) (node (lf 2007277) (lf 104463537258516) (lf 2007277) (lf 2007277))) (node (node (lf 46732801122323) (lf 8412580074508629049372) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115691405471) (lf 123157785346106) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457315920) (lf 1130525563401519142) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457325) (lf 96768029491236) (lf 3457325) (lf 3457325))) (node (node (lf 8117414155484147122316) (lf 9150422824656682041388) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 119311039013063) (lf 981896876067078220) (lf 119311039013063) (lf 119311039013063)) (node (lf 136904835915977) (lf 138003608223812) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457381) (lf 7674638258362913259556) (lf 3457381) (lf 3457381))) (node (node (lf 162730942447624) (lf 1035933474257109044) (lf 162730942447624) (lf 162730942447624)) (node (lf 7449731143) (lf 1103463281693196296) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 7453277314084833198088) (lf 2056437) (lf 2056437)) (node (lf 11543085067) (lf 118759604551748) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 1204363) (lf 918834388602028086) (lf 127557308121156) (lf 1204363)) (node (lf 11068532859376786292748) (lf 1117009263874179124) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912858317001) (lf 936823497538797576) (lf 114912858317001) (lf 114912858317001)) (node (lf 2040053) (lf 1044953869933281288) (lf 2040053) (lf 2040053))) (node (node (lf 7527046286980976582794) (lf 1106026) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11437512780695877238806) (lf 9150593966940080570422) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136903762026697) (lf 1130534358689366042) (lf 136903762026697) (lf 136903762026697)) (node (lf 3514795) (lf 101165404733462) (lf 3514795) (lf 3514795))) (node (node (lf 14563844233) (lf 8265123215508996046876) (lf 14563844233) (lf 14563844233)) (node (lf 1153027620096901296) (lf 9150539929242110165056) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6913024067) (lf 101166881923120) (lf 6913024067) (lf 6913024067)) (node (lf 3350935) (lf 11811717168) (lf 3350935) (lf 3350935))) (node (node (lf 6644129827) (lf 8265096202707324796972) (lf 6644129827) (lf 6644129827)) (node (lf 58829979607107) (lf 9150593983432754987092) (lf 58829979607107) (lf 58829979607107)) (node (lf 893029) (lf 134705745363024) (lf 893029) (lf 893029)) (node (lf 3539313) (lf 972878685722574886) (lf 3539313) (lf 3539313)))) (node (node (node (lf 4630683653) (lf 981886982408585274) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 126450951569460) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 1130500272888872972) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583256) (lf 96766418878476) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 927828394321723526) (lf 1026906483658752028) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 11585104751532957909034) (lf 9150449853951027707962) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 120410684874907) (lf 16846274670) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326223) (lf 972886377069330454) (lf 3326223) (lf 3326223))) (node (node (lf 85232590831888008332066826) (lf 9150620974244193681436) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042054213) (lf 126456722931776) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134604257418382180388) (lf 1103512762401538096) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3260747) (lf 13288128580) (lf 3260747) (lf 3260747))) (node (node (lf 6778363941) (lf 1116987273641803820) (lf 6778363941) (lf 6778363941)) (node (lf 44535388921869) (lf 125358956118106) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503516619794991923246) (lf 936823494652641288) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3391869) (lf 127555698245674) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1630343) (lf 954875280517398604) (lf 1630343) (lf 1630343)) (node (lf 7449600047) (lf 8265006136212335362102) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834406036) (lf 134705744871444) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056411) (lf 936849886958714892) (lf 2056411) (lf 2056411))) (node (node (lf 1543675923) (lf 7379535384781250838556) (lf 1543675923) (lf 1543675923)) (node (lf 12684992669) (lf 954865382698156090) (lf 12684992669) (lf 12684992669)) (node (lf 53332690034767) (lf 792724802137096230) (lf 53332690034767) (lf 53332690034767)) (node (lf 3424547) (lf 7969741122048971030554) (lf 3424547) (lf 3424547))) (node (node (lf 15944730714125) (lf 7084369473998944649260) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486430125394151096454) (lf 123158724870216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777063) (lf 1130517868430622782) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473755) (lf 130855843250256) (lf 3473755) (lf 3473755))) (node (node (lf 88859811120685952352403462) (lf 981886979388424244) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854109071898132620) (lf 1117018059967381604) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1007735) (lf 7305649318299359805448) (lf 1007735) (lf 1007735)) (node (lf 10469212171) (lf 8191246178216592326704) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 24740152582149) (lf 123154631311456) (lf 24740152582149) (lf 24740152582149)) (node (lf 3959873587) (lf 112162400469046) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332425) (lf 16443572246) (lf 53332287332425) (lf 53332287332425)) (node (lf 1941693) (lf 114359142055956) (lf 1941693) (lf 1941693))) (node (node (lf 46732801122309) (lf 105563585773596) (lf 46732801122309) (lf 46732801122309)) (node (lf 105565935583390) (lf 1035930175990972474) (lf 105565935583390) (lf 105565935583390)) (node (lf 123710025212113) (lf 1071947978631921702) (lf 123710025212113) (lf 123710025212113)) (node (lf 3424565) (lf 114360215797796) (lf 3424565) (lf 3424565))) (node (node (lf 4228112411) (lf 9150449846254446313516) (lf 4228112411) (lf 4228112411)) (node (lf 128106595147913) (lf 123158993305676) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108541542600) (lf 1103496271203270726) (lf 128108541542600) (lf 128108541542600)) (node (lf 3408231) (lf 891813892295540772) (lf 3408231) (lf 3408231))) (node (node (lf 58827831877675) (lf 918844280247222324) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966989007) (lf 1130488177992351752) (lf 14966989007) (lf 14966989007)) (node (lf 2056439) (lf 936849886690279432) (lf 2056439) (lf 2056439)) (node (lf 112159514787892) (lf 999907981276201030) (lf 112159514787892) (lf 112159514787892)))))))
set_option maxRecDepth 524288 in
private def p35574 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9842ff8609017a06342e49197228d467620080bea33709341278cdca333463418151978ace11ea660c1f31981465607290f0a2c34584130917b231a462a8c9c1a3039946466298c8502be30d28c5c6612315463e33082b7056a0bf28c6c0bd0b89462e18182b105fd45768ae8c64a31302ac88086ec8dd71ee437551618cc225e40f6918912de0bf413f82b71386257430b862922c14626158918784d626028c2c65f1a1a426c6855183832e154c0ef518181c645c28bfc11318d545f62e78cb48d4f1ea4353517b8e7e328a8bcc29722e145de02a8114a2eb162c67751738cbe0fcc1fb8cef213633b28b8c055226945be06680aaa2db1f2c387516b8aa636228b4c0bd0605459e32f807b21360ed462183d31b0145960648c02a2c718748b0c28f22bf430431e515d82fa32128adccef0aa635f2356c7bb0d59415e2f9866520ae1e828acc5b5178d455e0258098a2ab1ad43dc86aaa2a7198458051518cda19ac021804502ed43b61fd90ec8d7f0fcc1fb8d7c8d2f1ce405586970d7d453e2e78d0ea29b02ac1a586b922971ea439a514980ae016467650ed80ea197c87651478cda199c330860b0bfe0aac18f82fca28b0c9c1a85143804a08428a0c65f07e60fdc89fcd2d213634aa88fd09b1b091cfe65f873f223e32aa89ec04720e9448e2e78d4ca23f4434877805d0cc2197c150830303c602d405e818d031200a40d183b9194e32946599123042a085c61b473f80ba1cfc0d1911f195544ee89b80aaa2731ea436351378d8e1ea435c513581561ae4348c6910d8e046a899c5cf184144c62e78c9aa25f162c63c512d80de01c4645512b80960732633cc8d02fa31ba361c7b90d851cfe39f866d0cd201d488e82430c0e17dc6338ca10a9644ac10a8ca6a25726e4894c1c312b943e602a90f8a1d743ac352512580ba447e15081e298cf01740f182a11a0d1cfe336866900ea44741218cbf0cd6197c0098025005243c488f80b1017a05ec0c6809d01320ee40b983bb02ba329401290f10cda19a488e824300e2319c6509125191a34dc69680e307f212bc2c583a50e7e04fa893c7930da544960f982152246352c08e8c1aa247197c2c589ab190a44862578cbaa23f19b4333866105fe0c0c150831e98cf19b4334911d048619846338303054231ca633c02521e200a432f80bd031a0ee46378c6718c631e463e82150b1612bc4d5511d8cc206ac108511b8a9e0d4288cc661061e0a8417e51178cc2182c2ff911586060bfc889c30f055544462ba81d2a21f1eec367510d8cda19a4885c661048e092c883c079220d44261259107834a0842882c7b90e61440e3488735069144063dd86b68e7f1b4c3c9873ea1b719b4333866121b543fe330865f21fb01dc0ab50fb8c1617fc02e82ab21c943e607190f781561ae487ac6910d8e0452879c1f11a0143c60c490d08d831eec36050ef8cc201e410650ed87a60ed2842c07b21091e1e84d847a83af1f043c341cf839e004c0eb50eb8f721ad2874c65f07ea0fc4873cd8d2136365a872c66101720c0a871c66121c302c418150df80ba43760d181e28f37175434ec69d0f35436e06a831f05fd436633486070bee011c2a550d7802a00a40e647bd8f7a199286ac66b0c1217dc22e50d388220f62868c6610cbe433e03b815aa19b0d1c23b50cb8c1217fc23b50c98c6e0ac414182a88e1b188c26b845c8d431a8438646a385821c3c35187ab0c7942de85b870e835f188c2458652835b06b40d78612a18f0b74855469f8d3e1ed2862c6270c75430e09b8160a1831eb437ec7c10df91a6e3d7869b0e4a0c1a85fd08700551c863518721061142f639087078f961c1a85dc1dd1f6542e6311843b091a1364085845ea16f1f2c37d50b58522422633290890dfd1e963d285f28ea31ec43a847158ec21dbc38a50b38e9a1d663e58758a163198416682cf050e082a857c6d9215b1ec437f50ab89b642a60468174a14f0b7434150a589ae428e2d583d8886b1ebc3d8876a885b10b40598434a14318842a2867d08b9427e0d381a52131427684c8079034a082a836c32b20d9426e03d840306560ee2168c66105ae0b4284cc66105a1425e3178654a12b0b6c34150938f261b222b0c35f0ab215843095091816e02ec015508f8b3e423630c853f211719943ba90898f621f0a843c1a70352184a239c63308e6017c201835ea10b10141dc50838c5e193a840c40d017d41fe26983dea0fb18043068474a0f718b432a507989a60f8a83bc97f05ae2afa83ac05b070a01aa839c5af0d0541c63308b04a0df016c06a806aa0db01ec20183b088f311e43018472a0d7199c3358512a0d3140c27f8682984f306c2578c26a0cb0ff4832506780b60ff41bd835ea0cb0dec21950438cca0c1c3df87c10e451a663e1869b0dfe1efc34c87ad2085418e26d82df0d05418630485fb05ba417e26d8682a0bb196c1cd859b20b712cc82cc6650eb2415e3e587bca0ab185c31e853920a71eb43b9c7c10ee5414633286f70f3a1f12827c6090bf616bc2698682a09b196c1cd84b881db03a40768172a097108c21580bea09303b40aa50478c2e1214320463f8c2e18a431f5045887e110401550438c7e179414750418b46099c2ec503f8cba09fc17182bea07b16841e6503b84ce168c10e503983ba07d231dc6170c7540de20a841916f9) (ReplayFast.packedGroup 6 0x97412f8ce4a437340412d8d66a23f447c6c95219895e484e2c58bc6a40b319430585ff1946484c17082af2409335632f83f307ee3352902c001190a07bc0f882990cc2329c9029217857a296a909d213195948562c58d08a427328c05881f1195647cc6535211831a32b23d1c7c10f4617ca907c65f0cc247e41718aeea367197c594513b81c6045287ac5b7152943a615e82ec8f0f038c03787869ac302d43308191032e46ca66dc001031e336c6b0846b1ab60d9c6ac4cdb86e635623c3c13d0e1f43d436842f19a32083c66d400185e2328c0c580bd23d2483c17590e900010bae32f85ff0c1201c403987871a1900068f48ca524220bac632818902f6014c387800118ae044c12b913a8e1f48441758c65031205ec05e80b9016a014c32f86610e1e0564012802701ba0ee408986c90f261aec39b80ab04ae09640f28d5d1ace153c2b391451ab548460619212a32f095c1268d228e1f062c0c4817b017a014c2ff86090e1e484c90880ab04ae09648cb8d66a4230bac632817b00a6484435c521382621bfc05e80cb196a30d4876911b19651c3e0ae92130426086465081a30e1e0732909c0c305d631940bd805301061abc908c7a90d8e0462907c18b1975483605e83ef07e636146d5920b8ace1722175c2f105d6328a62ac02f006230e48cf8c54a1d30fe42e290e885d747a41758ca4a413097c68c42eb82621bfc05e82eb2237162c8ff41eb817a02e405a865f1aba426c1dc8d5b00520c8488d81ea85d70a5c0c580bd017202d432f85ff0c12078c0f4802907720bac6ca5203817243722dec5670b7a36228fec54f03c91af618282748b7b02f42af85c885e3319403082f10b7a459465345bd85e247f409886ff031605ec05e805303e207bc66485bd0f261af2900c3f921d10bc605882f104e947e632f8a9699ab32cc661d09b19611af6364817b00a60462178c1ef240647f40c5817b017a02d40298661060a47e412d920105e2330c66a91f1042230dc0c8806d0d790bc60c5820f1a26083c0bd80bd016209cc2e282351a3230ec1fc806d01560bc435d92078f261c6a902cca5041e3282901c0b10186328444f8c34a403096c8fe81310dfe062c0bd80bd00a616f43c9871b05e147fe2e28cbea3fb06246328299195947ee109826ea3f3062465646e39a460a6463745bd84aa065c03886bb0dc602ac0ef854f0b7a17248748daaa3ef19848d2510786460fa4880c00b0156440434646f38ece1bca664c6611992441c68146bd85e21c6438e87a90ece1b8435e81df0156153c1fc85c921d1083e0d2820e8e5f1ea439751f5834a091a38fc71f0e7147ce1878274a3e301d43308227041947be8aa80aaa3db06940e651eb9a060af469151e980f244728f3d1c90615083e3308079044a083a892c1a32249479615e813ca3c7014c061808300ca1a9e35386aea3c3038c08951df857a08028eec66123b7062417f51d980e208020abc0770cda19ac32f866104de02c4068815722bf434407281788e1f01dc336866b0cbe1984008804d0096457a37fc29b190a01848ca82b5056219845828b43148a2fa430e827b0dfe0a4414780f103e6049c185847d0e52190439587b68dff195c14d8c8500c246543308b0505622d0c52282b517d209ec30e866d0cd21c1437d86ff0e561f2c3d887b70e1e1c94161830b03f609841318641138211f4123919f024d475e12191d58492034413a51958c1617fc09291950551465e8cb85c88e231f0438851d38f261bc28e8c0b104e91d2e3a586b38e3e1aca8e7c6f30ece1ac28e6c0c104e9472e068823504dd455e03a80d1046a455a8e4c7af0e4932561b38c94a38f048c23a46958de6002c3b38694913f08d413947918c7a1b9e33287ad0f821efa351c7010b7f1e7437342eb8ac611ea14dc29b0d4641c444f866d0cd6197c3308aad05d62f1c45188a1190a319414c8ca303d2447486e81e30a9e329465080250052064452281bd02b2056c4e0820302f202f404b86ed077217145c687bb196632fc1cb87910b7d471607e8baea38717fc304847aa1d702ac8758064a3630044021915f82f2056214dc6a305360394868818b0cda46b48d8866705c20c642ff8609024211d25f5c5ff0c1211d214dc6a3235a46c463180f119220adc5568beb20e21a8c13f829b148a2fa48af8290a38319b4333811d06311a7e34f8754886b10d427c46a38d4641c28dfc661061e0bf2351c6a3155946f603b865f0cc2056c0ab866d0cd6009400880e5039a08d40bc475b8f821d6a351c27f0cae46f45f486170c521a8a8ded1bd1686198415b8d43234a32428dec657237e09fc8de51bf8cae274c13d91bd8e420b028ddc26b060d1c86390870e8f5f1ec43d751b98d7a02aa8dbc2b106311d3e3e0874ea36b187413d8290a367084468451ad860a46b483851b18cc246b455e51af861e32428d6caad05c62d0a8d5c27b051d46a66ae83f31acd469e03b8661041946960c483028d331a64332519f80ee197c330919e98af01dc32f8661005e00c46208c57233f03940b48158a2c310042e251239916162c64c4d558872415a665c261233e1cfc65f916119c607b40f88ccb1822355489190db8162436a891d13d2245467e8b0860b0bfe19848cf8303234a0aaa613cc2717fd46962e085ff0c12159c8d1c47b234310342e2519fa2c2)) (q (ReplayFast.packedGroup 6 0x1adc3dd868d0d6a1ee4355806f00a6334461b8327005e04d609a80829aef097c037817f1aee337293bd257249b468465f52239a3201e488e8d0103de0bc26c2c25104b633826bbccdb18d5344668785011a21336e071829922e1312e926922285df312c037817f057a0bba625c0c30196336a177cdab04b2197c84d8d8507ee01ec02980ab0d6a1ee435582ef1a6e173c6ce90ed07f648ec62542ef8cbe426c6bb8dab1b0a0fdc12c805301561ae43d4873524ee017435d87930e3600049178d9d05de49442a781e9052e0bca177c07b0cbe0c841dc80b305dd49de6d58d8507ee014c67b8553069d35de32f909b1b0a0d9c6bb5257a4ae32ea93ac57124e7154c57f522399ee488c39f524da4e20004330924d05fd49c60f88d36a4df154c1a84399a4be020c1cc8135826a002a91dc217247549b62da923ca47748ec92f526ba45e32d2934cd5b05fe0c3c6a4526780021984930cce524c20bfa932c297060548be03d865f245d498e06883e2a45f0fec06c922f0771495e32f92572136470a930c30f19c51af668081f11a810bbe8f492090d7a0bba92fc02f010d49764a2925b8b6a250292cc0b304e9495e2578cb2a4ab173c696525383e2352c1878d2ca49f0f9c0298327249d4946029924f86d60d2a926c30f1aa149062a785c0987f03240618c3ea47f17fc304840b08f5481633080790422006c33686690cc201e41068211017e0694902523d80a60dac1a75239800e0d228fec053032200240cb834b23fa33ba917c01d017d489620385c4a40b034c125512b8cc201e410880290cbe101c1dc46958cc2343403c911d042233bc0d2813b83de3342000c0bd000204ec06180cb0d2a30cc64d90ed0b8a48ba66dcc4b21da367234ac13b01924814653923f0276030c61a80cb196a43b46598695064a32ba34ac13b018630d40658cb521da32cc90291e9194a463465f858b0192329c0518001225a32b415e8c6501c61a5465081a3046a44aa34ac0530066064c34a82068277481400080bd0cbe489409d8c972136482c91743f5a42635720f5c2bd028504ee8c681eb031a04ec912865f0cc20fd466d8cb121361e1c8d44cdb87ea463405e9205244a07ac0c68d67027600048f4912d02f6014c32f80ab0d6a1adc3dc87bb0d4a1b3c376873b197e32c484d923901c6050c15e8d5d19b60e9c0018064a47331d463c920da4320e9a1fad18d017a481491281eb031a359c8f49245241907ae90291e907ea463405e92251ace32fc12c81eb2443446468343f5a31a48140f5922507ea00040c79119197e000490291e9225a05ec02980ab0d6e1eec39d813b0cbe488491c909b247a001c07183a718f148f6000923d240948e69128d48a4434814897d1e91a0d43e632f86610f0f0af4577470f857a198491045bd98fa12bc63c413ba44a48140bd80bd0cbe43e40c685bd1ace04ec897870f2136482c8d482bd0f0e479664183f318f11e1e02987868e1f06349128001240a47a4896817b00a631dc8f280e30e1d44be8f48d0b241649126b3d12f04ae09646ad920b1acd44be8f48d091a16482c904413b8b7a43e40c69225000248148f4912d02f602f4029865f01561adc3dd86cf0dda479484d920b247204ec09e800501c6081c8978c82827743e491c86b90f521b1c0c6817b02760af492051e598ee342c6ad80e323c916f62de918d19aa32fa925c7a90d8e48d2924c7a90d1d49168c283f31a3116f687c818d240a47a42de9245248748249215245a1f216f409b815d244a000490291e9225a05ec05880b500a6197c05586b70f761b3c376873b241a32c484d8cbf242232cc90c858b074608141dd80810426027c61a520d800248148f4912d02f6014c05586b90f521b1c91280b91a1631ac8f0829703d2158c68b45bda44a481405e85bd0b9143e665d920523d248949228001241a32fc12c83f5225a05ec32f84af2492426c87c8c78a4934894000920523d244b40bd90f918ed48360f592050002063c88c9225017a482c6a443f5817a197c2e292011b0a48341fa50e78cbe439a923c65f1ab6358c84d84af1ab949168c284af1a25490e68482591acd490691a8c74a47f446465552278772489c6ac5225a44a0634914523da3d244b40bd805301561ae43d486c7246a31ca912d225195948ee1dd83b4a473481491bd1e9194948d60298114a44b48148f49225194948ce0588272a46307a41378297060a0bb2917d20523d20004916c6ff2246327a1d3c58b074d482612b9208a4571374914c3472385489e35c87a90e6a0c84014805306ce47f41a55225800248148f4912d244a05ec029825701561ad43dc86a5195e00d41b38064a44b46341fb8cbea44744646a852218b162c1290cc257057a001c0048143073e081a0f5cca7017a17140f552038d2e0d3a0f5ccbf00a60004902873f23d248740f5912d02f602f405a865f243232942c58cd501561ae43d487352406326484d83b9192e32561908c950691480e15e8001240a47a4896817b00a602ac35d87930e360bcc14b91e90cda19a433092031942090c10a8978a433321465282bd20e10fd684d8d9283d747a4896865f2422324c6b38d091ac631d4071921902f60fd405586b90f521cd48bc81ea8d7f1afc6c683ef1b2d487e35a80aaa43b465c1288d0887eb197c1f883f51aba426c6ad521ba436) (q (ReplayFast.packedGroup 6 0x77e09a85c5197e077c2a98ca283bf014c09a92570cbe000427984f5033a0d1c2e28cbf06d649841d783f70bfe181c2b8806f03be454a1d7c3f7068e197c35a86b90f721ea43a48735083a0d241a783bb06420ebc8ad526186d6067409a85c5197e0fdc32f9257000213cc27a806f00a60c9c1a487310e6a1ee43d487490d7210741cd907103bf04e4055825d24cd04d692b8409081a32fc09a91fd03be49562e78d2a83bf0004330819d24ae10249348135833a495c20683ff026a357c0ef8d330e7e35360f88cf283bf0004330819d24ae0ffc09a8d5f05fe0c3c6a64135833a495c2068cbf03be04d439f91038b9e348a09ad257081a077c65f813504b210141f2806f00a61984668858b220602ac09c8b04a48b07c467751038d721ea439a839986d6014c1cc41df833a495c20281df2206357488c8d4aa20749140ef9257081a32fc09a825906d60f9405980bb00de014c193858b24aa07940c8820722061bba92ac54f249e1ccc13987bb04261bb41025245a4ae101465983e500de495c2068cbf026a09640298139244302ac35c87a90e6a0dac1ccc3270691077e0ce9257026a1014000866103be0e646ae82ff061e352a1ccd257081a17fc20486070ae2067465f80010cc2162c57f855324c1077e0ce9257081a32fc09a8259080a0f94037800100a6198409c80ab0d721ea439a86e124ce065c2a9924f03be49946ae4135a4ae10340ce8135073247a439f8d088733495c20683ff026a32fc202840907ca181c2ff8571033e0e6409c91530aa6173c6704399a2ce0e6492a516784a60974670419fa29e340a09ac19d026a47a49108d08826b495c2068cbf080a10241ff86070bfe15c409a819f1aea2fc6335866900fa0efc1ef866115a904d60ce83e500de00043308139026e459c5f8813523e2342417f830f1a0d04d692b840d197e10141f28c3b026a30e28b3d257081a32fc20283e51a1a33bc09ac25d02692fc60178327077e021435787a90e6a49120ced2570002182c2ff866105c2067406080c90186032c6538d75057a30d403a8bf123fa44ec8b38cb3194617141578c65197e49de14c92758b16295a8fec3ff081236025f8c19d0186032c61a80750192329c6ba82bd018200045f8913b1b2243b465a513b80ba02fa5f8d257080a2fc26c8c3470c0e17fc33085c50ae232cc65f8ca30b1649ca424cd8f1b46162c4244d75994a47c461a4d11988e47c46874cdb9a3247c46284bf1833a032c06180c924ae0ffc9378d8f1a66311c8f8870f1a1d21261a386070bfe198493a8cf2833b06744248bf0998717148734bf18cbe330a424c84924ae06741fb8cbf080a1712424c65f24ae00040ce840509e613d403d83b906420ed41dd909b1a22095c0bf806f00a602ac35a86b90f721ea435587490e6a21246b5803517de34ac5f89167042e021a5f8c37108392fbe03d865f077200741da8669245e02fc06890789093014c922834906da0d9c6ba85011ae106760ce8cb2872f0a6452d419da4ae34440ce865f00020f9427982bd0cc20fcc1f38397073a2b44424884b0b8a368c21480be833b344412b817f00de014c05586b90f521b1c0ce870f227631e20cec19d1a22095c037817f00a602ac35c87a90d8e495c19485c500a644ec641465782fe01bc66d4329881210346c6419d9a22095c037817f00a602ac35c87a90e6a1adc3dd82bd24ae1374000865f0cae49dc3878bf1033a13cc2a88329069115461b6836b1b2214046c743298dda01bc0048329040e161482d419d9a22095c037817f00a602ac35b87bb0dda49dc387819d00ba1ae43d48735057a495c1ff8d8f06d647f4100821324aa12c60598272833b49dc2d983471a22095c037817f00a602ac35b87bb0e761bb436782bd0c0e17fc2b8819d033f456c8a9419d8b6617fc1a386070ae20af412b817f00de195c33084b12432162c1d1820715fe08142d48197033e06742a88bef20ad49de92b92772342365a93bcd1104ae01bc0bf805301561ae43d487350d6e1eec37686cf24ae48649228da78002014c32f926f09e60d241a8836d0a9e17246d185011b4d49be1ff840d1b45491602992789a2305fc92b806f0cbe1984922807b080a0ee40148d1104220e548c283f7244a3462688c65f080a01ec1dc80290cc2084432f840500f60ee4190839500a6461468887350f521ae405592252411491692b8001234249dc93783f70d7e0fcc922805f00f244748b981f1186e34b2937d27704be05fc037805301561ae43d486c724de47a4940d13b18d549fe8f48053064e49fc688c00100a6197c279834906da0dac688527f87fe343c93cc36b069149be93b825f02fe35dc09a926f24ae05fc12f806f00a602ac35c87a90d8e49e493ec053227631a2371c0530dc604646375279800219ac32f866724f21024279920524f711ac289527983e234aa937c25f02fe0e64668ccef03e234b21ccc06f073233446704cf599ea14046794cd180f2198410881a519810e66193805301561ae43d4873524dd04d603c806f00a602ac92b80010cc2083c8f8820d0422084c00d8191026a30dc1cc8d7c986f19ac32f8667081213cc05f846b01b2144a1ccc6b70f761a3435a87b90d5601bc0298ccf188600cc1cc413580de014c05586b70f761a3435a87b90d5630dc01981ef19de30e41938134986f) (ReplayFast.packedGroup 6 0x479465f9173053243d243cc001068e0fdc35f922f1b450d461f285c4833b05fc001806f00a606741a885c5243602ac35c87a90d8e49f40ce800306a2171490d865718c90d46099865f0c0e17fc1ff8409081a49bc8fe8cf519e5067600181330002197c0ce835119e6036443c8ccf90fa02fa1a8c17f00de014c001819d0b8a486c05586bb0f261d94099865f0cc20d443c3805f0002333c6ce8d1301b21aca667c17f0e9304cc27143518266197c30385ff0ae20d448ac419d800604cc32f8661033a486c667874907fa33cc57782bd1a1e083c0f78cd2999f05fc037805301561aec3c987650266181c2ff83470ae235c4099865f06a30d441d7c55317850d46099865f0cc21e1c911419d82fe000c0378053080e10042058d8f19e63604193825b01561ae43d4873524820d42001c3a1000633940ce806f00a6333c2e2921b075d356632f86070bfe0d1c67ac5530ae22f0a667c13300de102420684051ab632fc6ae8553064e493c88b873319871eec39d400380060e861f283e907da0f9c6614003833a1044000866b0cbe199c00184f30b8a486c93d83a08d6701e405f43a18b8a01bc0bf805301561ae43d48735027633b432b8c76873301ec1da413b80a60dac359400382fe0674037805308121034202921b01561ae43d48735000633b41cc8cee800701bc0bf805301561adc3dd873b0d6a1ee43558405081202dc099866102760dac1948d7d19ea0e941d0858b0006359a09dc06f02fe014c05586b70f761cec37686cf081a10242028133027635f467a8ccf074104ee037817f00a602ac35c87a90e6a1adc3dd86cf026604ec15e9239028504ee037817f00a602ac35c87a90e6a488c6bb8553041e493c09d419d826601bc029865f033a35ac88f91471ac6356c0c0909b1aba171490d8cbf01561adc3dd873b1ab2445a88fc65f07d60f9c88f51479ad6171490d8ca300de05fc02980ab0d761e4c3b28133228d456632f86070bfe36342b89159178535ae0ce813300de014c32f80b707ca35ac6b18d5b0302426c2058d5d243632fc05586b50d6e1ee43dd86ab0e76445c0019181242634228c0c66123e208346208213077e021a88bc3a7074234241df91f11881356632f909b1aba0c946ac4d6b833a014c0998d6b07ca01bc0bf921b01561aec3c98765222e05fc1f291478cae138c63e511782fe0f946b8c4e319ed1d26099865f0cc233b457782bd0e9135ae0bf83e5016e01bc3308407081635f4676825b01561ad435b87b90f761aac36786ed0e7633d41d080032432359e68591f1041a310c109808699eb0ef46b54ccf82fe01bc90c87499a1607bc1078cce833b01bc02983e906d606742e2921b19ea358c0c0874899eb06742e2921b06d60fa4037805302fe1d2605586b90f521cd4359473999ba47c461c46b3868e0d241a78321064e49848ad8d96833b0dac1f4806f00a606746b18ce503021acc65f921b0aa6480a359c3e9026601bc02984071aba0c9c3599241249d1ace39987350f761ea439d86b9074202ac1df82550d2b31048f88d08833b0fa4037805302fe067490d80ab0d721ea439a86b50f721a941b583e900a61d220cec40702fe02dc1b583e900de014c33081390156095c12d869519ba0c9c8f8820d069230e41098739077e1acc92f413980a61adc35c87bb0f521b3c39a8349026b05fc099806f000e0c9c0a182bd0d2904ce000866124ae067409980c10192030c0658cad194e30d417f8075196a0c3c1ff8cf48267495c09c8d670266468439f41339ace04e48f48133026a067432f8d5b1a46426c905921d235235c26b3c139230204cc32f9257000204d427980611ace446488b85010259445e335866724f636026b3c135026604e42e280010cbe495c2798bef033a46a46b341398272445c8a380012315445e09c90fb8002445a09cc1390b6604cc0ce865f1ab643ec84d91a8827304e465f5181826a495c32f800109e604cc93285c5197e0fb48f4841100de19ac333866124ce0c0c14b8acb0a2611ac6858c7704b24602933c135026649942e28cbf07da359e6b38d70a4cb1044099865f24ae000409a84f30cd6199c09c8cbf07da43ec88b927b24a943ee90d8d71833a01bc02983af98ea038c0be90f6826704d40ce8133075e171439f8cac8e9301940018348875f04cc65381f1194504e609a85c482670d1c32f9257000204d4279806f00a617fc304813317de04e42e28cbf0d7e1cc412c8acb01561d241d78d8e959704c48ae4749864e017400080530d721ea439a834906a20d9c2a781e5004244ec06c8d708e6347a432f84f30bfe182468783af8a0211da09cc0010cbe495c09a84f317de32cc029813524ae197c00084f309ea04cc1b585c5197e0fa4208806f0cd6199c330832706921cc439a87b90f521d2435c841d077e0e6c1d780ab02722b2c6c8c48f0a250ebe8f482591876228c0efc0d1227504ce00081df026649ac6594133826a171465f83f700de00040ef90fb00a6495c1d787350f521ae4055813302721cc43dc86ab026219b43358661072a36446ba807d005e02141cd817511d50ebe1fb83470cbe00042798053075e0c84193926122b615441a752618cbe454e03d83b8a1f7198412c825d24360bfc66e8cf3061e01e406c8cf5a1f602fa1d7c3f70cbe0004279805306920d441b6855319e9)))) (q (q (ReplayFast.packedGroup 6 0x4cc03780531a4605fc1d08d4104be02ac35b86b90f761ea436786ed0e761b1c0f5813b0d7a47a49068d028d7b348c0bf86e319c107ae00183a10266312c8f481ea874304d400191611a6504d61d0813489c70af414c8a4e8277197c89f4135827632fc2e78134875f07c48bd4135826a000c09d83af0e7e32fc92a86bd00de04c40298ce109c6319c05544e38d6e1eec39d87310cbe426c696813300de0e9c1928d26875f04ec3708003027604cc03780531a4635040f5817f04be01e488e80ab19c21ae43d486c70dc504ee09a80010cc20ebc181813b0b8a0a843b243af826a04cc32f8661075e47a42e2840b19550ebe09a813b8276171420581f119d904ee0018d2b0816171209ac0030266197c30385ff068e138c09a873f197e15c42e783af19c104d6271813523d204cc0018748826b000c271813500de014c90d813b015605fc8818cbe82771ae43d487350275312e1a385ff0c0e15c432f8ce1075e3502271c5c5026b04cc001813523d2138c39f874983d61b862e78cbe83d7197c33091eb15dd04d61a380030266197c30385ff026a15c40f58181197e173c6708d370e92154c2028bc10b1633420f5c003026a1af4037800100a6198405581eb0d721ea43708c4b060632fc14b918322f5312e0f5800302662fbc0f890f919c92fbe87c8d228d7b459c65f41eb800604d43a485cf0d79067e0cf8d18826b000c2068135030249c467b4135800607ac0fd81351597466c12a8ce0826b0004330813505fe101c565925319dd2b2e0378053244107ae33080b7000601bc0f58211034a2b2c5f7824f19812fbe00187489597101c02980ab0d721ea439a87490b82153c0f8924f19dd1d26670873183de33220f5cd0303e2337209ac407000604d4672813983e2348a09ac36b000601bc0298d85027202aa001c1330002197c001805d026a0f940f585c5240232fc1f987490cbe36746c78bef09e507ae1f2865f07d20fb41f3911f21ce13cc9058bef1af904d65658135000647a402e813300de0004029865f0cc207ac3988303052e333c2e28cbf194a096405586b90f521b1c62580d9245e02fc43b8cf58b1632ca667c06f00a60fd4177825901561ae43d486c718960ff487a4c4b80a6478463d473183d604d400191e900ba04cc00087310b8a330c87c8c4a9987357c65f80d9245e359a625c65f1a1e1d2606c8cce8e630fd487c85519abe0ff46ad42ef85de368c1fe8d8c87eb343c1fe8d0a85df10042058d8083d704d4001806f000219841a381eb06060a5c17785c5197e0fd4071922b18961cc412c917085df07ac001813523d204cc037805309c632fc9158c4b07fe10146878d8f04b20bba1fac003000204d48f4813300de014c63d8c6b245e096463c82ef815621e466186b683d704d400191e9026601bc00080530cbe0fd42e2924301561adc35c87bb0f521cec39a8d490e9207ac17784f317de35ac2a8832710f2369a3a4c06f00a6000c8f483f50b8a490c3a443f5826a000c8f4806f00a60fd467a9243015635c46af83ff1ac535c635b87bb0e7604d467a800323d204cc0378d7105de0ffc202926f10f2363a67ac40d080236721fac135000647a409983f5248633d26a4cd091abe32fc91788791ab90fd632f86610802357c3c38d0e826b2b2c1fa8003000219841818297223204d48f48d4923fd4456029928087eb000c89791e90266197c88a911707e907ae35c87a90e6a1adc3dd873b0d9e000c8f4813300de0004029865f05de13cc5f783491ad6001c0f542ef826601bc6d58d1305de21e46c9512f826a000c8f4805d026601bc029865f222a490c05586b70f761cec88b8d09197e21e46ae807b244d445e00191e90266197c3308aef057a329288ac1350b891c6e1df8860826b000c8f480010cc204d4181911915960a5c38d87651a9232fa87ad1e118ed352603780531a0e096405586b90f521b1c8f08c728ecb102c6a4471b826a00043308303052e2b2c037805306d6138c65f922b1896101438d825901561ae43d487350d8e1d9243cc327074d1d961a48007064e046c63c471b8006446489744e38c1217fc1a3840d08f504d638d813502fe21e42048d5a826b1c6c00191e9026a04cc32f84e307eb34246ad8cbf21360fd2271c00323d204d4921806f00a602ac35d87930eca1c6c099865f0cc2138c3c38d130812342a38dc71b1aef05fc0be8c748e37000c8f48135248604cc0378053015633d435b87bb0e761c6c6b18cbf080a357419391168e37000c8f48135248601bc02980ab0d761e4c38d86b90f521cd435b87bb0dda1b3c67a80b300ba04cc6b882bd0286001c00292510402153c10992309ae347a468984051ad71ae43d4873523d249fc6864cf580de014c3a4c0ab0d761e4c3b28748826b000c8f481330cbe1984206840b10f204d4655cd5b0f0e342a43cc17f0302358a09ac407000647a40378053026a02ac6568257194904d692086b90f521cd435b87bb0d9e493c92881351ab9000e000860b0bfe198488a8002833b000433082ff061e32aa001c003033a357c06c81330002197c43c85c5197e33d46ad805f2136359e6ae80bf1ab3197c03c921510ed33d665f8d5919c921e6001819d1abe3394099865f0c0e17fc1fe84011ab615c41d78cbe833b000c099865f0c1617fc0ce83e50b8a21e4658909b055e) (ReplayFast.packedGroup 6 0x43da0a0cd2d1a06162c6a04133874a001c002921b076a197c33080770002056c06e80250bfe0e841a38609026648a40a084f2826719841088132876b000c64243a5830631921d0c0c9194d0bbe8cb921d1a05001e00186ff0002014c32f8661000a001c6498c75197e01dc0ad8c57004e0bbc03882590b16357484d83b91ab60f941fd8405074a357c6b1836b030a43aa177c0a5000f0014000866b0cbe19a400383a123d2018c1778033082201ec1da926322750e8600380030002197c33083a107ea01ec84d83b9192e009c0ad43f5800a001c000806307e9103e00186ff0b1632921fac00319121b8401943a1800e197c000922909e60d1c2ff86090283124c23b40638cda19ac32f8661074100ce001922c800f0014003803300c605048f49209017600148f482ef0cbe198405b800102b6009406e83e503c60a5c194922f074a31ec687807122e10ca600186ff194a33d465f42ef80061bfc0008c9b193e48bc89141418006001c0198063016e001437f80010cbe198490d922905de05040ad802501ba08441fa858b0652426c9178d80865304cc1d283fd1af9050664d83fd192d00ce05b80030dfe000432f866107fe49bc2028c9b1b1e056c2c580250422343a003c3e5017602dc002800100a6197c33080cb000e0504031832923d24824019815b004a03740f2840f072a426c8c28c7700e202ac348c1e30d720a5c348440fa3d2000c20886ff081e158c34bcd171b5e162c6ca4329800e0504031800524361a5a0a0c0bb016e000c37f8001065230dc20281410b1635f234bc0cb07ca02dc00080530cbe1984019815b004a03741088133072a426c8c28ced18ee01c414c913482670f9400186ff00a604cc03880ab0d721ea436386970b1633bc3b28c788d2f014c64187651a0104ce1f280b700a604cc66e8c6b00e60a64055913722fd00ce06583e5016e000c37f80530cbe198464b8c9f2136448c64c820f23e208340398c871866084c0558033077e45540434007817602dc00280030dfe000432f86610d2e056c01280e50422482435e81e50a9e48a4202878706d6032c1f280b700a6001c0998c5b00e200c487546bd8cc202dc32f800102b6009410880dd00061bfc30585ff055e48a420286bd0f0f060c6418c790e93162c63546bda412032c1f280030dfe014c3a4873100e202ac35c87a90d8e1af4029855319061d9614c81128e930d1c2ff86070ae2032c1f2800719de1cee3718c788e6334642a98cdc8dc70a64555469781960f9400186ff00a6327c12f869723d244b4891840500c602ac35c87a90e6a49b234bc003193e1bfc64486e32246101434b46e380061b8610781ef190d1a5e0018c9f1912154c1a385ff0c0e15c412f80cb07ca014c031889701561ae43d487352479001600285c48aa3096c66e43a180ee43fc0ad801901ca0e8405f43a5819632d21d0c0d102f1067688286a4814b000c000865f0cc2324c68480770149050600180010cbe198464b80a51a1504ce00180010cbe198464c8d0d014b450c0ad40638306061c63e400780a601cc34b924e8007000c0648ca7033a000c064813302822fbc0378133000602940a08007074a32fc06580010dc2017466185510192030c1d0922f1aba21e439e87a90e6a0c9c029806306911b860a081330006032406180cb000e0e841d28c41197e43b46ae858b075e05040038cbf0266000c06480c301960e8462090ed1aba162c32f806316ae0de46b243af99ca32fc32f86070bfe15c46ad855317810e9e3cf872b0e520c2a1d2c6e1028304cc00180c90186032c00383a1074a30fc6818075223a312c6958003019204cc32f806302822d621d2c003018635d21d0c65f0cc234cc6af87871a21001e8b0800682830de469e40078006032c06180c9018204cc000865f0cc234cc6af8c471a220af403a883f017e0016206923e8007000c0028141000e32fc39f800903e245ca0a0c1330cbe19840a08787000a001c32f91a9197e426c1fb8cb083d7483c8d94141800a000c003800919aa04d668c8079223a43ca004d1411a81001e1a88005800607ac00283af000a04d40008661060607ac003824d22c20a5c0378c7b01c605f48b8400783d604d48b08d0f00f244746a6400583d604d4001813300de014c32f8d77074247a490e80ab0d6e1eec36786ed0e7600140a086e321f2357c65f8d5b213635746ac858b074e0e940038009077604fc101815d0426085c62080d3013d1b8e0a08005026a35dc037805303d6000c1d091e9243a02ac35b87bb0e761ad43dc86ab0266197c3718d5f197e21e46ae807b21da0fec91d8c408dc70504370c13321f105066bb806f00a607ac00183a123d2487405586b90f521b1c88a4005826a35dc037805303d6000c1d091e9243a02ac35b87bb0dda1b3c37080051abe10042e4855f1ac9001609a813300de197c33082bd1082050c0a0800501c205741008213042e08548b08c5d188e334c2e2804d01660262370d1e91a1e10042e4855f1a2d1af68ba8d00874335dc03780530742486c05586b90f521b1c93e81f103d50e868b081eb026a35320f5c135000604cc000865f1a6607ac1d08d410d7a34ac09d83fd240a484c68146bd8e7e33846a0866d0cbe181c2ff86690cc20d1c2a9857117822ba40f78cc903f6162c0ff8d2d135243b412341eb8006)) (q (ReplayFast.packedGroup 6 0x15c4305800705e333bc6cb915b055e1cea003c005017a17142ff86070ae2182c157800700fa47c465f813503221c3c39c419185320d1c15e8c6a826b198409a813b857a49d208dc00118120af409d40078bfe181c2b88cbf194619a433583df076a0e9417840058002198400380790422046c5ff8005081e3272002c11b000a327c6448c930c16181c2ff8571192e154c15786e318c5046e330800700f20844000811b182606442078d648323001c0fd811b0d2a083c666803919ca015c00291a9197e3574037866100f208440c88d5b064e154c63a80e30743002c34687bb0e66451208dc06f000a198400380790422006c106821323e2083c0bf811b07720e841f8455185e2138e2da8aac881f035400d801307eb0dfc03543f18002029460d43b981b20ff405f43a1800e01e433082110036046c00980d5017e0d5403540a5800230bc1f98c0700ae029208dc0052436198400380790422006c8f8860b0bfe1afc15791c3073e046c6778c791b1e31140638656823719a433591f107be01e4330820d042608442ff86070ae245240c881fb02360e8465183b58cd219ac1ef829918f630c463b83bf0aa62e221d0d1f103f60bc41d28739074233ca178c65f05e22a4a1d2c5531b02310c1d0c3bf14fd0bc6554839b14f1046e0378c831b46336c1788d8d01c6046a1cfc0d9072f0ffc05f411b864e00e41df80c7010e002c92486ae814b00046038c21180a2fd412d8039077e031c03fd1ef010d001e0038d771909001e89680a5190a3294656860b0bfe0abc33082bd000e33bc1cb8c78800f182c2ff82af000e0af409d80d507420af432f8661102e20645278a57073a1af42c5839f01c634040cb865702361b2436387930f521a4c37886d10016080409e802d00fe084c0ae809918a10d1e330829918ee320c35e927286530af432f866106522bac527858b068e3402194c2bd06520e861a383518e1e34021a3c29918c90ca633586690cc2295c1cd83d9149904ee0008661180e2fec93b8c2e8273010c03541358c0e17fc68585710e622aaa052cc8522c219ac32f8667026a029402f8347081604e493d84f28273458430585ff055e19ac32f86690272035405f807507be04ec6ae92471abe1c6c620413b8cbe198415e88191082212c41e85bd07360a6467741398c1617fc15780010cbe19846038bfb1826309c2714135a2c2182c2ff82af000219ac32f8669181234246868cdd18d6016c06a8299014a102c05f8075106220941ef839b104502962ff86092345018e25790f880670e142bf90d900d500260008c02800f001c12b825519c9001e2a88d08800712bc6a840018002000c019800722ba02942028062800f00cc0048135000d00ce00380330013000432f8661027201ec004815b004e0ee420280a48273000432f8661001201dc0ad802504220ca48d080a5800631940c28cba8007001c09c813b014a000c09ad2250e7d000e09c813b014a00048f48003026a018c2038ca504b232fa001c0010272001c09d8003014904ee00080cb24d60e8209cc007027200ce000866106060a848f4866100660004003830300c24652019c005006504d632f866100ee00040ad80dd004a47a402e805300c632941f28071015604d463240038cc20c0c1508003192104e6003860b0bfe02941da83a10267477488991f6814b001c000865f0c1617fc33080a505fe0c0c099807702b60aac012830f04222b2c65241338cc2001c00082ff0006322412791af1919029605280030dfe04cc2db8cbe82670d44052c0090cbe198403b800102b60374012800700a60c0c1088297194a01c405586b90f521b1c0898c6480130fd487d800780060004029865f0cc2001c0048c931a4631d403b815b0742009401380dd026635741dc83e5080e0fec20280a50422490c65f8d6300e206141f880aa8267000c0048c751926197c33080770002056c06e8019004a001c1d086ff00e604cc67291e91a120bbc2c58cbf027204ec0c291a11ac504ee0298135015504e61f283ef2416356a09ac0530d2104ce00381390013001c004813523d20bbc91283a50cbe426c03d8003000217fc3308609027604cc64b413b8cbe426c03d80010bfe1984304813302750fc602986b90f521b1c2e7811518f504ee0018053191a44b464f80c907ee02ac35c87a90e6a04ec64a92608277000c64f8c8d07f644c209ac0070012197c84d807b000217fc330860907ea04ce0ad80270772101423d400980061bfc002800923d21e1c002800923d200cc32f866100ee00040ad80e501ba001c1d092090266014c030813b1afa31e46868071026a02ac900840f1b2504ee002800923d200cc32f866100ee00040ad80e501ba001c1d0920900a60184039813b01561afc1f883f31b56103e23581268277000c37f91e90dc104d692586b880130e9400381330012491409d4009800a486c00383f5081e07ec35a800907e604d235ad1a7042601cc32f866100ee00040ad80dd21fe05741d0805301561ad435c87b90f521aac363874903e231540418c39045633023a4c05318de1d94670440f881e32fa1fac003191a07c46444133800a001c00186ff026647a41d08787241200cc32f866100ee00040ad80dd068e1afc00186ff00a60fd403980ab0dc31ae43d486c7246a1af63a48c8287eb014c6868c7900e2) (q (ReplayFast.packedGroup 6 0xa6c1008073073a31940c180330162030405280aa80670014031860b0bfe0abc333866d0636002408e812302f6016c2fb806b00660e1432782b8806708046c28c650306001c01980df18a5029610080770cbe19840ad80dd0065001e03980068067060c35c87a90d8e00cc0894063814a47a402e80050cda182c2ff86670cd2018c18c82a902ae43748ea4063814a017400281310bfe1824107829b03c60094868818b238e02948f4800118363024031858b185d083e00480d5056209d2031c063045508363308210833f000460840a5814a32b209ac19f03d50296002800901aa01dc336866b0cbe198405291f1042200940ac8179238209d2052c0050c1617fc15780a5243619b43338135063200240c7c0d504e905ee022818e826b002406a811d024604d40bd818f80ee19b4335865f0cc246c20bdc05b031d04d60048123023a035402d8131053617dc2ff86670c1205ec09a8043041a0ae432783f508ed083615b820c826b19b43358179026a43fa106c0430d2e035402d85f70c0e17fc33483f50ae2152c2be417b8012047406a91bd113e04d60bd8131053601dc336866b0cbe19841a8817902b20374659820100e61af409a80ab0d721ea43638113053233742c58d00814b4584002860b0bfe0abc0048131053601dc336866b0cbe19a433080a523e208441ef802502b205e48e0811d03d6352c0cfc39b18e6083453f40a5800a182c2ff82af0012035402d866d0cce19a40cf80a5063209bc124919f008604a424b806a841b0a6467140a59966002406a916100ee19ac334820d008602948b081310536171405e90ff012e3194107839b23f20a6467983bd19d1083e0198a7e841b19ac0048123023a19b42ff860902f243fc0c58474833f067c002420180aa015c634419fa31a46f2002c0051909018e2af85c0800b32b4659800500ba002403180d7246e0af41008329000a018c91b8009057a080406b805d0bfe18241d041918346074a0a0c1a303a104d61f383f31b45018e00281410cce19b400491e90322067c15e820100c60174335865f0c1617fc3348661026a01ac106849708120dfc28983d909e60d6405a81e503d2068c1548243023a02740b991911b5e162c47541358cd6197c33380b1016604d2106c05d0bfe1824035849708ed06468b08190840319ac32f86690cc20114021915123220f8447288eb073623820c8c00504020504004817f23d20bbc89685c5016610340c88ca5041a010c00386b70d721eec3d486cf0dda1cd490c85c10402083402e854f0abe083c1b0806a841f0c9c1a58d888283083c00280010282304a107c20f0002306c0a08004874301ac1c18476841f001410783a1028303548f4805d0cda17fc33386690c1209d4139831902820924021806b0562048c0f483a586b211da1d0d1e9000230bc3878c08841f46841074351996a031c61a432787de0f9c6c0422b800230aa107ccad196600148f480639976018c652420d80b232c2100c40b2415050602e82b121b900166428005195904ee0009132827316d45e14005996604e405a8005064e198409d820d028208ac6518ca703da328209dc60b0bfe0abc3308ca3194a32fc6328299027504e66598667000a0c9c000866b0cbe04e4653820f0282300c65f805b0086033c10083ff22f90d1e0718764840313cc2498513031f0ca4865414180f219b433486612212083209cc005064e36140bf806f0282083c004805b031e01d406780bf07fe10248a483a1057a0d1c09c86b70f761bb4100819706a10806067804300ea19ac3348201042602921d0d14f1a31063e65180051b0a063a1a3c8491b010506330814123d62c12194c37b00d50c9e65991a1041d063e02b817f00de19b43348661048e329415e8197194e063c61a8217018a25d4100839d23110bc635d80aa841f001489086670cda0c6c30585ff055e07aa0c8c66d0cd2091c65282bd194e44840c7c65f0cc225cc10b8c3482730f9c8b7413589e6046e2498512800f32d41f380ab019a329a002cc85000e0014908818e814b0f6404e4007800e001405a80010c1617fc33080a5183633bc1578c790532046c6868211081e365208dc661242d029609a8007000a02d430385ff0cc2046c1088029014a064400440a58cc2001405a811b04220834109866b23e2083c0fd860b0bfe0abc09a800700de05ec3038669014a0f7c207856d1b5e154409c8c65053233cc5f88738827319b4335817524ba04dc8c891c103d5046e002860b0bfe0abc09a8007016202e408d82f106f604e430585ff055e046c336866b0cc205d465282bd197e162c8d688eb157a47048c842f1865232920c8c40f0ada419a09ad18d000900ce14c8ca2800f01bc00280bd2292171435f80071aba339465f8d5b1ac20c9c2a98c7501c600cc2c58d090d2a083c6668039074100ce2ff8ce5017a171465f8d5b0aa6000460986070ae219b43358661075e2bfc09b893d1a8604740b940078bfe001405e85c50c0e15c430582f1000e001405e85c50bfe181c2b880b1017219b4335860b055e0d1c09a91f102ea0644651800105322fec0198c80832300040c88c07006633f20c8c191001200cc8b541918cbe198452a8a93026e235209ac5ff0c0e15c408d81350066064467e43478bfe181c2b88001185e00cc6d740078bfe001405e85c50c0e) (ReplayFast.packedGroup 6 0x15c7978245061e01c48dc86f30ec31d841014245848a47ca3b0c21304e1091606c80b31eb23d541f683e91eb609147a647559dde0dc4774474986221a0a3a3d0bd060d035601f820701aa47cc797473f85fe0c0416c873e81ab03546e942079da23c2412a8133832e3cec15e8133040d1d16180873f8502426239dc2f7017d0e7e0c6839e8e73122439ac43b0e191c1601780c30e091cc613d82be810b0f24042472b81ae41d2394c28f0dfa1c8c183455da126002a1eac23f047a1a0a0b6c0d302da0f5404d42458aba171a01fcf231e2e00fc76840cda13e073201fcf09032e09340f8803f1c8e374c7978217018a080c37986b1023a091201fc1f103da065c02b824d00e2374c77e8f2f1eb2033c021806b023a0ca41bf8e7d1d4a3d547a08f4d01c205f4066803f220d1c7600d81cc8e370c8c1a542459c8e04d41228e7c8e3305f40719176848b00dc0414241848a19fc120471782fa3a92387c59f0b791c2e845853c8e0b020c8e782028dff44e48bb46f98bee1af418446f78d1e17ca378c4390676114a156c637055d0a961528605055901fe036807e8ac3017c2b0447388e611d2376c07123bd0bae26e82ea8dd301b48f146e38c3e420a370c61f212d0ee602f83b88dbf01b492f46dd809a0732032c05300c9164632c85908b2719642c9458f8cb2163a2c6c6590b1912de32d84b68967196c259453b8c3214ea29ec6190a7904f6037813c810f01b4043408980da0222101c071040504fe037813e869b01641a6434b80b20d2a041c06d01050e8e03983a2869301641a4434f80b20d3a08bc055022d046602a811882270154089408580da021236dc41720790a4e30e82928523187414842958c3a0a5222cc61b08b1115e30d845688ab186c22a428f8c3a0a3a103c071040d18f630b863c857f197415f44b98cb612e225ac65b09690b0e32e82c28583197416046418c2e1902229c61b08a514fe30c853e8a6f186429b45398c3214e209cc61f02711b5e3d887a483431ec40d046d38f621e02367c7b10e151b263d887748b7b1f042de46c78f821b5a2a4c7a90a911afe3dc921e8d7b1cac39446bb8e561c5a35cc72b0e091ade39586f88d6b1cac37446978e561b7234ac76f0ed91a4e3b787608d231dbc3aa468f8ede1d1a346c76f0db519963ce878a8caf1e743c146558f3a1d12329c79d0eed152e3e5854a8ca31f2c3c2464f8f961df22fbc7c90cc917ce3e386648b7b1efc33245b78f8a19922a8c7c30cc915363d385f28a971e842f941a18dbe0682005c69300151526347800a8a8f18748d541af8c5e06ba2a2c61f20f5131e06b9064876301ec1d840a180ea028204ec07501391316310854683c701740f143b380f60eca1dbc07b076d079e02e81e683cb01740f241e980ba07a2108c0790421082e03c820a859b198416644c38c3e193a22fc62308bd130632f84c288cb197c26244638cbe131a230c65f09810d7e02f835e813701d404d409980ea026204fc075013d11763108544881f18842a6440b8c4215221fac6210a950fc6311846487cb188c23043b58c4611721d7c62308c501ae02d806a8743187c328439d8c3e19521c1c61f0ca50b4e33082d2859f198416742cb8cc20b2a1a8c0772091055603b815482a701dc0a9415980ee0562001c39500050d1e023906e8653035c89e4327800230ba18ec00118490c560008c2085df000460d429b80023062107c001181908360008c08840b00046034201800230120f5c00117f505fe0008bf482f700045ff41718d161a0a0b7c70102b71e7437b415782e21a040b741438b5e090a09cc495210504d6723815f1cf9045637787a90d8e0452099c6ef0f521b1c752811582fe015c1a340a580de029206ec17f00a60af4038825123c21b2436387930f521bc438c820504c643a2052c143014a081a055c4f30886131a052d1d30da5018e3b3871c800f0c7433a83148007001430585ff026619b4335800323e205d4003803380663212003c005000e438c8728661060602f400185c5016a08340098009014a32fc32f80630271000e00380ab0006018c00291bf0cbe2a540cf804321ca438c06e80a51782077465140a58c0e17fc2b683f50ae1018e64280050cc2001c0314003815632140028661000e0c0c0c691bf0cda19ac32f85ff0c1205d40048003014a2492001c0050cc20c0c0c6800281bb001433091988157001c00291bf0cc20c0c05e911b1a0d02968c8811f08e9018e181818d237e000a003c60b0bfe001c15540338cbe2f1c83881371289001e0028661061e474417f4005800e352c0038d43000a018c003819f006605ec02d81310c1617fc154829b0cce19b418b80770cd6197c3348661026a47a405290d102b202c40c581e30346090c04e8179023e2faa052c05b004a078a019c00502f6016c003866b0cd20294058806b0156467c0198128815719ac33483e0814b00140bd805b000e01dc336866b0cbe19a433090ff02b603940bc8129019e01ac019c38307b1001e6568cb300660014004811d0246001c0c58bea800f0014031866d23d20bbc0048c65030601540bd805d00ee19ac32f866121fe056c0bc80dd019e01ac1b080a5022a1b243c986bb0e6e001c1bd8caf19620c941a440a580ba0f9405f4033995a32cc002860b0bfe0abc333866d00c60c6c0f58d850262))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4120824904c20c3c2ca8877100a212c09a858b0ba91ff615b88a9103203c467987ad0dfa1ff4688c27905212f0668881b7178203c43fe82790526352635c87b719e52f0603a807702ad0c3615b88a9061a2f0440c4d4180ea01dc26c8d19821605da684c2dd195533ce314863c99a718cc1d24ca18b3a212a5e0c6290ffa227e0de887f84f2458a436c5951a7920962688bc09013389471882991c6d201603b8d09199d1ffe67982c08fa718a4313882c8f9f42242a3430d856e22a43ff830d0f9e201432e821319a61f4c43b8137199a345c6a188248fa719746a187d2900b07fc40281bd1011201641888050c52345c436863b1012200e3d686fd0a8d1f3e109800f0042200c65087cf039a3462401c213015a01d403c80771c66343c76a821b04e63b823e7c07500ee086410a8e34861b0adc45487ff061a1f4c3e78629037a320c2a3430d90fe0c4415b88a90ffe352444f8213001e00840e68311061a078c666811d1a2e20946a088029a93084c0078021039a04dc68c865d0426334c0de87fb1a8718a469ec6170f2133ce3898c958f5e18f244fc87703fe228a43fc689042602d4056827306060c6a43bc07919e621dc0af8e7290ef01d403c8e3c90c302d403d83030009217e2438512900b21dc3ed48018c2e12042f985510d22227a3ffc2dd016e02d400b807500ee32ac0ab81750f3a03c408584cf0ffe46d438186b90d22200443f885f1a662182400c65d0c2e34f23ffc65d0c2e20143ff8801100616a464a4d4180f206f468c8d41057a3da46ee81f11ee535067b68ea905323d9269ec5a90bed34de1cd84b29a6710e422a4d1780f601dc2658d169a5b0e6c2c94d2b88aa349e1488d238d721d5a68cc07500f201dc7178ed5042e3b5a68bc43d08c5344616e807500f201dc124867d02e9343e0078d0b80420732684cd0305323a72683c2750481340e03b8ec89a0316dc34e85d299fb1e0c124479b8f3616da67bc2b7194533d62db86530a6d33ce03c80771d9533be332858e99db091c674c0ad04e93396293861299c7003c01081d299c31f1c2c74cdd8b6e1a742eb48678b2e16844334877826e21da66dc65d0b79335603d87ed0eaa1fba669c5970b461fca668c5190a710afe32e82be999f01d403b8ecd1cee057c7204c838d72320a666c01f001e0442664c6bb0581330e3da863e998309ec85a4cbb803e003c3118110996701ec03b8cad8886118a353c02f00ca1a9c36f487f90c6120442f486d90da120443f4cab80ea01dc652c4d502e9328e31783829943084c64ec0ad04e5326e34e85b6992b120421c89a993521542649cbf108a5324632d85bc991b1a0418f4c878ee616f42f38538990b18bc24c86870705320e3db863c9903057c7244c7d8356079215fc59d03fe1ef48b682be836306c40d9861298f719d43378667050e31e630981b3213131de0d181e498eb03642184c73899a20f2637c04901a2089c04e4c6b83120b1c0a94c699fee0dc48034c678b3e3092632c33f2119318e21c84b498bb14fc829863c865f1114237832f0c2514f628c853c98b71acc05f80772131315e373863e98ab099c8214c538baa314634e87b29897017c23c4c4788724172622c6950be5310e07590ce8dff05f437f86d10279310629686350c2530fe1fa85ab0b5a0282101c24d032608541014c3981660794009806a980b100c6024c3785c207ec1654c35847630ce068809c986342b43924c2f85ea0a041654c2b89b6025c0bc4c27863e0e7c2894c258a2e14e2610c4d50a19306e3438682983313441da4c1381ca054a608c5790271303657483b4981310f41da4c0781a610c2602c32b06bd300e30e85b697ff16dc34e85d897f7034c04e4bf584f21ae41474bf18d2217ca5f7c4cb087a117a5f5c74f0ee614dc2f68452978310ec243845e8b2316743de86510b212d5e31b847a95ff10ec1f24aeb8b6e19942c94ae98c1a1172154c63705512b2e26e84c094ab133c52a4a938d1a17ca53cc637091a11d252ac14f0981293634887b50c7526a63a8845492e71eb431d48e18ed21dac3a7889f8f5e11542f1863a90f3105c2d083ce9093043c1d748418a5614a4015483f829e20f622184c090470b5c3414817a3920c223e5c10b08bd1f2607e81648f8f19942db47c5824205ca3e1c5f70bbe18ea3e0c7bd04f645b416147bf8caa1d7a3ddc27b05851ee603980710f4d1ec6373863a8f5301bc03681628f4f14642c947a5887212e23d0c2c723491e7e00881cc8f3b136c86382dd017e01d40ba47938cfe1a041ec478b899a118a2a6c5550cae15323c3d07907311e1602681d28f0718840e94781818a0f0c01d80868efb13540bc419d806a0d9c1a5819d00c91dde3ba8fdd06e63f523bac36706da3f623b7c04301351db6277844308c11d9e2d783e08ecb02cc2e24511894e142e28886730a151d860c1829902251d5622184c909ca1182375c0c700760f240434531808e0e1c035432d81b209ca122c5310c25081e26c868281ab0cbc1968612807f00fc78b40a3861e1c5a02bc3fd06bd00fe7688057007e0354051413388760ed206acf2f061e4732051cf0900ae028c09940579e2e3c2401f819704aa03541038057048a38e40178ee5061e1c5c3aa80650d4a1bac3b0471781b209d2122c05703de3b64772830f2395015e38b8255032e) (ReplayFast.packedGroup 6 0x3a4a719cffb06ce3fd2712c41906c238941b38ff51c630d846a04e25817602bc02f84331ff53776767815f1c89374e21d84d7075d36e62d7809707c536de3d68daf8dfa0a3a6d5c1c50b4e14fa6b3c2d91acd206e0ee881a9b4f017c6d3836b06e23a426d3c05f00b636e41b18db69b470dac1b88ff09b3b16b43414d9788a6167c5f8472984f21ca26cac6fd1b271c8c6c7c26b06150676191819c9b1b017c02e805b06d20dd46f54d8998ce36163fe828e9afb02ec05c805f1af9360602f843b08ed35f623b844309e535de38b8fe89aeb126462580bb0172017c279862f088611da6b8c1ed1bf135ae006801b0b5616bc0ea4c2b85be30aa6b3c4cf029e05ca6b2c6fd0521358e05782749ac30b5418d4d5f899e1a0a6aecd232369356e2d6840e9ab3017c02e8d518a4e15ba6a6c05f00b637f40f78f7e9a9707c47e34d41817602bc2194cfd8cf633f268cd0671a0b18dc06a4d03a17a0c2267fc60d0c2206d266ac28105ae0b321a4c32306ca0d2239ec72f0e793336848835e99933ca40f88f0e997706b40f14ca181320274647c2d920bd31c622283330c251db626683ab0ed930be067806a902f205c320475f8cca1d7a44ec2d5185d224e02d8126911f198416a868290ef16a41e6486d8876218631b86129063169441848598d124252426c33f1097146429b48478c6e0af441c48458bc61794695483b89aa143a41cc44308c2301423d4831867a14da416c82d0ca614e42f085ef0c7a4304149482d8e021ecc14988298bca18f2403c7970bb11ffe33f867d02ea05cc024809c8fdb149c3f646f78c6e11c236dc6f70db51fee2da851d0b191f6e16f85af012e091a2a6c54d105a1f6c41487ff18ce070c3fd47ff907215343ed88290b3e20b441d86870ee61e5c05282db007e02d4181831704c217523edc0a5105a20ec3ed865d05b601d403c85ad1062091c3fd859704c218743cd454d814a1f6c32e82db00ea01e42a688450b5a223c12488070b2e1f3e0db85c38c3a1f3a2a6c7db04fe00fc05288390d0e187c01081e30cba0b6c43080b7015a01d4011801f00f218ac0ee88450b5a170c423824905161ffc1c185310af215041af8613086e212c2da851d19fe1532425c8591bd23e6c1b38f9c908b00fc41c8845108f18bc41c48458d0e1ffc1c184950afd20e63ed80a505b600fc05b807500f220e42be85ad0b86091c1248261036e00840f18845112620d444e81dd0b6a3e8a422c7d30c7a1eb43d986fd0b7e151c3fd9039100d20e601f80b700f601e441c8fbf200a170c447858b201920e601f80b70b8600840f1883910764032421c6c90f3120ee2da8830907307747d048198a4e0d642b747ff8d0e0e823edc819109619642cb87db1a8621323f3c0f105251f862a890ad051d04d62f48454814b04d43f0884d007e206431487ff05c218f431486170fce328403c80770f5a1eac38385bd0cb617ac32c8d0518e2323c14e8255032e05f407180a48fff04d401f88190fce02b4010826503c609cc7568f9305323f0a3f7c4dd09f51f8609a8819007e1a1c3f087ef0c5e0e843ff88470fce02dc056807b00f209cc13281dd1f2a3e4442585c30b163e623ffc8430fce02dc056800f004215dc2b9883b04e610cc42281d104ca06fc20c8f768fdf1a1c01f879c826b04d43ed88a88fdb15d422e47eb8c56147482b47e98a2e186482b47e5892a328a3f0c02103c51f6e01f8c848f9b311427c479d8922328a09ac135007e228c0ff80791e250f7e2128512861b1a44229415789b60f7a09ac03f0fca04d40ab42bd892e11d20abc7eb02ae1f3400f800f0fc2044407e8e7482af18a416e8d0902ae1fba09ac7e5007e01d401080771a2e1fb40f182bd026a1f9413f862900ee04dc74f8edd05321ffa15ecd170fda09fc30b865d00ee136426b87cd0fd204dc15e8e9f1dba17dc14c8cc8826b1f3416e8d18807f218415b88a9061a04d43ed87e50042078c01f879d107218a432e8d3d00f601d42ca82bd07c21fa241cc27f0c52197441c87eb09ae1fa415e8d3c90731f34007802100ee11346668839090233540e687e1026e03f46818e7103da39ba41cc7e101fa202614887f38d721edc31d479d8fca18a416e8d091a821fbc3f58157890218ec3d6874f00ea01dc0ba8157099e03c469987ec807f00840f187db0fca02dc05a801700ee0c4c1878311107200fc3e6879d0fd20af62cd87f2807f165403d807500f201dc0ae82bd197633343418d1709ae1fb43f481370b3620241e2803e90731f6c188830f0042078c3f2827f0cba20e43e682bd01e2185c2a890ad05221f8241cc07500ee34246a081570fde1fac402c0f110011f6e41c87db0c52197443682db00ea003c03c802103a609223edc6291a9600840f1830f06260b6c03a80770c4216b4341880502ae0af43ed48058c52197443b8ccd09ae20123edc65d0fb6333e2cb8d3c90ef18a432e80b7016a005c03b879d100b219c69e42bd90ee333c15e88049a970b6c5e0c07500f2091c12085ad19c5126e24d83b48ffb194c3804135856e22a440c8629026a1f563d6863c826b0c343f387fd056e22a440c8bc10faa0b6c314807500f200843b981e30c7a1ecc2df869d026a06dc6a5824704c20c3c0fa8ccf100a0a64735815f1c4d352e2ca85ad10963344422413597821f5416d807b00ea)) (q (ReplayFast.packedGroup 6 0xf3a37ac6f50b5621aa3f8d051043d1bd644585950dea1fc42d78e3310c91bd62ca807100da071411086f5215a1adc30e828f0bd617da3f8c5950fe238ce3dc85190f121b247124e3185020a9a712c1c30a711e3e3c786b7043d380e24b84789bff009400881d29bf7167c29b4df58bb231443204deb8c220aaa6efc04723253776069809e881b10346e8c18d09e5373602681109b6b0d0429e4d8d8b2e16842cf8b809b07168c4d04c8199023b4a6b9c4d108bd35365b285b516d131ae31a85270ad51dbe067876e988b06940e84783887a13023b0c18b18251bce297802a8d970c0c18082d521311ac60d5820a8a0b101471245018c6615aa19bc1a303cd0c460d681e4860b169429b42ed89b605e2137c43908a5096e078882484ab311427e419b839a0fd2028c05104aa096c28240518336014212dc3610a010146028836700be39d212ac31101e2224a0afc30b09fa1a5439340a381be45da041d1c90c81018e133830a80a3057c188805f00ba3cb478387831e42014473882350145014602f805d1e0e00c472280c300a2018c357808304261c74051c1ef1df5018e02f8ea301be017478391390ec23ce40518f3f06e23d3a028c05f1c8a3a8c06f805d1e0e00c405c80af003205746ee81530576095479c818304b60a643b086cb03de018c77d82ed060a09bc109822500a23c5212ac0190172054c15d80af00be0c3c6358f1523f6014602e805f1e0e065c12a80c300da01448ec86ef0de6152435886df066e3cfa3c1c78302bd31662cf85f68f07017c02e81f11e0d066e1b080bb015e10cc18880f103351c76006871c82bf017c02d8dd0820300dc0af81008eef18341d7450788760eba282c05f00b6373c6ea83631ba10c4628283110a0e016c0908db48a0f141402d8dcc8a0b0c4402f805d0f0614147ce81211d0d14163c180010622017c3bb8d731b0614142838c591d1e351c3418d4d0032003424e81109a9b003400d82df039a353262cc50500be04846ef8c5900021d246c64ddf8e2e36360f88e8c9b0738c46b9cd7306e21e0c188805f1ff6048474a47779ae60dc43c1831106c236343bb805f1d2a3a643268d829b1b1e0c02f8f2c9b0702ec0578e6e9b03086c0434d7380be1e0c7f8831102423a426a0c52708b921be3d986408f070dac1888361017602bc02f87831c66124c219478386c20c441b3836b0242124c71a474986261d223bbc12106211a7e34f86408eeb017c306860108f5140e35c82948a03124c6a043118622137462544ff8c7a4304148431190de14043c185030eee0dac1b3836d09fe1dd4289836106d60d9c1b684ff0a0600046b980bb015e3fdc38b8311085d13fe81184ff20391dd628087830eee0db41b3805d1f5207c43ba4d778ffa14fa6b1c36b20391dde280878300be1ddc6b1837306ea404a6b1c05f20560dc480a47778f06140402f8d7710de36046b18d8300ba3eb47fe84ff0a06000400d81ef1f0e07c436e87850eee16b46ff86829aef140402d812d0f060dcc43785011ac613fc281800106c202ec057805f085e35a46bb87770e2e0c46188907304e535de02f805d03e23e926b1c05f205a0dcc80b450380be1a246c68d771ac6140c38b8fde9ac7017c6b18fdb06ea3f726bbc68906d60db46bb85031ac63f926bbcd772061363602e8d8d06d60db40f88fb50a063eca6c6c05f00ba07c47d785031b191e0e280805f00b61e0c6ef8e151c260dbc7054ddf80b6377c70c83631c1d377e02d8dbb86d20d9470647838a02016c0968361017602bc217886f1b021404625878300be016c6118d6b982e0d9460a478380b6375c3c18dbb00be016c6b58ddf1bf641a46f58df51bff0c4438b4deb80ba017c02d81ed1bd537ee02d805f1bbe01746f580af0b5e09cc0f68df49ad7016c1b28dce8f0736ec00c800d003635ac36e878320d20b7c0888c19887630626ddc05f2195000e02d8003041d368e6418d108a0321bc6c0805b1b4636ec28081211c0536ee6c08da31b76016c6ff8363024237ea738c0af04e5000e05d805d00b60074930800305dd37fe6d1805b1bfe3602723c14f05020b326ddcda31b7636026d1c86f1b02368c1b3837100be391c2808e729c8f017c7234da390de360402f8e710a0204846d18ff49ceb3cfc1b58f429ce704847ff4e7182423fe2737c42f0b56160a723c1211c6536ee02f805b024237f26d3c5e5052121be43788829b1b017c02e8fad1b1a3eaa6c0cd8100be36ec6d38e949b77017c6c08e971b7638c26c0cd8106c2391c6a0836706d63a4a723cd8106ce0db41b58e4709263a6a723ce931b77016c28081269b03016c0cd83611a82369c6dd419b80b6124c0934199833606642a5486f80b613d420c8d8110de38c46dd486f89ea360420c8361017602bc02f805b10de10cc7094e1d8a32166429c486f9b020d8405d80af086621ba6f7c527098935c6306860108ed22466b88dee90df10646ba80bb00ba016c6f68e471c32121443788910aa6171c70e4e4780b610646ffc1211bfd38de2c185810a4e0fd2712c4bd09e536067128e37024236041b6836708320d8405d80af086640726c0cd751b0212144524d8188320d84723486f890a11fc43786331b01391e05d80af00be10cc8154e398dfa0a5271bc41906c202ec057805f1c6e10cc74a4e3788320d841b38e359a82) (q (ReplayFast.packedGroup 6 0x14bc30951498d620b2a8a0c60d0c0645028a3c6590aa1451626b83e302d20eba8a1c20b21313a4e30b8e929f7f07147df514183c215c289fc6170f6144f630b8551215a0ed41d7847d01e2369c7ef513785021bfa89ac1bf1fb1414e829863a9813132c604513381e23442749cfdf0aa2179474951318c0218941fa863b036e3b62897cfdf0c4e2502896c627171144ae265843d009a0eba891c61d17e9448630e8ba71a4e269288fc61f0cc20a0431886129d333a64105511d8b3a16f234dc69b0c79446e32d87b0a233169c2de511783861ca23bcc84b061b0c343bc51098662442288ad08b1095200607e8800a2270cc43179109893211c274cc52b1d3141c603d83950f5a1edc3ad86bd0f4a0c1c0989070a20f04c40b946998c362f1c52289c117d22f5c32d85a7038a120434c50f38d7243ca881c47f067e114a647c661191d43fe2ce85f2a1f710e464950f984f21e8c4b950f7837e415287ad0ad21e7179414750b78052082a832cbc717c22704832865b216d43ae0408166a1d3196430d8bc913862f645b584390b3a11fc4d450e789022a6279fcf3f20bd349e0e28fd88e8b05543a282ce88b307ec3d342b39a4e1162153c281113a0bd431882b30d620a9a872c65920f5438e17d86b2a1bb193c3d5454b84f218ac2a5509f88fa427a86cc7fd0529427e221909ea197183c84e50c1836e131285ec4990dc51bde22186f699cb18dc6724c938c36324a6dbcdb70c7d42de2d39088a16718dc23a42bd8c6e0af284fc63306b211c284bc1c5212b09e4147508388a20fba83dc3410b36186c2f985511b021a3c36483d104321fea281c5030bed306e16a8c1aa0eb41245e75073838a0a524cac5991329253e2ce859b129d41c617090b097eb2fd42fb506593822ab40e28f68a0bf0b5414082f50599415e82b85a70b4a266282bc9b50b522e024cac59d0b362652110d05104414126240903d81fa2112818c04b013540b68028292a04709841215017890221126dcc3fb0a1d21164228db8a00b17c422b4fff81a6026a7fdc6591432275c2cd8c569ff318bc7644ff187f60eca7f4c7030d721a442fb85e908ad36d66da84569fbf18743d84edd8b363b727eec32b08060eca3a2c1550e8912de09884b69fb70a0417d82ca9fb3196428c8599211614e26dbc2791b6d3f563198612904719844114f2381663c8a7e1d1b5052209e45294fbf9db218ea7dac07b208a0ed27d7c2771e253eb68a983fb07c53eae05e83009093135c4244fa985b6306a7d2c6170c3228ea7d1c05110b53e7671b840e9f3702f47914f9981ae01aa7cac0f123693e4e09887ba9f2312047c3c59f19413dfe24086409eeb32543c44f7381e20a427b6c4190ba53da613c82929ecb109c05f4f2f803a3cba7adc61f0d0a1a0a7acc44500553d368f3863a8f4f16643d34f418c3a36045f14f3f82621e9279dc14702e93cbe05d91529e5b18cc2384f298c6615c23eac6590a3a189c3d187d49cdf18bc2384cc18cba1d7e30e8cc08bbb39bc2ed85dd0b261d7c25c4e6f8f7a2bac3ac8e6e9e47084401491529e43111c0154b5b8902120c5ad4db98c761eb437e874f1b713c5e2f884549e2b06dc1fa4f139b6e1902787c7ad0c813c262de85510f5a42b46d3863c9e0f31c48a94ee58ae6149c7724efda166115a77dc0fd052935062b98d4097e32fc422b4eef83ae1e5c2e94ee98c5e12542384ee58c5a15aa770d0ad05293b7628e8aea9db338e43d64ed781fa3b3276ac02b05123b4622386129d9f10e43d290b308a53b366888ecb98620c2a764c47d08e13ab618591c90c7931a66348e009d5300540e94e9f8bea1a0a60dc61f18353a763dd90b70a8d3a6e2da8baa9d3306941fa4e738b2e39ca74bc41916d13a560e583f49d2742b41484e918c2e186c50f4e8f8bde0b0a746d0ad1a212bae32c8aea9d0f165c5ff4e7d88fe12045b34e7784d62ffa42bc05110ad39d630c8d809ce710645ff4e7183560842722c3790ae215f2712c0e50221360632c85991b0136e622a8db58be20a423e0c65d0f81360628c8aea99fb167c5ef4ca18dce190264fc62913ad32663148625055e275a64bc47f0902282a645c659148932263308ca090db19dc67e48478886211a416c59f105921362468132907f167c71247fb8b3236d2080c0e1020100e601c8d808f8f166442646ff8c4621b2042c0c701091bb607186fe84af095c37646e9805e1ba224dc4d109351b7e2678e448b23132c2c845058316141229ec4db1b710fbe2cc853c85df165c3fd429b899e20fa127c0c30dbd07ae037865f00e6326484d8c9700e2322c8f48c892256327c30385ff0f8d05ee32f866102b2009c87e80bd22a6062400240038cc2006c108801901724344896805b03d605ec071805f0536007432f80bb22a60bbc1f7800300ba0814127817d000a45948bc83028f3b1a143ce4c2f808630ba642c2b7190905b6024816c9bc3378404e8013041539be2f684b89c8b053c2324e358c224262719c489026537de03780710f753786059820b00520eca432c8651bc207c47ba486583da07bc6fb47c78aa615c444b421f9026087c45047b98926143237ac3af01e20a522c8c14f0f05087e2ca86f5043e16443dc87f70b5a222a2c8c5950cb218743e3421f8cb2187403980710b2201cc036807120a2087c2e785b70caa) (ReplayFast.packedGroup 6 0x2a0c2418a68833702d40cd401780ee005c8c851aba30a0b2a8d4c01b017d469603b802122853cbe0578f2ea34718a43138aaa9e5f02ec797843307b1467e20b841913fd466e30b85bc9fcf14742da858e9453196c32c8a2892a7254c51489f11406289c13384190b6a3f9a8ccc629227d465e20b85d29ff7185c7fd477589e61dd28cac6171941464e2d48a14a3230b3416780792309462e03b8079059d462616c91850056052c8a1487790ee2ee28c2c287051200aa8c1c179019e049a8c0c52b036942d630e90b4a2ff196c32c8bc4952b196c32c8a948f871edc3e14fad9f5a0f828bec3e101a610ca8bdc7bd0eb241328bacfb5101145ae3108661050e14ac30948778c3a2df44d8887716b945662cb916aa27b178c25c5131a25a3f7a838c59720e1432e865859b0b3a266a865c9bf0b522e2a85bc573073932262cb8c88a13f168c4b5506589b2042c816c4a107e13cfe31b8e309dd3042c0bc4ee588fa0fc243bc5b70736195420a8876999b06f41474c7b8a56149c666484988ba432c20744018802170434c84328e871364169c43b22b1066e0c690b0826b0b4c14d89a5026a167416986590c3a0e5484d87430b6e1994177819b17551d0e09a82d30b3a196430e839517322ec42db87bd0cca1d641778bab0a4e18cc3a18a8d0c521e423a1c6210cc20e54140861318e210dc3a184b90b2204c482f868a8d3316ac3f645918c4216ac64742d38b22426c63d88490b22136416c866113863ba4169896f04f218a477285ab0d320fd40db863d0f5a1bf41498f1781e2374a774c9c30c421a2c34185ab076e0cc41999130909304d4774859d0cb218742db85f70cca1ae42c884d9072a0bbc4248ee5876e0cc408583ae90930b6433085ab0d320fd40db90950c422aac21d863310923b92774c591213631ec16984d905b21884330868b0d0616ac1db8333226d3b9684381cc85a7227416990b7076d1a66306913c85a716ac74c889c854f04c425c419ba44a3b9209ac9c1033604d434c8baf17ae457430e82d31dd22f840e282a70aa2179c2f5894501fa0a4c77dc7011553194c41f42a7a15a1b243a88c67054e3bec07e8293205a17c413c833f08aa2aa484f8a6a9df7425446b42a78ea242b4153894501fa2fa414984811e2d3ba6169819b026a1a645d7915d0c3a0e544a2916f01fa1ef45e390650eb23cfa169c19b026a1a645d78bd722ba2f840e2917505a617ac4a28b4301fa099c765829285a72d0c0e2861d0aa216dc0ad90ad04ce425481d81fb22f60b4c77d88d685a718741408ee905a545ee30e8551215a425488986c90be61a3409884bf17d245e446b911f0a2a20fa8bcc0fd02c145d630e894501fa140c8b7c65b178d1a6614d819b026a2ebc84d916f17c20cfc34c8b68a2e703c40b946998d32125423c516f826a457484d8bc722de3fe28a2c1bd212943ee3148fde9ff3196c87d4c1b8b7a1d16391830a8e870a6c1db41358e8a066c30e839522e62f5c60d8fdd19122ebc09a89c1128a2fa45c680fd228a1d0c32a87510b6e17a422a84431ff1451620b8081079d04d630e8395090227044a28b8d01fa105c04083cf0e8619543a881350b6d306e8b984cd0b562f5c3a2819b0cc245145d78be9183616ac6a0894501fa27042668b4304ce3b344238aac8baf099c2eb51738e8a066c8b5909b0c3a2ebc4a28bc701fa196c21c85510ea211548b7c47d08f145165d79113a0922512774c2e120851d1614d819b0e8a3ba41db909b22262fa2774cbd705b2188433085ab09b61a0c8b58ee8a0e3168c4df4ee99dd21a1c5f44ee9a13618741ca868b175e2f1c4e08b430cb61ef42de87590f2e1e9409891451dd23a5c820474583362f5c83883950e8a45ae2d189c08e8b18745d78bc70902196c3de87b10eb21d12838c19b17ae270416c8b4304ce2ebc5e3848120e219028b3d13302e545163068611066242741db911b8b560fd20cdc19b1f7f132c764c43d1cdf12341da419b8336426c21d8fbe991316842d1899898f710ec73747458bc63ed425c813120bd066e0cd8745213632241cc8d8d076e02f401480270662082c44e82d50c3a446c26c8155213218147da8ec918f53ed63148aac8e8b32241cc8d8d076e3ed405e8029004e0cc4105911b0d021d1288dc3af076a03c423e8e929913135c30e843b075e0ed4078847d1912196c7498f870b4626d2644c9ab177a07144164c7ba2362f1a0cdcc7b19120edc014801506620ccc0cd867d226132262d584d705aa10ec1d783b501e211f4644913d89ae0ebc2d5860f0a560ccc8a1915301ca02f41fd914502a931ee63d8399076e02f4014802706620ccc105913d22630ebc1da80f108fa32242ca8e939d26177c2f58808991332241fa4c7b8b56135c63d915306620ccc1d783b507ea03c423e8c89836e3b6263dc5ab09ae0fec1f183a901663cbc311807b08760ebc1da80f1009211f48988c890132041c0b48c7b005536be078882c9b5741543d685ef1b5d31760e285a318ba36ac8b2c5e51b0944f634084d90e893b6676c86409f7f39bc5f44bf5838a2fd27dad057076e0cc400a80291e5e13647da83af08fa03c489e865b0bbe26ac7df8bbca2bb27042d38be0a2b7187436c8697215a17dc2f58290a26f198489b4e6f891639ba8acc48b0769455613c8aaea2a30714891514f8c6a)))) (q (q (ReplayFast.packedGroup 6 0x38419c808d0a020b640a7905f1912133c85c85230a4a196431fc80502e5149624082d9029e417c2678fb5155a09e48b988088a4718745d786590aa242b48b38a8c8a0303840a7808d19120ce482f861d17ae19642de87ad19e62a82270c1b708150ce604680e10536188416c8661099e1a2c341814f03360ce43ff80ad079b0c0485843438cb22fa219cc2d9029e0a048a184430c6e45aa0fec405076506ee74c9098826b19642de40e181c228b40708135148d06862938500826b023407090b9146e29145108481026a0a047fd4135a17202340708e91129e288451485f30d221a4c8c940e1811a0f340708135179104f613c90b4826b45fc09a81bb17d211f421c861d219617cc34982d916fa04c409e8b8f20ba455426e81a1155d04f68bf90cb0be61a4c5be8131050242640fd8b8f08720e6c82e8edd09ba04f20ddc1350c3a45fc86585f30d2210e422a80f10d260b645f48b7d026221dc13b8281171e417426e8aaf092e06863f5813d8a462f9a09ad0b91761038604680e1177604d464484810c3a45bc6504135a1722e62070c08d079a04d409e80e08333149c205413d890210e432d861d05b2057415d863f13a617cc3de855121f63fe444086910d260d0c19c845501e203dc505813100de21dc13b896f106e2ab482e84dd09c204f424b86d10a4615248d181bb0a4a07f40cc81a0941710e48268aac93a7196c8dc48818902196c87d8a7e8c7f120431f8c89050210e432d861d0c4219842f98ff90d221a4c22a80f110ee04c43d28c6307860ef426e84971c06049c1ac806900ce346404e8e668c7f322414084810872196c30e85f30d221a4c22a80f110ee04c431f487785b2289a31fc4810cb6318c89884dd06b2380a280c3590a01148e8d7857506b218cc2b784710d6238d2070cbd7238e196c291863f0c3a196c2f98693087241340378551215a1ef4383815d05761bb44408aa104f218a414f828f216a066401e80e08daf43ec550463f8c3a471c2a890ad1326451453a45238502196c30e91c70be61a4c5eb843905b22dfc1cd904d026242640fd8aeb0bc218743c84135a172264432d861d026a269454684b784f215448568ccc826b148c85c89910cb6187416c8281175e0e6c2f986930c6e18fc23e8135086e45ac859914309ba12da09ac39b0c3a057415d905d209a137437681351d4918fe30e865b0be61a4c1cd863f02624734826463f8502187484c81fb1fbe17845754523a1722dca0c0d0b91741038632d905d0dae41340c0852301c2449a1e6c08d1e1e253c85c8a0110ee28d431f8a171416287c5158a4308720e6c1e6463f9e1e023485c8877146a253c5008a291d2218fc4e98c571395274e4a78a291d2241644e98c571389274e21c833b079a09bc1cd86911986274a874c43921d20f3282cc94f18ae271a31fcf0f011a42e443b894f140228a474886e70c7e272251aca01142628144e68a35143641645114f0f90ee023478751d588720e6c32ac47f079b0cec2098453079a19543a951cd8bc63f7a8e4c65921f546e62ca91cd0c52475282cc33b149b18a45264f0fa17241648dc91c921962f245c78b6b08fe3c3a8e4cc89239147368e685a90b3625aa8eac4390c3a09e431d87ad0dfa1e8c14785151e29473653d859d12c54726240916f21f62a5c24090fb1ff229fc19d8a6ea37342e482c91c723712936526826ea37347245ec5127827a449c0055059974226445d891b922de43ec5464991932216a42cd89a093232dbc2ce899092b341646314877a17221dc500808d1cfa3a444a78a29050219842f985bd0d221a4c3d6919312b228aa8c9c2d90872474c22a813101e2289e8d7909d07ea284633e817292b32844501833b218a324c8e68a26929f253c8c98958a3a71e9450c90e987362912787c33b1ff139f685c8a2090ef0234787887697ab0ac48e94877a1722ec48bf90cb0c3a0b642f9869110ee2f5435891d51d3219f45e4843902e603c422a90e91cf9475614082c705592f56865861d22fe17cc3498281213204c45e48b7d8f4a2e3c1cd8be890ef432c8bf8b7d16ba2f5419d8876a3a722743588f3f85ea3cfa8e7c43920993dfe32d8659176d3c3e04690b91efe3c3a8e6c43719c93c3e30e8f0ea397178c6494ce58c423392787d16f19122d4c5d085bd090a3c3a7bfc61d191245bc2de91c90f5a3dfa8b7c65922dd47265af8bbb2382120c7fc47c38f861ae414785eb0bca1ec28e3d1c70b3616744c951c796f616a44d751c38bd60a3a8e0cb7f06762d7a8c4c52b0a524622414c829051d2e5e32d8659172d46fe22e840f0a5607328ded09b08e1023616c808d235e136c2d583f5019a024c0268176811b16ac0a791b3011a1006200845ca367136c2d5801501263eb2046c08d080246ca8d8d1b1174246e62428b529b07165c6c151b38b560b641fa91ed039a0a1c1654a9f953e11fc53651b18902120c5af477584f218a414e408d811a10060a58147029e01dc295852921221dd48c4408da3620bd40a3814f00ee136c2d583f5039a437c00d80291f5a023405f840123660d7479451b38b020d5420f85ab09b60f642828e02880316ac200922507b146c63458590a35f183c295914296132c2458c4c978c4e2902500ca01141628d423f8a1e940346bc64b8485140146be502848314352c262428b08a35b) (q (ReplayFast.packedGroup 6 0xe8604687e7145633745a38619037645bc1d0899d13820e6c36d83410e8626921d0c619037645bc1338cef07422e32677c61922de06ec2db86530a3220fc50c839b21ca1d0c5104b4794562d1c4d64cdd962e26045948b43073643943a18b2084ab105c12a47e78fce02345be8a2b22de2cec4dc8a3d18cf18742de872300c530c60fd828105960b8462a4aa9892a0e723f3c619011a2df4515916f18621f9c4e0895d0a3221de55485b68fcf42e424c86190c5e136c5be916f04ce2d1c2fb87bd0b6e1adc35c87590ca631e466e81c52076088c84a8c6703f601f43f3813118c61e9426e865517ca2ab414082b505560e742b184788cab0e5413386190bee1adc111807d2076162c43b86548fcf0b6484c817704ee1f9a66ec619226a291263cca2122422eba5a3cb47145930c630c898116862fd669389fc96fb165c8ae4b478c32349c5e34ae984d610641d344a38216128c22f4a6b8a32163a504c1c31411282e5058cd0946b16d45204a2b8c3e0b640a784cf0c5e32cc14d844309e2289c14083cc944f198463c9142942b0ad41c14a0f8cb24452505c6b70ef51fc613387f0941342543fe8cd093a7196c32c89aa8ff71fec184499584f2254e0e288819b0a33421d3c3a70bb1210e42185d890ef10441ed48498b6e146467747fb98620a423f0c51d0c5616d42aac1dd0aa9107e20f8f648ccb07143f0464794d6262c5fa8a088c7f0cfc7fc445987360d041378ecf0ea604c4332845921310e8620b8bfe8377265482b41818c323f62070c6590c36422c3fd40cd88ea11dc20484f2811b02340c08e7c811b060451b80e1029e060404680cd0b221a1c31f85730c8e15e41d040cd81c20b640a791af099e0a6c0cd884903760332424cc85011920de32c90fe8803189c7ba82ee86730e5486940e181c2060451640e1867220dc8d985ab01c20b642bc8401109120de07081812172288419c8579191245bc0c082d90c361ef43ac91d3027204c433888488da310141cc433986720382280c2650ba9138622286128673060485c83390d0e16445108a37191228b450684e114310ce62808573030242e419c85910c8e1b4451b480984ce1e6a368ca21074309c42e08a4512ba28344fe8a4108fe099c2da8fec867314042b98181217228dc2168c8904e217044a9833913da283c50a861b074114065be85008cab099c66e45d78eb212d2280c50103022862280c181217228dc516833994420eec4a784e106722822270c47f21d10ce61cd84390caa28320c0c339190a06021d0c6590b7a1e5c1d084171ced0e861d089831416265a1d0c2672082175420c85b5168d060616c88370302133c0a7829b0c7e14044244181a2de20dc0c0861d011a42e457485d7074238d464485f70d72138454b914513591386293916f19121b4430e85f70d7213841cd86db081606dc84a8a6f06762a32270c61d0bee1ae453f84e12129175e574916f106e060430e808d2172399c64485bd0f7a1e5c3288809146a175c30e8c890be61a4c2fb86b905b210e44408b891556473c09891af10ed220630e87bd0ca2274c13c888093a71ef432887eb110328ac53f4809a1720b644048131079e22022ebcb79178626b459484170b6a175a1e7c631079d22068b78c890b7a1e5c44089ad13a62ca2440d16f191217cc34985bd0f2e220451391cf13a626725bec63f00ee2df2733d1b30b5620dc8df4b7da366136c2d58f2f23121172574c83716fa0602234d17308a90e860468527223e0a0431682d915d219c41d084c308d215bc35882a1059538d62938d358b5611725bed16f0c3a2df464485bd0f2e2d0c4e08b8d04ce330e20b85d896fb16ac8d984010c7d0336508861108c610141d98015019a14041fa4a3596e62e645d58a2b87360bba513cb17239e2ca2508c301059920de04688370ae615e40c085970cb218742de87971422263c50589bc9423196430e85bd0f2e274c5878b3f141716d47b649d384ce41042ea84191a9922064d286590b7a1e5c5d58b210b6a099c2ea4837811a09c42bc81810c3a2204644842d106e3a5c5a189c104ce34c20ddc2d9029e0a6c26782810a0206ea440c08d04e215e40c0861d217216443238649175e274c44085a312fa262c23f826b1f91274e5a189c116d2099c23f8d34910315e441bc5bd0f2e270474b9041168506060468c85030120162aa87958c9e1e520c0c2d9030246bc30e808d100a471c5998b7f17ae26cc32c85bd0bee1e5c35c883710ee2024550487784f2425414881b701e2284426248378af2410420a8b5e901346bc140909d081520160c0861d011a2f5c32c85970b7a1e5c59989b30c7e099c2b985d50fff16d45e9463f8b560b644244181811a32140a78f7f0262187485c8181238e17cc3498bd70c7e2e82368cd410ce204e231fcb7f239e2eea1e7c495079d06060a78f7f0c3a02340c08bd70b2e16f42fb85f30f2e1adc349814f236616ac09880771666220c4d98bbb04ce46243d2863f0b6a162c5e9903b0ae6430231fc5a30ba90f3e15a839c811b0ce452383cf21720b64070814f011a0ce42678c8b191218fc51045258ce20c7a291c4810f99140616c819b0cc205d43ff8075016642c439f8de101550f3e51b8339811a038419c8bd90686187464482d9029e133c2f9868f171e105c0ba844300fa118c1ca83ce8673) (ReplayFast.packedGroup 6 0xf7c22c85d7074210e43328779067e263a1d0c3a11359175e51684390ef20cfc50644599442070c44043ef978e10e432343df89aa0f7a1d0c1c507de071432c912314cd09be74b8a2082371864046811b074210742eb917f08b22e2c5e2834104de1d440dd855088b3046c1d085d7011a107416c84588baf046c1d08bb0883b139414d43a1811a135416c86610b623d6a08dc08d0bae0fcc1d0841d0caa2eb45e2811b084a18fc5b34655874210741f9808d1762046c2128bc90872282c5b5411b811a1a2426a811a87430d0c1f98619011a13543f88bb10caa2f1421c85510f7a3fe43a88759067e11545b380f1091e10941d08439163b04c425a84dd0a1521de43b895a8cab2ec44c384390ca9261e3f88bc88ea7142c28984eb0ce219bc783907e8baf3214046879d056a2c743f8916f011a1a1431784910986198426a8b7d0c3e175c3a984250a1a30dc21b86478c32324c19f86468ea7023426a86850922144a2ebcb1d0fe20234342862f0922130c33082d909aa2df47ad861f07be143428984dd168e0f5c50882ed026203c461b84370ea61de422a833f0e9a175c4c3475381e21de422a833f0ea61d34329875919a212d40e28a02963b02342488c79163a26841338271039e06fc7bc4c799cfa269261bc61308ee0cbc2ac805687df0cfc1f74459979211645c74b4785b2051c0cd478f8bae1ef232ac9c3168a0d0c1f98619011a1354133878f179220dc348869308aa03c41d08131097219540e28a468f1f023426a82d9029e42640fd874b09d21b7c0ba839500fa1e3c3d34a0b867e1de2252c57709850f7e34284a507bd1d2e16c91a5011a053c8a190ab003602fc1d584e70dbd1bd619f8b4a8daf10946c843a185b205ca063c429084202fa046c0c7011a2f3c04680c717c242e43a580c7011a1b5c1d08617147a26e40de87c28daf16744dc43a189022e9a070cc37060d031e1d08bd7018e184407084d90dea3602070c0e10dae0e84063828114160e844d94a0b8b32196462d9151150503865a380e08daf03841d080c70502282c2cc86590dad282e50580e08743031c3088edd09b20e8437ac47d0f950e860638d851dba3a941d0828104ee184463c80f122e90e867528edd09b23614063861107420fcc4df83430de93b766c280e11dba12045d74edd818e36140708ea5050227040e28db715593a965228d85a17236143a580c70502360424089a50b323a5e32c9151151936066c2874b018e0a0413b89531b0225ba4a9c59912a5282e063828114152d1e063828112ba2d1c4eb4d8592ba031c14089d70e962d1e3148b469b0316648e44a0b8b32196430c8a0a8ccb196413b86649967120451046658c32199263cc4d9075d031e85c80c697ab19648bd46f3a2ca14e2296c6330c2611a629686f2818f11a45eb80e117aa11a40634c5b8b32315e32c8619038a154485686c91d2d031e2cc86590c322e844d98551215a1b240634bd588d228da5a3c5190b3243da519c6191f0d282e62b89d690df21bc29c47f185b2053c221829b099e450c23184f109de006c01483b32152316a1f7cd8507dd11a685c84688deb18640e28551215a1bd23a5d0b901c111a6070808d08d21d2c3f88a3317aa45bc50589c116832ab48a88a44941745bc24086170a32282c693919913ad282e4d68439141528ce234841d85b2469420e4a0b8c2e257474c896e8fe316648ae474b811a31e2234c0e10c2e11a48b78f910e87185c4d28baf1a4e2882234c0e10c2e02343a1848108d227048ae8ea5148911a6070874309020b640a7909903f6133c30b86590b3215446c08751072a118c21b84688e870b640a7909903f62c844d28baf146628840e28a0a81c30e840468be3074203844e1441d829e450c16c814f00520b3417b84cf0536110c27784632352431c1d940e181c20e841f986190686291c0e285f70d6e1ae484a8aaf113a0bd415881fb000e098410e40e18742270c1d083f30c320d0c2fb86b901c20a040e3ca47212e2aba070c3a117d20e840e380e107e618641a187bd0eb217dc35b82d9148e2d145e481c50e862e3c26d841d026219543d2441d87e642640fd8b4681c30e8430c82d9029e133c20e909901c207ec4df8d81072a32b220ec4cf029e0b64308828114aa32cc27883cc81c30e841a1861907e617dc35b814f05b242640fd80e114862d1c5a040e1829e0b6484c81fb07420fcc0e3808d029e291c0e28f4101c20e545c784430f150fce2d38599137d071e1d08bb0818f18642d381c520e6420c3e140859cea169c28c86190f7a19442c783f30aa21b243e385bd0f2e099c50587f1141e17640e380c7010a0d043a5841c9d9f18648214a0b941640ea650c4810c323282752c1c50f8521be329886e94d7169c30c85bd0f7a3f643cb86510baa08545354d5584f2355274cc62921f13a5e1f78c3188a20a52519c5a70b322682515cd2308ad0e8651583a1011a2f3a515cc8514560e8474b8b2f135e28cc16c8f7f038a169c30c85b72246056c54e8c3120751d0e32c87429d2f0e8473e89550a32166432c861910ed39f60df81809ccf0a048a48e308127024c17643a1990a0e8271ac1c5225133be24583f08fcf15dc09c43a1811a28ac8b787e707422cec0dd8b85147a18742de87971372105c8204cdd867e2dca5a3c1c504c608723a1c39b20f5))) (q (ReplayFast.packedGroup 6 0xe42643c619190d3a5e13680be9d2312442614e7d81fa46d271cc4a907053816249850a9ae742bc8da4b5b893a35ca5a7cb5b169e12145ce4b8b8b2e16845c54d91842209226c2c225061e0b3a6c0c07500f60f826bbc07700f6118a6aac47714ca11d24c3c89b130d1cfe30882a8802f0b6403b8079016a1cfc00b40cf819e0272693c63708ed33462498d7099970b743be4c978872115a528c18d05fd1d2e528874a888310f422090ce98f30edc0024c658a5607242624c5d858e05d252aca551689316e140878689c318dc270421d8296040c077420f839a068c3c3420d83fe08720bfc20f041a05fa62bc215060d30de32e8659160930c650c854715a92fd632d865d15dd2f163198ed0975b01dc03c909896cf04240274b41831a0b32586c65f16192c76294845c961b226c43043f3829a0fca430c44310c12b66341915f02e902ae0558464841b43bc665821704192b1e0c490ce8f3f00943cf49f993f22b1c2418ad893f312044fc4b09876e2b0e29483f4953f00a4012865f219e43c405e8a8ba4c20012528d1ad090a2942536d05d17c929ae30e8e9094cf07943c34a6588120d7a0a2c14501dd26364c689c294ab2c1c1718aae829305242604a5194ca29a42408a6c948718d444d8612806300c40324a33837a3a7250ac1bd03e927e62428ac2937f06f42a3499581620bfa4c6cbe903fe2c1a4c3c6371da126164c4848113091ec630b91a30f61226e141889a92cb26344d8847f13451f5630b87d491370a140154877882613f242bcf9f1f0207bc70048378b364752418ce051f9607c47d0482d8c6e111c14286128dbf46c436f47c1a16611e4222835e8f0f18dc155477995c6151c5104157812e055a3a9c61d0f811d2e54f8a8a8deb1bd45868b1f08fe2cc237acb090906120458546df96d62ec423f8bd88c7f13547ad45d781ce03a4309458b89b61d9a259c4450669116613d827914a110a613d84811e251086045817487e7112c26043ef890628821efce390f2d0f5e2d08bfe8753325c31e41c78b4234f20cdc2cf031a1cfa0adc26b0f35021608d808502b6023426a847d0d1214345a38513084a20c4684819b0906215c063419b811a135423e86890a1a2d1c2898d09084a216c063415b811a135408d847d010a1a242898b7d084a20c420e815b22de32145d689bf14862f145b3415b811a135408d847d010a1a24286841d0a262d1c26e8425084210a441882d9190a056c2fe8bb1191e2f241eb843902ea1df45b5813101e20cfc77e84b482b7023420e82d90dea2ec40988bc908722dac25a875d0d921f1a042c11b08fa20c404289c1023602140ad8baf148a071462e84511059056e046811b08fa071c0cd916f16fa18dc04283a907de0b6414091a50c321354330826707be226c52181c50b6e056c81d822303f601f47ed875287bf2df408d847d0c32023426a868507bd0fbe30c89f9038a0f362a8908d215a30c21d4c637023611f404683ef175902160e38b7d02360f3404289a5011a11f4241863703360a0433084d5131e109436b850b0ce219bc1d4408588fa066c8b7808d07e6175c62d848308fa186427a815d141a28b421284390a1620dc535808509ba1a4c2c584b287e7146451081c520aa179444043cd8a32071c5be811b08fa066c8b78619011a0f3443b863708fa0fbe3428a14879b31e408d81c716fa11f40cd916f0502023426a83ef130e2d140cd916f0c3217dc35e85f30d2616dc32984390502023416c82670f8e18fc1e643ef88fa18643428d2713fa0f7e2db869d20821044289419b8502023416c814f033642ac84c9143059a108400d90e2879b0c1c1708b1d0599066e0a7819b0e9509be137907e875313ac78383d884df1e1c1d49084838f42e40e38b7d04de0fcc4e086190cb214644d2895d12de26b43148d5484df071c08d8b7d08fa0f7c137916f168109be1e6826f090628344ca8a6e87bf023426a82d90cc2053c0ba83ef07ae0f4c3bc86df0bf641a21e6c2d9011a32ac23e84250a2213745a383ef04de0f7c09883cc87bf196430c8959152e265451641c796fa0f7c4e183430c32071a1f7c08d09aa0b640a7819b142218441f787788337023416c819b0a150f7e85c8a3316fa270404683df08b2186452a898e88b325444b2827908b128ce85c808d16fa046c20e916f07be28cc5338a4516d22f160e28c6494cf02341ef8c570c32283452ac33f141d28ce1378bae8deb450c37a9098943f18cc2b64a0b9aee0a3a418c08d09aa04ca3f8c519106119960fd86648ef3053c2314753818e1d4a37ac01b0d65046e85c811a8ccb0e542c9465581620c02323c08d0d120b6417a91b682370fcc08d916f1465175e30c8bf487e7107404643a18cb22eba176c3410de9046e08d83a107e617f404684d505b2198417685b10d06175c5d88bc91ff20d045c745d7811a1a24140861109aa0b640a78a5508c613a41f7c07b07990bb6046841d22fe0fcc14085fd0c32135416c866107de2f2421c8ff90be60cfc348869308aa03c40b982ed026212d43d284dd072a175c33883d90c7f10945b545d789aa1a0c1eb883a838f17dc35c81c687df45fc1f989a3143e454454543a1811a135416c86611eb616c404682d909aa19847ad8595050210741d0916f07be0fbc5d743a1811a0a0420e82d909aa19847ad859504ee) (q (ReplayFast.packedGroup 6 0x369e222835b08ed285633a8681211904ae026804702551df65dd81d9945a1df423e81d918322e620ecc6271786179431285e109062d641ac8cd123c61b948f28bbf0aea35446d381d9135a099450a51e58b3e379a8f1c7730dfa20fc6668bbf135a369e2ba8e988efb189c5e18629152e17942f086410f5a1dcc37e883f199a2efc4d685270b5a478c5cc8da701e203f44948493024e0b7c3be87ed185d478e412913701e246d45774e578bbe4652358c6b11e5139462478478936326c420b899a842f0df42b18c04842b085c72b8e51042a39528f0c6710cfe0c5a83cc42520f1477e2cf8bcea3bb1a0418c51d98d120b7418c4e159ac60dc470a42218b5202041104fe78b2e3f9a7ddc5b50ba53dee2d683f49edf040c61549598cb61afe30d895882af16bc0ab421b87d6061c35f421985ba0c6a10bc2171f7608647bd42178436085c7b751d587a62fec00a8ff0844f03441138272897712ec0aa519d885e467421985af10b1474e0d590df049130e606b8c388e370fa41b1871aa33b10bc26984328ad303648ce45658aca15a430951cd834a089410551c983620842833c04703a6149c7774fd9844a09ca61cc37b1fb2419a609c37f0ac630e41af47cb88be1f2c6094d63a392358c70751c986c60d9c70c51bf837a28f28decb3f16020b8c55551b9954e2cec1718afca35f270c4d984811349464e16b9192a35b2c7c47e80fd13f505262678148832318840c846a781861a9a8d4c0490221469665e8da4a33331f463b8248a3270b440c482ca9f43395c7d08db2a313062c25d90fc999333246ec40ab89e602ac05f415381d6054a8bdca8d15c60b8c59051778c5e122c261500581fa401485a4bd58b362f527eac43b1fa9361616d80770562361401f517589422bfa8b9c41709f9459e07e90b4a2bf16ac8af4c8199023a028b2c67d1c65457e26b8d80a2bb099c05bc617183502ae32f80b7016a01ec03b80aaa2ab01d403c86710cea09228a8c2d51759418e2d7906298ab168c62a51498cba306a89ac281175944c603c807705020b42893c6fd2129448616a82ce851700a4013828a8eef135c3bb911aa23f19642cd85bc9e1b009c224878b1e1a11821d5c3ab09ce118274ac5ad1d294466124911581a2026a87fc52b0392446a87cc6590b2e44fa13ec27d01e60a42425c341109543c661490f11b3d43de1b88d78a1e30dac6c3486d8bfa19ec0108079001e01d45d6886d014943be1aa8476a1d3032c0648d2e822f037c08b50e5838624ea43fc62910fd32f623e80f1197a049a421c59f04d6210a871c5ef051d434e310861f0af9431e1bc8582a18b0dfc23b4cbd88fa18842fa861f0bf632f423b837f0b054306310861f0b0542c60a7905ea15f070c854c59f0a7e1dec35c91c3211d1bce2cf86f297d7169c5f5472da20a1cb201ac0cb00694236276850c941f166450750858bea17ec1d24f298c6a0aba50fca1f1e520d642c145558c561552351c6a31429420e32786faa0f70b8c81f830703f6408a103c62305be081a839c57108ce32ec1518612a0b3175c01550578ec211825f5c1c50de525ce5f58972876f0e6c1db90189f2f08241684f6b809202826f3c1c30de52d0632d8550947f16b426249e5882a17624c3c9870055210e421853e92af062c5a0489192ae22446f3495792ae07c40f78f7a92af3dac0f98f9683ff255c4f281ff147d414e33e867f02e940060d187849ff710ec693473d8c46197c2658682874719f43408246864b0c941d1873d0689033e02180ce94f310ec53c4a4d890229323e3c7c70906414a7f6c5ab081d3cbe31581dd1e5d177632c85dc9fb7186c2de4fd9802a01aa7d2c1bd037e28ea628cc510bb1221e44389cf037a25a2443c1c3037e2522406c8870fea07144064fa183e2394a7c8d0870f093e1e16e817480cb12b40aa402f805e01927bac0b1017a10ba7b6c68910bf134442f4f6584fe0b02786c18b02a53bbe02381d3039a3a662d6845c9b571a1428945c78a4e15cc26241ab8356078a2aec0d906f601aa14fd2590b8d0a7614f829d00aa1572379cdab0bc21bca6d5cdab0c793a4630e8e989b131a147484aa98c5e2aa20fec60d0982118c19981fc853b0a7414f818322ed312e17c8006980f111c23b458d9dde1632470d0852379220e1e98c068e2b1c5425a48498c3221221d8c5532001079e16c82cd0bfa0b3c03c8c8f0b5e42c2005c3250082002a0d6c1ad03cd0e5e06b805b031a0e5a069c0d307f60f4c04d80150761206e40d87228f07132c3c148738386362236dc5a10db51f16267814f05b21f1242dc2e301711f2e26c87ca90371c4405c44f781fa344205dd13307c902e613d82c080a3014405d80b9091a312c60484f2886b121421a90c480a3216c31988831eca22540288c4b09ba18dc02f805b024e03c4439848111c23c3427b84110716206a7b2c62f11493c3602e8f0c90b7014424b885a98a3314431e4f41894230226fec60f0c020aaa6f4cde90aa637f2797c27f05c60a72787c5ad1dfb1ddc1fa4e918c5e3a422c5c0970b15128e26c84a29dbb1a2441d4ed18b5e3a52425c599109500e6062803887e7133c1f94c658b5a319271cc61d1f492a7e3308a9e8fd718c434282b51c710f7632c87ea87b70f7433e83da806b0dc401a80649d973b2c8da4ea58c3244621c8c359092e) (ReplayFast.packedGroup 6 0x2af200ec6750ff63d9c10b84e505be3efc2d0801d108e2e3a06ec59716dd0076340801d042e1fec33f80dd04660f8c047849709ca13c42779013015508ce31b844307020de423b40dd8cf60b5c16f8fbf0ff6085c27284f1003a223c34085a1088619b433f8213132a2d5c65683d317be103c22e82330452183c2e083610c6e0a5c41e849708ee131c06e82a10b9a1a9c7d045cd8b9a376a06ecd1901ba1a9c2e6c5cd1bf103766d98e271c5a390471e8e3f0b0a037268cce210d4e39a25abc6370ec2054c24b81271a3211da4cac2df1f7e085c2728bdf0d0219ec33686750cfe3fb41ea83e2911f1a645ef4861928a2f5c8248bae803b085c27784e505ae0b7c3fd86371f7e110c3408d7705b619d400e90131ece11dc4308cad0656265430783b3111e2f7a4cacc050cea3d9c221866d19ca2f7a430c4f109de139431b84430cf619b425e815310c2035453285270aca265421987931b19007600e821709ca3efc24c82df17bd211e7d78a188ed7405451e44358b322e3200ec2170d020b7c23e84e509ba1fec7df85a1088635dc33d867f093200744238b57086a149c7d1888e886b1dac499890b086a2502859cb21207a27f23b5cf1509f21dac3d7863b0c4e411c5b24f15946e40f45d04b5785ae0b7c7df821709ca1374523894716ae2c1c8da80fd17612d5e381869509f22f62423c847171d00763fd867b003a14a45ab8860908f139426e88470a4e44b431d87b50d2a13e45bf484790c2286478a88469f5f2dfc488904916e52d5e30787fb0b42110c3408d770cf619b433a867f07ea06dc1ea81cb1136482450c88479f5e2e3a41ecce523f5171e340867f03fa0fd210bc7fb0c6e110c3408d770cda19fc23090b316ae017c1959243042e125441c8ce5248a171a10bd243107a110c34084610ff62d5c195805f216618dc6bb867f108e085c1be82af1136072c71b484788861a042308b570656017c6bb866d0cfe211c6728def248b072c44d48478d02211a921c7fb05be3efc92145658cf619b42b282aea487110c859849909262f7e2cf859717bd20f616b8681107a0b6c8ed524181fa24ca91fcd7322f148f64778ae320922c1a91dc597243a2912579c59715e51fee16d87fb0b2e2d0a3fdc2d705be3efc2cb87faa473165c4a252378b2e2912525cc11149648d623f815f8832057a918c26b1d9548be2cb88d688e70eb43aa84e50a121094239521d91d603f456f47fb948a25145828aad175e03f413c82e30ff5453e3918308a213165c5f04ec98d023b2285fc62f08ed11ce2218472a0eb181423b5015974e41d449d501380a235f25efc937148a2f345ef904917452b2e0988aca95b7278c56d8af111d2412457d4ffb8c2e16f43d691950c7a18a44e68485138903ae07581589fab0414086802a874b18cc1d24f0d8c463f521d6c3ad1e1908362ce820c810b14cc042411b8a66046a610c4a124390eae3448c2082ff44340bf41df89920eaa061c07503bd00be061802e989712347fd488387f6220a011c2b11895005e01180169c8b39142c14fe985b63642440c59911011f0e30e87c29943196c6504e1586564422709c61b1fd1005e007801690c3197c43046d789a61b5a63dc52918f5382e141914e8747073c0e981a5074537ae02690be8977062c072816b097536ee3018dea9ac7382c6b1836d1b75382e70a8e0b06e60dbc7094e0ba0260dd47054e159c2a4052916c4d30b5610941ec522b870a14f2803ce010652401a4b9c341090225ca0b8c65f099e05c2914cc8f0119057e135815e991f16bc64752278a6615f2911c1e518ee14ac26252218e3e1c6a90fc2dd236d487608683e4a43731f416551978b42465a90cc527234215aa8ecc1e10369309e34484d505ba309c8ec478f826e1e3a629cc530c79485e26a8512a20f03c4883447186b218cc21d8470a42b127460c46f189061bc2909c5af104548462d185509b3b18846ce502b892611e270ace152055483e29c87fd23f948365e48137128d482e5f385b517d1482626685ab075a0f82902c63308ed480e59080fd11fd41462cf88f6829313c40a4422381024144111428b851603528fec27b052543660e190d9107d47ee18882aaa3d709ac8a442558b4209527f1c51723d526a630d89a8879b3f8c8fe91fb134a0f344c7857913710f3623e83cd19ef1a1c67b43cd84e20f344ae42a985ea0a041545201882e0f5a1e6c5330386083c0e78cc6841f070c2cf861b079904ae86b812b1136083a8fed1fd23f547fe0e18f88a3fb09ac64289808da71b4c2aa51fb89ea46ba7f1c47f13493e2630e85b70bee194c35c8f889f63169c0e287730dfa3e2687185389efb2c7c7b3c2b50932328a755cfe31f1207b47d84e73a17a0ae214ccf671efa0a647554a0b84f6282a586c6591ce5223e3108ed11619095e344888e832f05d40248172822b065c08a82569eb315442f3853681d303a47ac51f989d6142c1fe8478a3ef16942cd8be0a0af415c6564a939526430a7ffc0e502a93c0e0248ffe9deb012404d4dcb88fa46521d2c497074914ee0e1853b0529371e6e38ef51b9607bc7814ef583e607b46e44dc79dee371c0f88ef4a3e7210420548498b3221228f8c61d208547be7db8f8f03de38828f5c3410609479e2f39054a3c719cc1f1508d85be05ca77dc1c31df60a3a29dc7fd0a75)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a0433a867f0a263dec207860f0d823342400cb9901fa28b211cc01d05be19d47b380d3001613d411c84dd100220f45cc8bc90efa28b46418e7c907b197409b882d236a291c51084830d7e168450686d7143120b637d86b90eb21edc25a85e3087218f45d848018cba251c46287ef04f642d436b87fb8b4224423f7c91d0906242a3d8c1fb1079034e33a8f6701a51c5646f8c11047a23a2360c67b0cda11b41bc832f0ac1034e16b885102fa002c23e801d05ae1a0433a8bf50a26034c4f38b030c3a10441358e8681a70b6c16b800b0d8208e4069847d0d0219d428984eb0e2a049c06b80be8e2b08e426e84eb001611f434086750c6e007416f82d70cf619b43d88c190e2a1f343fd835f0a4e20b43f747fb801611f416f847719a2111c3f7cdcd1ef51f36013801502211c5630b847d0a26109438a47b193d22c1457e87698b32379a069c47d01a51d862cf8afc8e2b2bbc5718b05188e2b52362c089052908e611c800a8d83002c23e8a148d5304a40968045022115965328d7082fb05f4005847d1831148e2b9824f963608f62cf91fe82fb002c0be823988fa1a0433a850c845f04dc07e923e83270de422e417d89ba002c00e82df05ae0b6c33a817d03263d9c47f8ac116522c845a2813709062c3c2128b170b4225620c9c01d05ae137416f82db032504fe09b8439027d064e53088ff158227f45948b21240610e409b84b51d1a1d720bec00b08fa1a0433a8512827f1c547b24101949213dc4ec40e39efa27ec59391ad042d034e31b805d00be11dc17f86110559002e24986810cea002c289408993d223bc07e8ae280ab275c46d80fd151900de59489fd1642480c10b400b89260b5c00e82df005e43f40058ed2805f124c50a400b89261a0433a850d092600bc0058e610926002c16f8675006e04b2005c02f0926002c724823d04723c040f98f268017124c017800b01e200bc24982df0cea049c72480378ede1b5c617400b803a00dc38c90930016015408e8db1045e08f46f881931bc90156711822f047a3a240c98e84801700dc071805500de002c08e8e8080170b7c6d880d3047a385c6f2800b1c1d00be249801d05ae084c0178f32806f39b408e8dc0805f2fd426e84931d4e1c643629093221e1ab436086a9006e04746eb824f005e0eec7a283c306ce3d5c8368f50806f3a9c0be80e3196e01f40988c811d0204fc08080371e8a10e404483cb0786416a22cc43b1e1a156490243e7877e0f9c03f42179aba34ca00ec01d092619d4340801d09ca143200ec681088639bc00e415381e2141a00ec2db05ae0b7c00e821702a618cc31b8523146e24cc57b8ba108b219748b345238ff629ac291865d247a27a2291c52311fe27f44008b208a471ec437c848122f5054e10b82d705be0074221868102a6130426e8ec90ff629ac2218565146e27a4510865d0a4515962b2893315ee1fbc5d04565a47a19742b285bd0ed21eb440084f90dbe0e945d585c78c4e18f22b2c8ef123a1974201c4812329054e16f82d708061d8410b815313d22bdc41c923c82a71f3416b82df08061d8409882db003a19740a988ff13fa159423e848d2165159647f86170be61a345f791791641054e00e87cd0c2e0b5c16f865d0b7a1da4201876109ba054c51b84f908fa12045f78a2082a71f3400e815308fa19748ca41538cba007416b82df0f9a170c0db86170f7a45b409880b905c21d4c0fd840309e2054c3b0844308ee2fbc42389330b8e24742408565225d211e30b85f30d1a058c05b807d107b098412047cd85be0b5c201876109ba04c410b801d128e2f645238b070c3a19743e685f308fa1a345f79179176120e62468bee8807110c23a849708051fee4a38a47160e2ec43f7c65d07a51db630b8cdb13d1100e34082d710721db4221847b05b6100c8ed85648807110c16f82d708f61a042308fdd0eda0cac02f8d7702a6226c05880950fde110c23d868108c2100c21947ef8d0219fc1f1476d888611d424b82d7088630dc23a8131042e1db4523801d1ff51db616d82d7042e007430e8c3708fa1ef42a8916d0f5e19045578b0710b62d123afc2e31ec9171e17188da842f085c1d6c62f088613942488474842f0b5c16f8217003a0b6c1d689e905b60b5c16f801d042e0eb434082d315c619d434083ad11de110c3af8f670b8d1d7e07e915b0bd62b5457b829102c21c0c709816702621a541e487ef0981171e07e915b0c3a17dc2f991670d721a4413c8295200a29fc0b081b7068204c42e38fc2875b19d434083ac88272c4419d8b0a875b0b4c1d6865d0826288430d91ea882727b44f989ef0c3616dc329841313d630443f389f51fc627da209cfdb0ed2104c23f84fc875b0b4c1d644c791e211fc47a43ad8c3a19747b390bd075a170c3de870711fe439446d857308e73cbc4a043ad84f6187432e91670bee42d435e920322f60c2210bc675217a0b6c16b82df003a126410b42338c1e47ea10bc2170d0219d41d6857308e6131c4fe8a3704662ba450345cd84f6070c44044c78c3a30dc26385cd179e2f845b1826b1619173661b91fe898f47fc59d43ad8d02085c3b683ad0c5e110c1af847687a703f43af42178cea304410b83d3186e131c8ff8afc898f09ac30e914887a728f4119c61904d645244f4421793fa30447b38a61186e2cec50481c30b86) (ReplayFast.packedGroup 6 0x4dc85a87bb0972161c5eb43c5a36a1ae43db904685cf002c16f893301a602dc07d91b50d721edc82381658d02213406980b701f646d4381868d02ca00741e290c305cd0f1605b80d302ca0b7c80b80fb04f6197485a91b50d721edc480859f122a11cc2e3891685cf405c5cc42e5892e04a43548025088e039c1d28a6682cb0b9400580d301f602dc00e91b50d721edc0b282e7026e2d5423985c717690b9e06980b701f646d435c87b705ca002c16f890308e6171c496416580160b7c173816512650b9e06980b701f609ec00e877d09fd059606980b701f646d437d827b0e061a343ac865d00161a0485a816500fa2d7c71982e7078a1e945d042e781a602dc07d91b50df609ec3ac800b05be1a047198faf0d021d9c1ca913d09fd0b960058bcf0b3e034c07d80b7198103ee06982d7001603ec00e8ae50cb602dc57981f78c2e3c2207dc1f705ae0b0405b80d301f612041728add0c4e09ac75642e585ae0b0405b80d305be002c0fb80fb13f218e423991e515b507de16082d701a602dc16d9017156503ee07d830b1e9a1c8c2f28d6481f73a4c32087b50d2a07da069c2d713d2002c00e8639016e185c33f865d01a6288c1608a1b01f61d343d587bd1a6628042cf8a2f0fda0b9207dc681003a002c05b80fb01a60b045118a1b087204dc30b87590f4a12d41ca84dd05ce1eb43638cdb02ca01f41e2876714250b9e1f382e71c050f9e31c8a010c810b9e1ac82e58b8e28c2160c6811099034e00e8a2d05b602dc07d865d0c2e430c54986d90d2e1a343a887710e4e0b044fe830906160b8c0698a2114f2275a160c4811a6503ee16f88c4816f0b0c00582c1016e32cc51b40b78586002c16082df016e3c5445e40b78582007451682db058227f405b82c10586288416f8213118a203c07d81370c82205c3d687b50f6e0b9417386c70eb61a5435e81630f4a13f418580c507cd0b0e3408152858303c4340850705820b7c16d9202858302dc0788617003a1a04160902d058603f435a86c1041e04dc6f38b928e43167c54246c1803a03c405b82c10d0240b416180fd0d6a1b042cf8b928d83002c16f86c103861daa360c5470d721edc36085e30c791b062a386fb0eb204dc74e84b90b0e218235ac67f058202dc32e801d0d0203c481686b50b8606dc35f82c30c2e336c3d680fd041e04dc2e38b948d6b02dc35a81b71b2a151a35ac67f05821ad435fc5751bdd1ad616180fd01e20b04340902d0b2e363c39287af0c7a189c5d4469f9f023f240f68f9e858703c400582df0d020b0c23e83f11266120448e42c385861902239c67f0fd90b0e16f80b7003a24a413d80f10f5a1bf42a382df00161a04283891d0d6a4392160c0b704f603c4005801d05be1a0428382c108e60b0c07e890b125210e434f893b0d6b10e478981b71ef6149c43087d512811a7e34f91028ba3149c7bd42c38d0203c428382df123a007434080f10a0e2e6416080b7026e09ec3208f130f5a1edc0db86c70e221af40b182c3061601f43d8447380160b7c920800b0d0203c42838ba0858318e4005868101e2141c36f427f90360c22107c65d2292170c2fb875304c206dc34b81fb048201f40b141f78ba213f20bec597232904fe2cb88ea816f0b5c16f868105b600bc05b80838106363a05bc68105b60b5c16f802f003a002c078847d07e204fc56b865b02fa09ac05b417d85ae0b7c078868108fa0fc4005813f13ba165c90e413f8902239c07e89e081a713742e884fa80ab14742aa402f81e223744ec80fd0a0e2aca005c01d05be0b5c005817d01a600bc02a820f0cea1a0423e8bf501e22094535827f05c604fc3f78513084a24442d086f8827f03c4412813f05c607dc3d68cf2827f0b8c23e86810cea23145168a21027e1374286427f81e220945238bb101fa251a107c02f02fa0154171827f01a6007416f820f148e0a4437d916d241a3d92107c02f02fa015400e82df041e18a4171863d0f5a1c447b288c5026e28b2107c27f011335241484055805e0b5c0698055160e18a46d189e880ab0b5c16f80f1104a0222017c02f05ae0b6c16f801d0016296c33a868108fa0152069c02f001611f400e82df05ae0b6c340867501a6296c02ac055041e143202ac0f1104a0152107c4dd13ae09ec46d8a97026e46d437d875922da12d41608439183245ea069c17d003a0b7c06982e3041e2314516813704731c847b2420f85c63624107826b0e520c1c87287250ae61b3c239420f85c6453c0fbc27f0dfa1c441488f6501e204dc412880081a736240be800b003a0b5c33a8bf513d218740698c110ae62b3c58081dd04d607dc2cb8b0483ef17dc5ff86b506ea07da069cafd0c3a070c84a90ad0ec21542017c00b08fa306433a8f6701a61974005847d05be1a0433f802f123a251c46287ef041e24ec11c850908f241f40c9423985be2314069865d047224442d085c3036e1b0211cc6750dad00be069801d0472200409b86751ece0b5c16f802f21fa1974005847d105a291c510848308a2113c506884709ba12d435f875d0b42167c3d78a19147a1a641d448478d0219d4284847906f23bb2416c239001611f433a8f6714d6034c32e817d0d0203f4135882d0a1210445ff883d8b2e2eba416c23901fa19d47b380d3003a200409b84dd105a151c0db81c3174e1b06275800b08fa)) (q (ReplayFast.packedGroup 6 0x3f468882951ece070c5258fc281c7034c32d802f05be19d416b80eb01f63d9c07180f71192304417340f78cb603dc127871481ef241c608823d1269038e33a8f67005e0b7c34082d701d60b4c07180f70e46236c135830705c623ba07bc0d308720d8433a90bd1ece196c16f82d701d603ec30e85bd0afe04fc37e861d04f6151c0db8f7b0a2a1e8c917862b0b2e24f2071c91711c6093c46640d3805e007416f867505ae03ac06988e512463d9c12788ce81a71a0416b80eb05a600bc00e80d315ae2e5433a8f67049e2a02069c02f003a19d416b80fb01fa3d9c9188a4f04d63b5a01bc01d00160b7c33a868105ae03ac169802f01f600dc5da8ae5123e2e4473e86fb0e0e3cbc7b38a8e806f1a041698af70cb619d401b8913125a10e40698f6711a246d437d87071e5d034e3ec87d704f6187407f80f71ece234431582e31e5e1c2436786fd0e221e8c3929095207e148428f851d0a921bbc1018306806f19d409b822f17363d9c541885b0e261b3c797402f81f603ac05b800b003a0b7c16b82db0d0219d433f802f156e2c8c47a8b31165a04dc1698b1901fa00dc5958c111cfa03f421c86fb0e061d6434686910f4a1f2422b839500fa0f8420940378a2e070c2cf920e805f00bc00e82db165100be16d80b7005e00dc1608b1e806f00bc16d868105a62c82017c4390cb6002c16d82df01f603ac16b8675005e11fc01b80e3045e131c60880d281c72aec5588f671822292455c82790c56057a01bc0b705b62d12017c2db05be007410982d7016e11343408675005e3d9c0719076805f00bc2268036805f237401781011a4634ca07dc2db01f627f20afc59f0fd103ee34082d701d603ec169800b003a0b6c19286751ece057c32d865d13bd057e13584590e8a1c441e0815f1446273409b875e82bf09ac18587250d9e11cc608823902be11fc5104473939e3cbc51c4239940604dc11c445984d627844ee830b0e463f6c2cf89e3182248d44ed43c18c32167c66d432585ae0b7c45b80eb118203ec33a826b1ece22d4161c2e30e8e3cba127c2e31a063cba11cc9db13d608e44e242178c32283a107c48b0e6903ee05b8a4681d702dc0758a4705b602dc07580fb16890596246873481f70b0407d4041887234cc63187a508ae11fc26f8587078214d4020832481f7059400580b7003a03ac07d82d70cfe083c57a8aed15c2364c21c865b0c3a1bf43a785bd052a34cc22b847f0a6a2b343f68afa841f46d4381868d02c204dc5e44165816e03ac07d80fd05862ec2075c68105b603ec0b2845908e619d4075847d042e093c0788cef01fa18cc2618573026e187410784b98b3e2e9a10bc63308fa130c2b9865b042e093e8da87030d1a430a10bc0f101fa33bc12740eb88e6116407d81650cb6007416f82d705b61a0433d866d0cea12e407580f101fa33bc29190bc81d704dc10b8b210932328c85e85730c6610ec67780eb217d12e60b280fb08e604dc22c84b91ae6058225cc68101e233bc22c80fb01fa059423981370c3a19d425c85731ece083c11c8720897319d485e447388b2059400582d705b619d433f84730a0e1aa432d90bd0ae612e2354c65b217a1f9c2b9815f047a2b22283c65b1a82141a239c45902ca196c31982d705b619d423e84c30ae611cc283c23d157112e611e8af088e719d4319847d098615cc22c816505ae196c30e826b0ec2306a22cc1650cb618cc00582d705b619d422c89e113b211cc23e84c30ae6278c25ac26b0c32167c60d447393b21f9c0af89da88b3059407d81370cea1f9c16d845913d608e47b389c488b3059407d800b003a0b7c16b82db0cea116423984b513e911ce16d82d705be007400580fb02ca116433a8473145e12d62b990bc88e70b6c16b82df003a002c07d867502ca04dc22c815f0c6611f4261857304723d9c4e744598d02116423986190b3e47aa239c9f308fe0b4c4f7445993fa14cc09b86750c661a0433d866d08e610ec2458cef217e45dc0d780eb88b23e442b180eb1db63b7c0f7811d1b8911ce30c865b02be286c21c833f1b2d0f9e2cf855084730b8c11c4165803a0b5c16d867502ca2ad44f8865d217a15cc11e8b2482cb19d407d800b003a0b5c34081650fce3d9c85e857307ce2b945478bb305c612d21f3c3e715ce2a441358ed71d96054c5c943e78c3a167c8f58ae91589059633a89df0cba3d9c85e89cb0ae60b8c1f38a2481f70b6c00e82df01f623cc45d80b7124e0b5c47286751ece42f4467857305c612d449040fb816e002c16f867502ca03ec7b3893081f719d416b82df016e059425c865b01f61f9c47684731272167c0e185c281f719d416d82df016e03ec0b284b90c3a141c484826b161a250a283c6751ece059225ccf671185059633a82db05ae0b7c00580b701f6059447388bd11a224c417190bd0ae624ac25ac26b222d059633a82db05ae0b7c05b80fb0cb6059446188b7116a42f41718573117e0f9e135859f1d9d059616f80b702ca236416f80b70cea0b6c16b80fb11da0b8c30e865b04d6410c1e2c5971285059633a82db05be02dc07d87e7217a15cc0b242e7847a234a0b2c61d05be0594482826b161a24da0b2c65b047903ee32d88b911fa42f42b980d3a0a247fc47b40b782ca034c07d827b0cba02dc005801d236a1bec3ac916d05ce0f1427f85e30efa) (q (ReplayFast.packedGroup 6 0x16b4103434b85c6315c81f427584ea18dc1a58275056a2294225836911290fb631383ec893f16d4522436990a609ac2e387b70d7a3e8c13a805d060e0b841b482ae88973e8c13a8635089615d46ac444b9112214c135834b04ea112c15a8853093e202c0e183070e46145e3b986fd21c620fa24fc59f1bce2042225c2751f4601741708f2906d318441b4427584ea3e8a1f6c5970b6a314a044c27901110f1616f80970b5e092a02fc2df0b5a18fa028c05100be125c6be8e0284eb0f14057800d003635d413a86851822074c02e805b1b8d0f762d28972878b0ae41a5436980be0d4624b8d26869f13447194349894e0d221a5cfa3092e0d2602d812c8643165c7dd42a38a2e14da12cc43d06a109366988bfe8453384c14885eb0be22fc20a0c579093e130c3388673181904663f087950ba9044e26c83f082031804301849f2141037e310866122d63b52060c48112a102a6022806a814f1a24286403b834631dc01d827f20cd00ee0d18c770076157c833403b8346011c1ee81e300d602b40c8805b007611f426f403b8076029c08e811f1ff9029e01d83dd185e029c73281231cb5029e080803b0152029c02383dd00d631dc02d80ad0346078c1e2855b052e03040c8806d1cf63d4c65880df07da45c40c182591e71040601d804707ba01ac06b8f4e8077011c1ee806b01ae00ec08081231eb9040602383dd00d630bc06b803b1cbe32d402383dd00d631dc02d80ad0346078c1e281910182035c14b855b014e02a401d810100da39fc7af80df07ee45c412c85648203018408e811f200d00ee1ee8c770346153c1a38c2f020200ec2e78e4a8077068c1ee804703c601ac0608c770a9e029c05483e9078a156c31a8297032201b401d8f45023e32bc73c80df22e2060c0c28f3720e63d1a01dc71b00761ccc29986ad0282084c3754101808e074c2998e3f00763c7a054c3dd068e3a8402383dd00d631dc0d180a90a9e035c61781d30a6604047628e2b1d7a00ee1e4803b06c60c8c38d872d0689040602383dd00d6040409180d70b9e3ad2080c04707ba01ac06b8ec70b9e3b0a054cebf02463aca053c3dd068e029c2c3804700d631dc02d81a303c60f142ad8ddf045a08a48f48c2f0322112c05682810825029e6ef80a7008e0f740358c770346078c2a7829701ae040412680a91ebe3d8c08f8e8301be3d2c08992210d9902a605480a7052e0464366871f069e0d241b49020849b016c02383dd00d631dc05681a303c60f1412691e90ab60d1c0c8825904a6097c78e4101849a47a4080825f04a6011c1ee806b18ee016c05681a303c60f142ad834703223abc12cc2a3082504061ee83471d6209348f482130152094412c8ec7008e0f740358c77015a068c0f183c50ab618d42a780d7185e06447628e2b1d720da489282a3025204042a483211d820d2c3c08ebc84b3048c75b424d87ba0d1c126825904a63c42126cf2b049a3c622c3c5871fc209647dc4587849a094c7e0456583063cf22a4c07b0c260cc40804523911a0604451450785ae0b2a26fc63708ee35c43048611082501661918058882713844c343dd98ee0f74209405980b20fdc8a644c79ae23bba239cfd507c90f760d181e5008e0f72225ce71048d10ce32f8613089610ca22cc3a5088a3c82219c4490055104e0d1906687bb068c888434b8d5e452c1a58ea2879716bc83c43c5834631ac0e943c19b9a0fd219cc04b03a50c9632e8b0685cf187407e8502858315e455442bd889603ba13fcc130ac600a40f2424f80f2420211cc8030c7508be16a82ca8407159483e415f890612044c4413f80b601a405f410180b6011482c40ff979e03ee0df912881ef110c23a40eb85fa461450840e38992139c23240d381b210ca062c67d0ce2144a05bc18b080a43440139260810f025c2d78fac808301045c185a9136d01062d385a5133500de0e18a0a805f16843de401d8e1a183488d400b85be1a0405b8037005e002c426891a801700dc16b82df016e00bc476865d01f6010400591ff1271002e020803705ae0b7c05b802f11da197407d87cf006e00bc05b82df010e243c020801d124e10e407d82d711da09ec005893101d624fc30e8f7b1286183441b905d07ba242426e82bd11b1021e07d861d006e02dc16f802f05ae23b432e80410f7a1944075893f0d0219fc4a185b505de0ce46804041806e00bc05b82df078900be00580b7003a00dc07d82d7005e2bd43408041109a2e7a020c22f177100be05b801d006e00bc07d82d7010e01046ca80c4808300bc6ca80fb005e0b5c0208137016e00dc04380fd089a002c16f801d01d63444148829514b209dc0db81c315b6034c3ab86bd0d2e0c24185816705c2098403e824118fa0ab2069c4390c3a19fc699847d08fe2b341fa840f1ae241f4581909b06f2137482e879315a5010607d808701fa113405b82df003a00dc30e82d722f21b6436a8697215a1d443ac916d018a196c2fb923d23fa01043dd40c59cfa2bb2043c2c1016e2ec401bc02f01f60b5c340867504260b4c01b80d301c6021c571867505b60b5c07d802f0d020b4c01b80d301c6084c0438f67026e45ec13f4087845e03f421c865b0c3a03dc38186b90dfa1a3434885f70e46059c8bc8d3308ae0c2c062847d08fe00ec1e58ca3010e1a9c35791390e3239ac08e8dbc81ef) (ReplayFast.packedGroup 6 0x26ee0db887e918315d446049b589261d5427291d50a15267e7ee8f2c8e7b16b4005873c9333165c8cd41718b5a002c310817084eb16b43108274809f019c02749978d0219fc77e416189f22b2c0b0428782160b5c5d682870e5110fe8af90ff087d0f461cd83d0932b0b5c14349918cb24472143c287041242648c98ffe931716ac71b8fec930f20944c2d133148925d607881f692cb16644b24973842e2a9a4b2c6591a79256632c85991a85254632c88ff8b2e350a34dc69b228a23fa4a5d145136922fe45f8ba292872e8c49fc1c3212924e630b81358b2e04d249ac6170aa124c60db80f10eed1a6e31490950d3607b43ba48c98aea232213ac68b04e90da6345836892570e042c1417d8cb205f2087c6591a85041e08781070e29249e0e181bf1295248e4d7887713310d2e84b834a92432edc5de830516ed16762ce859b12c5247e04580be9237082467f4151803e0542101c5270405245e30e911e8f9f18cc3e742758cc209d2182c48106091a5e26d869688430b6c21047cb8bbe1f2a0d0c575034120662ba881892271a2490b42a38b3e0a8a080c5790201242e2948d34808719b43358043008a05e2484c61d19b51e3e32e878e920f196467049058c323d621dbc4ad076d16362cb858c9093196442447cb8cc6479a220c4410f95152e30e854a8b8719742e1415f82be2592481c62f1c290d2e1a58af89203167c2cb8aa28ccb14dc332858a91ff0b8c4ba48fd882a41020afc98502be12144cf47d9802a1f6247bcc37232923d66a18a9891d7197432c888d189a23ac0408ad08e7b1a2c39e48f389aa332c0728f8691e319c433a824291df2364319835924321442474c18d0605239e11a8c3291cb129c471c6890a25237e34486d691bb273424089c891b345840d048d3a2262f5a466ca99150a273c82488d291933194460c1e3103122fe2d28b6e917b196444983a1191613dc4a2415185ae009c00886d902a202fa45dc4391a6d22e632c83a109022f5a45bcbab09022f4a452ca9b09022a1a451c8cb0b36235a44dcaa109022a3244ac89512d216644b548958b3a169c551471385aa1c4a449c659155920663198818856703f4159480190022fba447c88f1306166c4c5488f8b3a16a45a4430d861a114e2f48452911b197432c897491130b7c6ce481b9036354206ec5a101b92206025804d02f11386015871509c120ae223882a90c3168c2d08996857b040c15e485b89aa1a2485348538b5a216237bc7551fba1bda423c5970b4626ea420c5970b422e1a41bc65917c90e7e18c850d073e144a419ce330912132c23a818d019920be24b90ee905b471c2408990905718dc6aa48278dde1bfa40fc60f0c02488c15542038a52080a40dc03b071d205e7ca8afc901f0a04407481189921a0a407d21b05590746014801503a1202e16e8ee88293110c0a44803825204b40228f98900310f426590568ff324ec4dc808117091ac614082f50d622272238c48908e11fa624483e488bf188c309866b08bd1f8e8fb8b8485f70bec05f47d9812a3eb23ebc00b049110fe26b83b509ae10fc39483f08fa3090c19c82468f9f1834236856a8def139437b42238b52088a3e4c5a322b91eee15884a70e410af60a682bc8f63353c7ef47958cb22f823c9c35918951e06222852c8e271c243894771887228ac8da40f789ca03da3b0c4d30a251d7e16f8757812e136c0ba475396c6479450642198d1208623a6c689063d1c86684872107550a9e26d82a68e8f186467a474581e22bfa1dfc0f11dc90ef63a28747077e0ef472c47479fe60f2472e47459cbe400c1e18ff48e77433c7c3453785be14da127c26718a5044e085849d0225027e068809e8007000c12744df8006137a219c0030865104e001841288e7000c23944598006116206fc00301bd1cb60018dea8e53000c7ea40eb800603aa095c00302551c860018c268e3f000c8f940e9800603a2234c00308d114b6001852c8ad3000c2b4471d8006290a38ac003108102ae00180aa8e27000c8d5470d80063a5a384c0030e75031e00180c68ddf000c44d441f8006107a36ec00323091b6600191908d67000c359439f80060e7a05fc003017d1b56001904a8057000c01546cf80064112366c1d70efd1b062a890ad0d6b3444354c0f118551a5e90980848b8f3dd441d4307860e07ec13087da87bb0a848ca430d9926178c89f430586820f742f085e3061a0c122c3c4810f85159629a8f12854f0b7c04b858b02ee0e54153455b88a242d229bc5af012e0922257c137010238ba1a4d027203612bc77642ed931e333450642a18cb22da213ac2d91abd04462c084c4815f2d441768b60813b077467d405b854206aa028c0d92275000e13a8c850005006e7fe8f9f0aa6402a00cc61120e9003634482dd063d000e7d1805104ea000c1588348800714dc41980190fa2000c41388330ff215940e18dae800709d426a82dd0d12000c057800d0036188434185ad0b5609cc3f1809d105e082c1328ccb07da1b7441585750429006629b805b0ab620cc13a82db02ba1a240018019001a1fe436b8565103e04442d0862309a2379c34185ad104d156e2ad834880bb16848ca405b80ba016c05782730e3a371a2b2c4a71125156e15882748a9318a46284537894e224c07888a519e61eb437e8d111021112e16c8e4686d3)))) (q (q (ReplayFast.packedGroup 6 0x22561a9847a911f0cec19f8b8290ef0cf419f8b70836b40dc0da48278b42167c5c148218d0a0e0a408c65f102120762da8bdc86fb11d41be847a8fe3468c31e4241a3920902022c04520dd035606a84768fd313441cf43178cd6197c334831700091e0e2c1822a8d531aa453147818c6611a42b8477781b20ffc217474583de3eca1bacbc50f0200aa1b8c37106ea0dcc1b78e1a86eb38441ba901e8e7b0ed433e83f48d57080c7bd4371a04a40cc1b88e1e836b2d2c20b8b5c800706d400185708d53105c534431787c60e620bfc17f062d1a6e8d091610a1507e637281f881ef18dc24980f68b3b123c37b44fd8cbe133c6ce44f98e2a209a1f5cc4108d21c72134c627116d09468e485368437168453d41718b4634f201cc171155a05c432c859704360c2401c825104d215d4477434b884a14f2184d195151a120c53742f389ca1d54221899e84d3165c32c825ba34634f2128c171043619644808973232a275c546845103ed086e90a8038830f096c0fb4163a2be1ddc88d8105021a1c5201cc18702c600e40b886590c7205f43a58699114a189c667418782c605c432c81870d3623742cc91fe830f058c01c81710cb2185c32087ad0b7a166444a89cf119a2a14354884482c7059401cc34b0cb205c401c817d0e7a166c0b886170b6e1a7431c874b1a7a189c45281a10b6617548cb826b14bd00e60b890b90cb200e42ce919508fa1d1430b85f30d1a07dc4e388b521d6252201cc171069600e40b1816788fa2bfa0b1c65901e2165c69e81f70c4e27344e884851192271203fc0f122e900e61098171217219648ca86410b36228c3d687b50f6e297453a8821103a271c36386950d7a13e4184830b09fa13741f5818704a209a4178821b240e1aac01c80f900fe058c098878314e604dc17940398c821eb43638ed90072059a39eca71090229d234dd0e715090d2e0b8834b0cb21a6c39e9195119a47fc46e473d82e219641a591950e7a19644eb8a6f087607dc07887e88e7b196430b834b0b6e194c24288f50fe229d234dc1710696196485c85ed913646521a5c5990b3629da0b8c951148a21fc0de8951148a09e4314817109fe03c42f6834b116203f439e45ed92a229140b886290bda18f43d687ab0dfa1c1c34d862904f213fc0788d6722de45646a145ed92fa1596314889e86970d2c4a88171148a18a431e87ad0dfa1eac383869b228a25f21a5c95102e20d2c52286290c7a09e427f80f10f5a1bf484a81b7011a1ed434a8565228a16544d788b1209226843bb87b1111e1214491456592a205c452286290c7a09e427f80f10f5a1bf40468d43228a26bc45889d3209220e44d0434b8c52159431e87ad0dfa05c44a88a4504f213fc078834b0bda21dc49b84f7104a2e8a43bc2790c5213fc078863d0f5a1bf45f588b109ee1cf641289a08bdb17b413c862909fe03c431e87ad0dfa1ebc6b3894b0c2e2fac04289ab03762d021a5c95102e2159452285ed04f218a427f80f10c7a1eb437e834b011a1cf449b84f71ba62e8a39ecbeb135e22c48248dd3134117b6314863d0f5a1bf43d587070d350d2e4a88171148a15940dd834b011a17b21a5c1bb10fe18a431e87b70d7a1eb438886fd069622346a1456592a2159459b46b58c7a1eb43d78773120915964a8817112fa2fac522443f80f2107603a8cec82e310740b889510c52291413c8565087e13fc8e28944887f09e4314843f08fa13fc4988db68acb2544522827902e21074314863d09fe1eb437e85650d6a03f44a146b5926e18a431e87ad0dfa24fc52245658c52291413c8f1709fd10764a88171083a18a431e87ad0dfa291439e85a10c5218f43d686fd0ac9107620e86290c7a1eb437e8951130d107635a895102e218a431e87ad0dfa291420e85a10e791076314863d0f5a1bf44a88a45083a344235ac1710c5218f43d686fd0d6a159239ec90d09ee2dba35ac6b50b5a18a431e87ad0dfa25445228d1101e221fc0db87b50d2a18e43d8873d1a86196c1508f7f16ee121443b47b189420fd430683e48d6b05c44a88d8d0bdb18a431e87ad0dfa291468880f1078e159645e8d42883b03c41e3c48d15fd0c362f6845682e32544314863d0f5a1bf40b886b5148905c64a88b8d0b4205c46a1916f083a30da13ac33b054105c64a889dd0c5218f43d686fd130a1edc35e871105be18e485c83c70b5a05c45bd8b6f0902291443f89df036e198c83d89db15a209d45bb41718b420c341e386391a8605c47bf430da17218a44f584810c5218f43d6874f12a218e452290fb061a0cec150849705721ec21e3d0b912a22774314863d0f5a1bf44c283c716de22fc522859516f612045c086290c7a1edc35e87ad0e220b7c13c887f0aca06dc526907b13c122fe4a883c716f642e45b784810c5218f43d686fd130a278a1e3d0b912a218a431e87ad0ee61ebc1e38bcd173a16941a08904878f27744a889e70c5218f43d686fd130a42e445f8a450b4a12042ca86290c7a1edc35e87b50d2a1eb438882df10fe06dc83d8af91ace248452683c709f9279e85c862913ce12044f5c3a11a79279e4a886290c7a1eb437e8985148a277e31489de93c729145bd8b8121f6328432e89e19242359c56849df9fbe30dc6b3916e93bb25445a149db890210e4748851507e90a9e69980f1054d276603c80750491) (ReplayFast.packedGroup 6 0x82c29589aa8d63023447b4107820e149c7bd86b0893b12744018f6c8d630034083850f8d621632233c50f08ce144a39dc28323b111ee1ba802b0c220d6c23d45ed882a2e222c7c43b091a18dc066458d991223da18fcb0900090b5600980250e3d044616a82f51cce47843008110820f18e400681070b021634338867f063d163640f84c48a2b16b47ce44a189aa23cc39d43d78926080a184c2b10e9909362498128840f0ac4096410785620032052c5ad0cc2041a006c0a52172003410d8207112617b2103c0a50072188426a82070b5a0932103cc89001a224c69e83090d52468a083c20722aa041a1cbc597072d071e0e3863c849b163442c41c7a2de1ebc49a410789b23dec0838f0e801b0f5c12682790c520294310800d0b5a128401c81c70c7a1eb42c6885b1ef61454293874b0c52185c2408f7f12fe1dd20e3c00d1ef6149c28a86290c761ecc32b87ad03ae12842d680a505be45bc0e380dd0b1e22f40fd902318a5071e314863b0f5a185c1268279001a3dec28a87a30a4e128421c81c716ee25445ba4775976e25445da474b81ba2e5c69e41c78c52071a2c6c6071ef5128600680a50c52185c31e87af094230dc2a885498b2e16845c643978b422b42006c397001a2fd46448d42872f0934314889f072e18e4126800d235e322444690fa872f029412686290c7a1eb437e80391a2203c44da8cca801b0934314889f014a023401c854908fa244c20886610c42216c00683ab0da23424644824d0c5218f43d58707135a3144130821905c21dd41cb8865133a0e6c4e045498c42029401c808d0cc2216c0068c89049a1fcc4e990fa801b023426a82dd029e414c0cb8c3517f600343e289128943133c0a781fd1ef50f5e85c80a4821f07745d540bb89062832052c0a50176043c546889304360f5c4eb840181fa07da1ebc8930436185c46b88b511960f5c45585511a7a06f487a43d78072188416d85ad133e233c1cd85d108022352087c0bb0436029431c8617021e2a0c5448a71082e196468088a5232a16cc0d0874a8437165c10d410f821e02ec1eb89cd1916100a1ebc0fd209207dc32c8a9c821f02ec01c863911ae232c46885970902105c32085491bea1ecc16d85ad04c21a741eb83210d7e235205dc0a50c2e18a431e87af017603741d08550817718a431e87ad0dfa093427b87fb049a18a431e87ad0dfa13dc01c80bb0d121ebc13c86210c2e333408788b105b616b44088b41124902ee31480a5017603744f540bb8c5218f43d686fd049a13dc3fd824d0c5218f43d686fd09ee244412686290c7a1eb437e84f70f6a1a543d78617228e02ec497424d948a165c3148c8b1a7906ce07e8a2b09ed02ee2409172814b093401c88910942485412680bb0d5211f4604858d152a00e4644890522ca0fd43d8860f0a5214ac0d980a50e5124164ba89968b1b27344e389d1148a16344e540bb8c52128423e8c090c7a1eb437e8905017618a431e87ad0dfa451464489d31a792416314847d181229145148cce81773dec30680ba8943093401c84a111230b6c2d68f7b0c1a14a429583dc82fb05f452243dd984225cc1ee44a1849a32244a789f3094230244e991948d5315d40cc45499912185c32087ad0a9227cc4b5891712c515264a4899114890f762508472849b09342d686391f390f5e1258243185e06ac71b8890849b48541ee824d04c2185c2a484850542241453186a907ad241624282a1120a350a2a4d215085a0f74126809f04c215244aa896714ea234453481bd082a0204727495588fa18a431e87ad0dfa45148e389548a93279c50389cd140a15221eed2151912253c24683dc8fe718a43f99144929b18f43d686fd199a17ac69e424da42a1234644824d07ba25344aac955090a0a846a1896092ab259c3148da31a8603c432d8bef134d253690a842d04ca06f46638f77129a12146a186a8929b331c4a68d4314d12536663841513d90f7621689f3129a0f7420c8d99232925364b38989132643ec20a8d98849b10b430b894f13ce28141268265129a12144aa4a05882a467c50249f3837a1f0a4a7c94f13e5281e2d08a12940716b412549ff941a105450c49f3991646524f8cc9f1a7927be6a18a8c93db350c53a49e7942612144ff49e38c2e16f432c8b8c93072d7c20a8b7e920b16842d18905130527865cb84830541277e2ef8c9488a7114c2de49dd98fa475a4edc211111d163e45e80dd0b1e2a242aa8ba891fb2c844d28b7311fa2d4a4e2c95112dd26ae2c0840a933f1a2440849878b2e427a25fc717097e055a219c7150865261603c8075015a341a4b9c079111d250e135897291cf168c4a14245a10e0912025c04b11cd163628e858c92ff10e43d148a5a32a229469e458d8b6a0e6c20b858c8d9b0e6c366497384ca25fa366c2ef0d9a1f824a8ccf321ba1f821d3c26b074d252e36a851292870994629408789b6021a404c5a3101124de063907e9263165c67e487798e20f82057c877015d1c2e30c870a8bbb0e6c2ee49239e06144a490cc89232922963138629114924162428992836724840d99143120a3ffa490d09911de3ffa482c20b11dd23d61a98e5091df0b2c0c49098919b168c2cf89b6866b180c30083349193197c6af48bf95ee2ccc1718aa0917b3a6c5d7488fa232090a43bc877111e2e92451cd43154d)) (q (ReplayFast.packedGroup 6 0x1e545d38d4300ba2a9c3dd8b6284b300345c291f70f2a24ec0c38795049f10045d3424d849a087456a81c30b8509362d28b7f15aa2dcc0e18428843b16946f3420b8f262f72103cd8d1a7906fe1a08a20825f003451e8a19025e28dc1828a210b4a06fc4f48c8b055216944f841bf8c2e197466d91951a7a1eb42428c9f07521e4c506412f825e291464586891432003451e85a5102a0b6c10b8d3d232a0d0464f847d14420ac43f4830882bf438418d41458f960512097c00d025e03ec3e581bb028b185c84587cb0a72178469e412f828a00340dd8a3d137206f40af81bf0f8611f409741bf947a18e45d382b11f0606fc2c38bce837f1eec2c1415f801a26e40a28a3d037a06ec0af8207037e2f3c3e184850f262d8a0dfc00d028a057c3fc89b9147a06f40df82b11c99081e00689b9147a06ec5ee8627129906fe6ee8f6c82bf24ec51e8ba7207a120c04f8b62828b051407d800d02be1f2c75287ad01b5057e07d87cb0376350c4b74145801a041e51e80e9954e15944dc40db8c7a2fac64f40c586820cf45a940c181fe06fc0e180c0817710ac03480da814b1a243dc404f83862912011c2df09f9003602785271ef6003423e804f0046149c21d873c801b013c64480230a4e003489b88f680bb120c19d82068047013c35480a508fa013c644800d0046017405d8c370c2e16f42a88d3d0f2e42b42f288fd09060bb205dc5270cc20a0416c808d226a339426a83f50ce2031428684d523f210bc23687652306450407440a5801a017464486b119120afc06e405d809e1aa400680231912082c23e805d0dee46c202ecc890c2e278469e85e50fde16f43cb88fd22ce02ea027c05d014a0b7c2d681070046003413980a5001a01740838f7b0c1a44c4140804f043a1c52052c10700ba4194052805d011a09342c6410780ba42e431c80a50046017428a8106821702445b341079912023461b91950c72057c37a825904d2093a052c00d0046017408380a505be32ac08585ad028902961598c371912029423e810700ba003426a859d05aa1374285902b0a1a41f4338819285ab185c69e85e30c4e44b453681d88567041c011805d1912029423e800d002e0b6426a86170b3a45bc8fc880f05f6460c07882b2814b041c02e8023001a029416a85ad05be09ce4c2814593ba3dec300860f0c1a013c38a8103028a09ca027c0910212013a16ac0a50b19042e26a82d51ef61c54084810a85ab0b64140814b020603b407740a58046017400b800d020e167405285ad091e0b6426a91f9101e0bec0458c5d04910afe24986f682170b6484681790296024438a41078c72042a074c10901d103768b79194809301244ed405d81ba185c02e810722ea3d04078916f056707dc2de87ad0751017606e843b00ba11f40118c890e7a26142958529055d017602e80dd056619043d6843b1c66122433e86810e7a278c295852907ba322202ec0dd05663d048b7805c85670374083c48d020d0abe21d848d08e5081e30b82070f5a18ec2ef91ca840f1d3c22940dd81ba081c45c82690a9234f2139c2ff055d081e00680dd08fa1bdc2a4827281bb081c06e9237108240f431385a121f2243213ad20313f909ce8b78d3d0c4e250452084011755082e8ca85df0bd6196464583a104160acc4a2424d84d220b41264259917a120c6a6424d917234f2103ce57040d082e31d87ad227e278c13a83a0840f44fc32c8c8b074240f44a2410b87ae26aa011c0230d52042a088c1e1055d042e006810b0b5a0ac4310863704660fd2085c00d0216008c15882dd0c42125c31b8207046601a41fa82730a49042e011810b03420d648d08e028217008c088800d04b20bd4085820b0b5a09b47bd852b057d082e0858261001a096417a820b05a9042e0118111001a096417a8c370216322412687ad22ea03c40fb83a8846718343038232821716b416d810b04850b56644824d0f2e1eb416a863c857f3fa477a9174849b30dc30b824c84b3008c00682590d7e19fc33891b684b3003415882a521920792126cc890b79082e011834f0223003404f802282173dec2958210814b45bc490409f85620b92011c6390a2a027c23e8023014a042c006812f2361042e48987770755029631c85150149041e21d82030e79029604f8107014a008c23e800d246609641019136820f029401184d10d12027c23e832d0a25029604f86390dbe00341268023813e11f400681070222082c05284d90046042c220908c8417027c23e800d025f0ac408580d1019e04ba088c6390a2a003404f847d020e008c105863902220966625858f1fba2002088c02305621984140905f02220964672420b85621272083c107013e11f435541078c72003404f82a908fa185c0838b4f1402057c4fc82b104f6080c15f82e123c20fd2083c00d013e11f434482b106121a04401851281a31364405409f8c72145404f8c890d62041c04f832d001a082c31a85270c423b743a584e509da128406882728e97135434486610502119c30942d58c4e1d2c896420b8c723224083800d193a160416a820b113a23da126c2b10089027e04f85271ef60932287c5d707810936006850f013d01161268493008a04b2154c2b10551027e31c8515013d1dd617a82b11c611d2e6618bd2813f3224083874b013e18e42c088eb23291d2e0068639113a) (q (ReplayFast.packedGroup 6 0x467479182c906e906263308f9b21a1034e136870d01a646740c48689243e0052049c6b105be16b4615875701ca024c38a83f4886b10d4358c07b0b151a4610480848173187432e85a1005e17dc8b680b8860f30ac07891b50df61bf48b68723060e1cc2114c61b045102e635c80b8861b1a4418646af8c420fd433486128d5718ac55746a39f663f940f88e188c77157c63b45c7942e06f44cd40ef8c1a183c07745a58e2a34d22c6c58d1f4a070c4ad458d9f4a26da00ac0150012161e3308c2f00d602cc06b90e1062d159631c85619316003229ac6170a69157631690b68a03168c28044e18c4213822a4c0c70a7914d62fb90f31a7914962b98d8882c31d3c37e81611fb5083613281dd0d4645120b7c265037a08340b789be879309ac1e441118c22180c08843c984ca25ea1b1c1cb039200aa1a2c3c906c61abc397914b06461c6c1a2854f244d147633891e28a2b249c4fa81bd12f5144e3308e0b03c2246a18ec661226a0c72281c46d0ac113f628c904d0eba1b246fd400585fa001225ec61d0a0512763f090831a21029e27284c9014d11be237846d210d121e11b827087cb1b3c1f244738c6220821c3c387076911c63398c8c87730ee42b844538e2e1f6a111c263044508ae104822a87830f04094439f873e251a202c40509e510d64858f6f0869110616f85af012e136c56c443598ca00ac0e58fec885316b429581c907e9107e3068e950d9d103662583530e51011624987210089100e243873488032fa44c68be70a3a241a1f5c16300190f9e68085d30bce177c40243dd8af20f3a1ebc5a3193614021e5c4db0b562b621dbc93b076e28f21dfc61b0c3a28821dbc0fd174d011690a8044873f2c1c3c78bc886331c5c29e42f985ba0be418c40e38992139c6dc80e281270b740494357971e0d045d840c5818a33721a7c67323b90cb60d8888e82a30bec0a8431d85020faa189c07900ea091a054c12d015204a2182c359074a380c221873f081a1f3a181c59f0bb1025604a83ca84a32944286421d8c22104a0a5c6fd0e2202e208dc0070071036e0a59098813f052c0818172800f027c85c80068183160c2be83570715001e00386010bf2181c306809f043a0304615809709b63e1c0728077023618e4299826f04a2051c06d91b1083e14f2137c31b0e59001e04f821d0182025c26d8f870b5e14cc00381890f4214dc181831b029e3eb2003c09f043a136c06080970b5e3e1c03b811b05ba18e429980db08fa09bc00391d3060a287c2be8f34860b46342b4922502ad09be04b84db1f0e30ac2d782dd069e09b41899061030e11dc23a818b081202aa06dcc2b012e084c0ae80db0b0648ac1b08305063a09bc19685af09b61d241a7c7db078a06943c2432d9c021ba47304305870214f2137cc230dd2312206dcf3502423d82060c11b04de14cc5be8639060a03043d680db235d0306299877301823872182c51901f621ba137c3051489061e2ff8e9e81270424049411b813e342410e84db0c7214cc08d80970b5e3e1c0c3818b065a031c137432d89b6025c7c3818b0b5e342425e8936830f30ac3448edd0756109408f85830f06418c0908d528237087404f8533023611f448984250ea6120c3a1411b813e061c32087ad0dfa3ec408d89791c6a151a0c3c21d0a66327c5228a210f8e061a10ec32d043a0172196c05d036e167c64f90550a32291218dc0291d5102e68da910701710bb60c585c6830f237c3a9409f813e00e20b3c61907cd054e0a98088813f061c18d85990cb227c404f84d70b32059a0c3c31b0ed20c6c32c8599030e0cb418d82ed11b6146431485990a66439482a42ed813e2564176432d8636327c4b2431ba3ca29120c3cd3d030e4652182cbeb13810bd6458903d13410bb6546812f11be29ba15fc7ad0c321c3a10ec1b70de507de0fb800d013e2e12105c1dd147107de04f800d043a0bb415f820b104a03c40fb42ed801a027c51e42bf801a363210ec5a1001a027c49d8ba7057e28f2024c0491b2106fe30b87230e4a277c2de41678cb246541df81f6813f027c2cf8de71431058607e82950a6a36d204fc1bf013e16940fb80f1107245bc0b3409f8b4a185c462809f067a28340b08d3d232a178c313847d148230242388a2d09ba417452241618cb6177c516863d099610f460488390f5a1ed424d847d01e21b1c34a8161146d06fe10e81be82cf059c8ca41bf8b4a06fc04f42e5895a41b204fc6170d6a17842ef8cf4808b124c04f8803008a238c340874c85ab1dbc1c542bf81fa07de0fb85df0bd613fa159c027105508ae297873a820304040a0417b8cbe426c00284091ba2199c335818d08d6144c336866114a20c3c1cf860b0bfe0c0c155800f0aba08ac1bc879d0ac61602019c17b006509ce21d883284d315d446c42598aea206a127c3bb076d00de2cf8036849b05e40728ac6830f18a446e412f890640f202ec18721720174097800d049e09340e1825916fe2dcc5c684810a3216644374259838647dc12c851910de415431482a9113509665eb8305175d093e02e800d170a1e545e78ba723ee100a0c3c05d025e00340c3820b1bce47dc21a420b970a1e545e791f7232a350c69e8485154e189c1058b62830f3ebc8fb8de70f2a093c49d405d825e4794097800d170a1e548fb8187025e003412c8b8523ee) (ReplayFast.packedGroup 6 0xeee0de85c282ff168c0bf401d803a003200fc4d511110046008801e813f0b6404f42338c0208ca073c0e71b990ec6319847a800714bc00140d5888a0352139d21504e508ce2fc823284b3096435442b7856e12a439041998ae6066200ac65f002a31e21cfccef0ce645da1c8c59b0a690e261ca86da8013199c00443878c3a48440de8ee0842b1d3c3ad821486f7166c69643758c3a1b021b3d0d90bce08f2094c49702510d2e13589e4864f28d42ea43179852361c1b38d788623446c00641158af20452185c4d105a500ce2b9803285f72ffc2088daa85c7134c90942bd83ba174c1f387990bb61b4a156c021001e2f040e642a78e120bec01c429b81fa08a2137c5a90aa109a617b8d6081f703ec8df89b884b713bc14d42498c42214a022c2b10089091e0ee8f04842b10e415340d989b60b7c04b80d90a6d07f62718aaa83f3381c0f88fcc831737a4703418985c204420bfc61d096d049e2cf8126823316d41358118824f070c612877b0d720a3c2f58f88824b070c135859f190e07e203cc127024a01e4095c59f0289049e07d8125839e09c41e48ef71c7201e41e4851506161c943d7863d0bbe306c2d189b881df134c26a81f680f309c40e789430b1a331c4668e390bee01e407786bd00c626da077c271039e250c2c68cc7119a38e42fb8f8900f21af4031895a819f165c2d189ae80f327ec11e8b3880d3033c03480790c6e37f41558e99050607340268124819f033c63b807980f2033e0348269072101e67f6800d00d2045403c86210cbe110c90585c123de07a431b831080f33fb40068115241601a403c85c1019d01e67f6800d022a45fc6ad807900d2188491984b10b9247bc19381e92446014431b86710cfa0c447198467077e04aa067cfef1c4207cc7c74069822a049c7f6800d00d201e603c8075019e16b43eb40cf80ea01e464e82150fe901a6093840b0a5614a4300860d019e125c0338069023a11d441780ee819f049c2078067092e049c7f6800d022a16b4067840b0e3e18343008529105e301c1d9837b077a171c7c141418016280a095cc891a020f5c4d841278076206409585c1024d04ae023803b004201e4685800b0b5a2f0420e8eef1b0a183c3c391510a99049e093803b1032011c08a87150b4a3a6422e867d1c6605fc1bd867f0cfa01a424b812b08620ffc23c412ba1ae3fc402381cd034e29ac8f6837b1912033c0348497007606dc21187550282349c815812b055a10dc26e811d05f605e40c48a410b862c020c4cc890312189c1cf4141831600e415c814117cd062e3aa916f14d63224389818b04b62f9a0c5c1890c4e1aaa0c4cc89038e062a0bfc621022a011c01d881900d2049c2d287151d32117433486710cfa38cc0678497036e0e241aa83531fba00ac237850903fa180c31b846122de06240bf920b027107f6338867d0cd2011c015846f0a1229ac0d281a70cfe32240db9087088645bc0c480bf11de05fc0c5d20b080105fe644817e831332245f38a41116e1f0a0bfc6271a79007e00f802509bd050678283b12019049e0938f3482733edc8148e69205e07741e18a7c824f125c223813908ea049c1aa8027003e00940238eef00d20474077c0ef017d04fe0878a8c827300943008eee824f00942634115822a125409c86711ae2117208ac115027219c424a907d08b904561ac835306aa125437081390cce18bc3438d890c4211b40bf846f056a06b408a84f323a2049c08e8cc8824f049c02380ef1ddd0456236813906aa19cc2788d77027e04e4339846d09e2188431783590cce125437082b5035a05fc237835306aa19d433881410d0e36241c98d770c420d840c9860f031207342198213057a049c71280eb03fa1e2c1dd842711061acc0c581150d4e376208ace291caa398c08a8e3a8317394c3538dc88313013409340ef816a062c077802a82ff04e4338840e82ef12b48a9413b99c609ba072cc6118be1a0a06cc17703f63e4a069c2e3060d00ce31684c28013181c2d6845d0cc2002401981c9042100ce30586070bfe182435740098c0e3b4433680930b5a002461f8248801319b433585ad1b02039400482470ece0f8c1fd80d9017d002604985ad011e034c0198009185e1a642e08cbe8067455c6538033007604ea019c65f0cd60f6484d86070bfe18242d98571006604ec6178531070e15e436b88bd0b9e482c3ff84811b3503962d6866b0cbe02f4072802722a6034c1ec40e58b5a19ac6c0836301a619ac1ec832b016217fc30484770a620022069c3290011024e31082df012e024c615875701ca034c647906300460f2c5638a9f017a0c5c108845281a7024c069817f0cce30ac16f875701ca01dc04b862103120d8c904858b18e20b247cd8c42831330ac16f875701ca01dc0c491b306331c547bd4189878a0b7c3ab817f0cce024c310814f097e47220bfc6011ef605fc61582df0eae039403b809706c648242c581891f36433a0c4cc2b05be1d5c072807706c6242c3218093028e1524345417f8126034e18c87da8127024c3588c2b05be1d5c0728363086a14f4194858b07f6025c26d85ad0c42062415b85791f521a1c069817e8313025c04986b118560b7c3ab80e506c648240e581c9086a162c2a0862103120d2c282832b1c0506262c582df0eae30ac072853d07f6160406987db0312))))) (q (q (q (ReplayFast.packedGroup 6 0x2de48b78391178d0846041803f16b1020e108821f179219043d6877301062efc51681c31c3a2f1a041c21f1792084432087ad0dfa020c11681b7212a28b2116c083043e2f2410886410f5a1bf40068a2d228a091a041ca97043e2f2410886410f5a1bf4041822d145a00341f58b99207a24a404989ad05520912041cb29043e2f24108808284971edc35e8d8e848f0fac4d68b99012640f4494422d836e087c5e482110c821eb437e8a2d0a8e0aa4577421f8932087c1238685006608b2123ccf71652087c1358211145a091c7f585730459091e10f8bbb083233dc10887171b3240cc11e8573177d09164df8aee84630b6431f421f9786087c5dd84a90fd633dc54b82311651087e20c84f5178608441b08c8509322ca4135821f1fca474492c84f30f822a5c0f490ba843f084438b8f26842308445e48483090a087c5cc4211842208b61038bbe842311f467b8b2904222a5c1168b9908fe2eec3428033178608c608c8bc6845b11f467b8b29041e2de42d08415074d087e90a8bba842311f43f58631056a2eec1c1847f0ce621345cc4207945a08f42f385eb1df507ae19583330ae1079e1168c44838f446c2be41af9796077454c416d85ba0bdc0a3826902e605d40f38c6f2241057e26a86891f0e0bb42504087812e332a039c0f101b101c650b88c30102256a037c3ef141901b603688a100e601c473a406d9142021c037807300da057c3c4878d0f5e1a3c349863d0c82222c2f1862708fa225c0b6886b209a21ec43c82f3110905b623e80870d321cd442e848310e9057e32c80870c2e01cc03885970b2617843c841458f5a185c6484087810e051442a87a90d1a1c9c6c74087810e1f7a05bc61918b1021e45380b702be021c046415f810e1fdc427806f00e228cc4094087810e057c03780732172071a043c15f02da162c0d78405010d06be0a3875e810f057c0b6858b1206021a0b6c16d02bf06bc16f84cf02be053c0ba415f82be024c0398071111639d4450415f82be22120e3c84f10f621d43d287630d7637dc40941af812e06bc0b6c06f00e605b444241af835e133c44281c7012e07ac20b886a83d70b7c30f806f00e23b8c11888c91dce192477941c7910632b20d7c1af110a053c04b815e835f221404b806f00e605b6036886b217221ec43a88790f7e1e920afc86b114201cc03688790e8219448b685a100de01c42c98e8f109d02de0b682df02be07ac54f8661042207ac03980711a1a0bac05b8d1282db1a14039806d00e205b40f591a71876343487680b7107505b6409815f05b21fdc03780711466213a0afc21f0c7d051664288a6827714cc09d821301f504ee2d3814482730f5c51b40058cc20012096d215085903561ad8580813747d41254049852a48da01fc0d509121ce4054800b0876188c85c8c211c6645d47a0867d020a0a1401f831301360abc2148995027200e4096888f009218bc3198244825b0a0c1d1876f025904e6339867d001604e41d1815f206104e6005824b02be3bd204dc67d00160d4c213831b049605b416a403f835e0d641aa83530876308439c90b9222a12248ba8f41050a0414719867d0152002c8e9809b19ee172401f81390276219c3e981c6827707dc1b1916f2346081a09cc0a917ce04ec1578429241615f409c413b848e20d201fc09b091233dc14381af06b20d4c8ba80a9001604741878393007e15f421482ae813710ec610873921724454719867d0152002c8e98287035e0d641a9848922ea3d0414281050ce603543118039057218bc08a84c30276026c21f817b00910ae615c8be7077a091c53e4287835e0d5490a873918e906be39c81af0912485423c83ff18e906be21d8c210e7242e488a848922ea3d041428e330ce602a41c5811d035e11e423b8605066a0a1c474834f00720ef45c74285a0da1b447014283857218bc08a813a848b07ec5f18be9241621220bdc02b0dba3e5a06ac66b1c6502a606a80cd015210ec246817b048a0a0c33583b48507312c1ad86370876188c8438ce3055d091653c8c4b0812188c426835f0cd634120bdca791896102424690b901aa033405486370876188c39c83a506a6091433386070cbe19ac0bd8a8b08be3744491910c81ab059424690b9015218dc005843b0c462bfc1da810d0cfa19ac4ec888f01aa06c4394400383c2000a024c2830091033605482850dfe03342468202819b02a414286ff0a5610ec31b91750912126c7a080cd016a1032142c48d21a9067e0cf90db00d50a0e009832c815302a4056c2d30ce63d9a054c2830c1e0a142d6845d1d2a312c246800b0b020d6c37780ad087e0ac40544283a42a0a0c8ba843308190a1685c828505060a043058637001610ec311848d02ca0f1c1da813b0cfa0122219c0b51a2e163a218c10d078d109e29484b2883b07bc7c2440b8bee42d435c827b052a06f44bb42598c6e0d6412c4401808e0e2a001c63306b2004c00187650f010d164988b8b012641c219cc3450dd5050e0d18338813712ec1be40998132026c005814287f7150c2bf42058c56193c2a58557086e433201fd18b007d010e10280430b0d0f9e1ef850087b3250407e8baa87af46d457b43cb8bee1c2c35c90e286830d0485443c98a8e2bda1e2c563066d0f0e31684a48233165c08c430d83860a5429d830d0e050efe85687af1051) (ReplayFast.packedGroup 6 0x58402585f50bfa0aac1878f2881b3013c02580d90ac6188430f85fb06a2160a06cc04f02c20ac46a9404f82c218841178007147a2a9c4dd816110da089c025822f000e18845538cf30f5e1eb437e871101b21c3451e8623174e13dc49d85f90c3e017429b81ab143e013c203815681b3188451e8623174e13dc49d86790cde18540a4816d17ea2bf443f91b50aa206dc07880d91b1908be310861f045e354c2c1804b0bf60e92117c61f0c422f8c52381c302c2089c136804b0bfa0c3c1508fd9045e2c1c2e68be88543188430f85fb19ae0e942c1422782c2187c11382a1148e2abc4e1827912a62fa2150c621039e187c2c68bed119a185451d89b7096e2a92113c621020f001c083418f90fe28f20b0c04b0e2e063c2fd83a50c3e188406e85831b3e43dc614404f8bf217d42b483b88097188430f857d0096187c2e0920b1b59012e31085c11b5a012c8e68cd702c207fc2da804e83ff16d45f041618b8236b43108161103a2f6a0b0d1cd19ae07ec31185c11b5a22f433c86770236000c3d6877303ae013c42587a717120e5411383e0809717046d68bf304c234540258be50c4220742c28623117a046c00187ad0f661dcc34e884b171207fc0b0832683ff16142c4811b00061eb43b98539036e075c3328085137a2fac0ff416182c2496a025c5b50c422f845f9804a8217135408540dd81ba32145878a0d0542165c5b442a18c3a0a842de8d9284631984118808c8217198408542f7829e01fa178c653180506fe8cf8a3681bb2dac5b486170542165c09a8d3d0f5a18a40018a6e809706fc08d401f808a1a24011801f0432012c06e42ed829e133c21080aa85d717b45b242b984e23dc214ec92f09ee2a720bec481209205f2143c6170b7a198c137c6590506291200cc483003106fe2cf81be84a306dc2de824da46e151c1cb423f8c2e36342de41c78c7200340e38a3e819f033c2408d82845748dc2cb81bd05e906fe30b81be843f08d402e42079bfe01720e5c2dd049a3e1a0dfc6e70005062691b8db7130d051629485ad06c6103a09dc0030fe104ae1e48a368177151c362406380c6149c14091310cc2188405d841282230514001410b85b23d6a077c5a30775037e41f87fd040d030685a85f11351022658e87290a561172037d16f232a48e481e883c80c70724115404589a60024124401d80061eb430b85bd0cb60222001c003242a000c054864108fa011414389b3003a168c0db8283146d011602280030152190424280630f260a72031c045000602a4320847d0c7a177c30b8735003a09645a681b7131e09bc5064045800602a421d86230c8211f431e86270c4a22644de8bd3027612145ee8b65003a43548ba9087081900662428ba0800718f431385e50bbe17843208003116e2eac1d4848316ca011400c8bdc808b167c060401981ee18f4312862100320c44006860d0c0e183c916882f1e0d006631e86270bbe06dc29a859717c9000e031800b008a190423e863d0c4a06fc6d3801906ba000c2d6843f00de188429380bb0e3a037c333866b04a22a2a037c5fb0c121834223846d017610a41d840038c82000c037863d0bbe03bc25c82b881df120c07740198c7a1894320847d0006369c02281bf00c618e4603902b1a4e334427584ed003202ec2c1821e81df08f45b140bb83963b4400640198bf6002c10f85830b5a10fc26f83630222144c17f40038c8211f41ac8003088a349a001c1bf00c602ec077800b13b20d64320847d0c7a18947018019180e13b408580030055042e033810b012a07da077c1bf01de018c005864108fa19c42d781f719560d6470184ed129502ee1758641037e018c0db81890a4604ac11b823f06b2380c05d84eb09da02fa0c4c35908fa17ec693412b836e04ac0db82eb06b206fc031800b008a190423e8b3b1c06349c3048a3d20d20efc200872508b206248dd42eb80c60b562d687ec85732e9c6f38a20837f190423e863d0bbe18e436f8259037e12040f0cba7047a28820dfcbcf047a28da031d159008a18f431385df00c606fc59f87c9137906fe0228283036e18e403c85270621018e8ac81bf008a257403189fc8183156c3a3404585620114320847d0c7a189c31286390dbe22dc1ac830519a609647018c070886111439f8dbb1ba207841ff909100ce0302137c3bf04dd0a765b1813b131d0a1e5e7813b13650a1689584f8850714d42ef85eb22c501b6310850e80b301b402c426980da0a72123c06d2201091603682f080d315d4034422d84ca461a10fc6350b8a15aa108c5a10c3a105c6804207847a070c8e141d9883e0ed2052c4c909ca029206ec5ad00120c7a041c1c3068101fe03f8bc901062d6410380dc811328b40448bc303b2049c5df41d980fe2f2404183dd16b1037608a8bbe8113020c5ac807f179215dc1e7407f945a02244d6807f17d62efa03fc0dd1252020c5ac81d9045a2e6403f81d910fe2a5c0418b591db20a5423e86b90f6e18f431382591785037606e81d9811206f44d640dd811226b406e81d90c7a1eb437e87af0b46185c14785eb0aa1037604489ad0b46020c5ac8bbb01ba41945cc40dd89020372044c08316b221f41038bbf0c4208445cc821f012624a4214903d01fa412423e808917762a5c04a922d2136137a116c0fd20920a543be8c82843f081c5df800d036e)) (q (ReplayFast.packedGroup 6 0x1a240b4815303ce08dc3898219014e072a033c35717c5000626a88e50002019c6e740018d120d8426a821302ba000437481691c86054c11d8ef903e63c7a033c0670e563d22053c48f014d097e6b3807e84af18743de42538b2e196445141c98b5a0b5c14081c90412460444e89dc81ab094c06a8be284a719645d8861b0126251c2cb8a470bee1ae415484f7155d035652385990cb20bc40e180d4848b0eb403f42438c3a056a120cd6307160372039c547236a06dc039405b8cb2016a016c02d10ed08e6016828a802300b4008422f805a0c72113c02d0a0508760168440842b00b41d841f7805a09020ecc02d10b5074e0168696839b00b439641b1805a48a20d6c02d242506ae0168256834f00b47c841a5805a418a0cec02d035906460168ad8830b00b42eb4183805a289a0b6c02d104505a6016885882c700b465d4161805a06c20aac02d065d054e01683d4829700b48434123805a1a0a08fc02d0c25035e25e813d110d035670e8be8816700b4306821c808f456400e403b8076045c06a8347008e001c01c81cd05b62f04059811d02460f92059c0470d9e0d1c23881d9023e0eba01dc11701aa00ec02390b9036e001c31c8025005206940d381c90b0e01ac05880b301ae052c21e84cb091a054c1f8811d1e69052e8b7915302aa42943658c890506326469e40d582ca485401c814b0c7210b406e848d06e203546b1414b885a10c408b80070c72037421d83c7091a04141b883b50cd61a040a58153805a343c0e68581034e14b20a5cc091ac641b41b18075055a361463483bd090a218a0a4cd830b79050e06e84831b0627ba08bc565000d041e5448ba9117a1552068c4cd00fd031606280dc800f001c01c408792122bf2003c107022e001c06e808701a2050c0fb81b70292121443f8a98829307dc0db80071b6e2a9a0a1c0d1000e021c08b814309ae054c5534143800e4052068c087022e001c06e8aa7179e121482387ad0dfa050c04b80d1174e30ac3af821501e201fc8da814f15f9050e06e8bcf208e1eb43a786fd090a18a402e8b85036e08e47b48afd01e242e46b38ba70de201fa071c02d09aa1a2416d85af00b2418c04b875f133e1f6454f81d31b21021e01a8689022e001c06e8aa70c5218f43d686fd01c62e1402c8817010d038e0038aa70c5218f43d6874f17c2165c26a8d090d120b6c20a8c5104c20864170814b15fa050c03f814f0842038c15341438de2044c5d340358d120b6c08b8007154e09e4314887f09fe06dc07883b7006a07da08bc007147903962cf805304d6201a06cc2d91e75032e20a80dc81930cfc06e40a38a52238204dc60d11c1016e2cb80c080b300b417140538386145a027c2b114cd01360b181f6809700fc06e4035a09e2d6a016c035195200b40918cbd197100d6654802d0cf2188433d866f0c3e19dc01a811d0b06039201ac0351952012c01686790bea19ec33786770bf643140724035806a32a2025c11d005900d6091802c80630dbc06e402d809a00b4018804b1802188430f81f119e233e42c1854f19ce00d435291050e360d64675404b8096188402680310c3e34bc60590e91a72160c692854f00960d6469483e903390136018861f0c4215f46cf804b1a72173c2e08dac805b012c310861f005a15f463e8c291a72026c02586210cf619dc0d180c8805b00b401880590c42016c02981cf005a153c018804d0abe028c0278d7e8147173c0f98cd880b700b401885630ace367c2e78dac80a700b4018805300b330a42af8c2d0b9e3072029c02d0062014c6bf8d870abe173c6c540538062014c2af804da1e20132029c213005a153c0188621009e014c6bd871b0e661ab437581f3189e050c66c40538b9e00b2027c04b21d2368406c8d6c805b153c018804b0cf619dc69c8d2f1816158c2af80cb1a5234fc1b5802d009e090c68e805b1a4231b412f818300b23492027c04b006234e42b18d291a5e00b4662862101f500b602586210c3e06440a181cf1a4a00b461e8213067101361c680dc8063013c0188c2907024302018c04f009600c402983810099014e01890c100a500c602780310c42187c4958cd6809f013c84280a2809f013c310861f022e160c6d2411781ba35ac06e837306da35a2027c0a3009e188430f90c6809f30a46d28359009e0372051c04b21a634e46148031013707cc66b4053809601360f98d388063013402586790c4219ec337867700620de46148d3901360394800805281370134018837906ee4692018c04d06c2052433c867b0cde19dc04d80a3071e0484072803118fd03263e881ce8063012c69c80c900621a943618161052e045a0b0c16102d20cdc67c4169809607c469c41618bf217d486f856e8147187c310857d009a0e04842409b809a0d84310861f182e30546148323070215f4611854f17f218846ff81cf009619ec3118677197a0d345fb87370f0a3734849809b0e3205a45fe404d81ba430418b90c101ba012c31083fd185234e40278da506360d7c2358da918fe01342b3805383e233e2026c185009634e406480530cf217e42fa867b0cde19dc6d6856d04a60fe4026824501ca424c05141499a8a012c310861f1a3a303c6a985830afa0de42a78d47029207c4782414980963474064863b1aae03661fb819c809f0dcc6bc404d809a0642025c0d9009e) (q (ReplayFast.packedGroup 6 0xc461404b8aa21ef4856916d00e5012600180850b222f8a023c00317d10116098908c8077000c1a2403980062aba01ac003138500ae0018a46803f16ac561401d858e476a00cc3f300fd00361358a60800f09ac4af4003800642e40068003000e03340018019000e01340018d170cbe0034003879f21ae0a1200cc019008e003200cc00d00060334003400d800600ec01f80192346001c001803b0e7200340db8c8900550066003800300761ce401a800c8007001c00f8003003200740228659007248dc51b8cb3232900e600380030032007402285ad007206dc2cb8282808b16b401c81b71f6a291431e87ad0dfa0a0c43f82951512086c07e809311ad00e635f8116803b001c0018019003e007402285270071011608b8a45036e044c141401d8cb2001c00c85270006007c2cb801d00730c4401ac8c10346206200ec6390dbe465200cc003003e007461b80390032211c4524019807200d400f80070c2e024c00c813b0f5a04d449e817d17a100e601a801d186e000c00f80070072024c00c813b0f5a26644698a448073468c01c8045138100e661b91a302e100d600e800702761eb461b86170dfa00e200ec0032346001c01a801d012600340db802b043621fc91b401d803e04ec3d686fd003a000c30b8135148a444c14e40358006007c09d87ad011a185c01a85bd019e08ac08940358dfa00d2022c049138900ae1378d3c803b185c09d87ad003a0e840a4401d803e04ec3d9869d0cae2e840018007117a2a3400c8093232e2db402a8b6e8033000c546813b0f66195c3d587070f5a1bf400191a31272041c5228919175217bc28f8521212a070413e81dd04d1000e00182a90039000e022801f00061eb437e800700560174025847d0032120406e812b15ee04e412c828d1cfa113c49687d5125d017600380030f5a00ac61b86fd0c2e052409a8adf0a8e06dc2e8801d00ba001a025c007003a000c3d68045005630dc37e8617108a16f491d8547137e06dc02585d100bb071c1588232808b007415880030f5a001c30b805d22de018c034806722de0112034c01d003e001c04681c903ca3cfa031c01f000e01a40378063011901be06e916f00fe000c3d6874f0dfa001c30b806f036e1de403386f1012630c2037c6390ac2001a02ec01d000e42c461b80030f5a185c02e8067a2b216f202ed0b1186e011600187ad0dfa185c049803984a20032015d2370ed9007631c801f0072001c34580450b5a017401580030f5a185c00e85bd099a05b461b405d808a007c003923700ce00e42cb805d11f62cbc82480cd1641019e01c824b000501762d0859701262e32025c617026a0bd2022c03900061eb437e861722b20112015c003011e1eb200fc04b0806001c00f91590096185c01587ad0dfa01162de80358bd619644e08ccd191500ae001813b0c7a190434c85df0285007e0258007008a00e4033804b000e011401c80030f5a1bf400f80930c2e48e491b805d005603dc003804b008a007c049806f08fa16ac005843f007218dc04380030f5a1bf431c80bb036e00d40e3858105660512043c04b000e011401c80030f5a007c049861700c61a6461b80dd0b7a48e491b812f00bb04d45d7404b800e00340db804b010e000c3d686fd012a017403182f3186e09346e5405d800e012c264865f012a092404380030f661a7400681b700ba16842ce80dd069610545a18321167d0256644808700061eb4003808f801a06dc14340878096029401c404b800e00340db916f0096021c2d089f10b4214d2043ca7f11fe2e3202ec0030f5a075c37e8b8d14322e242a383ed1fce2b5413581fb113a2c5a025c0030f5a185c02581351719012e2d0801c809316d4473403589a60c4421290a3091e1834051402b800e018c0e48281226219842d6812f01fa40f406e804908fa02549169079036e18dc05984e11586023c04d81df02a1007e39c80cd0075001e053801f000e1e5407d85351479007e5be8007800e000c3d680a712722f82003c01f000e00d401c4007814e2f3c0158007090a012a003c0a700561e548ca87e30e72001a015c0a70ed5001e0548006803f046c0538be1005600045e7801f02a6029c088402b814e28f45f0811b005603a43238afc803f029c5f08597147a046c00f80032162021c3d6401f89ea133c0538a3d02362a9c0748cf30f5a1bf4388801f012e01cc57e814f01b2057c639401f814e046c02e81b7003d057e12d82ec82a7029c129411b8c7201e408d8039014e054c088c07f17c2165c08841538072000c3db86bd0f5a1c4437e80a7167628f48dd807305c2112c57e411b8072000c3d680a70f2a08fa04dc5ab01360fd2089c0cf0311029e08d80a70006014c3d640e399c62612053c11b0006291432c82be80cf03dc00e402b947a05bc4dc40238676037200fc18f154d000634484d505ba0adc0898001003e038c01180af000e0174158830905f2087c11b81908047007c00082b70b063d2200fc0010d1213542d682490126008c0d5815f003e022c048802b22d210bc249906a80570ac40cf4001894e1354472868905ba00042d68249030e1824303819308ed000600084a70756135447288df0f76108c2158113056e342416e80670236081c02e831b110200ac0d481a3014e49342ff869b03fe39142b68bdc814f0b7426a88811a12) (ReplayFast.packedGroup 6 0x196c340802100aa03dc034c4bd045603c40344021808238e432d802100e20a04166905f21320b840fd822101b101c632d8081010a393415882230225008602081371c5e170c038400f909a135c0d184d90d0202a403b8021001e01d489a81d5015a0294428812b028612bc08d408b8b063e32034d175030d018e03180fd00d101fe0748a36803b008c00e407b89b6026c2d084d509b2021c0d4861b0146136c04d865b047639da01dc0cb0bb100b6015802d037a01ea016c07b0b460064330803b005a196c03d82d90056028c30e91230bee00e414082670d7a1adc03f4029803202340148049003216c203fc0e1207500a633081d90051012633880190091007e86b801e80fb0b34165813105ee07ec2ee407b803200d2016c2f7005900ee0ec808c805b006416c802d0c1a183c3008182805b06a4016819f03ad00b6016803b0cc2076416c81a9003201ec03f8b4702ea066c16c8de121561aca03dc02d0076006416c86110356426484e914307661a441fa8002807706a40e580be805b00640464029803201e200ec1ff1ff10066023801900f6000401481470602006401482c500f6000400e82f7028e198400b86370076135400085af012e1f6c016893724b205da01dc07b242a00ec001801905ee04c4055402980f64854014850703f600ec001807b0002006417b812f03d6011c0a38131002e18645ea85190c322bac1ca809b018e055a014c01905ee07ac01d801905ee000c01480470c3216645a04029807600ac00c82c904ee0bdc09880030c3242b4023828f17aa06dc29b809a803301ec26a803b00060b6400c8029059e0b340fd802b04ee011c28c875f015e1e248568f73211900a63af807b0052022c000818d002e0b6403e861105a2284410480b280fb01ec045803b0006011c28c812f003201f406d802b03f602bc328865b04ad022e26a82d9032d01f603d803b000200a40c6801900060b6403e8301008e1464140822f05a205b40fd80af0f12057c36482a280fb485403d402980f648543af807b0002135416c8175211a022c078802900fa3eac04f842f1c0901f603e803b02a20064001828105a2011c0fd8519015e1e243c687510d1e325c1e88110815f0dec04d402980f600a40008017007602bc36a8510813f01ec26a82d9032e00a406a8001002e28440758605112900a603d8001002e135416c80bd032e00a404f817a80530b6403d84d5032e1d7c00c8001002e198401d8029004e48540c788f5015e15ec0f2834881ab111403d8001002e0b6426a8ca5012203b40bd40bf833e01fa00cc07b05b213540ba807b0002005c26a8091011600640e581c9017d006600c807f035605ea03dc07b0136023c01d80030c3203540d881a90276067c85c81d702be0e220d8c07b011e011c04d839b0076000c32d809b0c321b6c85c815e81ab0bdc098807b0076000c02390b90157026c043815f043d01ee0d8868b21720354023403b8cc200ec2d68093008e00ac32c861d015601ec0e08369011e026c043825707361b6c328802305de1fb40b641c1808e196403d80930076026c015861d0be61a4c0e08131239e485404341c1807601ec02380ab0cb200ac30e85f70d7a028c8dd82e1168242b426a8cd5211a44cc01c419b85b2066a03dc0ab002e0b6433082f7035201ec6ce868b0392072c48f8174815700040ef82f7035201ec21081c1038e02aa0f5c439010d077e85c81df012600040f580470b5a1fb40b68637047d07ae319816d0292170412541df885207ac44e905f0126011c01d81df013507ae0498001049a09240b68153085a011c04d80870046078c0f5424d84920b540b642498a9e092444e8c7d0ee9092e21681530a9e160481a4249808e024c11fc09b0d9a00e211dc417011d07ae1cd824f2032079420381ea83bf07ec09885dc80f706a417b81df003201fc03d860d066216b41b183f483bf0bdc0d481de8473053c051814518a902060398081010908de01580fd00b900167ee8004845718641e542278006070c015421f887213f206ec41b01b908661b980dc842b106406e420786ca03720ffc47f01b9079e25684f283cb12b41cc4159895a056203fc4c100fd077e232807e83af118c03f41cb89ce01fa0e4c4e900fd071e277807e838313c403f41b589ca01fa0d5c44900fd06a6267807e8347132c03f419f888601fa0aac155044d02ce30480b2832718cc6d340db85b2036a0c8ccad09e5063e234821481d3105c074418993ee2cd455d85cd1679061e19e80dc81ff28dc57b80ff0b8505f611c835e80df09ec13c806e81b70a2406d40d98df203620a6c14d00fd000e0018be281ab000c06a4071800601c20b8c003081505b60018be682d3000c2c6415f80060d5a0a9c003036902be00180ae82a3000c413414f80060c92020c00300810526001920a828b000c52a41438006203209dc003068504e600190ca825f000c498412b800621a208dc0030fb9045e00188a88227000c55f411180062dc2083c00314f903de001899a81d3000c50b40d980062c52067c003121d033600188b28177000c4ea40a78006268a052c0030fe9028e0018b448137000c5c7409580062c1a047c00317b1021e0018bb0810b000c5694073800625da037c00314b101a60018ae080cf000c4b64063800623b202ec003128d0156001895a809b)))) (q (q (ReplayFast.packedGroup 6 0x3c2c000857703d1011e027805b000207bc2bb8579008e01742cf85d90f2e1dcc70e8a4480bb082c4e7405b83de3cc402783df060600042bb857917ba00042bc81dd056a2a9a02ac4ab0001013e0f8804f03e63bfa027ce7f00964004785404d892a0e4a025c115000101260128914808f000415a8f3080833c2c6ea81f11e4900fe6c480008073004c4ee4035802608b415c40318026073c07d822d04e23de2017c499000100b6248800080570014013c001004e28dc5d0802b005e470404985ab136635045e9802d00262ccc30e88090b6a2f5a017c013004e00ac5998a370c3a00bc216898316fe35bc001402f805a004c59980931366319c2d185a11366024c5bf402b974228dc5e780c9215d009e51b8933000a009407e802723be2f3c0648228804f03f4013802f036e00aa017c2e7005b19645eb402b800218740cc8bd717a619642da859700b608a40188d00804f165c5eb40038b42000a012c027174e00ac5108a8d0002004c08a8b2104d618bc30e8871093220f40128ba10052149432d810f175604f4891825723e239dc0ad82050b7216ec07980f903720ba406e851f048d00ae0008115056a3d9c24c86710aba0acc11983c080530914000402780262c841d084b4804b08541d34021841a236a00cc79d0001004e6428000801f45f421640079be608647e24003819639da000c0050056009400c800300e60004031803480071874010813b0bee1ae400182a9000e004c000800f052606dc014402584260064000861d00420094031814f02e1009610980128033009400c80ef014d009600c8001005a010200cc2bb0002003c01a4001805e006404a804701e200bc00c814f0006000430e80210b8606dc11380930b5a021c012808f013600e410885b3004e068401f4047805e006401ac021029e000c25e90b5036e089c13b806f0ba210a4027402f802600d40778094805b197401083d2804b000c15881291f39000e0108003010e0094015861b008e19642fb86b900ba39f404a4025804a004a001c021009a00b405180870136186c0018035008e04ec62a82e1005e025416c828100f900be0258003804a02540158cc101e2170c0db82df00f6053c30d802f0eb2045c0bc8173012204c402391cf029a173418c8002805b29ac016802100aa01240154055805a012e01a804702de00aa016c02d0129012632e804a805b0124016404d809a0064009404d8056013430e8239006901360518145012a00ac03d804d00aa0c1c083405585be01ec05c404d85be034c05c809a808303bc066403f8cba07fc12a402980560094154861d0072009c01485d1000500a609d823c804f011c09a877f0fc205b2012c025025e04ec0238025000618642db86530a3220fc01540258056001400c805d0276021c01082e7036e17440518149048500862cb8046802700ac009808d0c3a011c014802d0b5619f43388659000a124c043809b0a1a00bc26e81b50eb222ea009c0350056001409d8387001f08dc043400784f200e2002c005000e06dc00780030302011a003c013000e001490a816502a5004e0b28013000e04b2009c005001e089c0078007000a022a007c3c7109a0014003845b040619f422e83f509ae068c268866b087616043199205032611d40c281cd05ca0d7425d80b50041001e90a843b000e12246694007800a05b48ba80f1007e1ce40078e330346004c30e8007052a34440de8066802704e403f80bb093e0af2003c65b000a00fc39c8139211100162458aff061610ec2458005240a122c21d862f08ea001c25d82d2800f10ec317848b08ea33dc0098007000a038c1ad872906ba041408684a3001e05ec17e8a8b034e058401281e703460b4a012c0b123a202640fb402183ce068c0c84005800a004c317848b0afe0082003c62f0916001c010c4c30ce604ca003c005087618bc2458021002603ec003802508ee073c08e857f0ac6371a012c013039e09947b84021891633dc13840078026073c08680050c5e122c67b800f0876008408e806b08ee1b847b8865504fe0a6400340218026073c6e38201087618bc0078162800b00fc009862f039e122c67b82710e7210ec08681bb01e2003c01091770fce0df423b8353000a0de40ce921505a609cc34081a30976196c17286d901ae03fc50c8a450736105c75540218ce638ca009c48b19ee004c01985730a4e19c433a839f0112131421f8d0e80270b4c080848b0c5e068c32d820f09a210b4335843b001e0f1c078847508ee080c26e8c050e7a047c0db8277002606fc85a88410436168424e8b8c8027196c0098a4514320e6c7aa401385261c0c34a90b50b4213ec5bf400f815a10c41e3848d0026003c101843b027603c40b280a90e7a06dc09c84bd0055004e007843b093645d4719866b034629e4625810508120d4c0f380b509f1003e42686731ece02a403c800f004a004c21d884d0cd602a426b84d9014218dc0a581610082000c0d1889d02b20084026400f8152003c01381d1055d009e42684d903461a0402a8069050229e4013895700c9009e0078027055d01a626c918914f1015642684d70152136402a8f6b078d013626c80a909ae013202ac84d09ae02a402084d9000601a4026c04d00aa0332034c0a9004305a40104055819e07140d1865b00d1008642684d70152010426c80030346) (q (ReplayFast.packedGroup 6 0x224a006c02d001a165c556400d805a019c01f823d154e2a84006861d0032149c0fe815a803300b403392011cee29fc00c8214808f03042f485eb1a5500f610a80cb0115001e05480068073028c003403580ea001a018c025115d00b60528006801f196c21c800f0062001c064861b014a02dc0b3859f0d421d44847874708ae17842f781950a3600f407a89d7005a09a40f680e917fe134c4ff4031947a003e00380a5001e00c401180fd089a196c01a813d09ee168c5c289b90dfa1c8c05084d3035a03148dd4035800e02940078aa6806303f421c80a1045206cc3b885a114ee294c2d1805912d1003e07e800e8037196c014401980ee34d2003c02f000d003e064830c800f001c007803901b6038403c8019000a02ac067800b0ce200d4782801b14822eac5ee81c306ce1144854401b83ba00c400d403581864662018c2a518b6033200dc9d7024e2a9a00cc007001e036c07080ef00323cc40288d4f007202d405780cf06f2006c0084019801e001c01c80b52016353c03c82130822172c8048077000a02ac00c867100623c1412e80110b6a006c0ed806d06fe105c42b8e01036e089411a8fbd1cc214743828b7305ce2862008ca41047a2f72007c007003200ac0588046800f001c04c80d9014e01f403880a100560014007826b00ca023406481ff1fed003e00380a700fa026403880a1000a00ac06c8fc91a3e07fc0f04007801e0174008826b1f9200d47e38c05000e30bc61c83db05d63cc201ac2071f89004606e800f1482017403b8bdd04d6167c68f91fe801f003c02681e918ee026c06b80730b8203ac7e68fc91ee203ec03b802b000a07fc45e400f9e0a07740078073013600347e5400f9e0a0774007806100ae01dc1c2837f1e62016c04d80d700e20044002806d082e00d451e808104d6347c25a403580ee00d40938064806b01dc01a838500c209ac0928fc91f8a2e9c5c28451245614748d48e8a80b7275c553812500cd015e2bf8c2f00b61a7c00280190282009c02b80eb042a0f342d18d1b17fd016e1948f31003200ca007c5c110623c140ee81f900b6003c78d406d946e049c5e7400f801a026c06b80710ce219cc2e78f3106f2003a02dcf0503f2062c2a98d4a806b073c07d803480af01e40758d1e809b31f40f48c77013623c4038403980fa029a018c675006231dc01c400f87fa30140074047842a3cc2020c025123900ce10a802a802f028402b8a650a11004e7988e7f008e047409080130142217c01940139e6239fc09080171cfe3cc4090811d0482016c05f80410ac601b40028f311cfe04842ca8013146e2e840268d99018101b67068fa701e607c40718fd6809b004c5d080471e6239fc08e812100b602fc020807f0b2a28dc05280c904322a6460f813c80273cc40238e7f023a004c7a182191ba9004e0028e7f1e620484009805b017e01340208016809b366403f81e08027011c7988e7f023a048402d80bf03fe3864120901d002e01042b186a301c6004a020cf311cfe011c08e80a50ce202fc0f483fb009a01040098a371c3237b400281ff143a07744e4404d9e62047433880bf07f603ca020c0471e6239fc08e8671017e01341fd80a5000a07a40098041027e37b2026c5ab0afd010601180c9002638646f68de303fe06f40d785ad132500ce0508241062a02cc28584d508121f341af804d0ac6055407380f30026375200bcf31014a00140238f311cfe0474120805b002e00cc063809f062a01b40818109017231ec0be83f501c20f1402040b982ba3cc408e831505760b64091816b017203443768ef10432370a068cdbf04323b0a05cc0b91d7501b6101806c81730aec0ae82d90dda048c0b58eea802f3cc473f8047023a005c04280d1203a403c05c81ff01a5034604280c52022086470440c58172032405e401384321d1400940179cfe3cc4023811d062a016c063809f048215fc2ac81850ac6005c3e691a91b9a03cc06283e307b60d740bb80d0818b03e40628ba681f303240118b8481e7383420e8fa6802f3cc473f811d062a061402d810905b2005c091816b01e60d6c0bd405b808e39fc798805b01463cc408e8e1b2066086480f4047808e375473f811d1e61004e7988f8d00ea3e2a006c013001903de00981888003042c00040f384620002077c01319d100ce019800081db0f0c00040eb802608b2074c2fb0001038e009848681c3004c92c40dd8dc2000206dc01323a103662ae800081af11cc00040d5802609d2069c013117d017e02f8000819f0b0400040cd80260bfa063c0131ce502fe85e8000817b004c8dc40bb802646f205cc01322f502d6009829e816736ac00040b180261c5a057caa90001005e0098016815b350400040ab8fca0002054d18f0001029e2a28000814b0ad400040a38c920002050c6850001027e3228000813718c400040998c5a000204ac013118d024600988f8811f004c52e408d80262c82045c013162102260098b12810f004c456408580260bf2040c01313f901fe2b9800080fb15dc000407b8026257a03cc01304e101de2bc800080eb19340004073873a0002038c383000101be009898080d7004c4be40698026297a033c01314c101960098b3a80c7004c5a1405d80262cfa02dc64b0001013e0098970809b1b8c0004047808e0004030804c808f00047988047056a) (ReplayFast.packedGroup 5 0x32403e802503a603da012c005001a01940468021019201f40098011012203f41b340218022019400a859f038614fc3bd86b9004200140e1808d127e0a5407880fd185600c2010c005007201942cf8011038614fc3bd86b9006e00540468079039e0a5407e8021009e074c043402184ca3bda00ac00500ca023400a801d819242bc0084015800a00340468013002201f40418088800f00b40034013804a00a4032802d0072008401f80930096004c4448007800e0052009c00500960094010803f0126004c047808d0b4213540d4801d00d1004e002800d006a024c025808d0a9e0a5c0ee81e90086017c01e842d00263ecc2288fa6807f001401f80250022035424e8062807f0094016806680671684011c023053500c60168094804b0094016803111b600c40128119128900c601c8011004200b4018804b0a9e0b7c04981e9007e0774021805f1b3a06a432d804b03ba003401a861d00060014216802b00662dcc0ff8fb2807f004430e826b005a00fc5564031805a00c2012c011004200b4018804b004a364a01fc597007d0096002803902ba009407e861d0dfa1d3c09a84f7052246d46da85f10046115453d81ff14ae016454e403180520134553402180620144022802d00420042028c0050022011401881bd004a03f414a87010b7e00b42a7805104c640e40de81fd07cd01460088031005a08340334031805a001402280310022014404380fd00f612740354051805a25bc08c89c0808b00b401c80790052153c008861d01d60114025805112de01bc0ee82c312f216440f4899d19be000a028c01101d6187410685a3007e2ab2022c9b9041a2a9a01cc039001900a60938011801a004451e808100fe290401689d702322912008c00d005201f4520859f00221864522803f8cb216d43cd4029800a00a40648a208053085c522402780fa0032008c26b0101003e0078028801b00140068a210102186c1358a451916165c60d400d808a003401f8011005a014403c8c6503c6009c04e8836804f009c01f405184d634ea022c0110cb2018a01fc011003319642f380df17c100460028019002208f45d34011847a004400c800d02fe01944dc826b22463b5c6c680511275004600c803f0022003430e802d01f6070c032826b1dae24ec0288d8d170a1ef48f8813d00061d6405e80f100aa03b412f867317c201148e74051803200348848374807f0064006803f03860194026c11917c100fe0ee8279224e1b940fa826b10e6019200cc04b003100be0028040803300bc1018e990031009e2d680ac803300fc03c80eb005e3fac0258005001a009c00281ff02fe2692006c00d005a))) (q (ReplayFast.packedGroup 4 0x640088b8900462502002c0090002003c006807f0026218400289bc801300b4007800d00fe004c5554005801e0044000826b001a01fc009914517121c0434e803a8003003c135802d0006003403f8035002616ac269800900f2007c00b8005000202ec042800a800b0024001800f001a01fc0088013137a001400d83868017003401a8fd31fa2081c7e740098006134c0078009001600a200cc00f001a01fc009801c800700b4007800d00fe00d4008861d0026017400e8aab005609ac0ff82151dae250400c8021171210b46cc80028033003c006807f002600ac10a801d03fe01741358035017602147e980b12021003e0088019004a00c40078011002a18741358003005e073c03c80fb1ded00be0788c2b17090096018800f0022005430e8003070e26e416f8b85004a00bc2d7809701b6442a018c23d0021001600283d8805f00e410e402980723672012c0390349008601c8590803b00145d5400f803a0014024800f002224ec0198b84801f008449d8005002a0084024802503fe003c5e740258042001400a8011009203f4023826b1d9a00b4480402180720014010800d006a00540088761082201040e180c9108500860088015038600840028ba1042a039200ec01d005d008606490a8802b001401c800d00ca005404680130042) (q (ReplayFast.packedGroup 1 0x9c009800317ba000c008801500a6364a001c04b0003003c006807f00260174007800d00fe004c000884100260004007800d00fe001c001800500be) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35574 : (runProg 6 (evenMask 217) (s35574,get4 s35574 0) p35574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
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
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h16 h20 h28 h30 h46 h52 h56 h63 h64 h75 h76 h80 h84 h87 h90 h98 h107 h117 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s35574 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4276 u90 90),(R (R Z7752 u28 28) u52 52),(R u1 Z5 1)⟩,⟨Z1044,(R Z5353 u90 90),Z1044,Z1044⟩,⟨(R u71 Z2013 71),(R (R Z5970 u16 16) u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2955 121),(R Z6844 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z267,(R (R Z4669 u63 63) u127 127),Z267,Z267⟩,⟨(R u121 Z1274 121),Z5465,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2254,(R (R Z6228 u52 52) u75 75),Z2254,Z2254⟩,⟨(R u126 Z3209 126),(R (R Z7078 u16 16) u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4992,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5580 u63 63) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2485,Z6448,Z2485,Z2485⟩,⟨Z3568,(R (R Z7407 u16 16) u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5246 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1861,(R Z5739 u117 117),Z1861,Z1861⟩,⟨(R (R Z2717 u84 84) u120 120),Z6636,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3787,(R Z7527 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4327,(R Z7811 u98 98),(R u65 Z29 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z5381 u63 63) u90 90) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2058,Z6012,Z2058,Z2058⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6883 u52 52),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z298,(R (R (R Z4719 u63 63) u117 117) u127 127),Z298,Z298⟩,⟨Z1372,(R (R Z5493 u63 63) u127 127),Z1372,Z1372⟩,⟨(R u76 Z2283 76),(R (R Z6296 u16 16) u80 80),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3339,(R (R (R Z7191 u16 16) u75 75) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z588 76),Z5030,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1659,(R (R Z5616 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u57 Z2522 57),Z6498,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3614,(R (R Z7437 u16 16) u80 80),Z3614,Z3614⟩⟩,⟨⟨Z833,(R Z5273 u117 117),Z833,Z833⟩,⟨Z1893,(R (R Z5773 u63 63) u127 127),Z1893,Z1893⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6686,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3833,(R (R Z7595 u28 28) u52 52),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4392,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1123,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1123,Z1123⟩,⟨(R u121 Z2119 121),Z6068,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z6937 u16 16) u80 80),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z334,(R Z4947 u90 90),Z334,Z334⟩,⟨(R Z1470 u30 30),(R (R Z5520 u63 63) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2342,Z6352,Z2342,Z2342⟩,⟨Z3413,(R Z7282 u75 75),Z3413,Z3413⟩⟩,⟨⟨Z623,(R (R Z5050 u63 63) u127 127),Z623,Z623⟩,⟨Z1729,(R Z5648 u117 117),Z1729,Z1729⟩,⟨Z2590,Z6532,Z2590,Z2590⟩,⟨Z3671,(R (R (R Z7462 u16 16) u80 80) u98 98),Z3671,Z3671⟩⟩,⟨⟨(R u20 Z878 20),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1930,(R Z5828 u117 117),Z1930,Z1930⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6760 u75 75),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3875,Z7672,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z141,Z4524,Z141,Z141⟩,⟨Z1182,(R (R Z5442 u63 63) u127 127),Z1182,Z1182⟩,⟨(R Z2186 u98 98),(R Z6164 u52 52),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6997 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4968,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1553,Z5549,Z1553,Z1553⟩,⟨Z2405,Z6408,Z2405,Z2405⟩,⟨Z3501,Z7332,Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z5210,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1818,Z5696,Z1818,Z1818⟩,⟨Z2647,Z6588,Z2647,Z2647⟩,⟨Z3739,(R (R (R Z7484 u16 16) u52 52) u80 80),Z3739,Z3739⟩⟩,⟨⟨Z958,(R Z5333 u90 90),Z958,Z958⟩,⟨(R Z1975 u98 98),(R (R (R Z5859 u63 63) u117 117) u127 127),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u57 Z2939 57),Z6800,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4192 u90 90),Z7717,(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4300 u90 90) u117 117),(R (R Z7764 u28 28) u52 52),(R u1 Z17 1)⟩,⟨Z1054,(R (R Z5359 u90 90) u117 117),Z1054,Z1054⟩,⟨(R u71 Z2021 71),Z5984,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2959 121),Z6851,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z272,(R (R Z4690 u63 63) u127 127),Z272,Z272⟩,⟨(R u121 Z1280 121),(R Z5469 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2270 107),Z6244,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3306 126),Z7114,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z477 76),Z5000,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5588,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2501,Z6460,Z2501,Z2501⟩,⟨Z3574,(R (R Z7417 u16 16) u80 80),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z745 71),Z5251,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1865 u98 98),(R (R Z5746 u63 63) u127 127),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2732,(R Z6648 u52 52),Z2732,Z2732⟩,⟨Z3805,Z7552,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4348,(R (R Z7817 u52 52) u98 98),(R u65 Z33 65)⟩,⟨Z1107,(R (R Z5393 u90 90) u117 117),Z1107,Z1107⟩,⟨Z2071,(R Z6022 u52 52),Z2071,Z2071⟩,⟨(R u57 Z3022 57),(R (R Z6915 u52 52) u75 75),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4732 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1390 u75 75),(R Z5499 u117 117),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u76 Z2287 76),(R (R (R Z6310 u16 16) u28 28) u80 80),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3355,(R Z7203 u75 75),Z3355,Z3355⟩⟩,⟨⟨(R (R u76 (R Z595 u75 75) 76) u80 80),(R (R Z5035 u63 63) u127 127),(R (R u76 (R Z595 u75 75) 76) u80 80),(R (R u76 (R Z595 u75 75) 76) u80 80)⟩,⟨(R u1 Z1674 1),(R (R Z5631 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2541 121),Z6506,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,(R (R (R Z7442 u16 16) u52 52) u80 80),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z847 65),Z5287,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1898,(R Z5779 u117 117),Z1898,Z1898⟩,⟨(R u62 Z2792 62),(R Z6702 u52 52),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3854,(R Z7608 u98 98),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4406 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1127,Z5418,Z1127,Z1127⟩,⟨(R u121 Z2126 121),Z6086,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3115,(R (R Z6942 u16 16) u80 80),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z340 7),Z4954,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1490,Z5526,Z1490,Z1490⟩,⟨(R u126 Z2377 126),Z6360,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3427,(R (R Z7294 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z629,(R Z5193 u90 90),Z629,Z629⟩,⟨(R Z1787 u43 43),(R Z5659 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2610 u98 98),(R Z6544 u28 28),(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3689,(R (R (R (R Z7466 u16 16) u52 52) u80 80) u98 98),Z3689,Z3689⟩⟩,⟨⟨Z897,(R Z5317 u90 90),Z897,Z897⟩,⟨Z1937,(R (R Z5837 u63 63) u127 127),Z1937,Z1937⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z6780 u16 16) u80 80),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z3879,(R Z7693 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4548,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u20 Z1199 20),Z5447,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u107 Z2217 107),(R Z6184 u75 75),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u126 Z3197 126),(R Z7036 u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4973,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1559,Z5561,Z1559,Z1559⟩,⟨Z2431,(R Z6420 u98 98),Z2431,Z2431⟩,⟨Z3515,(R Z7371 u98 98),Z3515,Z3515⟩⟩,⟨⟨Z683,Z5216,Z683,Z683⟩,⟨Z1823,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1823,Z1823⟩,⟨Z2659,(R Z6602 u98 98),Z2659,Z2659⟩,⟨Z3759,Z7492,Z3759,Z3759⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R (R Z5339 u63 63) u90 90) u127 127),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u7 Z1984 7),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2943 57),(R Z6808 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z4212,Z7727,Z4212,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4310 u63 63) u90 90) u127 127),Z7787,(R u65 Z21 65)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5365 u90 90),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z2030,(R Z5992 u28 28),Z2030,Z2030⟩,⟨(R u121 Z2963 121),(R (R Z6861 u52 52) u98 98),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z290,Z4702,Z290,Z290⟩,⟨(R (R Z1311 u28 28) u30 30),Z5482,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2274 107),(R Z6256 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3322,(R Z7145 u98 98),Z3322,Z3322⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5011 u63 63) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1643,Z5601,Z1643,Z1643⟩,⟨(R Z2505 u80 80),Z6480,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3591,(R (R Z7423 u16 16) u80 80),Z3591,Z3591⟩⟩,⟨⟨Z811,Z5258,Z811,Z811⟩,⟨Z1869,Z5761,Z1869,Z1869⟩,⟨Z2743,Z6660,Z2743,Z2743⟩,⟨Z3820,Z7567,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4356 u117 117),Z7843,(R u1 Z37 1)⟩,⟨Z1112,(R Z5398 u90 90),Z1112,Z1112⟩,⟨(R Z2080 u120 120),(R Z6036 u75 75),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z3048 121),Z6919,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4933 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u76 Z1426 76),Z5509,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2313,(R (R Z6324 u16 16) u80 80),Z2313,Z2313⟩,⟨Z3378,(R Z7247 u75 75),Z3378,Z3378⟩⟩,⟨⟨Z599,Z5040,Z599,Z599⟩,⟨(R u65 Z1703 65),Z5636,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2556 u117 117),Z6515,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3642,(R (R (R Z7448 u16 16) u28 28) u80 80),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z854 65),Z5296,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1919,(R (R Z5788 u63 63) u127 127),Z1919,Z1919⟩,⟨(R (R Z2821 u117 117) u120 120),Z6727,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3861,Z7618,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4420 u63 63) u127 127),Z88,Z88⟩,⟨(R u7 Z1137 7),Z5424,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,Z6100,Z2151,Z2151⟩,⟨Z3119,(R Z6957 u52 52),Z3119,Z3119⟩⟩,⟨⟨(R u71 Z363 71),Z4959,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1498,(R Z5538 u117 117),Z1498,Z1498⟩,⟨(R u126 Z2386 126),Z6380,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3445,(R (R Z7301 u16 16) u80 80),Z3445,Z3445⟩⟩,⟨⟨Z637,(R Z5198 u90 90),Z637,Z637⟩,⟨(R Z1791 u43 43),Z5670,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2630,(R Z6560 u28 28),Z2630,Z2630⟩,⟨Z3710,(R (R Z7470 u16 16) u80 80),Z3710,Z3710⟩⟩,⟨⟨(R Z913 u84 84),(R Z5322 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1949 u46 46),(R Z5843 u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 Z2894 56),(R (R Z6786 u16 16) u80 80),(R u56 Z2894 56),(R u56 Z2894 56)⟩,⟨Z4062,Z7698,Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4585 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5454,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u107 Z2236 107),(R (R Z6195 u28 28) u75 75),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3201 126),Z7057,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z440,Z4979,Z440,Z440⟩,⟨(R Z1578 u63 63),Z5566,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u107 Z2440 107),Z6430,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3522,Z7388,Z3522,Z3522⟩⟩,⟨⟨(R Z700 u80 80),Z5222,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1831,Z5715,Z1831,Z1831⟩,⟨Z2665,(R Z6612 u98 98),Z2665,Z2665⟩,⟨Z3764,(R Z7512 u28 28),Z3764,Z3764⟩⟩,⟨⟨(R u20 Z976 20),(R Z5344 u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1992 7),Z5930,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),Z6825,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4239 u117 117),(R (R Z7741 u28 28) u98 98),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4316,(R Z7803 u98 98),(R u65 Z25 65)⟩,⟨Z1082,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1082,Z1082⟩,⟨(R u56 Z2047 56),Z6004,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6874,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z294,(R (R Z4708 u63 63) u127 127),Z294,Z294⟩,⟨Z1358,Z5488,Z1358,Z1358⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6272,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3331,(R Z7156 u52 52),Z3331,Z3331⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z5017 u117 117),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R Z1655 u80 80),Z5610,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u57 Z2512 57),Z6492,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3609,(R (R Z7433 u16 16) u80 80),Z3609,Z3609⟩⟩,⟨⟨(R u1 Z825 1),(R Z5264 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1876,(R (R Z5767 u63 63) u127 127),Z1876,Z1876⟩,⟨(R u62 Z2777 62),Z6675,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3828,Z7587,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4368 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1116,(R Z5403 u90 90),Z1116,Z1116⟩,⟨(R u57 Z2089 57),Z6052,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,Z6926,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z327 71),(R Z4939 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5515,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2320 u46 46),(R (R Z6334 u16 16) u80 80),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3385,(R Z7264 u75 75),Z3385,Z3385⟩⟩,⟨⟨Z615,Z5045,Z615,Z615⟩,⟨Z1717,Z5641,Z1717,Z1717⟩,⟨(R Z2582 u52 52),(R Z6526 u52 52),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3651,(R (R Z7454 u16 16) u80 80),Z3651,Z3651⟩⟩,⟨⟨(R u20 Z866 20),(R (R Z5302 u63 63) u127 127),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1923 u117 117),Z5821,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u56 Z2831 56),Z6741,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3866,Z7636,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4500 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1145 7),Z5429,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2162 u46 46),Z6142,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6993 u28 28) u98 98),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4964,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1536 126),Z5544,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2393 126),Z6398,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3454,Z7314,Z3454,Z3454⟩⟩,⟨⟨Z650,(R (R Z5204 u90 90) u117 117),Z650,Z650⟩,⟨(R u107 Z1799 107),(R (R Z5686 u63 63) u127 127),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2642,(R Z6572 u98 98),Z2642,Z2642⟩,⟨Z3733,(R (R (R Z7477 u16 16) u52 52) u80 80),Z3733,Z3733⟩⟩,⟨⟨Z917,(R Z5327 u90 90),Z917,Z917⟩,⟨(R Z1971 u98 98),(R (R Z5852 u63 63) u127 127),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R (R Z6791 u16 16) u52 52) u80 80),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩,⟨Z4095,(R Z7708 u98 98),Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4646 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1239 57),Z5459,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 (R Z2240 u75 75) 107),(R Z6212 u75 75),(R u107 (R Z2240 u75 75) 107),(R u107 (R Z2240 u75 75) 107)⟩,⟨(R u126 Z3205 126),(R (R (R Z7074 u16 16) u80 80) u98 98),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z457,Z4986,Z457,Z457⟩,⟨Z1585,(R Z5573 u117 117),Z1585,Z1585⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6442 u52 52),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3534,(R (R (R Z7403 u16 16) u80 80) u98 98),Z3534,Z3534⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z5234 u63 63) u127 127),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1850,(R (R Z5731 u63 63) u127 127),Z1850,Z1850⟩,⟨Z2706,(R (R Z6622 u52 52) u98 98),Z2706,Z2706⟩,⟨Z3782,Z7518,Z3782,Z3782⟩⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R Z5348 u90 90) u117 117),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u7 Z1997 7),(R Z5962 u75 75),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),(R Z6837 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4254 u90 90),(R (R Z7745 u28 28) u98 98),(R Z4254 u90 90),(R Z4254 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4284 u90 90),(R Z7754 u28 28),(R u1 Z7 1)⟩,⟨Z1046,(R Z5355 u90 90),Z1046,Z1046⟩,⟨(R u71 Z2016 71),(R (R Z5972 u16 16) u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2956 121),(R Z6845 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z268,(R (R Z4670 u63 63) u127 127),Z268,Z268⟩,⟨(R u121 Z1276 121),Z5466,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2256,(R Z6232 u75 75),Z2256,Z2256⟩,⟨(R u126 Z3210 126),(R (R Z7081 u16 16) u80 80),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u76 Z467 76),Z4995,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5582 u117 117),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2488,Z6452,Z2488,Z2488⟩,⟨Z3569,(R (R Z7412 u16 16) u80 80),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z722 7),Z5247,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1862,Z5741,Z1862,Z1862⟩,⟨(R (R Z2718 u84 84) u120 120),Z6638,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3789,(R (R Z7529 u28 28) u52 52),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4328,(R Z7812 u98 98),(R u65 Z30 65)⟩,⟨(R Z1102 u30 30),(R Z5390 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2061,Z6014,Z2061,Z2061⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6886 u16 16) u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1378,(R Z5495 u117 117),Z1378,Z1378⟩,⟨(R u76 Z2284 76),(R (R Z6300 u16 16) u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3341,(R (R (R Z7195 u16 16) u75 75) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z592 76),Z5031,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1663 1),Z5625,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2524 57),Z6500,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3615,(R (R Z7438 u16 16) u80 80),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z840 65),Z5275,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1894,(R Z5775 u117 117),Z1894,Z1894⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6688,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3835,(R Z7596 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4396,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1124,(R (R Z5413 u90 90) u117 117),Z1124,Z1124⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6076,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3102,(R (R (R Z6938 u16 16) u80 80) u98 98),Z3102,Z3102⟩⟩,⟨⟨(R u7 Z335 7),(R Z4950 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1472 u30 30),Z5522,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2344,Z6356,Z2344,Z2344⟩,⟨Z3422,(R Z7283 u75 75),Z3422,Z3422⟩⟩,⟨⟨Z625,(R Z5052 u117 117),Z625,Z625⟩,⟨Z1730,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1730,Z1730⟩,⟨Z2599,(R Z6536 u28 28),Z2599,Z2599⟩,⟨Z3674,(R (R (R Z7463 u16 16) u80 80) u98 98),Z3674,Z3674⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z5312 u63 63) u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1931,(R (R Z5831 u63 63) u127 127),Z1931,Z1931⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6774,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨Z3876,(R Z7688 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4528,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1193 20),Z5443,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2187 u98 98),(R Z6172 u75 75),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u62 Z3181 62),(R Z7007 u52 52),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4969,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1554,(R (R Z5550 u63 63) u127 127),Z1554,Z1554⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6412 u28 28),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3503,Z7338,Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z5211,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1819,(R (R Z5697 u63 63) u127 127),Z1819,Z1819⟩,⟨Z2649,Z6592,Z2649,Z2649⟩,⟨Z3741,(R (R Z7485 u16 16) u80 80),Z3741,Z3741⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z5334 u90 90),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z1976 u98 98),(R (R Z5862 u63 63) u127 127),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u57 Z2940 57),Z6801,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4194,Z7718,Z4194,Z4194⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4306 u90 90),(R Z7765 u28 28),(R u1 Z18 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5361 u90 90),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u71 Z2022 71),Z5986,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2960 121),(R Z6856 u98 98),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z287,(R (R Z4691 u63 63) u127 127),Z287,Z287⟩,⟨(R Z1282 u90 90),Z5471,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u107 Z2271 107),Z6248,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7118 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5001 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5591,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2502 u80 80),Z6468,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3575,(R (R Z7418 u16 16) u80 80),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z746 71),(R Z5254 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1866 u98 98),(R Z5748 u117 117),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2735,Z6650,Z2735,Z2735⟩,⟨Z3806,Z7557,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4350,Z7823,(R u65 Z34 65)⟩,⟨Z1108,(R Z5395 u90 90),Z1108,Z1108⟩,⟨Z2074,(R Z6024 u52 52),Z2074,Z2074⟩,⟨(R u57 Z3033 57),(R Z6916 u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4922,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1391 u75 75),(R (R Z5502 u63 63) u127 127),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u76 Z2288 76),(R (R (R Z6312 u16 16) u28 28) u80 80),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3372,(R (R Z7205 u28 28) u75 75),Z3372,Z3372⟩⟩,⟨⟨(R u76 (R Z596 u75 75) 76),Z5036,(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨(R u65 Z1698 65),Z5632,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),Z6508,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,(R (R Z7443 u16 16) u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z849 65),(R Z5288 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,(R (R Z5782 u63 63) u127 127),Z1899,Z1899⟩,⟨(R u126 Z2815 126),Z6708,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3858,Z7613,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4408 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1128,Z5419,Z1128,Z1128⟩,⟨(R u121 Z2128 121),Z6092,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3116,(R (R Z6945 u16 16) u80 80),Z3116,Z3116⟩⟩,⟨⟨(R u7 Z341 7),Z4955,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1495,(R Z5528 u117 117),Z1495,Z1495⟩,⟨(R u126 Z2380 126),(R Z6364 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3428,(R (R Z7295 u16 16) u80 80),Z3428,Z3428⟩⟩,⟨⟨Z631,(R Z5195 u90 90),Z631,Z631⟩,⟨Z1788,Z5661,Z1788,Z1788⟩,⟨(R Z2611 u98 98),(R Z6548 u28 28),(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3696,(R (R (R Z7467 u16 16) u80 80) u98 98),Z3696,Z3696⟩⟩,⟨⟨Z909,(R Z5319 u90 90),Z909,Z909⟩,⟨Z1943,Z5838,Z1943,Z1943⟩,⟨(R u56 Z2881 56),(R (R Z6782 u16 16) u80 80),(R u56 Z2881 56),(R u56 Z2881 56)⟩,⟨Z3881,(R (R Z7695 u28 28) u52 52),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4551 u63 63) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5450 u117 117),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u107 Z2220 107),(R Z6188 u75 75),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 Z3198 126),(R (R (R Z7038 u16 16) u75 75) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4975 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1564,(R Z5562 u117 117),Z1564,Z1564⟩,⟨(R u107 Z2432 107),Z6422,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3517,(R Z7372 u98 98),Z3517,Z3517⟩⟩,⟨⟨Z685,(R Z5218 u117 117),Z685,Z685⟩,⟨Z1825,(R (R Z5707 u63 63) u127 127),Z1825,Z1825⟩,⟨Z2660,(R Z6604 u98 98),Z2660,Z2660⟩,⟨Z3760,(R Z7499 u52 52),Z3760,Z3760⟩⟩,⟨⟨(R Z969 u87 87),(R Z5340 u90 90),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1986 7),Z5890,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2944 57),Z6811,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z4216,(R Z7728 u52 52),Z4216,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7798 u98 98),(R u65 Z22 65)⟩,⟨Z1076,(R Z5366 u90 90),Z1076,Z1076⟩,⟨Z2041,Z5996,Z2041,Z2041⟩,⟨(R u121 Z2964 121),Z6864,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z291,Z4704,Z291,Z291⟩,⟨(R Z1312 u28 28),Z5483,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6260,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3323,(R Z7147 u98 98),Z3323,Z3323⟩⟩,⟨⟨(R Z514 u12 12),Z5014,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1650,Z5603,Z1650,Z1650⟩,⟨(R Z2506 u80 80),Z6484,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3593,(R (R (R Z7424 u16 16) u28 28) u80 80),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z817 1),Z5261,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1870 u98 98),Z5762,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2744,Z6664,Z2744,Z2744⟩,⟨Z3823,(R Z7578 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4362,(R Z7844 u52 52),(R u1 Z38 1)⟩,⟨Z1113,(R (R Z5399 u90 90) u117 117),Z1113,Z1113⟩,⟨(R Z2081 u120 120),Z6040,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6920,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4935,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1427,Z5511,Z1427,Z1427⟩,⟨(R Z2316 u46 46),(R (R Z6328 u16 16) u80 80),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3380,(R (R Z7250 u28 28) u75 75),Z3380,Z3380⟩⟩,⟨⟨Z603,(R (R Z5041 u63 63) u127 127),Z603,Z603⟩,⟨(R u65 Z1704 65),(R (R Z5637 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,Z6516,Z2560,Z2560⟩,⟨Z3644,(R (R (R Z7449 u16 16) u28 28) u80 80),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5297 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1920 u117 117),Z5817,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2825,(R Z6729 u52 52),Z2825,Z2825⟩,⟨Z3862,Z7623,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4466 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),Z5425,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2157 u46 46),(R (R Z6112 u16 16) u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3120,(R Z6969 u52 52),Z3120,Z3120⟩⟩,⟨⟨(R u71 Z364 71),Z4960,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1499,Z5540,Z1499,Z1499⟩,⟨(R u126 Z2388 126),Z6384,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3446,(R (R Z7303 u16 16) u80 80),Z3446,Z3446⟩⟩,⟨⟨Z646,(R Z5200 u90 90),Z646,Z646⟩,⟨(R u107 Z1793 107),(R (R Z5671 u63 63) u127 127),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2632,(R (R Z6562 u28 28) u52 52),Z2632,Z2632⟩,⟨Z3712,(R (R Z7473 u16 16) u80 80),Z3712,Z3712⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5323 u90 90) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1954,(R (R Z5846 u63 63) u127 127),Z1954,Z1954⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R Z6787 u16 16) u80 80),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,⟨Z4064,Z7701,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4586 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z5456,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u107 (R Z2237 u75 75) 107),(R (R Z6196 u28 28) u75 75),(R u107 (R Z2237 u75 75) 107),(R u107 (R Z2237 u75 75) 107)⟩,⟨(R u126 Z3202 126),(R (R Z7070 u16 16) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z446,Z4983,Z446,Z446⟩,⟨(R Z1579 u63 63),(R Z5568 u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2451 u127 127),Z6432,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3524,(R Z7390 u52 52),Z3524,Z3524⟩⟩,⟨⟨(R Z701 u80 80),Z5227,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1833,(R (R Z5716 u63 63) u127 127),Z1833,Z1833⟩,⟨Z2694,(R Z6614 u98 98),Z2694,Z2694⟩,⟨Z3776,Z7513,Z3776,Z3776⟩⟩,⟨⟨(R u20 Z982 20),(R Z5345 u90 90),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1993 7),(R Z5947 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2948 57),(R Z6829 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4240 u117 117),(R (R Z7742 u28 28) u98 98),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4322,(R (R Z7806 u52 52) u98 98),(R u65 Z26 65)⟩,⟨Z1088,(R Z5375 u90 90),Z1088,Z1088⟩,⟨(R u56 Z2049 56),Z6008,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6876 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z295,(R Z4714 u117 117),Z295,Z295⟩,⟨Z1360,Z5489,Z1360,Z1360⟩,⟨Z2279,Z6276,Z2279,Z2279⟩,⟨Z3333,Z7167,Z3333,Z3333⟩⟩,⟨⟨(R Z519 u43 43),Z5019,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1656 u80 80),Z5611,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u57 Z2515 57),(R Z6493 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3610,(R (R (R Z7434 u16 16) u28 28) u80 80),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z827 1),Z5266,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1879,Z5769,Z1879,Z1879⟩,⟨(R u62 Z2780 62),Z6676,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3829,(R (R Z7589 u28 28) u98 98),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4376,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1118,(R Z5406 u90 90),Z1118,Z1118⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6056,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6930 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4944 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1447,Z5516,Z1447,Z1447⟩,⟨Z2325,(R (R Z6340 u16 16) u80 80),Z2325,Z2325⟩,⟨Z3386,(R (R Z7267 u75 75) u98 98),Z3386,Z3386⟩⟩,⟨⟨Z618,(R (R Z5046 u63 63) u127 127),Z618,Z618⟩,⟨Z1723,(R (R Z5642 u63 63) u127 127),Z1723,Z1723⟩,⟨(R Z2584 u52 52),(R Z6527 u52 52),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3663,(R (R Z7455 u16 16) u80 80),Z3663,Z3663⟩⟩,⟨⟨Z869,(R Z5303 u117 117),Z869,Z869⟩,⟨Z1924,(R (R Z5822 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u56 Z2832 56),Z6743,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3868,(R Z7641 u52 52),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4510 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5430 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2175,Z6148,Z2175,Z2175⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6994 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4965 u63 63) u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u126 Z1541 126),Z5545,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2394 126),Z6400,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3456,Z7316,Z3456,Z3456⟩⟩,⟨⟨Z651,(R Z5206 u90 90),Z651,Z651⟩,⟨(R u107 Z1805 107),(R Z5689 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2643,Z6576,Z2643,Z2643⟩,⟨Z3735,(R (R Z7478 u16 16) u80 80),Z3735,Z3735⟩⟩,⟨⟨(R u20 Z921 20),(R Z5328 u90 90),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R Z1972 u98 98),(R Z5853 u117 117),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u57 Z2935 57),(R (R Z6792 u16 16) u80 80),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R Z4108 u117 117),Z7713,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4647 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1242 57),(R Z5460 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z6216 u75 75),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R u126 Z3206 126),(R (R Z7075 u16 16) u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z458,(R Z4987 u117 117),Z458,Z458⟩,⟨Z1591,Z5575,Z1591,Z1591⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z6443 u52 52),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3563,(R (R Z7404 u16 16) u80 80),Z3563,Z3563⟩⟩,⟨⟨Z705,Z5241,Z705,Z705⟩,⟨Z1851,(R Z5734 u117 117),Z1851,Z1851⟩,⟨(R Z2713 u120 120),(R Z6626 u98 98),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3783,(R Z7520 u52 52),Z3783,Z3783⟩⟩,⟨⟨Z1023,(R Z5350 u90 90),Z1023,Z1023⟩,⟨(R u71 Z2007 71),(R Z5964 u75 75),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2952 121),(R (R Z6840 u28 28) u98 98),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4256 u90 90),(R Z7749 u28 28),(R Z4256 u90 90),(R Z4256 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4288 u90 90),(R (R Z7757 u28 28) u52 52),(R u1 Z15 1)⟩,⟨Z1047,(R Z5356 u90 90),Z1047,Z1047⟩,⟨(R u71 Z2018 71),Z5976,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),(R (R Z6846 u28 28) u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z269,(R (R Z4671 u63 63) u127 127),Z269,Z269⟩,⟨(R u121 Z1277 121),Z5467,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2259,(R (R Z6236 u16 16) u80 80),Z2259,Z2259⟩,⟨(R u126 Z3302 126),Z7091,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4996,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1606,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1606,Z1606⟩,⟨Z2491,(R Z6455 u28 28),Z2491,Z2491⟩,⟨Z3570,(R (R (R Z7413 u16 16) u28 28) u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z723 7),Z5248,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1863,(R (R Z5742 u63 63) u127 127),Z1863,Z1863⟩,⟨Z2723,Z6644,Z2723,Z2723⟩,⟨Z3801,(R Z7541 u98 98),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4340,(R (R Z7813 u52 52) u98 98),(R u65 Z31 65)⟩,⟨Z1103,(R Z5391 u90 90),Z1103,Z1103⟩,⟨Z2067,Z6016,Z2067,Z2067⟩,⟨Z3018,(R Z6901 u75 75),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4730 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1388 u75 75),Z5497,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2285,(R (R Z6304 u16 16) u80 80),Z2285,Z2285⟩,⟨Z3351,(R (R (R Z7196 u16 16) u75 75) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R (R u76 (R Z593 u75 75) 76) u80 80),(R Z5032 u117 117),(R (R u76 (R Z593 u75 75) 76) u80 80),(R (R u76 (R Z593 u75 75) 76) u80 80)⟩,⟨(R u1 Z1666 1),Z5626,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2525 57),(R Z6502 u98 98),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3616,(R (R Z7439 u16 16) u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5276 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1895,Z5777,Z1895,Z1895⟩,⟨(R u62 Z2789 62),(R Z6694 u52 52),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3837,(R Z7605 u98 98),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4400,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1125,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1125,Z1125⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6080,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3106,(R (R Z6939 u16 16) u80 80),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1485,Z5524,Z1485,Z1485⟩,⟨Z2345,Z6358,Z2345,Z2345⟩,⟨Z3424,(R Z7286 u75 75),Z3424,Z3424⟩⟩,⟨⟨Z626,(R (R (R Z5053 u63 63) u117 117) u127 127),Z626,Z626⟩,⟨Z1735,(R (R Z5652 u63 63) u127 127),Z1735,Z1735⟩,⟨(R Z2607 u98 98),(R (R Z6538 u28 28) u98 98),(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3675,(R (R (R Z7464 u16 16) u80 80) u98 98),Z3675,Z3675⟩⟩,⟨⟨Z882,(R Z5315 u90 90),Z882,Z882⟩,⟨Z1934,(R Z5833 u117 117),Z1934,Z1934⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6775,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3877,(R (R Z7689 u28 28) u98 98),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4539 u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5444,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2188 u98 98),(R (R (R Z6176 u16 16) u75 75) u80 80),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7018,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4971,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1555,Z5559,Z1555,Z1555⟩,⟨(R u107 Z2428 107),Z6416,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3509,(R Z7356 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5212,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1820,(R (R Z5701 u63 63) u127 127),Z1820,Z1820⟩,⟨Z2655,(R Z6596 u52 52),Z2655,Z2655⟩,⟨Z3754,Z7489,Z3754,Z3754⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5335 u90 90),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1977,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1977,Z1977⟩,⟨(R u57 Z2941 57),Z6802,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4196,Z7723,Z4196,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4308 u90 90),(R (R Z7768 u28 28) u52 52),(R u65 Z19 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R (R Z5362 u63 63) u90 90) u127 127),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u71 Z2023 71),Z5988,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),(R Z6858 u98 98),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z288,(R (R Z4692 u63 63) u127 127),Z288,Z288⟩,⟨Z1296,(R (R Z5472 u63 63) u127 127),Z1296,Z1296⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6252,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3319,Z7121,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z481 76),(R Z5008 u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1633,Z5596,Z1633,Z1633⟩,⟨(R Z2503 u80 80),Z6472,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3579,(R (R Z7419 u16 16) u80 80),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z751 71),Z5256,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1867 u98 98),(R (R (R Z5749 u63 63) u117 117) u127 127),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2740,Z6652,Z2740,Z2740⟩,⟨Z3808,(R Z7559 u52 52),Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z35,Z4352,Z7827,Z35⟩,⟨Z1109,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1109,Z1109⟩,⟨(R Z2077 u120 120),Z6026,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3046 121),(R (R Z6917 u16 16) u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4924,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1392 u75 75),(R (R (R Z5505 u63 63) u117 117) u127 127),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2295,(R (R Z6316 u16 16) u80 80),Z2295,Z2295⟩,⟨Z3373,(R (R Z7238 u28 28) u75 75),Z3373,Z3373⟩⟩,⟨⟨(R (R u76 (R Z597 u75 75) 76) u80 80),Z5037,(R (R u76 (R Z597 u75 75) 76) u80 80),(R (R u76 (R Z597 u75 75) 76) u80 80)⟩,⟨(R u65 Z1700 65),Z5633,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),Z6512,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3632,(R (R (R Z7446 u16 16) u28 28) u80 80),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5291 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,(R Z5784 u117 117),Z1902,Z1902⟩,⟨(R u126 Z2816 126),(R Z6710 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3859,Z7614,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4416,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),Z5420,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,(R Z6095 u52 52),Z2136,Z2136⟩,⟨Z3117,(R Z6949 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z344 7),Z4956,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1496,Z5530,Z1496,Z1496⟩,⟨(R u126 Z2382 126),Z6368,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3430,(R (R Z7298 u16 16) u80 80),Z3430,Z3430⟩⟩,⟨⟨Z632,(R Z5196 u90 90),Z632,Z632⟩,⟨(R Z1789 u43 43),(R (R Z5662 u63 63) u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2612 u98 98),(R Z6552 u28 28),(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3707,(R (R Z7468 u16 16) u80 80),Z3707,Z3707⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5320 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1945 u46 46),(R Z5839 u117 117),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u56 Z2882 56),(R (R (R Z6783 u16 16) u28 28) u80 80),(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z4056,(R Z7696 u28 28),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4576 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1222,Z5452,Z1222,Z1222⟩,⟨(R u107 Z2226 107),(R Z6190 u75 75),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3199 126),(R Z7049 u75 75),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4977,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1574,Z5564,Z1574,Z1574⟩,⟨(R u107 Z2434 107),Z6424,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3519,(R (R Z7375 u52 52) u98 98),Z3519,Z3519⟩⟩,⟨⟨Z696,Z5220,Z696,Z696⟩,⟨Z1827,Z5712,Z1827,Z1827⟩,⟨Z2661,(R Z6610 u98 98),Z2661,Z2661⟩,⟨Z3762,Z7503,Z3762,Z3762⟩⟩,⟨⟨(R u20 Z971 20),(R Z5341 u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1987 7),Z5899,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),Z6813,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4224,Z7729,Z4224,Z4224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4312 u63 63) u90 90) u127 127),(R Z7799 u98 98),(R u65 Z23 65)⟩,⟨Z1077,(R (R Z5369 u90 90) u117 117),Z1077,Z1077⟩,⟨(R u56 Z2042 56),(R Z5998 u98 98),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2965,Z6865,Z2965,Z2965⟩⟩,⟨⟨Z292,(R (R Z4706 u63 63) u127 127),Z292,Z292⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5484 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2276 107),(R Z6264 u98 98),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3325,Z7153,Z3325,Z3325⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z5015,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R Z1653 u80 80),Z5606,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2507,(R Z6486 u52 52),Z2507,Z2507⟩,⟨Z3595,(R (R Z7427 u16 16) u80 80),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z821 1),Z5262,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1871,Z5763,Z1871,Z1871⟩,⟨Z2772,(R Z6668 u52 52),Z2772,Z2772⟩,⟨Z3826,Z7582,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4364,(R Z7848 u52 52),(R u1 Z39 1)⟩,⟨Z1114,(R Z5401 u90 90),Z1114,Z1114⟩,⟨(R Z2082 u120 120),(R (R Z6044 u16 16) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z3059 121),Z6921,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4937 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u76 Z1430 76),Z5513,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2318 u46 46),(R (R Z6332 u16 16) u80 80),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3382,(R (R Z7252 u28 28) u75 75),Z3382,Z3382⟩⟩,⟨⟨Z606,Z5042,Z606,Z606⟩,⟨(R Z1706 u98 98),Z5638,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2579,Z6519,Z2579,Z2579⟩,⟨Z3645,(R (R (R (R Z7451 u16 16) u28 28) u52 52) u80 80),Z3645,Z3645⟩⟩,⟨⟨Z859,(R Z5299 u117 117),Z859,Z859⟩,⟨(R Z1921 u117 117),Z5818,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u56 Z2826 56),(R (R Z6733 u16 16) u80 80),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3863,Z7627,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4467 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),Z5426,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2159 u46 46),Z6120,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3121,(R Z6980 u52 52),Z3121,Z3121⟩⟩,⟨⟨(R u71 Z366 71),Z4961,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 Z1530 126),(R (R Z5541 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2390 126),Z6392,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3451,Z7308,Z3451,Z3451⟩⟩,⟨⟨Z647,(R Z5201 u90 90),Z647,Z647⟩,⟨(R u107 Z1796 107),Z5680,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2635 u52 52),(R (R Z6564 u28 28) u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3713,(R (R Z7474 u16 16) u80 80),Z3713,Z3713⟩⟩,⟨⟨(R Z915 u90 90),(R Z5325 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1965,(R Z5848 u117 117),Z1965,Z1965⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R Z6788 u16 16) u80 80),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,⟨Z4068,(R Z7705 u98 98),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4587 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z5457,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u107 (R Z2238 u75 75) 107),(R Z6200 u75 75),(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩,⟨(R u126 Z3203 126),(R (R (R Z7072 u16 16) u28 28) u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z447,Z4984,Z447,Z447⟩,⟨Z1580,Z5570,Z1580,Z1580⟩,⟨Z2454,Z6436,Z2454,Z2454⟩,⟨Z3530,(R (R Z7398 u16 16) u80 80),Z3530,Z3530⟩⟩,⟨⟨(R Z702 u80 80),(R Z5231 u117 117),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1836,Z5727,Z1836,Z1836⟩,⟨Z2695,(R Z6616 u98 98),Z2695,Z2695⟩,⟨Z3778,Z7516,Z3778,Z3778⟩⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5346 u90 90),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u7 Z1995 7),Z5956,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2949 121),Z6832,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4248,(R (R Z7743 u28 28) u98 98),Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4325,(R Z7808 u98 98),(R u65 Z27 65)⟩,⟨(R Z1098 u30 30),(R Z5377 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2052,Z6010,Z2052,Z2052⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6877,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z296,(R Z4716 u117 117),Z296,Z296⟩,⟨(R Z1363 u28 28),(R Z5490 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2281 76),(R Z6288 u52 52),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3335,(R (R (R Z7173 u16 16) u75 75) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5020 u63 63) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1657 u80 80),(R Z5613 u117 117),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u57 Z2518 57),(R Z6494 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3611,(R (R Z7435 u16 16) u80 80),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5267 u63 63) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1885,(R Z5770 u117 117),Z1885,Z1885⟩,⟨(R u62 Z2781 62),Z6680,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3830,(R Z7590 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4380,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1119,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1119,Z1119⟩,⟨(R u121 Z2115 121),Z6058,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z6934 u16 16) u80 80),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4945 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1461,(R Z5517 u117 117),Z1461,Z1461⟩,⟨Z2336,(R (R (R Z6342 u16 16) u52 52) u80 80),Z2336,Z2336⟩,⟨Z3388,(R (R Z7271 u75 75) u98 98),Z3388,Z3388⟩⟩,⟨⟨Z620,(R Z5047 u117 117),Z620,Z620⟩,⟨Z1724,(R Z5643 u117 117),Z1724,Z1724⟩,⟨Z2585,(R Z6528 u52 52),Z2585,Z2585⟩,⟨Z3665,(R (R Z7456 u16 16) u80 80),Z3665,Z3665⟩⟩,⟨⟨(R u20 Z875 20),(R (R Z5306 u63 63) u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1925,(R Z5824 u117 117),Z1925,Z1925⟩,⟨Z2837,(R (R (R Z6749 u16 16) u75 75) u80 80),Z2837,Z2837⟩,⟨Z3873,(R Z7648 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4511 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1148 7),Z5432,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2183 u98 98),Z6152,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6995 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z387,Z4966,Z387,Z387⟩,⟨(R u126 Z1542 126),Z5546,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2401,Z6404,Z2401,Z2401⟩,⟨Z3458,(R Z7322 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z652,(R (R (R Z5207 u63 63) u90 90) u127 127),Z652,Z652⟩,⟨(R u107 Z1808 107),Z5691,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2645,Z6580,Z2645,Z2645⟩,⟨Z3737,(R (R Z7479 u16 16) u80 80),Z3737,Z3737⟩⟩,⟨⟨(R u20 Z926 20),(R Z5330 u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1973 u98 98),(R (R Z5856 u63 63) u127 127),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u57 Z2936 57),Z6797,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z4116,Z7714,Z4116,Z4116⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4648 u63 63) u127 127),Z247,Z247⟩,⟨(R u57 Z1245 57),Z5462,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2242,(R Z6224 u75 75),Z2242,Z2242⟩,⟨(R u126 Z3207 126),(R (R Z7076 u16 16) u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z459,Z4989,Z459,Z459⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R Z5576 u63 63) u127 127),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6444 u52 52),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3564,(R (R Z7405 u16 16) u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z716 7),(R Z5243 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1852,Z5736,Z1852,Z1852⟩,⟨(R (R Z2714 u84 84) u120 120),Z6632,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3784,(R Z7522 u28 28),Z3784,Z3784⟩⟩,⟨⟨Z1030,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1030,Z1030⟩,⟨(R u71 Z2010 71),Z5966,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2953 121),(R Z6841 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4260 u90 90),(R Z7750 u28 28),(R Z4260 u90 90),(R Z4260 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4296 u90 90),(R Z7759 u28 28),(R u1 Z16 1)⟩,⟨Z1049,(R Z5357 u90 90),Z1049,Z1049⟩,⟨(R u71 Z2019 71),Z5980,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2958 121),(R Z6847 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z270,Z4688,Z270,Z270⟩,⟨(R u121 Z1279 121),Z5468,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2269 107),Z6240,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3303 126),Z7100,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z473,Z4997,Z473,Z473⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5586 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2497,(R Z6456 u28 28),Z2497,Z2497⟩,⟨Z3572,(R (R Z7416 u16 16) u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z725 7),Z5250,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1864,(R Z5743 u117 117),Z1864,Z1864⟩,⟨Z2729,(R Z6646 u52 52),Z2729,Z2729⟩,⟨Z3803,Z7548,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4346,(R (R Z7815 u52 52) u98 98),(R u65 Z32 65)⟩,⟨Z1105,(R Z5392 u90 90),Z1105,Z1105⟩,⟨Z2069,Z6020,Z2069,Z2069⟩,⟨(R u57 Z3020 57),(R (R (R Z6902 u16 16) u75 75) u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4731 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1389,(R (R Z5498 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u76 Z2286 76),(R (R Z6308 u16 16) u80 80),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3353,(R (R (R Z7198 u16 16) u75 75) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R (R u76 (R Z594 u75 75) 76) u80 80),Z5034,(R (R u76 (R Z594 u75 75) 76) u80 80),(R (R u76 (R Z594 u75 75) 76) u80 80)⟩,⟨(R u1 Z1672 1),Z5630,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),(R Z6504 u98 98),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3618,(R (R Z7440 u16 16) u80 80),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z845 65),Z5285,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1897,(R (R Z5778 u63 63) u127 127),Z1897,Z1897⟩,⟨(R u62 Z2790 62),Z6700,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3839,(R Z7607 u98 98),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4404,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1126,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1126,Z1126⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6084,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3114,(R (R Z6940 u16 16) u80 80),Z3114,Z3114⟩⟩,⟨⟨(R u7 Z338 7),Z4953,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1487,Z5525,Z1487,Z1487⟩,⟨Z2346,Z6359,Z2346,Z2346⟩,⟨Z3425,(R Z7289 u75 75),Z3425,Z3425⟩⟩,⟨⟨Z628,(R (R Z5056 u63 63) u127 127),Z628,Z628⟩,⟨Z1765,Z5658,Z1765,Z1765⟩,⟨Z2608,(R Z6542 u28 28),Z2608,Z2608⟩,⟨Z3677,(R (R (R Z7465 u16 16) u80 80) u98 98),Z3677,Z3677⟩⟩,⟨⟨Z883,(R Z5316 u90 90),Z883,Z883⟩,⟨Z1936,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1936,Z1936⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R Z6779 u16 16) u80 80),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨Z3878,(R Z7690 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4540 u117 117),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u56 Z1197 56),Z5446,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u107 Z2216 107),(R Z6180 u75 75),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 Z3195 126),Z7027,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4972,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1556,Z5560,Z1556,Z1556⟩,⟨Z2429,(R Z6418 u98 98),Z2429,Z2429⟩,⟨Z3512,(R Z7357 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z5215,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1822,(R Z5703 u117 117),Z1822,Z1822⟩,⟨Z2658,Z6600,Z2658,Z2658⟩,⟨Z3756,(R Z7491 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R Z967 u84 84),(R Z5338 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1981 7),(R (R Z5868 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2942 57),(R Z6804 u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z4200,Z7726,Z4200,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4309 u63 63) u90 90) u127 127),(R Z7771 u98 98),(R u65 Z20 65)⟩,⟨(R Z1074 u117 117),(R Z5363 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2024,(R Z5990 u28 28),Z2024,Z2024⟩,⟨(R u121 Z2962 121),(R Z6859 u98 98),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z289,(R Z4696 u117 117),Z289,Z289⟩,⟨(R (R Z1310 u28 28) u30 30),Z5481,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2273 107),(R Z6255 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3321,(R Z7130 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z484,Z5010,Z484,Z484⟩,⟨Z1637,(R (R Z5597 u63 63) u127 127),Z1637,Z1637⟩,⟨(R Z2504 u80 80),Z6476,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3589,(R (R (R Z7421 u16 16) u52 52) u80 80),Z3589,Z3589⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R (R Z5257 u63 63) u127 127),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨(R Z1868 u98 98),(R (R Z5752 u63 63) u127 127),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2741,Z6656,Z2741,Z2741⟩,⟨Z3809,(R Z7566 u52 52),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4354 u117 117),(R Z7842 u52 52),(R u1 Z36 1)⟩,⟨Z1110,(R Z5397 u90 90),Z1110,Z1110⟩,⟨(R Z2079 u120 120),Z6028,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6918,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4927,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1393 u75 75),(R (R Z5508 u63 63) u127 127),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2310,(R (R (R Z6320 u16 16) u80 80) u98 98),Z2310,Z2310⟩,⟨Z3375,(R Z7239 u75 75),Z3375,Z3375⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5038 u117 117),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u65 Z1701 65),(R Z5634 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),Z6514,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3635,(R (R (R Z7447 u16 16) u28 28) u80 80),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z853 65),(R Z5294 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1918 u117 117),(R (R (R Z5785 u63 63) u117 117) u127 127),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u126 Z2818 126),(R Z6712 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3860,Z7615,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4419 u63 63) u127 127),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u7 Z1135 7),Z5423,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2140,Z6098,Z2140,Z2140⟩,⟨Z3118,Z6954,Z3118,Z3118⟩⟩,⟨⟨(R u71 Z361 71),Z4958,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1497,(R (R Z5531 u63 63) u127 127),Z1497,Z1497⟩,⟨(R u126 Z2384 126),Z6376,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3443,(R (R Z7300 u16 16) u80 80),Z3443,Z3443⟩⟩,⟨⟨Z635,(R Z5197 u90 90),Z635,Z635⟩,⟨(R Z1790 u43 43),(R Z5668 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2613,(R Z6555 u28 28),Z2613,Z2613⟩,⟨Z3708,(R (R Z7469 u16 16) u80 80),Z3708,Z3708⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5321 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1948 u46 46),(R (R Z5842 u63 63) u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 Z2888 56),(R (R (R Z6785 u16 16) u80 80) u98 98),(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨(R Z4060 u90 90),(R Z7697 u98 98),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4582,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5453 u63 63) u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u107 Z2232 107),(R Z6192 u75 75),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3200 126),Z7054,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4978 u63 63) u127 127),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R Z1577 u63 63),(R (R Z5565 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u107 Z2438 107),Z6428,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3521,Z7383,Z3521,Z3521⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z5221 u63 63) u127 127),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1829,(R Z5713 u117 117),Z1829,Z1829⟩,⟨Z2663,(R Z6611 u98 98),Z2663,Z2663⟩,⟨Z3763,(R Z7510 u52 52),Z3763,Z3763⟩⟩,⟨⟨(R u20 Z973 20),(R Z5342 u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1990 7),Z5902,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),(R Z6816 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4228,(R Z7732 u52 52),Z4228,Z4228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4313,(R Z7800 u98 98),(R u65 Z24 65)⟩,⟨Z1079,(R Z5371 u90 90),Z1079,Z1079⟩,⟨(R u56 Z2044 56),Z6002,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6870,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z293,(R (R Z4707 u63 63) u127 127),Z293,Z293⟩,⟨Z1341,(R (R Z5487 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6268,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z3328,Z7155,Z3328,Z3328⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z5016,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1654,(R (R Z5607 u63 63) u127 127),Z1654,Z1654⟩,⟨(R u57 Z2509 57),(R Z6488 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,(R (R Z7428 u16 16) u80 80),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z823 1),Z5263,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1873,(R Z5764 u117 117),Z1873,Z1873⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6672,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3827,(R Z7586 u52 52),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4365 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1115,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1115,Z1115⟩,⟨Z2083,Z6048,Z2083,Z2083⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6923,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4938 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u76 Z1439 76),Z5514,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2319 u46 46),(R (R Z6333 u16 16) u80 80),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3384,(R (R Z7256 u28 28) u75 75),Z3384,Z3384⟩⟩,⟨⟨Z609,(R Z5043 u117 117),Z609,Z609⟩,⟨Z1713,(R Z5639 u117 117),Z1713,Z1713⟩,⟨(R Z2581 u52 52),Z6524,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3647,(R (R (R Z7453 u16 16) u80 80) u98 98),Z3647,Z3647⟩⟩,⟨⟨Z864,Z5301,Z864,Z864⟩,⟨(R Z1922 u117 117),(R Z5819 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u56 Z2828 56),(R Z6740 u98 98),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3864,(R Z7632 u52 52),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4474,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5427 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2161 u46 46),Z6136,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3124,(R Z6990 u52 52),Z3124,Z3124⟩⟩,⟨⟨(R u71 Z367 71),(R Z4962 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1535 126),Z5543,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2391 126),(R Z6394 u52 52),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3452,Z7309,Z3452,Z3452⟩⟩,⟨⟨Z649,(R Z5203 u90 90),Z649,Z649⟩,⟨Z1797,(R Z5683 u117 117),Z1797,Z1797⟩,⟨(R Z2637 u52 52),(R Z6566 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3715,(R (R Z7475 u16 16) u80 80),Z3715,Z3715⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5326 u63 63) u90 90) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1966,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1966,Z1966⟩,⟨(R (R u56 Z2902 56) u64 64),(R (R Z6789 u16 16) u80 80),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,⟨Z4093,(R Z7707 u98 98),Z4093,Z4093⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4636 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,Z5458,Z1235,Z1235⟩,⟨(R u107 (R Z2239 u75 75) 107),(R Z6208 u75 75),(R u107 (R Z2239 u75 75) 107),(R u107 (R Z2239 u75 75) 107)⟩,⟨(R u126 Z3204 126),(R (R Z7073 u16 16) u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z450,Z4985,Z450,Z450⟩,⟨Z1582,(R (R Z5571 u63 63) u127 127),Z1582,Z1582⟩,⟨(R (R Z2475 u46 46) u64 64),Z6440,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3531,(R (R Z7400 u16 16) u80 80),Z3531,Z3531⟩⟩,⟨⟨Z703,Z5233,Z703,Z703⟩,⟨Z1849,(R Z5728 u117 117),Z1849,Z1849⟩,⟨Z2700,(R Z6620 u98 98),Z2700,Z2700⟩,⟨Z3780,Z7517,Z3780,Z3780⟩⟩,⟨⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R Z5347 u90 90),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u7 Z1996 7),Z5958,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2950 121),Z6833,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4251 u63 63) u127 127),(R (R Z7744 u28 28) u98 98),(R (R Z4251 u63 63) u127 127),(R (R Z4251 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4326,(R (R Z7810 u52 52) u98 98),(R u65 Z28 65)⟩,⟨(R Z1100 u30 30),(R Z5380 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2057,Z6011,Z2057,Z2057⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6879 u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z297,(R (R (R Z4718 u63 63) u117 117) u127 127),Z297,Z297⟩,⟨(R Z1365 u28 28),Z5492,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2282,Z6292,Z2282,Z2282⟩,⟨Z3337,(R (R Z7178 u28 28) u75 75),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z587 76),Z5029,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1658 u80 80),Z5615,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2521 57),(R Z6495 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3613,(R (R (R Z7436 u16 16) u80 80) u98 98),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z830 1),Z5270,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1888,Z5772,Z1888,Z1888⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6682 u52 52),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3832,(R Z7593 u28 28),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4390,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1121,(R (R Z5408 u90 90) u117 117),Z1121,Z1121⟩,⟨(R u121 Z2117 121),Z6060,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6935 u16 16) u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4946 u90 90),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R Z1469 u30 30),Z5519,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2339,(R (R Z6348 u16 16) u80 80),Z2339,Z2339⟩,⟨Z3390,(R Z7274 u75 75),Z3390,Z3390⟩⟩,⟨⟨Z621,Z5049,Z621,Z621⟩,⟨Z1726,(R (R Z5646 u63 63) u127 127),Z1726,Z1726⟩,⟨(R Z2586 u52 52),Z6530,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3666,(R (R (R Z7461 u16 16) u80 80) u98 98),Z3666,Z3666⟩⟩,⟨⟨(R u20 Z877 20),(R Z5308 u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1928,(R (R Z5827 u63 63) u127 127),Z1928,Z1928⟩,⟨(R Z2851 u63 63),(R Z6759 u75 75),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3874,(R (R Z7650 u28 28) u52 52),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4516,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1149 7),Z5436,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2185,(R Z6162 u52 52),Z2185,Z2185⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6996 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4967,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1546 126),(R Z5547 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2403,Z6407,Z2403,Z2403⟩,⟨Z3481,Z7328,Z3481,Z3481⟩⟩,⟨⟨Z657,Z5209,Z657,Z657⟩,⟨Z1814,(R (R Z5692 u63 63) u127 127),Z1814,Z1814⟩,⟨Z2646,Z6584,Z2646,Z2646⟩,⟨Z3738,(R (R Z7482 u16 16) u80 80),Z3738,Z3738⟩⟩,⟨⟨Z943,(R Z5332 u90 90),Z943,Z943⟩,⟨Z1974,(R Z5858 u117 117),Z1974,Z1974⟩,⟨(R u57 Z2938 57),Z6799,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R (R Z4119 u63 63) u127 127),Z7715,(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z259,(R Z4660 u117 117),Z259,Z259⟩,⟨(R u57 Z1248 57),(R (R Z5463 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2253,(R (R Z6226 u52 52) u75 75),Z2253,Z2253⟩,⟨(R u126 Z3208 126),(R (R Z7077 u16 16) u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z460,(R (R Z4990 u63 63) u127 127),Z460,Z460⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5577 u117 117),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2482,Z6445,Z2482,Z2482⟩,⟨Z3566,(R (R Z7406 u16 16) u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z719 7),Z5245,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1854,(R (R Z5737 u63 63) u127 127),Z1854,Z1854⟩,⟨(R (R Z2715 u84 84) u120 120),Z6634,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3786,(R Z7524 u28 28),Z3786,Z3786⟩⟩,⟨⟨Z1032,(R Z5352 u90 90),Z1032,Z1032⟩,⟨(R u71 Z2012 71),Z5968,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2954 121),(R Z6843 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4272 u90 90),(R Z7751 u28 28),(R Z4272 u90 90),(R Z4272 u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35574 ok35574)
