import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s33190 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 8191246163922941165590) (lf 90117)) (node (lf 6509797401) (lf 126454038577176) (lf 6509797401) (lf 6509797401)) (node (lf 47834057990211) (lf 119852807667764) (lf 47834057990211) (lf 47834057990211)) (node (lf 129757540335786) (lf 1103509461450686476) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 110511187435657) (lf 1035911486239457304) (lf 8560172049193664806954) (lf 110511187435657)) (node (lf 59926672416811) (lf 85767678771228) (lf 59926672416811) (lf 59926672416811)) (node (lf 14832738445) (lf 105558888153142) (lf 14832738445) (lf 14832738445)) (node (lf 7986798647) (lf 134703731900490) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731940489) (lf 17046757502) (lf 9731940489) (lf 9731940489)) (node (lf 3959857203) (lf 12885426230) (lf 3959857203) (lf 3959857203)) (node (lf 6510256201) (lf 8043699256020504772672) (lf 6510256201) (lf 6510256201)) (node (lf 3260681) (lf 1044936277747367944) (lf 3260681) (lf 3260681))) (node (node (lf 101715094446217) (lf 109956800512007) (lf 101715094446217) (lf 101715094446217)) (node (lf 140200686117051) (lf 136354072559706) (lf 140200686117051) (lf 140200686117051)) (node (lf 1144036915530023070) (lf 9372062994310682837068) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3309873) (lf 7305793435686459179020) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1138823) (lf 3408241) (lf 7453277323980437848090) (lf 1138823)) (node (lf 11208532131) (lf 1143997876691976216) (lf 11208532131) (lf 11208532131)) (node (lf 4899528773) (lf 105558753935412) (lf 4899528773) (lf 4899528773)) (node (lf 69826438291535) (lf 1103472078994309146) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 42333143932933) (lf 85771235786780) (lf 891809490625151024) (lf 42333143932933)) (node (lf 130303739125901) (lf 9371810766343270563868) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 6711574582) (lf 14966972619) (lf 14966972619)) (node (lf 1007725) (lf 999907976779907142) (lf 1007725) (lf 1007725))) (node (node (lf 10403094675) (lf 1008900883859898412) (lf 10403094675) (lf 10403094675)) (node (lf 65425170161687) (lf 119859250413626) (lf 65425170161687) (lf 65425170161687)) (node (lf 52232909840411) (lf 1035933474257403968) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 6051198665889813790732) (lf 3195157) (lf 3195157))) (node (node (lf 102814874558611) (lf 119852807913483) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691389105) (lf 981879282806980652) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731139018789) (lf 119853479051350) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522875) (lf 6125012668180596998164) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 7453277329477995986980) (lf 1409392645)) (node (lf 94569074278532) (lf 94568469331996) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490495625) (lf 1035940071326974004) (lf 13490495625) (lf 13490495625)) (node (lf 1007715) (lf 1103509463061299236) (lf 1007715) (lf 1007715))) (node (node (lf 139275) (lf 1138740) (lf 1044946176573243466) (lf 139275)) (node (lf 3288719399) (lf 1035913683048103964) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 8043645209526441345082) (lf 5839167571) (lf 5839167571)) (node (lf 14093884496544902529086) (lf 7453151213295266594824) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 86321931657363) (lf 6711312395) (lf 86321931657363) (lf 86321931657363)) (node (lf 11585104751532957909034) (lf 112163608428616) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 990912328639266970) (lf 1035937872303784008) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3440925) (lf 8191029985643268849676) (lf 3440925) (lf 3440925))) (node (node (lf 103914386186389) (lf 139646433148939) (lf 103914386186389) (lf 103914386186389)) (node (lf 97322144410151951708749891) (lf 864785693166534700) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 128108608643239) (lf 1144037459110953056) (lf 128108608643239) (lf 128108608643239)) (node (lf 3211591) (lf 891813891221798932) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 702645114081869848) (lf 999900283486847014) (lf 1105927)) (node (lf 25841543503907) (lf 8043555121041219354652) (lf 25841543503907) (lf 25841543503907)) (node (lf 8043708269824413548682) (lf 123152013983796) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1728691) (lf 909820591472197674) (lf 1728691) (lf 1728691))) (node (node (lf 1433739) (lf 1106006) (lf 8560199086184591867974) (lf 1433739)) (node (lf 35737416622125) (lf 136350985551916) (lf 35737416622125) (lf 35737416622125)) (node (lf 7986667591) (lf 1008908577555513402) (lf 7986667591) (lf 7986667591)) (node (lf 1157564758855778496) (lf 7231871349203642138632) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 83573018345606) (lf 918836583665713163) (lf 83573018345606) (lf 83573018345606)) (node (lf 12685107357) (lf 704596) (lf 12685107357) (lf 12685107357)) (node (lf 69825364451407) (lf 1035937872303915080) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309863) (lf 7453232280287582666764) (lf 3309863) (lf 3309863))) (node (node (lf 2080595991) (lf 1144050654123114616) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 1035922479140995116) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047274569) (lf 1103490769484300296) (lf 7047274569) (lf 7047274569)) (node (lf 3408207) (lf 7305649325995941199894) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 155655) (lf 3457381) (lf 6272631660065350516762) (lf 155655)) (node (lf 4362280977) (lf 774702704563159064) (lf 4362280977) (lf 4362280977)) (node (lf 98530627489893313900199942) (lf 139646432886836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893005) (lf 134702523645972) (lf 893005) (lf 893005))) (node (node (lf 900803497552822404) (lf 10470121500) (lf 909820590599782442) (lf 900803497552822404)) (node (lf 26941055082509) (lf 1035913683047727132) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 1116998268757737526) (lf 1695823) (lf 1695823)) (node (lf 17114783975) (lf 16443179118) (lf 17114783975) (lf 17114783975))) (node (node (lf 1187977) (lf 94567328546860) (lf 1187977) (lf 1187977)) (node (lf 12550824099) (lf 704566) (lf 12550824099) (lf 12550824099)) (node (lf 5704851481) (lf 981890277923520576) (lf 5704851481) (lf 5704851481)) (node (lf 3195149) (lf 7453367386077380771848) (lf 3195149) (lf 3195149))) (node (node (lf 101165338624136) (lf 112159514853452) (lf 101165338624136) (lf 101165338624136)) (node (lf 140200551866527) (lf 136354475212896) (lf 140200551866527) (lf 140200551866527)) (node (lf 17248821471) (lf 139646433149012) (lf 17248821471) (lf 17248821471)) (node (lf 3473717) (lf 891789699415851020) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204363) (lf 3359091) (lf 7305793443383040573466) (lf 1204363)) (node (lf 12013854883) (lf 900803493995544600) (lf 12013854883) (lf 12013854883)) (node (lf 4899528713) (lf 1144019866924613684) (lf 4899528713) (lf 4899528713)) (node (lf 7449976881) (lf 909811795379175450) (lf 7449976881) (lf 7449976881))) (node (node (lf 81000834017446539126980612) (lf 981870490002604060) (lf 909831590682116158) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 8043681221830785957916) (lf 103915728511117) (lf 103915728511117)) (node (lf 15101190345) (lf 119852807929910) (lf 15101190345) (lf 15101190345)) (node (lf 2105565) (lf 1044946172076949578) (lf 2105565) (lf 2105565))) (node (node (lf 12013756563) (lf 1144008871808172043) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 136351925076026) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765696389844702937114) (lf 9372062987713613070400) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3211543) (lf 828743704692031500) (lf 3211543) (lf 3211543))) (node (node (lf 120409073868947) (lf 6711574539) (lf 120409073868947) (lf 120409073868947)) (node (lf 141300197695665) (lf 837764092583657516) (lf 141300197695665) (lf 141300197695665)) (node (lf 107598678076773038304034852) (lf 1144037459110920278) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3350935) (lf 7231817312605183361044) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3441021) (lf 7305793448880598712356) (lf 4630683653)) (node (lf 1368103) (lf 105563585773596) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 123151745450036) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 134702523793446) (lf 811059) (lf 811059))) (node (node (lf 90119) (lf 12482723851) (lf 7453367415764194721854) (lf 90119)) (node (lf 4228243499) (lf 11543150636) (lf 4228243499) (lf 4228243499)) (node (lf 5839151171) (lf 7527172404258653405242) (lf 5839151171) (lf 5839151171)) (node (lf 140204310257855) (lf 7305586267904576503816) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 85772108734610) (lf 5637586955) (lf 85772108734610) (lf 85772108734610)) (node (lf 105016045559979) (lf 123158724870216) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832853149) (lf 1008916274136924232) (lf 14832853149) (lf 14832853149)) (node (lf 3178785) (lf 6272586616372495335436) (lf 3178785) (lf 3178785))) (node (node (lf 121506572181645) (lf 119853479051275) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235326147) (lf 900814489111822380) (lf 15235326147) (lf 15235326147)) (node (lf 135805189808295) (lf 16443179131) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342663) (lf 101165002768404) (lf 3342663) (lf 3342663)))) (node (node (node (lf 581639) (lf 83572212269080) (lf 7305793449980110340134) (lf 581639)) (node (lf 10994520702001000833034) (lf 85765531271196) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1495254455082893380) (lf 139646433263668) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 958549) (lf 134702523875376) (lf 958549) (lf 958549))) (node (node (lf 1695879) (lf 15033491552) (lf 1695879) (lf 1695879)) (node (lf 4362477585) (lf 12885426228) (lf 4362477585) (lf 4362477585)) (node (lf 52232641372183) (lf 1008908577555529786) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 7305676339897124077576) (lf 3227907) (lf 3227907))) (node (node (lf 1677910037) (lf 981886979388424203) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 15435874388) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 981896874993287244) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244331) (lf 8191120057635816423436) (lf 3244331) (lf 3244331))) (node (node (lf 6375596055) (lf 94568200896536) (lf 6375596055) (lf 6375596055)) (node (lf 97926681115941660810297348) (lf 94564711579692) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8121032777) (lf 999873891919446024) (lf 8121032777) (lf 8121032777)) (node (lf 3408215) (lf 7453250300183650320406) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 286739) (lf 3408231) (lf 6272640667264605274138) (lf 286739)) (node (lf 10625756967207314882576) (lf 1116976278525083672) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 98531217821735768159698950) (lf 981886979388424244) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315497005) (lf 1103472078725873686) (lf 7315497005) (lf 7315497005))) (node (node (lf 221195) (lf 85771235524636) (lf 909828291610361904) (lf 221195)) (node (lf 11068532857727317475340) (lf 837755298369716252) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6375989319) (lf 109956934729782) (lf 6375989319) (lf 6375989319)) (node (lf 141303956185273) (lf 1103492972131467326) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1812111379) (lf 918828887084204043) (lf 1812111379) (lf 1812111379)) (node (lf 1387172460461703204) (lf 15435874358) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 8120967193) (lf 1144019866924777536) (lf 8120967193) (lf 8120967193)) (node (lf 3162383) (lf 7453376393276635529224) (lf 3162383) (lf 3162383))) (node (node (lf 50031738740763) (lf 1008918476045942860) (lf 50031738740763) (lf 50031738740763)) (node (lf 9371810785588751483038) (lf 17046683748) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6778806339) (lf 123152013983828) (lf 6778806339) (lf 6778806339)) (node (lf 3408183) (lf 8560289126291302236172) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597587) (lf 3252619) (lf 8191246166121964421146) (lf 1597587)) (node (lf 8338730055520019054755) (lf 83568655761432) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259970569) (lf 981894675969933364) (lf 57729259970569) (lf 57729259970569)) (node (lf 1657385143260479536) (lf 792723702625468452) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 112711552868493) (lf 85771235917852) (lf 909834889216999492) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 9150503880653881835548) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101141137) (lf 126450683117622) (lf 15101141137) (lf 15101141137)) (node (lf 2007229) (lf 134705744560232) (lf 2007229) (lf 2007229))) (node (node (lf 46732801122323) (lf 112155286732811) (lf 46732801122323) (lf 46732801122323)) (node (lf 136352328261784) (lf 12885590080) (lf 136352328261784) (lf 136352328261784)) (node (lf 121510733373595) (lf 8265060189303468556360) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326231) (lf 7453151215494289850380) (lf 3326231) (lf 3326231))) (node (node (lf 8043618172539877081226) (lf 139647305891924) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1153027620231151792) (lf 981879282806997036) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 61029942616103) (lf 1144050653250650198) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473729) (lf 7453223277486374420500) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074084997) (lf 3359103) (lf 828755801064947750) (lf 11074084997)) (node (lf 10847144912193109417990) (lf 10469687324) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12175256455500821782538) (lf 139646433132596) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 2007267) (lf 909818392046288934) (lf 2007267) (lf 2007267))) (node (node (lf 647215) (lf 12886040640) (lf 7453376426261984362564) (lf 647215)) (node (lf 7449600047) (lf 109962706092076) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 900822186766958650) (lf 14698569875) (lf 14698569875)) (node (lf 140754602934462) (lf 7231817306008113594376) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 1237015) (lf 119852807667723) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 139651399532616) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 1144024264971305032) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 7231817308207136849932) (lf 3178789) (lf 3178789))) (node (node (lf 990895282651873420) (lf 1144034161448697946) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14161633475) (lf 8486403088396713525292) (lf 14161633475) (lf 14161633475)) (node (lf 9076843046387410583718) (lf 1103464381204840456) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293515) (lf 7453367392674450538516) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1630343) (lf 900803497418096664) (lf 909818391576526886) (lf 1630343)) (node (lf 12550774955) (lf 85767678754844) (lf 12550774955) (lf 12550774955)) (node (lf 13758980293) (lf 102260219002934) (lf 13758980293) (lf 13758980293)) (node (lf 8523817079) (lf 909823889604427824) (lf 8523817079) (lf 8523817079))) (node (node (lf 7600842271574581133446) (lf 819211) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 864788446912544912) (lf 704564) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120885333) (lf 8265123232001670463546) (lf 8120885333) (lf 8120885333)) (node (lf 3318163) (lf 7305703361494888349704) (lf 3318163) (lf 3318163))) (node (node (lf 1677910025) (lf 918839882200645643) (lf 1677910025) (lf 1677910025)) (node (lf 69823350956087) (lf 15033172054) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862815) (lf 1117004865827668044) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391789) (lf 8191147079233580695564) (lf 3391789) (lf 3391789))) (node (node (lf 14966579355) (lf 105563317338136) (lf 14966579355) (lf 14966579355)) (node (lf 109964384813188) (lf 1035922479141126188) (lf 109964384813188) (lf 109964384813188)) (node (lf 15638249672) (lf 666609718516678668) (lf 15638249672) (lf 15638249672)) (node (lf 3359067) (lf 792716005171658774) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 6494019610548032061466) (lf 1138821)) (node (lf 2885984291) (lf 83568521297944) (lf 2885984291) (lf 2885984291)) (node (lf 1035937878814244998) (lf 1116994970222805044) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8523735143) (lf 1103490770423824406) (lf 8523735143) (lf 8523735143))) (node (node (lf 1269899) (lf 864776894657298443) (lf 8560145030894435418160) (lf 1269899)) (node (lf 130304007577771) (lf 9150422815860589019164) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695947) (lf 1117004865827602486) (lf 1695947) (lf 1695947)) (node (lf 1153058410180968632) (lf 1103492972534120516) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5570224147) (lf 94563771711499) (lf 5570224147) (lf 5570224147)) (node (lf 34638307680279) (lf 109963645616186) (lf 34638307680279) (lf 34638307680279)) (node (lf 12691900407449786056728) (lf 981890278594658368) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3293455) (lf 8191264170624869285896) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897410068490) (lf 1144026463994478603) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592305) (lf 94561624293420) (lf 4362592305) (lf 4362592305)) (node (lf 15504007331) (lf 136347495727188) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 828744804740546580) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3449251) (lf 7453250307880231714852) (lf 872488965)) (node (lf 55528894341157) (lf 1008889885857857560) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012103) (lf 1117002666804314164) (lf 15638012103) (lf 15638012103)) (node (lf 1007735) (lf 1103489671851704356) (lf 1007735) (lf 1007735))) (node (node (lf 6346382602072256233604) (lf 11543830572) (lf 999907981276201030) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 1116978477548617756) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123159128408208) (lf 1144050653250650166) (lf 123159128408208) (lf 123159128408208)) (node (lf 1153055660864929980) (lf 828743704423596040) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 46732801187861) (lf 9328836660) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 12885721152) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 109956934828104) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277083) (lf 5682272791614206427148) (lf 3277083) (lf 3277083))) (node (node (lf 15944730714125) (lf 123151745466379) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 8043618180232095678508) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 1117012562409193562) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178821) (lf 828759098391920660) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 855785095410728998) (lf 13221601413)) (node (lf 126455045701766) (lf 126454307012636) (lf 126455045701766) (lf 126455045701766)) (node (lf 14698520779) (lf 139646433148980) (lf 14698520779) (lf 14698520779)) (node (lf 2023635) (lf 1103489672254357546) (lf 2023635) (lf 2023635))) (node (node (lf 1302673) (lf 13690830859) (lf 8560199085085080240196) (lf 1302673)) (node (lf 11745452199) (lf 119858310889516) (lf 11745452199) (lf 11745452199)) (node (lf 5839151175) (lf 9150503897146556252218) (lf 5839151175) (lf 5839151175)) (node (lf 17249067201) (lf 7231862342004387381256) (lf 17249067201) (lf 17249067201))) (node (node (lf 84023517546408279848181766) (lf 6711328779) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 846779546229620890) (lf 13691027532) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 69825498701911) (lf 9371927884122838220872) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162407) (lf 8559982881516640485388) (lf 3162407) (lf 3162407))) (node (node (lf 253979) (lf 1144037459983581280) (lf 253979) (lf 253979)) (node (lf 46734412128323) (lf 94563772039212) (lf 46734412128323) (lf 46734412128323)) (node (lf 7047274597) (lf 1103478674856214536) (lf 7047274597) (lf 7047274597)) (node (lf 3440973) (lf 1044916484793237524) (lf 3440973) (lf 3440973)))) (node (node (node (lf 9740205138888510980100) (lf 83572212547608) (lf 7453340383171314171946) (lf 9740205138888510980100)) (node (lf 6862972516324592599178) (lf 864776894657511452) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713566560397) (lf 1116994970222805046) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800679) (lf 134701986463792) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473613) (lf 15436177510) (lf 3288473613) (lf 3288473613)) (node (lf 105564995960976) (lf 15435874356) (lf 105564995960976) (lf 105564995960976)) (node (lf 6510272537) (lf 9371981919621785370682) (lf 6510272537) (lf 6510272537)) (node (lf 3383707) (lf 882806691161735176) (lf 3383707) (lf 3383707))) (node (node (lf 204809) (lf 981890277923356683) (lf 204809) (lf 204809)) (node (lf 96114251527134608856825886) (lf 17046683734) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1008928926708908190) (lf 1008918473428697164) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522861) (lf 7231979437793722482700) (lf 3522861) (lf 3522861))) (node (node (lf 999903581552459926) (lf 10201251864) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 43435608825923) (lf 105557411676212) (lf 43435608825923) (lf 43435608825923)) (node (lf 15235375275) (lf 1103490769752735756) (lf 15235375275) (lf 15235375275)) (node (lf 3539291) (lf 7453340372176197894166) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155653) (lf 3375461) (lf 8191264178321450680342) (lf 155653)) (node (lf 4362313745) (lf 136349643374616) (lf 4362313745) (lf 4362313745)) (node (lf 56630151012419) (lf 123151745204276) (lf 56630151012419) (lf 56630151012419)) (node (lf 15168258218) (lf 675621316220600340) (lf 15168258218) (lf 15168258218))) (node (node (lf 684626317392527492) (lf 1116976279532273688) (lf 7453376411968333201450) (lf 684626317392527492)) (node (lf 24741897609229) (lf 981870486713974812) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906480269) (lf 981890277923356726) (lf 15906480269) (lf 15906480269)) (node (lf 7986667575) (lf 111063023444042) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456909) (lf 17046683659) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 13422362678) (lf 3959873587) (lf 3959873587)) (node (lf 8120967253) (lf 918839883811356736) (lf 8120967253) (lf 8120967253)) (node (lf 3293449) (lf 7305766411889671651336) (lf 3293449) (lf 3293449))) (node (node (lf 84122707067016) (lf 109960223178824) (lf 84122707067016) (lf 84122707067016)) (node (lf 140200686117039) (lf 139652607492186) (lf 140200686117039) (lf 140200686117039)) (node (lf 1843297) (lf 123151745466452) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 7453367388276404027404) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204359) (lf 3441009) (lf 909828290133966874) (lf 1204359)) (node (lf 11476967587) (lf 7084387477402337886232) (lf 11476967587) (lf 11476967587)) (node (lf 57729259987013) (lf 105558888153140) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438291503) (lf 765696607303057434) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 42334217805837) (lf 85767678558219) (lf 909823889134665776) (lf 42334217805837)) (node (lf 103915728511141) (lf 7527172387765978988572) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972615) (lf 126450682986550) (lf 14966972615) (lf 14966972615)) (node (lf 208915397509228) (lf 1103509465343000646) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10403111059) (lf 94564711235595) (lf 10403111059) (lf 10403111059)) (node (lf 65424633159703) (lf 123157785346106) (lf 65424633159703) (lf 65424633159703)) (node (lf 50033349713947) (lf 1116998268758032448) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227925) (lf 6124985642184786214924) (lf 3227925) (lf 3227925))) (node (node (lf 120407060603027) (lf 119856096297044) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197744825) (lf 1008900880973856812) (lf 141300197744825) (lf 141300197744825)) (node (lf 107598678076773038304280644) (lf 1117012562409111638) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211583) (lf 6272586620770541846548) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 8560081973902582349860) (lf 2483134469)) (node (lf 11544076450) (lf 10469408796) (lf 11544076450) (lf 11544076450)) (node (lf 128106595131529) (lf 1144026463994478644) (lf 128106595131529) (lf 128106595131529)) (node (lf 1007699) (lf 134701181157412) (lf 1007699) (lf 1007699))) (node (node (lf 253969) (lf 1105974) (lf 111063023337546) (lf 253969)) (node (lf 4228259887) (lf 1116978477548732444) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 864793389747929146) (lf 6107603027) (lf 6107603027)) (node (lf 14093884496544902398014) (lf 5682272789415183171592) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 86321931657349) (lf 139646432870411) (lf 86321931657349) (lf 86321931657349)) (node (lf 11585104751532957909018) (lf 13422461000) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 999919527894007962) (lf 1117002666804412488) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3473693) (lf 675616917301673996) (lf 3473693) (lf 3473693))) (node (node (lf 103914386186381) (lf 139647305891926) (lf 103914386186381) (lf 103914386186381)) (node (lf 13356277955) (lf 8486367059599694495788) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288199) (lf 9372063005305799114848) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227975) (lf 909828289731313684) (lf 3227975) (lf 3227975)))) (node (node (node (lf 73735) (lf 10201653272) (lf 1044936279760633894) (lf 73735)) (node (lf 32438613270563) (lf 774704904525938716) (lf 32438613270563) (lf 32438613270563)) (node (lf 1679437) (lf 1117015860944044084) (lf 1679437) (lf 1679437)) (node (lf 1108019663920054450) (lf 1103509463463952426) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1695883) (lf 14630838362) (lf 1695883) (lf 1695883)) (node (lf 4362477615) (lf 139649520484396) (lf 4362477615) (lf 4362477615)) (node (lf 5839052823) (lf 102261292957754) (lf 5839052823) (lf 5839052823)) (node (lf 3162371) (lf 7305658325498614562824) (lf 3162371) (lf 3162371))) (node (node (lf 86871620378758) (lf 102260219002891) (lf 86871620378758) (lf 86871620378758)) (node (lf 12953559213) (lf 14630469716) (lf 12953559213) (lf 12953559213)) (node (lf 69825364418639) (lf 1117002666804543560) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326247) (lf 8191102043237306908684) (lf 3326247) (lf 3326247))) (node (node (lf 4228112411) (lf 85772107743256) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 1116987273641623596) (lf 55531042086981) (lf 55531042086981)) (node (lf 8121032805) (lf 909801899371872264) (lf 8121032805) (lf 8121032805)) (node (lf 3440975) (lf 7453223278585886048278) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 155659) (lf 3506533) (lf 6493992588950267789338) (lf 155659)) (node (lf 10625612833327407104016) (lf 8486276976612030644248) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 98531217785703672605851654) (lf 864793387331960884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 892973) (lf 909808496441638932) (lf 892973) (lf 892973))) (node (node (lf 900803498022609030) (lf 774704900767711243) (lf 855785096081817648) (lf 900803498022609030)) (node (lf 59926672416781) (lf 1144000075715231772) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302214727) (lf 1144019866924613686) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 1103489673596534846) (lf 2039929) (lf 2039929))) (node (node (lf 1450129) (lf 94561624227851) (lf 1450129) (lf 1450129)) (node (lf 12550824083) (lf 14630469686) (lf 12550824083) (lf 12550824083)) (node (lf 8120868889) (lf 1008911876090396736) (lf 8120868889) (lf 8120868889)) (node (lf 3244301) (lf 8191237149027105013768) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 981896874993221643) (lf 1269787) (lf 1269787)) (node (lf 864796144299262110) (lf 139653010145376) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 140752589668572) (lf 119853479051348) (lf 140752589668572) (lf 140752589668572)) (node (lf 3506485) (lf 8191264172823892541452) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335435) (lf 3391859) (lf 7453367395972985421850) (lf 1335435)) (node (lf 15235080355) (lf 900803494129762328) (lf 15235080355) (lf 15235080355)) (node (lf 57729259986953) (lf 918844280247222324) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944113) (lf 1103509462390210586) (lf 7449944113) (lf 7449944113))) (node (node (lf 81000834017453136398098442) (lf 1008892084880637963) (lf 999903583229689918) (lf 81000834017453136398098442)) (node (lf 130304007577741) (lf 8265042150715703230492) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101173961) (lf 6711590966) (lf 15101173961) (lf 15101173961)) (node (lf 2105533) (lf 1103509465611436106) (lf 2105533) (lf 2105533))) (node (node (lf 14161240211) (lf 3624304651) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184537) (lf 139650460008506) (lf 136902151184537) (lf 136902151184537)) (node (lf 12765696388194831515674) (lf 918844280784126024) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227927) (lf 7010429357724455305228) (lf 3227927) (lf 3227927))) (node (node (lf 6862900449933387776138) (lf 9328951380) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 869299194305118384) (lf 864785690750533676) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892455) (lf 126450683117654) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 7305604288900155785236) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 3473789) (lf 7453367401470543560740) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 109961632350236) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 50033081294923) (lf 6711574580) (lf 50033081294923) (lf 50033081294923)) (node (lf 679987) (lf 101166210834470) (lf 679987) (lf 679987))) (node (node (lf 253963) (lf 12483387450) (lf 7453376422963449479230) (lf 253963)) (node (lf 7449468971) (lf 11543167020) (lf 7449468971) (lf 7449468971)) (node (lf 5839151123) (lf 900822185693216826) (lf 5839151123) (lf 5839151123)) (node (lf 140754603131102) (lf 7453160220494521352200) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 83572884127876) (lf 9328820278) (lf 83572884127876) (lf 83572884127876)) (node (lf 105016045559963) (lf 13422592072) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305037) (lf 109957874368584) (lf 15101305037) (lf 15101305037)) (node (lf 3211553) (lf 6493947545257412608012) (lf 3211553) (lf 3211553))) (node (node (lf 846763051944411276) (lf 119856096378970) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13624729795) (lf 900814489246040108) (lf 13624729795) (lf 13624729795)) (node (lf 1108013067185963206) (lf 134705744666728) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3162443) (lf 7453340371076686266388) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122439) (lf 83572212285464) (lf 7453367402570055188518) (lf 1122439)) (node (lf 10994520702000933650442) (lf 864776894657495068) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1495254455082893324) (lf 1144050653250650164) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 958517) (lf 101166881923120) (lf 958517) (lf 958517))) (node (node (lf 1433759) (lf 15033171979) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681342992) (lf 13422362676) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511432038389123694614) (lf 102261292974138) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3252619) (lf 7453250292487068925960) (lf 3252619) (lf 3252619))) (node (node (lf 1677910037) (lf 102261292744715) (lf 1677910037) (lf 1677910037)) (node (lf 35738356244535) (lf 16643981396) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202833862875) (lf 1008918473160163404) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260715) (lf 765688909849247756) (lf 3260715) (lf 3260715))) (node (node (lf 6375858207) (lf 10200973336) (lf 6375858207) (lf 6375858207)) (node (lf 112163609419970) (lf 1035922479141011500) (lf 112163609419970) (lf 112163609419970)) (node (lf 136904835915977) (lf 1103503963624030216) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178841) (lf 828759098526138390) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548899) (lf 3424615) (lf 828753601236353050) (lf 548899)) (node (lf 10625756967207314849808) (lf 837753097467379736) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 127007486189767) (lf 1008908577555300404) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941709) (lf 1103478675795738646) (lf 1941709) (lf 1941709))) (node (node (lf 352267) (lf 85765531074567) (lf 1044936280431722544) (lf 352267)) (node (lf 11068532859376786243596) (lf 8043618171436002656284) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449731143) (lf 109957874253878) (lf 7449731143) (lf 7449731143)) (node (lf 1153058410315284712) (lf 909831586588475454) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5570207763) (lf 94563637493771) (lf 5570207763) (lf 5570207763)) (node (lf 1387172460461703188) (lf 16643981366) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 8120770585) (lf 1008911876090413120) (lf 8120770585) (lf 8120770585)) (node (lf 3211535) (lf 8191246156226359771144) (lf 3211535) (lf 3211535))) (node (node (lf 85231410240267290920763402) (lf 112156897542155) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1144019871287591070) (lf 136354877866086) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 6913024067) (lf 1117015860944044116) (lf 6913024067) (lf 6913024067)) (node (lf 3424567) (lf 999876090472939532) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597603) (lf 3375481) (lf 8560199061995336056858) (lf 1597603)) (node (lf 1351717) (lf 1008889885857841176) (lf 1351717) (lf 1351717)) (node (lf 7047028745) (lf 1008916274136809524) (lf 7047028745) (lf 7047028745)) (node (lf 202317388120112) (lf 134702523777060) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 95118293049477) (lf 1116978478823964700) (lf 999906881764573252) (lf 95118293049477)) (node (lf 8707709976289488486564) (lf 85768618541084) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123159128408264) (lf 136347495727158) (lf 123159128408264) (lf 123159128408264)) (node (lf 1941725) (lf 5460866824533992112136) (lf 1941725) (lf 1941725))) (node (node (lf 29139004497941) (lf 5637570571) (lf 29139004497941) (lf 29139004497941)) (node (lf 16644513944) (lf 12885606464) (lf 16644513944) (lf 16644513944)) (node (lf 122610245066955) (lf 918844281857867848) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162395) (lf 8191020978444014092300) (lf 3162395) (lf 3162395))) (node (node (lf 1286173) (lf 119852807929867) (lf 1286173) (lf 1286173)) (node (lf 1153027620231119024) (lf 94564711317548) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 57731273252903) (lf 1008926170010091610) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522881) (lf 828753600833699860) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 7453250308979743342630) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 119857237147676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175256455500754599946) (lf 119852807929908) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007251) (lf 909818392448942118) (lf 2007251) (lf 2007251))) (node (node (lf 81605370723245044590002182) (lf 13422878792) (lf 8191246189211708604484) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 112161729380396) (lf 11879702699) (lf 11879702699)) (node (lf 5704933445) (lf 8486403096093294919738) (lf 5704933445) (lf 5704933445)) (node (lf 140204243140798) (lf 7305604282303086018568) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 47832447000599) (lf 119856096297014) (lf 47832447000599) (lf 47832447000599)) (node (lf 855787295844221098) (lf 13690896460) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690034775) (lf 8265123239698251857992) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195173) (lf 7305604284502109274124) (lf 3195173) (lf 3195173))) (node (node (lf 8117414155484147122316) (lf 123152013983755) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235375299) (lf 918828887621337132) (lf 15235375299) (lf 15235375299)) (node (lf 1108013067185733798) (lf 1103466580228128776) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3342667) (lf 7453376399873705295892) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122313) (lf 83571944095768) (lf 7453277332776530870314) (lf 1122313)) (node (lf 11745452195) (lf 85768618278940) (lf 11745452195) (lf 11745452195)) (node (lf 15906480331) (lf 102260353220662) (lf 15906480331) (lf 15906480331)) (node (lf 8121147495) (lf 909823890007081008) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 1138788) (lf 1187857) (lf 1187857)) (node (lf 105564995961004) (lf 14630469684) (lf 105564995961004) (lf 105564995961004)) (node (lf 5839167513) (lf 981886980059775034) (lf 5839167513) (lf 5839167513)) (node (lf 3449251) (lf 7453277314084833198088) (lf 3449251) (lf 3449251))) (node (node (lf 1677893641) (lf 105558753935371) (lf 1677893641) (lf 1677893641)) (node (lf 69823216705591) (lf 819286) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699612367) (lf 1008918473160179788) (lf 140202699612367) (lf 140202699612367)) (node (lf 3440941) (lf 882806691430170636) (lf 3440941) (lf 3440941))) (node (node (lf 12819095703) (lf 109961363914776) (lf 12819095703) (lf 12819095703)) (node (lf 112163408068740) (lf 1116987273641754668) (lf 112163408068740) (lf 112163408068740)) (node (lf 136355080093896) (lf 1103463281961631756) (lf 136355080093896) (lf 136355080093896)) (node (lf 3391835) (lf 891813891356016662) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 7305676349792728727578) (lf 1204357)) (node (lf 2886000675) (lf 83568655515672) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177416278150) (lf 1144016568389681204) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7449927759) (lf 909809595953266710) (lf 7449927759) (lf 7449927759))) (node (node (lf 1400971) (lf 918820090991050763) (lf 7305793455477668479024) (lf 1400971)) (node (lf 103915460059301) (lf 9371783744745506291740) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695943) (lf 1144026463994478646) (lf 1695943) (lf 1695943)) (node (lf 1040507) (lf 1103509465208782916) (lf 1040507) (lf 1040507))) (node (node (lf 5570256915) (lf 94567328825388) (lf 5570256915) (lf 5570256915)) (node (lf 30239992635415) (lf 112162668904506) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691900407449651839000) (lf 8486484164185122619456) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3326223) (lf 909801898902110216) (lf 3326223) (lf 3326223))) (node (node (lf 87421711769747) (lf 5772050443) (lf 87421711769747) (lf 87421711769747)) (node (lf 175926223028272) (lf 837764092583641132) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859779) (lf 139646433263700) (lf 1859779) (lf 1859779)) (node (lf 3440955) (lf 7010438369321756573716) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409359877) (lf 3473785) (lf 828759099465662500) (lf 1409359877)) (node (lf 55528894275589) (lf 83569595301912) (lf 55528894275589) (lf 55528894275589)) (node (lf 13490512009) (lf 112155823800372) (lf 13490512009) (lf 13490512009)) (node (lf 974947) (lf 1103490771363348516) (lf 974947) (lf 974947))) (node (node (lf 7526974222789667537028) (lf 11543085067) (lf 1044943977549987910) (lf 7526974222789667537028)) (node (lf 8707709976289488437388) (lf 981870487385358364) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123159128375440) (lf 7527136375461634375738) (lf 123159128375440) (lf 123159128375440)) (node (lf 2089087) (lf 7010429355525432049672) (lf 2089087) (lf 2089087))) (node (node (lf 46732801122309) (lf 119852807651339) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638576115739) (lf 126456722931776) (lf 34638576115739) (lf 34638576115739)) (node (lf 999920078253867210) (lf 981894675970031688) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293467) (lf 7010438364923710062604) (lf 3293467) (lf 3293467))) (node (node (lf 1946329101) (lf 123154631229526) (lf 1946329101) (lf 1946329101)) (node (lf 5033730115) (lf 9150422824656682041388) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798918) (lf 1144034160576069722) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195205) (lf 7453277320681902964756) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 3539327) (lf 882806693175001126) (lf 11074183301)) (node (lf 126455515504774) (lf 136349911810076) (lf 126455515504774) (lf 126455515504774)) (node (lf 13893198019) (lf 1008926169741606964) (lf 13893198019) (lf 13893198019)) (node (lf 2023603) (lf 1103490771766001706) (lf 2023603) (lf 2023603))) (node (node (lf 1433745) (lf 1106004) (lf 8560289157077627813956) (lf 1433745)) (node (lf 12819226795) (lf 123156845821996) (lf 12819226795) (lf 12819226795)) (node (lf 5839151127) (lf 9371864826031473524794) (lf 5839151127) (lf 5839151127)) (node (lf 17249018081) (lf 7305649318299359805448) (lf 17249018081) (lf 17249018081))) (node (node (lf 84023517546408279781031942) (lf 139646432886795) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 855786745484361882) (lf 126457528238156) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825498701903) (lf 1008916274405441608) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211559) (lf 693631315811188748) (lf 3211559) (lf 3211559))) (node (node (lf 253975) (lf 136348770959460) (lf 253975) (lf 253975)) (node (lf 55531042021443) (lf 981879282807242796) (lf 55531042021443) (lf 55531042021443)) (node (lf 66527500755045) (lf 134702523547656) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457357) (lf 7305604289999667413014) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9740205143286557491204) (lf 981868290979348504) (lf 8191210146121038413866) (lf 9740205143286557491204)) (node (lf 1417261) (lf 900805692213346332) (lf 1417261) (lf 1417261)) (node (lf 14832738501) (lf 1144016568389681206) (lf 14832738501) (lf 14832738501)) (node (lf 8523800663) (lf 134703329247300) (lf 8523800663) (lf 8523800663))) (node (node (lf 139273) (lf 16644104312) (lf 139273) (lf 139273)) (node (lf 105564995944592) (lf 16643981364) (lf 105564995944592) (lf 105564995944592)) (node (lf 8120885321) (lf 9372062984415078187066) (lf 8120885321) (lf 8120885321)) (node (lf 3178761) (lf 891813890416492552) (lf 3178761) (lf 3178761))) (node (node (lf 84122774184073) (lf 1008911876090232843) (lf 84122774184073) (lf 84122774184073)) (node (lf 96114251522628260181950494) (lf 123159932829786) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1144037465621479582) (lf 9150593979034708475980) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3178801) (lf 7305766414088694906892) (lf 3178801) (lf 3178801))) (node (node (lf 4362330141) (lf 119856968712216) (lf 4362330141) (lf 4362330141)) (node (lf 47834058006599) (lf 112155286749236) (lf 47834058006599) (lf 47834058006599)) (node (lf 15839543498) (lf 909804098395127820) (lf 15839543498) (lf 15839543498)) (node (lf 3211615) (lf 7305793441184017317910) (lf 3211615) (lf 3211615)))))) (node (node (node (node (node (lf 286725) (lf 3391845) (lf 8560199059796312801302) (lf 286725)) (node (lf 6509797393) (lf 139648178307096) (lf 6509797393) (lf 6509797393)) (node (lf 56630687883331) (lf 6711328820) (lf 56630687883331) (lf 56630687883331)) (node (lf 1941613) (lf 1103473178103300116) (lf 1941613) (lf 1941613))) (node (node (lf 7379382255801213173892) (lf 1143997877296545816) (lf 8191264189316566958122) (lf 7379382255801213173892)) (node (lf 59926403964965) (lf 1008892084880850972) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886822541) (lf 105559827677238) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114800375) (lf 134705074077790) (lf 17114800375) (lf 17114800375))) (node (node (lf 1187981) (lf 17046790270) (lf 1187981) (lf 1187981)) (node (lf 3959840803) (lf 13690830902) (lf 3959840803) (lf 3959840803)) (node (lf 6510256153) (lf 9150503900445091135552) (lf 6510256153) (lf 6510256153)) (node (lf 3326217) (lf 7453340364479616499720) (lf 3326217) (lf 3326217))) (node (node (lf 101165338640532) (lf 1008916276754251848) (lf 101165338640532) (lf 101165338640532)) (node (lf 140200686117023) (lf 15033204832) (lf 140200686117023) (lf 140200686117023)) (node (lf 794719) (lf 6711590996) (lf 794719) (lf 794719)) (node (lf 3391797) (lf 7453376395475658784780) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335431) (lf 3457393) (lf 999900282681540634) (lf 1335431)) (node (lf 15235063971) (lf 9371783742546483036184) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 981890277923356724) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503584176538181550126) (lf 909811794976522266) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 80999653353768227677749252) (lf 85771235803164) (lf 8560289146082511536176) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 900805693018800156) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893214409) (lf 136347495596086) (lf 13893214409) (lf 13893214409)) (node (lf 2105589) (lf 134703462858822) (lf 2105589) (lf 2105589))) (node (node (lf 12013723795) (lf 1116987273641295883) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 12483067962) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12765696389844703002698) (lf 1144019866924908608) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3277077) (lf 6272559594774731063308) (lf 3277077) (lf 3277077))) (node (node (lf 120409073885339) (lf 123151745449995) (lf 120409073885339) (lf 120409073885339)) (node (lf 141300197744817) (lf 94564711301164) (lf 141300197744817) (lf 141300197744817)) (node (lf 107598678076773038304280612) (lf 123152013983830) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244351) (lf 828747003763834900) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 909828290805055524) (lf 4630618117)) (node (lf 11074289796) (lf 10469425180) (lf 11074289796) (lf 11074289796)) (node (lf 15638012041) (lf 5772050484) (lf 15638012041) (lf 15638012041)) (node (lf 1007667) (lf 1103478676869480486) (lf 1007667) (lf 1007667))) (node (node (lf 385041) (lf 442379) (lf 1044957171689521246) (lf 385041)) (node (lf 7449485359) (lf 1144000075715608604) (lf 7449485359) (lf 7449485359)) (node (lf 5704933443) (lf 8486367067296275890234) (lf 5704933443) (lf 5704933443)) (node (lf 14093884496544365527102) (lf 828744803935240200) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 702645114753925252) (lf 102258474139659) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11585104751532957843482) (lf 13422477384) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101305051) (lf 1144024264971288648) (lf 15101305051) (lf 15101305051)) (node (lf 3490077) (lf 6051225687487578062860) (lf 3490077) (lf 3490077))) (node (node (lf 121506572230797) (lf 1008926169741606923) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624713411) (lf 9371810775139363586092) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 1117019159478976612) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260743) (lf 999900282278887444) (lf 3260743) (lf 3260743)))) (node (node (node (lf 188423) (lf 10201686040) (lf 101166210727974) (lf 188423)) (node (lf 90067113590792198824411146) (lf 8486276978811053899804) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 1144037459110920244) (lf 42336231399437) (lf 42336231399437)) (node (lf 991349) (lf 134701583810602) (lf 991349) (lf 991349))) (node (node (lf 1302663) (lf 14630469643) (lf 1302663) (lf 1302663)) (node (lf 35737416605713) (lf 442420) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232641470535) (lf 1116994970223018042) (lf 52232641470535) (lf 52232641470535)) (node (lf 3187075) (lf 7453232278088559411208) (lf 3187075) (lf 3187075))) (node (node (lf 86871553228934) (lf 102263910203450) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953559197) (lf 15033172052) (lf 12953559197) (lf 12953559197)) (node (lf 105784551419033653416149022) (lf 9150620998433449492552) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162411) (lf 7010528436916257636364) (lf 3162411) (lf 3162411))) (node (node (lf 6375596059) (lf 702645111464624152) (lf 6375596059) (lf 6375596059)) (node (lf 97926090784102505085681668) (lf 1144008871808499756) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258185) (lf 1103492968507588616) (lf 7047258185) (lf 7047258185)) (node (lf 3490133) (lf 828753600967917590) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286731) (lf 3539301) (lf 7305649328194964455450) (lf 286731)) (node (lf 10625756948515482959888) (lf 9150359763266782461976) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 98531217821732469624815622) (lf 102260219002932) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693645) (lf 1103509461987557396) (lf 7315693645) (lf 7315693645))) (node (node (lf 1138699) (lf 774704907143184412) (lf 882806693846089776) (lf 1138699)) (node (lf 11068532859376786292772) (lf 7084387479601361141788) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6375989323) (lf 918844280247222326) (lf 6375989323) (lf 6375989323)) (node (lf 1693419988264583272) (lf 1103490773108179006) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1204243) (lf 837764092583575563) (lf 1204243) (lf 1204243)) (node (lf 102266595197074) (lf 15033172022) (lf 102266595197074) (lf 102266595197074)) (node (lf 8120967241) (lf 105559827841088) (lf 8120967241) (lf 8120967241)) (node (lf 3260685) (lf 8560172030501967134728) (lf 3260685) (lf 3260685))) (node (node (lf 32437673631771) (lf 981896878281670732) (lf 32437673631771) (lf 32437673631771)) (node (lf 1144019871287689390) (lf 15435874404) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1859683) (lf 1035947767908483156) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 8560199054298754662412) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597579) (lf 3424627) (lf 8560172040397571784730) (lf 1597579)) (node (lf 12013887651) (lf 8265042148516679974936) (lf 12013887651) (lf 12013887651)) (node (lf 7047028805) (lf 109956800512052) (lf 7047028805) (lf 7047028805)) (node (lf 7315726385) (lf 1103473179177041956) (lf 7315726385) (lf 7315726385))) (node (node (lf 95118293082253) (lf 1008892087766876188) (lf 104465953570878) (lf 95118293082253)) (node (lf 103915460010125) (lf 900805694092541980) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758963857) (lf 139646433148982) (lf 13758963857) (lf 13758963857)) (node (lf 2007277) (lf 1103509466953613406) (lf 2007277) (lf 2007277))) (node (node (lf 7748434236364146507923) (lf 102258474123275) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12886417560) (lf 109964048269376) (lf 12886417560) (lf 12886417560)) (node (lf 104576584825607806998102042) (lf 918844280918343752) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3277079) (lf 7231790286609372577804) (lf 3277079) (lf 3277079))) (node (node (lf 8043492070650799079562) (lf 136348770959444) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9445602264933595545776) (lf 94563637575724) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 57731273482279) (lf 136347495727190) (lf 57731273482279) (lf 57731273482279)) (node (lf 3408193) (lf 7453178241490100633620) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9463472261) (lf 3506557) (lf 7453376408669798318116) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 112160655638556) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99739700883462732043010058) (lf 126450682986548) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 111830139851395718072385586) (lf 1103489671985922086) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 385035) (lf 12886007872) (lf 8191264200311683235902) (lf 385035)) (node (lf 4228243495) (lf 102266124582956) (lf 4228243495) (lf 4228243495)) (node (lf 6107586627) (lf 900822185827434554) (lf 6107586627) (lf 6107586627)) (node (lf 140754603131070) (lf 8191029983444245594120) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 85771907383428) (lf 5771804683) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015911276715) (lf 126457259802696) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101304989) (lf 1035937872303800392) (lf 15101304989) (lf 15101304989)) (node (lf 3244321) (lf 828747003226963980) (lf 3244321) (lf 3244321))) (node (node (lf 990878240020267148) (lf 1117012563684425818) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161600707) (lf 8043681230626878980140) (lf 14161600707) (lf 14161600707)) (node (lf 1108013067185963174) (lf 1103458883646619656) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3195211) (lf 8560145015501272629268) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1237127) (lf 837753097467133963) (lf 7453376409769309945894) (lf 1237127)) (node (lf 11745468587) (lf 900805692213329948) (lf 11745468587) (lf 11745468587)) (node (lf 12249124496039062568972) (lf 864793387331960886) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2040053) (lf 1103489672657010736) (lf 2040053) (lf 2040053))) (node (node (lf 1695903) (lf 15033524320) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 13690830900) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510272597) (lf 1116994970223034426) (lf 6510272597) (lf 6510272597)) (node (lf 3260675) (lf 828759097586614280) (lf 3260675) (lf 3260675))) (node (node (lf 1677910025) (lf 1144016568389681163) (lf 1677910025) (lf 1677910025)) (node (lf 35738356244527) (lf 17046683732) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025195679) (lf 112156897607756) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309867) (lf 7305703363693911605260) (lf 3309867) (lf 3309867))) (node (node (lf 10671579287) (lf 10200989720) (lf 10671579287) (lf 10671579287)) (node (lf 918844288368394372) (lf 1116987273641639980) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136355080093896) (lf 1103509461182251016) (lf 136355080093896) (lf 136355080093896)) (node (lf 3227993) (lf 7305703369191469744150) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 7305658335394219212826) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 864774695634255896) (lf 1335331) (lf 1335331)) (node (lf 927851487757353094) (lf 102261292744756) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1941677) (lf 134702523662358) (lf 1941677) (lf 1941677))) (node (node (lf 614411) (lf 85765531074571) (lf 101166881816624) (lf 614411)) (node (lf 97318390292645) (lf 8264979100320919928860) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 112156897542198) (lf 7449862223) (lf 7449862223)) (node (lf 1153058410315284664) (lf 1103509464806129726) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1812127763) (lf 94567328809004) (lf 1812127763) (lf 1812127763)) (node (lf 11363716796102272647188) (lf 17046683702) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12691792315561036808216) (lf 105559827857472) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3244303) (lf 8560181037701221892104) (lf 3244303) (lf 3244303))) (node (node (lf 85232590831888008332066826) (lf 112159514984524) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1144019321196232862) (lf 139653412798566) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6913024035) (lf 1144037459110920276) (lf 6913024035) (lf 6913024035)) (node (lf 3522871) (lf 5682272796012252938260) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 828753601907441700) (lf 7158066364012550996100)) (node (lf 29140078338083) (lf 83569595285528) (lf 29140078338083) (lf 29140078338083)) (node (lf 13490512069) (lf 109957874253876) (lf 13490512069) (lf 13490512069)) (node (lf 958547) (lf 101166076616740) (lf 958547) (lf 958547))) (node (node (lf 112711552835717) (lf 1144000075715018763) (lf 1044942878038360132) (lf 112711552835717)) (node (lf 8707655931444491223180) (lf 1116978477548601372) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008919579920498832) (lf 139646433263670) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 1941693) (lf 7453115184498247565320) (lf 1941693) (lf 1941693))) (node (node (lf 46731190542357) (lf 9328820276) (lf 46731190542357) (lf 46731190542357)) (node (lf 136352328261784) (lf 119859653066816) (lf 136352328261784) (lf 136352328261784)) (node (lf 122610245066907) (lf 8486421118188385828936) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195163) (lf 8559955859918876213260) (lf 3195163) (lf 3195163))) (node (node (lf 1946378261) (lf 119856096297046) (lf 1946378261) (lf 1946378261)) (node (lf 1153027620096901296) (lf 1144008871808253996) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 56631493189671) (lf 9150593986731289870426) (lf 56631493189671) (lf 56631493189671)) (node (lf 3547567) (lf 7453232284685629177876) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3408255) (lf 828759099599880230) (lf 10000375941)) (node (lf 95668720124038) (lf 123155772080156) (lf 95668720124038) (lf 95668720124038)) (node (lf 13893214411) (lf 126450683002932) (lf 13893214411) (lf 13893214411)) (node (lf 2007219) (lf 1103509463195516966) (lf 2007219) (lf 2007219))) (node (node (lf 1187979) (lf 13422911560) (lf 8560181070686570725444) (lf 1187979)) (node (lf 11879702695) (lf 11543412780) (lf 11879702695) (lf 11879702695)) (node (lf 5704818709) (lf 9150485882748046737466) (lf 5704818709) (lf 5704818709)) (node (lf 17249067257) (lf 7453178234893030866952) (lf 17249067257) (lf 17249067257))) (node (node (lf 84022336846697872777953286) (lf 123151745204235) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 855787295844221082) (lf 13690912844) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690034767) (lf 981894676641169480) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227941) (lf 7453178237092054122508) (lf 3227941) (lf 3227941))) (node (node (lf 990895282651824268) (lf 123154631262304) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1613893) (lf 918828887755554860) (lf 1613893) (lf 1613893)) (node (lf 1108012517094375590) (lf 1103472077786349576) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3375437) (lf 8560199058696801173524) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9739988966106397196292) (lf 83572212531224) (lf 909828291207708714) (lf 9739988966106397196292)) (node (lf 12550791339) (lf 1116978477548339228) (lf 12550791339) (lf 12550791339)) (node (lf 13758980237) (lf 102261292744758) (lf 13758980237) (lf 13758980237)) (node (lf 8121147479) (lf 999895882152001584) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140957193) (lf 15436144742) (lf 1140957193) (lf 1140957193)) (node (lf 97318457409680) (lf 15033172020) (lf 97318457409680) (lf 97318457409680)) (node (lf 6510272585) (lf 9371927876426256826426) (lf 6510272585) (lf 6510272585)) (node (lf 3482023) (lf 8191147077034557440008) (lf 3482023) (lf 3482023))) (node (node (lf 204821) (lf 105562176667712) (lf 204821) (lf 204821)) (node (lf 69823216705567) (lf 15435874390) (lf 69823216705567) (lf 69823216705567)) (node (lf 140202699612319) (lf 112156897624140) (lf 140202699612319) (lf 140202699612319)) (node (lf 3457325) (lf 909828289194442764) (lf 3457325) (lf 3457325))) (node (node (lf 14966579351) (lf 112160387203096) (lf 14966579351) (lf 14966579351)) (node (lf 112163609419908) (lf 9372062976718496792620) (lf 112163609419908) (lf 112163609419908)) (node (lf 16644907208) (lf 666609718919331852) (lf 16644907208) (lf 16644907208)) (node (lf 3473755) (lf 909828289865531414) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 7453250302382673575962) (lf 1335429)) (node (lf 3422904355) (lf 1008889885857595416) (lf 3422904355) (lf 3422904355)) (node (lf 1035941177349128326) (lf 900825483422728244) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8523735119) (lf 909809596355919894) (lf 8523735119) (lf 8523735119))) (node (node (lf 1663115) (lf 918820095219302428) (lf 7453367408067613327408) (lf 1663115)) (node (lf 95119232770189) (lf 864776897073512476) (lf 95119232770189) (lf 95119232770189)) (node (lf 1827023) (lf 5772050486) (lf 1827023) (lf 1827023)) (node (lf 1007707) (lf 134703328641092) (lf 1007707) (lf 1007707))) (node (node (lf 82814444134824463330082835) (lf 981879282806915083) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 34638307581975) (lf 12482936890) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 1008911876358930496) (lf 1794139) (lf 1794139)) (node (lf 3424531) (lf 5534689831825006821388) (lf 3424531) (lf 3424531))) (node (node (lf 102815008792731) (lf 9328836692) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691421881) (lf 864785690750517292) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859747) (lf 1117019159478976596) (lf 1859747) (lf 1859747)) (node (lf 3473723) (lf 7305586274501646270484) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483101701) (lf 3539321) (lf 7010555471708161441828) (lf 2483101701)) (node (lf 10773132750418740527108) (lf 1116976278525362200) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 128106595147913) (lf 1008918473160097844) (lf 128106595147913) (lf 128106595147913)) (node (lf 974931) (lf 909817292534661156) (lf 974931) (lf 974931))) (node (node (lf 7527046280383705464964) (lf 1105972) (lf 108864000081990) (lf 7527046280383705464964)) (node (lf 1433647) (lf 9371927859933582409756) (lf 1433647) (lf 1433647)) (node (lf 123158994157712) (lf 864793388674187322) (lf 123158994157712) (lf 123158994157712)) (node (lf 69826438225983) (lf 7231790284410349322248) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 83417800140907063963435012) (lf 119856096297012) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638576050203) (lf 136352327729216) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253867162) (lf 1008916274136907848) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3375389) (lf 7305586270103599759372) (lf 3375389) (lf 3375389))) (node (node (lf 1279038238836817932) (lf 6711590923) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5033746499) (lf 9371783753541599313964) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798886) (lf 9372063002007264231514) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227973) (lf 855785094202769428) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 85771235328007) (lf 891813892429758502) (lf 13221666949)) (node (lf 1035923583015338118) (lf 139648446742556) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698537163) (lf 119853479051316) (lf 14698537163) (lf 14698537163)) (node (lf 1859795) (lf 909820591069544490) (lf 1859795) (lf 1859795))) (node (node (lf 1695889) (lf 688139) (lf 1044942873072304196) (lf 1695889)) (node (lf 12819226791) (lf 11543543852) (lf 12819226791) (lf 12819226791)) (node (lf 6376054855) (lf 102260353433658) (lf 6376054855) (lf 6376054855)) (node (lf 17249018049) (lf 7453223270889304653832) (lf 17249018049) (lf 17249018049))) (node (node (lf 711652314142883974) (lf 864793387331960843) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953559227) (lf 136353133035596) (lf 12953559227) (lf 12953559227)) (node (lf 52232909938767) (lf 9150593976835685220424) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227943) (lf 7453223273088327909388) (lf 3227943) (lf 3227943))) (node (node (lf 516127) (lf 139646433263627) (lf 516127) (lf 516127)) (node (lf 46734412161093) (lf 1008900880974118956) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273498697) (lf 1103486371437723656) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490125) (lf 7453178242589612261398) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9740205143287027277830) (lf 1008889888475185176) (lf 7305793452179133595690) (lf 9740205143287027277830)) (node (lf 26941055131685) (lf 918820090991263772) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906480325) (lf 918839882200645686) (lf 15906480325) (lf 15906480325)) (node (lf 8523800631) (lf 134703463465030) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288473609) (lf 16643981323) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 17046683700) (lf 1466419) (lf 1466419)) (node (lf 5839069209) (lf 8043681241621995257920) (lf 5839069209) (lf 5839069209)) (node (lf 3211529) (lf 909828288926007304) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462613) (lf 105559827677195) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115691405487) (lf 14630551642) (lf 106115691405487) (lf 106115691405487)) (node (lf 9371954918371161129118) (lf 1035940071327170636) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211569) (lf 7453340366678639755276) (lf 3211569) (lf 3211569))) (node (node (lf 6509813789) (lf 123155503644696) (lf 6509813789) (lf 6509813789)) (node (lf 56630151028807) (lf 5637586996) (lf 56630151028807) (lf 56630151028807)) (node (lf 15839543466) (lf 909804098797781004) (lf 15839543466) (lf 15839543466)) (node (lf 3277151) (lf 7453367393773962166294) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 548869) (lf 3424613) (lf 909809595483504662) (lf 548869)) (node (lf 6510092317) (lf 7379472332187444281368) (lf 6510092317) (lf 6510092317)) (node (lf 56630687948871) (lf 136347495350324) (lf 56630687948871) (lf 56630687948871)) (node (lf 893029) (lf 1103478675661520916) (lf 893029) (lf 893029))) (node (node (lf 900799099506311300) (lf 10469212171) (lf 8560199070791429079082) (lf 900799099506311300)) (node (lf 59926403964941) (lf 85768618295324) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854107422429315212) (lf 1035933474257109046) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712130791) (lf 134705745166440) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879456905) (lf 94561490010123) (lf 11879456905) (lf 11879456905)) (node (lf 3959840787) (lf 688182) (lf 3959840787) (lf 3959840787)) (node (lf 8120868937) (lf 105558888316992) (lf 8120868937) (lf 8120868937)) (node (lf 3178765) (lf 7305793433487435923464) (lf 3178765) (lf 3178765))) (node (node (lf 101165338640520) (lf 112155823800331) (lf 101165338640520) (lf 101165338640520)) (node (lf 140200551866543) (lf 126458870415456) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101321437) (lf 136347495612500) (lf 15101321437) (lf 15101321437)) (node (lf 3424565) (lf 8191246158425383026700) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597575) (lf 3482023) (lf 7453340374375221149722) (lf 1597575)) (node (lf 11476983971) (lf 9371810764144247308312) (lf 11476983971) (lf 11476983971)) (node (lf 7047028807) (lf 105559827677236) (lf 7047028807) (lf 7047028807)) (node (lf 7449976937) (lf 1103492969715548186) (lf 7449976937) (lf 7449976937))) (node (node (lf 81000833945388945089052676) (lf 981870486713761803) (lf 891817192172601406) (lf 81000833945388945089052676)) (node (lf 130304007577765) (lf 900805693153017884) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101190349) (lf 139646433132598) (lf 15101190349) (lf 15101190349)) (node (lf 2105581) (lf 999910175803162698) (lf 2105581) (lf 2105581))) (node (node (lf 14161207443) (lf 1116987274916986924) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 126456320278586) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12765696389844703002650) (lf 9371981922920320254016) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3162391) (lf 6493920523659648335884) (lf 3162391) (lf 3162391))) (node (node (lf 120409073901723) (lf 123154631229524) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557171377) (lf 1144008871808237612) (lf 106115557171377) (lf 106115557171377)) (node (lf 107598678076771388835266596) (lf 1117015860944044118) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277119) (lf 7010456383720266088468) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 7453340379872779288612) (lf 2483200005)) (node (lf 11544076420) (lf 102265050841116) (lf 11544076420) (lf 11544076420)) (node (lf 1044945627757707400) (lf 119852807913524) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 811091) (lf 101166210785318) (lf 811091) (lf 811091))) (node (node (lf 647185) (lf 1138742) (lf 7305793463174249873470) (lf 647185)) (node (lf 3154468903) (lf 9372062967922403770396) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 9150449853951027707962) (lf 6107619411) (lf 6107619411)) (node (lf 141304358756543) (lf 7231799291609604079624) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 702645114753925252) (lf 105557411676171) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11585104749883086422042) (lf 119860189937736) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832853197) (lf 981894675970048072) (lf 14832853197) (lf 14832853197)) (node (lf 3522845) (lf 6125012663782550487052) (lf 3522845) (lf 3522845))) (node (node (lf 103914386137229) (lf 1008926172627337306) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161584323) (lf 7527172396562072010796) (lf 14161584323) (lf 14161584323)) (node (lf 127008828350631) (lf 1144040757645852772) (lf 127008828350631) (lf 127008828350631)) (node (lf 3293511) (lf 1044936278552674324) (lf 3293511) (lf 3293511)))) (node (node (node (lf 319495) (lf 774702701744422923) (lf 7453340380972290916390) (lf 319495)) (node (lf 10994466657705893576714) (lf 9371720694350722990108) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 59928551710733) (lf 126450683117620) (lf 59928551710733) (lf 59928551710733)) (node (lf 958565) (lf 101166881873968) (lf 958565) (lf 958565))) (node (node (lf 1433735) (lf 14630871130) (lf 1433735) (lf 1433735)) (node (lf 4362477613) (lf 12482723892) (lf 4362477613) (lf 4362477613)) (node (lf 52232641470487) (lf 1144016568389894202) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195139) (lf 7231889363602151653384) (lf 3195139) (lf 3195139))) (node (node (lf 1253401) (lf 102260353220619) (lf 1253401) (lf 1253401)) (node (lf 12684992669) (lf 819284) (lf 12684992669) (lf 12684992669)) (node (lf 105785658228184424664121374) (lf 112155958083660) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195179) (lf 7453250294686092181516) (lf 3195179) (lf 3195179))) (node (node (lf 4228112407) (lf 9150287705672744402968) (lf 4228112407) (lf 4228112407)) (node (lf 97926681079912863791333380) (lf 1008900880974135340) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738633) (lf 909801899774525448) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359063) (lf 7453232285785140805654) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548875) (lf 3359079) (lf 7453223280784909303834) (lf 548875)) (node (lf 10625756967207314882584) (lf 83569595023384) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 98531217821735768226848774) (lf 102260353220660) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315693613) (lf 134700107415572) (lf 7315693613) (lf 7315693613))) (node (node (lf 106507) (lf 85765396856843) (lf 891813893100847152) (lf 106507)) (node (lf 11068532859376786292748) (lf 7379535384781250838556) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449731147) (lf 109956800512054) (lf 7449731147) (lf 7449731147)) (node (lf 136905775456441) (lf 909831586185822270) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1543675923) (lf 864785690750451723) (lf 1543675923) (lf 1543675923)) (node (lf 29140480991253) (lf 819254) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510157849) (lf 1116998268757901376) (lf 6510157849) (lf 6510157849)) (node (lf 3293453) (lf 882780301137838088) (lf 3293453) (lf 3293453))) (node (node (lf 50031738724379) (lf 1008918473160097803) (lf 50031738724379) (lf 50031738724379)) (node (lf 1144019871287689374) (lf 16643981412) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 6913040483) (lf 1117012562409111636) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 909804097925365772) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3539315) (lf 7453376403172240179226) (lf 1335443)) (node (lf 15235113123) (lf 918817893578801176) (lf 15235113123) (lf 15235113123)) (node (lf 4899512329) (lf 109956934729780) (lf 4899512329) (lf 4899512329)) (node (lf 202317522370664) (lf 1103478676735262756) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 112710479126669) (lf 85768618082315) (lf 891820490707484740) (lf 112710479126669)) (node (lf 130303739076749) (lf 8486403079600620503068) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101173905) (lf 1144034160575987766) (lf 15101173905) (lf 15101173905)) (node (lf 2007261) (lf 122053643321438) (lf 2007261) (lf 2007261))) (node (node (lf 1220629) (lf 105557411659787) (lf 1220629) (lf 1220629)) (node (lf 16644571321) (lf 112163071557696) (lf 16644571321) (lf 16644571321)) (node (lf 122610379350219) (lf 8043699260418551283784) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293463) (lf 7305577262904345001996) (lf 3293463) (lf 3293463))) (node (node (lf 8043618172539944263818) (lf 139646433132555) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1153027620231151800) (lf 94563771793452) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 61029942616135) (lf 139646433263702) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440961) (lf 828752501322055700) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000343173) (lf 3539325) (lf 8191264186018032074788) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 10469670940) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12175202411205714526218) (lf 136347495596084) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023669) (lf 1103490771497566246) (lf 2023669) (lf 2023669))) (node (node (lf 647199) (lf 12885426187) (lf 8560289153779092930622) (lf 647199)) (node (lf 7449468967) (lf 105564659515436) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 8265042167208377647162) (lf 14698569923) (lf 14698569923)) (node (lf 1153061708849987774) (lf 8559964864919107715080) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 85772108734596) (lf 9328836662) (lf 85772108734596) (lf 85772108734596)) (node (lf 105015911276699) (lf 136352864600136) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832738461) (lf 1117002666804428872) (lf 14832738461) (lf 14832738461)) (node (lf 3277089) (lf 7010456379322219577356) (lf 3277089) (lf 3277089))) (node (node (lf 990895282651873428) (lf 1144034160575987723) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15235342531) (lf 900814490185564204) (lf 15235342531) (lf 15235342531)) (node (lf 1044962122311188646) (lf 1103463281693196296) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3244363) (lf 7305793440084505690132) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1368199) (lf 864774695634010123) (lf 8191264187117543702566) (lf 1368199)) (node (lf 11611234467) (lf 85767544537116) (lf 11611234467) (lf 11611234467)) (node (lf 1495254455082844172) (lf 918836583665713206) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 2023543) (lf 1103490772168654896) (lf 2023543) (lf 2023543))) (node (node (lf 1695919) (lf 1106020) (lf 1695919) (lf 1695919)) (node (lf 106114751766673) (lf 688180) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167561) (lf 1144016568389910586) (lf 5839167561) (lf 5839167561)) (node (lf 3293443) (lf 7231916385199915925512) (lf 3293443) (lf 3293443))) (node (node (lf 204823) (lf 900825483422728203) (lf 204823) (lf 204823)) (node (lf 69823350956091) (lf 14630469718) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202833862863) (lf 1035940071327039564) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326251) (lf 7453277316283856453644) (lf 3326251) (lf 3326251))) (node (node (lf 12819095707) (lf 102264782405656) (lf 12819095707) (lf 12819095707)) (node (lf 918844288368394372) (lf 9150593961442522431532) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16644907238) (lf 134699302109192) (lf 16644907238) (lf 16644907238)) (node (lf 3277145) (lf 7453277321781414592534) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1106053) (lf 3260783) (lf 7453232287984164061210) (lf 1106053)) (node (lf 2617548835) (lf 918817891968008216) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 1035930175722176564) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906480301) (lf 1103489670912180246) (lf 15906480301) (lf 15906480301))) (node (node (lf 1155211) (lf 837755296490422283) (lf 7453340386469849055280) (lf 1155211)) (node (lf 97318390292621) (lf 837755299309240348) (lf 97318390292621) (lf 97318390292621)) (node (lf 12322920488879339946054) (lf 1035940071326974006) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1121531563521933496) (lf 1103490773510832196) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3422740499) (lf 94567060389932) (lf 3422740499) (lf 3422740499)) (node (lf 1387172460461588500) (lf 105565599039546) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12691900401952093700120) (lf 1144019866924793920) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3260687) (lf 891787500392595464) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897477251082) (lf 1117004867103031372) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1581121) (lf 139654620758136) (lf 1581121) (lf 1581121)) (node (lf 1892579) (lf 126450683117652) (lf 1892579) (lf 1892579)) (node (lf 3359035) (lf 6272568606372032331796) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3424633) (lf 7453232293481722200100) (lf 1089541)) (node (lf 55528894275619) (lf 1116976278525345816) (lf 55528894275619) (lf 55528894275619)) (node (lf 110514274869385) (lf 1035937872303685684) (lf 110514274869385) (lf 110514274869385)) (node (lf 958515) (lf 1103486373316771876) (lf 958515) (lf 958515))) (node (node (lf 112711552966797) (lf 1144000076588236828) (lf 909835988728627270) (lf 112711552966797)) (node (lf 8707709976289488486540) (lf 85768618557468) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 113263389507728) (lf 1144040757645852726) (lf 113263389507728) (lf 113263389507728)) (node (lf 1810621) (lf 5534689829625983565832) (lf 1810621) (lf 1810621))) (node (node (lf 46732801155093) (lf 5771788299) (lf 46732801155093) (lf 46732801155093)) (node (lf 136352328261784) (lf 123158187999296) (lf 136352328261784) (lf 136352328261784)) (node (lf 122610245001371) (lf 9150503904843137646664) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 666609718046916620) (lf 3244315) (lf 3244315))) (node (node (lf 1946378253) (lf 123154362794070) (lf 1946378253) (lf 1946378253)) (node (lf 1597507) (lf 7084387488397454164012) (lf 1597507) (lf 1597507)) (node (lf 65428391780423) (lf 1035947767908565082) (lf 65428391780423) (lf 65428391780423)) (node (lf 3457347) (lf 7453250299084138692628) (lf 3457347) (lf 3457347)))) (node (node (node (lf 11074117765) (lf 3441023) (lf 7453277330577507614758) (lf 11074117765)) (node (lf 1035923583015338118) (lf 10469802012) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980291) (lf 136347495612468) (lf 13758980291) (lf 13758980291)) (node (lf 2023651) (lf 134701315375142) (lf 2023651) (lf 2023651))) (node (node (lf 1187975) (lf 13691314252) (lf 891820485741428804) (lf 1187975)) (node (lf 12819243183) (lf 11543429164) (lf 12819243183) (lf 12819243183)) (node (lf 12544308434414017740820) (lf 8043699252721969889338) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17249067233) (lf 8191047997842755108872) (lf 17249067233) (lf 17249067233))) (node (node (lf 84023517438318590189256710) (lf 123154631229494) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 855787295844155546) (lf 119860458373196) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825498701915) (lf 8486484168583169130568) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309861) (lf 8191048000041778364428) (lf 3309861) (lf 3309861))) (node (node (lf 1302559) (lf 1144037459110920203) (lf 1302559) (lf 1302559)) (node (lf 42336097181763) (lf 918828888695078956) (lf 42336097181763) (lf 42336097181763)) (node (lf 1908841) (lf 1103473177297993736) (lf 1908841) (lf 1908841)) (node (lf 3391821) (lf 909808495971876884) (lf 3391821) (lf 3391821)))) (node (node (node (lf 79791760533807327459983364) (lf 83571944112152) (lf 1044936280029069354) (lf 79791760533807327459983364)) (node (lf 12550758563) (lf 837755296490635292) (lf 12550758563) (lf 12550758563)) (node (lf 121509793849541) (lf 1035930175722176566) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121147447) (lf 1103509463866605616) (lf 8121147447) (lf 8121147447))) (node (node (lf 139277) (lf 15435874315) (lf 139277) (lf 139277)) (node (lf 864788446912544912) (lf 819252) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120967255) (lf 1144016568390025274) (lf 8120967255) (lf 8120967255)) (node (lf 3547567) (lf 855785093397463048) (lf 3547567) (lf 3547567))) (node (node (lf 1677893641) (lf 105558888153099) (lf 1677893641) (lf 1677893641)) (node (lf 96111964126363120197550110) (lf 16643981398) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1144037465621479630) (lf 1117004865827684428) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3506477) (lf 1044936278015803404) (lf 3506477) (lf 3506477))) (node (node (lf 14966841503) (lf 10201235480) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 102258474139700) (lf 1630279) (lf 1630279)) (node (lf 15906463915) (lf 1103489670241091596) (lf 15906463915) (lf 15906463915)) (node (lf 3490139) (lf 7305766419586253045782) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 765696606430642202) (lf 1597573)) (node (lf 6644129827) (lf 1035911484024471576) (lf 6644129827) (lf 6644129827)) (node (lf 1646665) (lf 918839882200645684) (lf 1646665) (lf 1646665)) (node (lf 8523735087) (lf 1103509462121775126) (lf 8523735087) (lf 8523735087))) (node (node (lf 1155085) (lf 85767544340491) (lf 7453376415266868084784) (lf 1155085)) (node (lf 103915460059277) (lf 8486367050803601473564) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893198023) (lf 119852807913526) (lf 13893198023) (lf 13893198023)) (node (lf 1007675) (lf 909835984232333382) (lf 1007675) (lf 1007675))) (node (node (lf 10134659219) (lf 1008900880973791243) (lf 10134659219) (lf 10134659219)) (node (lf 65425170161703) (lf 12482953274) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909905947) (lf 9150593972437638709312) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178773) (lf 5682263784414951669772) (lf 3178773) (lf 3178773))) (node (node (lf 120407194837147) (lf 119852807913479) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691421873) (lf 94563637559340) (lf 106115691421873) (lf 106115691421873)) (node (lf 55531981545509) (lf 1144050653250650196) (lf 55531981545509) (lf 55531981545509)) (node (lf 3506491) (lf 7453160227091591118868) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 7231916400593078714404) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 9150593950447406153752) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15638012101) (lf 112156897542196) (lf 15638012101) (lf 15638012101)) (node (lf 974899) (lf 909817292937314340) (lf 974899) (lf 974899))) (node (node (lf 7527046286980976582794) (lf 425995) (lf 999910180299456586) (lf 7527046286980976582794)) (node (lf 3288719403) (lf 9150593952646429409308) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 864793388808405050) (lf 1728595) (lf 1728595)) (node (lf 14093884496544902529118) (lf 7305577260705321746440) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 83418980732527781374738436) (lf 123154631229492) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 32439015923739) (lf 139650862661696) (lf 32439015923739) (lf 32439015923739)) (node (lf 999920078253801626) (lf 109957874352200) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3391773) (lf 7453160222693544607756) (lf 3391773) (lf 3391773))) (node (node (lf 86322065875085) (lf 9328951382) (lf 86322065875085) (lf 86322065875085)) (node (lf 6644359235) (lf 7379562415175108132908) (lf 6644359235) (lf 6644359235)) (node (lf 128108608643271) (lf 1117015860944076896) (lf 128108608643271) (lf 128108608643271)) (node (lf 3162439) (lf 882806691967041556) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 702645113813434392) (lf 909828290939273254) (lf 13221798021)) (node (lf 1400875) (lf 774704901438930972) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 1144034160575987764) (lf 14698504387) (lf 14698504387)) (node (lf 1859763) (lf 1103492970789290026) (lf 1859763) (lf 1859763))) (node (node (lf 1302667) (lf 1138772) (lf 8191264204709729747014) (lf 1302667)) (node (lf 1450033) (lf 126455380754476) (lf 1450033) (lf 1450033)) (node (lf 6376054807) (lf 981886979388637242) (lf 6376054807) (lf 6376054807)) (node (lf 17248821441) (lf 828753600028393480) (lf 17248821441) (lf 17248821441))) (node (node (lf 711652314142883974) (lf 900822184887795723) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12685107373) (lf 139651667968076) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451415) (lf 9371954905720602493000) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260711) (lf 828753600296828940) (lf 3260711) (lf 3260711))) (node (node (lf 778271) (lf 1117019160754192486) (lf 778271) (lf 778271)) (node (lf 55530505183301) (lf 94564711563308) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121032807) (lf 1103489669972656136) (lf 8121032807) (lf 8121032807)) (node (lf 3539277) (lf 7231862349700968775702) (lf 3539277) (lf 3539277)))) (node (node (node (lf 110511187370117) (lf 1008889888743620632) (lf 7453367404769078444074) (lf 110511187370117)) (node (lf 26941055131661) (lf 85767544553500) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758931085) (lf 105558753935414) (lf 13758931085) (lf 13758931085)) (node (lf 7986798679) (lf 111063023394890) (lf 7986798679) (lf 7986798679))) (node (node (lf 401425) (lf 16644137080) (lf 401425) (lf 401425)) (node (lf 3691421747) (lf 12482723894) (lf 3691421747) (lf 3691421747)) (node (lf 8120885273) (lf 900825485301841984) (lf 8120885273) (lf 8120885273)) (node (lf 3227913) (lf 999900281473581064) (lf 3227913) (lf 3227913))) (node (node (lf 101715094462601) (lf 1144019866924613643) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115691405471) (lf 126458467762266) (lf 106115691405471) (lf 106115691405471)) (node (lf 1144037465621381278) (lf 1117004865827799116) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3244337) (lf 8191210129628363997196) (lf 3244337) (lf 3244337))) (node (node (lf 4362313753) (lf 10201366552) (lf 4362313753) (lf 4362313753)) (node (lf 56630687899719) (lf 5771804724) (lf 56630687899719) (lf 56630687899719)) (node (lf 15839346858) (lf 999876090942701580) (lf 15839346858) (lf 15839346858)) (node (lf 3318163) (lf 7453376400973216923670) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p33190 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ac0728254a50b1c440694247848e0932415c84710561932941c36f15fd4a061e183eca4f3018c93c527f867a0dda93ec06300f949ee276820ca4f300f403a527782da03ec1608760a32f018c01f843100ed1d8603191d50ffe1d841258011000a465a8eac0630e061cbc8ea51c5a38a09423d3c8190f4d49d61cb927384f60bc28d7d1af05e149c615282faa4df04540f08093067a0c740c9925124db472439b51a3802a034c8d186e6a4d71ffc3b6526980da07d40af47bd90621ef2933c223056d499608f9214a4c701b40b047c98f521f22930c3a105f1497e08f814aa3834704069525d8446090292dc71301a5496608182f0a4af4824105525580c603d4052807724a7481c3855251822a0552132c33d04c9493e26385530a4d49362a98dc0a44b01bc912524181d64902925c09304c9488e3329222a4930dbc1cd524790aa1e664238798a48b47243a6524390321daa920c0d905f148fe038849b082b0f0c20a523d80b6052a91dc76d0ffe1c3a91cc103054a0bc291bc2d505f148d604b8103054a47ba919c76d002a1ffc3775231854a0bd2917c2d504a948b6346922b8d4620d44238844a39f036407291cea45301b4913c11f02c1489616a9180a44719c4346522190aa1fce42387f2a43f47243b44837907220da38cc71901a5487633583010625455e3b2915705d547ae10d87aba3d6461a3cbc39b0f561e5a361c67b0ab21b0a90dc301062148662ed90f8a2fb0c0c1b9834290a3214c428917c8e431c8442086fca42f040437852018cd6480290ac06d03e60572900c3012401484e133921181a6468c3b3520f907e1d92906c1010105482e418875ca4131d34903c8310dfd47ee03391faa40b05b4105520380ca034c8e3815aa4030c448b68342a3ff214c3cb51fd8cd60c448bd868ca3f700ec03a470990821c2287ec64d0d4643f441451f98e221d94069819104d547de37c86c2a3eb199437c917ca3e743b4401518d8c9a463440151f1820a47be02b80b8a3db024c033821b23b647ae133875b23d321043b351c5a38a1d728f3c06723b547960ec81b701a6029c8e0c711107e1c1a378c097009a02e2372c7590ec21b9437886fb0f8e47023e1c71501a51bae06987110e2a1b9437586fb0f8647068e08078a3c7034c205871523c320c43e151df8eb2476a8eec7610ffe1f1a8edc21b049947661de84e90821475e08a91c2a3ab01d40018154a3a7014489451d1814a0bac38488410ef9473e0278082a39b027424c80f0a397471c06951c3a386034a8e4c8310e55471e39591c590621c528e1c717228a05523c0c6f10f014706003840aa37f015c12051bd907e1c9a8ddc167010546e6032803d01f605b48dbc075230b034c8c286faa36b0b748d9c06f04a946c640c8738a35f0e5c10551ad8f7e1d228c9d1930eb146ae0f08154a35320fc3ac51a780d6020a8d2c8410e691efe41f87bea347210438951a18e9208328cfc3970912082c06991850e9106be04c81aea33b0e5416b83b4a337036417851998302020a396c72d10321d7a8cbc15500ea46563939193907e1bea8c8c74b231f2104390518d90a620a28c5c6f10ec146260268082848f1d8406986f10e31090e121801d048d06c604c81b0a30f086c12541b1824606c28c2c83f0e21460e03782dd2303088412a408980d60222412c6310deb1bd4412511780a6445a877c6c10df3214437c884390861a8a3cac09903610e3e33890ee871b0e3c075838c8def1bdc3ca516da2da1e5a8bfc2290456198a057c365015d45f63389170a2f720d43c2c8470f0945e63d7839aa2ef0b7c1cd47ab8df21eaa8bac67d0d8545ce3d5878f90a61e3a8b8c69b0d8545be428916d90a61e0a89bc3130f0f1a8c89b8786a2d7054c193482d905a19323f8c7f110a61cf28b4c6850d99459e3fb88010f3d459642987f08de71bcc3c983268fcf214c3f3516390721e1a057c54f015e0742882c651220945861b286b8a2bf0b6c13c44bd8d361afc317885110a6207a259c4b301ba12f28aec67d06e20c928adc38106a9456603581070105446e1e5911a8d331b6c34c5157907e1dea8aac35f06b1454e06c80dd0af145468998696a29f128c0fa8578a29b1b648a5c3630d7145260388414a28f1f148a2c8190e59450e20b91418b7e170c331513f83ea059289ec6072277199c2d491398d46201c89bc839109144d6038849f082944ce3428576a26301c43498687083944be36e8698a25b1a1c34b512b80620532894c06b088a021a893c6170d7144963368698a24719b43428694a243127425d511f80d6041c043444380d6110c043511d8d0a1a242f6511b813a127c23051198b12161c35c5111813a0f14888457b893601c421a83c3082d15de2bd80ed0aed443624d910ca22f01ac0848441010d4456035849b0876105a889c06b02121104042511188e21264230510f893610ec20a510d887612ea885c6a30736211442387aca213153c1b386b8a20f194c882c3652207153c35c51018a4a43fe35187f121fb214c42150fb844e09e287cc6650d1a169441a8805908e201287bc28d21eb1a8c3ba8827109543ce30b854b0d7143c625484b101e143be34686c1106643b64298850a1d7182c1738632a1d31a7c181836b0681097611382d904b9439e34e8553098e1492872c60908d1438e173860b0519) (ReplayFast.packedGroup 6 0x454166821b063a09ac3b487670eda20c442087ff0e561e8c39d83d724fe07fc0c943218642105428f901d1fd23d9c07c8399036e05bc393c1e307ae4914105451f8586024c10d851f1fba3cfc0f1833d01f209fc135876d0ffe1c3c39d81b70de3029400181928abb0e5c196451f863a086c04980670586147c7aa827f0f55147e18e821b0126019c161833d25f910561619053202e3f9c7b0809303c60cf408a827f04d21db43ff873b036e064a1fdc43b20d90c860358101009a0c841fd901d1fd246ec0f1810105860f5c393883f0e921dec07f8399041606cc96086f087f70fec7ee841d01fe105220ec04d020201ac8dd4415863a079c10d804d02020b0c1cc841d10621054811441d812604043a687690416099c0d9827b0de11056033806b0e564ba48cc8fac87f7086c04982c3067a09ac3b4876710622104395874b01fe0134080806b2376078c026810100d60f5c7fa8399041606d48cc8f9e87af078c033831d24a10c8680b80ff009a040403591bb1fce045403281e320a60cf40498e5302020b0c1eb81b323de1da43b3876d106221043ff872b0e261e8c39d925102ae034c0cc8321098e157429287f7100221641cc83790c3a1afa1ebcfe7022a078c19e809303261cd4420874b25950c661eb831920ce425c81390791e0a3fe40b683fb03c203f410d80910582019c20e84151f9601540f0821b01220b040338e931d1e06cc39c81050a3d1ce608a81e101fa024437d86ff107e20c439387650e9a4a5c133820d050243fc873451f81fa01f420f851f04ce1d9c42087130e96034c10684890b0612ea28fc0fd00ea00fc864809704f611fc05e4415822a03f410d80910582019c01d91fb0df620fc371875923f200541268489076e100c865807108290fee0f080fd04360244160806702da0fec0d9841d883a47b413385ab0ed21d9c41888410dfe1c4c03a807d01a600fc1fe92f4883b025c13d827d23e2411a20ac067082a107437d85ab107e477a20ac07500fa00fc20f841521910fee0b6811503c2024403381950e6e1cd441888410dfe1cac3ae871300ea01f494b824d01a600fc1fd85ab25e90c661eb91eb20ae414c77290171fce0b0c049833d00c603f40f1811525760c8418c87390332064c28e816d073206d47da851f20de4bdc3b388410e961e8c10983790b061aec2bb52f780aa024c161826b04d2085410c827b048240da28fc11501263944729851f237e09ac134821f251147be049809704d609a410c827b23de40da8dfc7690ece20c4420872b0e264bdc0ab4739867a024c161873910321dac1358269042a086413d91bf206d4aee0b681e301fa018c19e82c324a21c9c41f86fb00c6024c8ea87ff0eda4aec13551eb80ce0b348f5831d1fba3fbc7658fe90122078c07e833d043609ac3b388410e261e8c069839906f2187480352f182223e7a8f5d1eb1daa40847ee81e724ed47ae166806701224bfc0f192f920e50f5e1eb91eb25e2415c8298ee5202e3d84161809325f70cf407e803904fe09a43b687ff0e1e06dc05252f1863a4bc47ee51eb87ae47ac1eb809103c64bec82b90531dca3f9c7b082c3067a018c13f82690ed220c4395816d24a14bee0f1809100ce0b3497d8ef320e63fbc7b7833d0436045407a803904d61da43b3883110821ba43ae8713002a094c0699303876e100c2d58489213e4c06038841ca5f70b34033809125f64bfe19e821b25fb09ac3b488310eba461a97dc1e325f33fa493b8eeaa5ef157406943d7a0ce425c81390791e0a3fe47be80670582024410d80fd03c2045401c827f04ce47b43b487670eda16ac41888410ffe1ba437f87130e1e005403c80d301520f5c1fc92f5a19215ec86551eba02e40847aa901d00ce0b34047827f23d54bce1359243a4861ce2978c09100ce0b3418e8fef1d963fa479f80fd067a086c01c827f04d61da43b3876d106221043ff86ff0efa1c3c03a82eb03fe02921d9c2cd00ce078c93f83b3230d1e9616681e3067a461c1bd83b38eba20c43d243ab87661aac1d547d38f521f4a8acc05122b1020e0278082a5df20fc39952ed811e03e4144804301494bae41887550eba08fc2ec824c84ab01bc0178254a5d3043c0b48154a5cf0ae4972c10305f14b8e01883f2a5c302640f892d2a30301bc8c052df85aa0bd296ec03307e54846908826aa5b7014c88952d980d6014404347178e2e034a96bc17f241949be033926ea5ab042c24d80f0a5a7042c968c49d01e147068e080a8a59f29dc1b88a8c810705ec041472590321c92966c2d707294b2e1cc820aa5932b3c566836f15c54b1e3df86faa58b46943e052c380de10e42e2841aa58309ec17552bf88c612da95ed24504254aee0028074a38b471406952b9858e461a95bc7c10f9b21043e652b581360b4c078471180c6034c388883f0df601e40028246a38f034c8e38156a567040c958c06f05aa03c2957d20904254ab606e92ab81de0bd2954c49d0b014a9e18e8760a54b09ac0088192a54701bc2d5825884b701bc12d52a1807202a294fc0dd05f14a7690387688e2b034c38a920700f14a6e15291bea467018c01e8219246609aa38dc71b01a54a6613d82f4a52f018c0b68156a52b047c0a6529381b203ac17a5291872e0bc2947c33b21f94a361b5820aa51710ac375c0630dd54a2614090fca50f)) (q (ReplayFast.packedGroup 6 0x254229468d8cca1a3235fc69b0d7d0d0634f83408a571a7429545278d3a149a1a3c69f068d0d1634f834486871a7c1a146c18d361b02362c69b0d8909a604982688b53199c2d445a38cce168a2d2c6670b49020e0368082902720e4416411d90720472403c83910251e4e41c8792900320e440347e3908e1f8a3ebc8470fad1dc642387708e7f211c39f46e990621ba23f6c8310fd91d5641887548e4720c439147cb907e4a12371c83f0dc51ed641f87ca8f671ed43d947a18f6a1e823c6c7b50f191de63da87788e8f1ed43a347f790021fda3f2c8010fc91f7640087dc8e8b20043a243c1904e0f0240ac82710291f6e41387da9013209c404471d90a61c72407c853101d1ea63d4881c8fff1ffc40d47578ffe1d5a3fec8190ff91fbe40c87ee8e9f20643a746e790821b9a3ddc8410f751d4e42087528d47213c3514829909a1a8a3f1c8450d451f8642586a28f6f2124351464d905e193238ec8290c99125e3f184968ddf1f8424b43c18f6e0f0208ec71d0239005637780148ddb1bb400a46e98dd20052373c6e700291b8e371801482c303ec0318160a3a70cf40f182c906ed46ae03392b8a30f045403291aa8dff076437f515f820201348d3515789364b0a89ac06f245d44be335921aa25b1a7492746c38d361b0a88fc09b22bd1a663368698a22719b4896510f8cda44ba886c071221d43ee084910c88c3027423040bd812e02f212cc06f04b1095e037825684f3026c13c4fd7813643ea349c66d0d25105e038841682cb01b40b2408580d60212045c06b011502ee04b80ba8173025c05c40bf812e02fa0afc06d02bd021e03580868d2f19b434b46958cda1a520d6c099035906ae04c81aa883301c420c441b80e2106a3d1c17d24c91db61e591348ecb014488f451f8212474a12ec06f04b90c6636b86b882bb41c424983fa80fb0c6403e9067212e409c83c82c10122086c07f815d1efa09fc0db82670eda1ffc38780a5006e00e402280410a3e3c120aed097204e41e47498e8f02ba3c143998fcb245205f48544759a2ae099a399c0ff03b2086c04882c100ce04440b981b5007647ec37d883f0dc61ccc3ac8765002a1bfc0ca91db230e099c2c984cd067e1a04944415d82ba1c4e0bf90a882bb0134036920c81a710ec865407d86320574069807d0e251d9e0be92288ab705e4106407d858601f480b8f55203a023c13f821b222501f60f1876700ce01f47758f6701fa00e41cc81b70ab63edc0b0877d82ce48a20b0d25700e901f6161806d043601f48ef81608eeb019c03a803702891d9e04882c320a63b9497d8f608ebb09ec12040d38632034c389d02120ae41cc04881e3067a0b3410d826b0eda1ffc39d90910dfe3eec0be86ff24523eea37fc091022206d40c940d382ba0c64069901d20a63bac0f183990ab63edc914817d20e91bc62cd80348ab703f40b981b524ae47ea20ac789063f209c3ba40d382ba0c64378841500fa3b548f78fad02fa408a03ec21b00ce059c04982c303c60cf48f5826b0ed21d9c41888410dfe1d74389874b0efa1e8c069817d00fa3bf2069c33d03c6019c0b3809305863b0403ec0fd0732084c3bd80d3076601f48ed837905020c7c219861b0ab612f220ac2c31dca405c07e81e3067a0e6420a8fb502fa417a378c06d0de23f5c76a91ef244e3eb28f7c39903ba03f410d80930586025c0b991fb0df61bfc41f88310eca1d34133820b04f609f40d991f1201d3f5e03691eb244e3f5a8f5c2c3043604440da87349faf0b0c049821b067a09ac3b388410e261da4418875d03c6019c76080fd01a6476c30d8fd68de30b0c0368ee5202e03f40f1833d073210549138fb4882b05cc0da82118e56082a0e6c0fd23f5058e036816282bb0c6403681cd2042415c839809103c60cf4166821b04d61db43ff873b04223dbc20a81b70e6a04447dd817b02b91056048810d023e064c0dc8fba8423105484841cd86321bc4108839923d647bc83a41cb839a1adc0e551ef82fe01b48f7811f02bb473c0ae51ef9ece3edc80e81b702ea27c44f18365039547ae20a9074a333019c975876884230b0c049821b042246647aa827f2227444c13351df821a047c39a91bb836e06d479851998586024c10d833d04d61d9c42087a30ed220c43ae81e300ce09348cc827f07320de430c8f8ea3330b0c049833d04d6444e3b388410efa1dea879c093067a09ac3b687ff0e1e1cd400180a48ef70b0c3bd42118422105481142118436024c03382c303c60cf413587670eda21043ff87130e961cec8798735032e04340888415058601b47e1817b01fe0e64108815d01a607d42aa90bea1e70404036841501061eae0da8fc28ef703fc1cc82ea8e6b024c0f1833d25e6064a378c2c320a6405c04981e3067a03fc39a8f6104fe06dc134876d0ffe1c3c39d86f08e6b105482f472b81261d3c3a5881910821dac39a92a4882b013403692d686431b7c1b190f286330c641909067212e409c83c8ff90582024410d80ff082a3df413f81b704ce1db43ff870f014a00dc02280410a3f43247e590a90302444a20ad027022a0784048851f009a040407f806b2376105228fc27b04fa090c823441584360b04033806b04ce47b43b487670b5620c4420872b0e26055c06984070912432c21d841a86430c84810905720e63fbc04881e3067a) (ReplayFast.packedGroup 6 0x86c15f926d04f602e405e81b3038e072424192fb0d720ce41d1838d0d8e4c1a936c82f0c363c6a927c07d02ba3b743d192011d9605bc03e815d1dba1e8c9008ecb022a379402a80ff03b2086c03382bf012649b40d981c703924bec19c900704ce09ec05e8483249d49b603e815d1dba086c02a80ff012602e413d927ea40301547e9c181234d3b76082920102ce03fc10d8067057e024c7e98de31bce3b040da811107b63b7402b900704ce437e13d80bd09064b02827c15724da0652803c1d90ed647a48d8874f24b6065410684890a3a15542c18f19200707dc2bc4fd382ce03fc0ec821b00ce0afc049804d02fe3f4c133827b04fa02e405e81b304863ec4088847f2096012426a813f0e3e46a43e586e323ce12241db840325ed3f4e07f81d900ce0afc04987690ed647a48e48755241646c43a7925b23ce12242d58fd3036a044437f820d032a1a7c2c1851d0aaa4c2480381f7209e400c96c81570876138c86f50078b564c2c7f190070a3e16c4802530b82ae138c2bc930b21bd3f4e7cf811502ae138c7e9930b8876106a984c21b04fa011c1ed866b04794806082920122be3b040b4929d1d954c1e78c84951e351c961dc813f0e4a1bb2900d15f1bc6379c76081b502220f6c76e92010bfd4c1610d920f04d64bfe19c838a9ca703f410d82bf105e099c3b485e11ca54bf62d593011f094bd610d82bf105e099c2d58769240e4bd297dc193248609aa927d24f0d714be61e18416a5e704f4979813ea5eb03f40e6927d25ea10a42bd8fd2a5ef16ac980904ca5eb03f40e68075007e3f42974c0fd057e09f48384e3f8436019c15f809325d209f47d88e3d1c7e04440e6803b0df61bf48d4920f0dc6463c12591e704d6164c09e813f0d020cfc979d12f098a4bae38e8782a5d303f410d82bf20e2099c7d88769240e073296bc051234d47668ec8768a5ab126c98052c3a18216c486142b58c2a0aca158c2b50d6a0ac2960c241044a180295dc6070fc50f6e10d82bf04fa20bc1ed8266a573153c1b281cea333184c35c43db84360afc3b4920b04961a043aa872324d6019c049804723320f6a2d3d1390b4d4a86950851f21814a968d5872d230d0f6e0238015047a08fc09f8593061e181c1ed85a3098a4632950c62b21853f567ea85b308763f4a94ec1f302c54a5e017814ca5131ae48fbc3a323ed4a06052800504cd475608a81d90e0e1c34977874f0326082c19c83fb872e0e2a10fd1650aaa14920aec0ff00fa0574772821f1ec209fc0db8039014a1c2c82f920707f601d47da816d0f463f9a10fc21f20bd394e903927c9ca3481c03a464d83b206d401d8160843f03fc15f836907f63ed402a87a31fce087c13d827d048640da10fc16d03b2394c72891d5043e1bec03a927d007e107c214906b20da11fc940421f822a46f4907883f04d2099c34184db067e087c19286f70c994a16082847f01791ce61e183f084c704540b681d9057e1bec97781950326098c39c527f8aba1d6293dd26b04cd493e1d183310daa0e32838c219007a099c94e807487f7018c07f81d91ca6394415f8093036a05cc088803b00ea1bec37e870125de1f2c8c7874f032a04fc10684c30aaa14948b288430c5241c20aec3fb1ec206dc82f924f0212057293bc27f057e024c8dc80050eb1493e7b0827f00fa493c3d18fe702de495e4f189e906ce495630a82b6a4a3010c10c923b814a48ec133524f9ec209fc07f82bf1f6a01042ae91b887f704048af905f02bb059c07f81d9057e024c0bf81811fce3ed40328115036a493c81b92d902ba1f0c8e4815709c60fea927c0ff057e09f410c804704ce1da43b5872323921d3c09f927b02ad48ce049827d04321d62917c13f09de055a913d29d00f1486e1e483c70cc5483602b82af090a02f2900c057055e47ee30980bca3ab47548c3926b228a099c380800500e947e603a9195230d47de348832ea2471b5489151f58f1e1e0a8f8c7550ed147be37c86bea3db013c8d351eb837247128e7d1cf02bd479607c8043051246e28eec7dd1051476e08f815e8ddf1f8c37751d9a41646aa8e8c27b0ef547160888734a383477420551bf83d246fa3acc2bf0eb143ce16490f2a257007c89551b9811e47428c4c08f2381091e0338246a2fb019c8e251758d3647da8a8c0f723c9450e0389142a27f024c91946e580d21b92898c1db23711cd616487348f4b019c3d2426581260992429c48d23b1213e34d91f4909b023c92a438f8d360e3a425c66d226121263369150908f076c9744845820e4622420c07125a920fe0ed92969073076c93b4831811e4a82417c2c723d920b634f9200904f1a7c8be481d80b6090240dc69b22e92066036913e80f3018c03c407580c601d203dc06300f501de03180768a5b1a7429645298d3a14a2292c69d0a49169e33385a6832702440c9424b80ce092a054c08f0151099e0498266832b02440ca419981220662206c0690819102e034840a814b023c052444f812a113a204c069081110460348410881f01a420741978122065a127c067049d094e0338252849b019c126425180ce09420adc06502b5055e032815682b301940ac415580ca0552226c0950899114604a8450814f023c05340ab811e02aa18ac66b06290c4e3358312862f19ac18b44d78cd2135a188c66b062109ae049826a88a7))) (q (q (ReplayFast.packedGroup 6 0xedc200910d213d15761419250880f481c39191c9245e01da1edc03901ea48ea145c1cd00fa057416080ff051640747aa821b04fe099c3b4920707b63eb43d18fdd080e3b5401c816d00e9101e160901d1eaa086c1ed8fad04fe024c07f818124fd0f6e07f81bb008220b2145c3db080e3d9c145817302da3edc3d18fe8851700e40db8e5d1cc2076407f836902c201d437d86fd25de1c248c780a505161a8c3d0855d1f6e1e8c7f48115107243a40c9455d82221bfc09e849786020d02203c2c10436101c01c8e98880f076404880ff058237ec6fe87331e621e8c79f811502da4ba47ae8407007e3e0c24b824304f620bc21f85ab0be1125e16080ff03b23cfc08a883906360c8c0b68dfd1bf6125c7c6440782da086c03380750df646f48d487cb0dc620fc8f38489076e101c97e43db87b615740b78fe90f463a7e0ba8fb68abb0f6c7b38eeb036e3a7c7f4817f0ab93a7e1ed8f67036e3bac2ae81811f6e072c74f90391d52042496c4ea9822a07649364e9f84660a241588a408abb3d9c92b827b0512090c81c43db87b6059c0b7855d1e7e05d43d18f308abb06dc07f855d24ed1d6606c838a8e4b042489443db81fe0f6c3ac80370e4a3ad476580410f463b023acc3db04360b0474c8eb51e7e05fc3d191bb0396278a1edc21b01fe0b0403383db006e1d64392c1091fa6042401b9129058246ec3928e9f04fe01044178fd525b23ec274fcf310092445c7c14759822a024407f8eb504fe06dc80382668e4b09f492880471e610f6e08a821b012203fc16080671d3237ec6fe8eb50eb246ec798810907b63d7496c911708763e0c7c284d50e491d6610d81811d3e3d741968397262a1d6274fc23304fa0ac44f44e9981fe06dc416c27f2475057680b815d20a5073603e924f039a415c8109073105a3bca72fc0330489394e8a4909e9c7f126c8a44e3d8e3e1d2409e820b1c3b0c443c287ad073520b637780fb03b20244163821b00ce0da441680750df61bf497791a9241e1f2c8c791ab23ce09ac18186811c3a3fbc19387a30f223eec3f98111036a04fc85186e3032a131424a85249c3b0244409c115102520b608282c70436019c01b803f213a11fc05e827b04ce20bc3b491e90b56481c92d857b24fa0ff484f4813858e086c03380750df646a43e586e32606479a377c17302da3eec3d18fee89b745143764263893612d20e6d24f00fa098c8298e5f203a3bac160809101fa07347db80550f463fa40f081150502136c81c86ef210e47dc1d182428ddf18ac84444db82da019c10b9279007a44c437d86fd0dce12248de91a9076e055c12684050b564c0484141cd81fa407404882c100ce0da4088803b03b206d40b981cd0df61bf438092ef0f96463c3a786ff032a04f409f820d06020d0426185550f3e1fdc29243a3855e0ab435c4281820a072424080ba84c70414985821b057e493c03e836901fe098c7128e291daa20b47d680550f463f740b6883903b60c6c377827b050202f423f902b007e01d437d920f102609aa131d30b00fa0e8c71f81790f4601540ec810509b61bbc13d80b9017a06cc0e381c908fe120c1318ffd007e0b9c0b0426383b203fc10d8067057e024c08a92fb0d3e387401f80750df6098c8d487cb0dc6479c24483b7077216ac9808e9e9c3b3a6494446ef81fe041410d8067057e024c133882f0ed247a42d5920724b601d493e8489007e107c1fe84b708fe106c86844db8f4601540ec80ff020a019c15f80931ca609ec14080b9017a06cc23f848309b6387470d8ffd200a465c37d870123521f2c3a791e7041a16cc2d885850ddd136e02a87a31ca609ec05c81b303b203fc10d82bf022a4bec34f8e3d1d52136c86c4e3d857e015413d80b90366076410d811525f61a7c97492c101fe38f48258263232d394e0ec80ff0436019c15f809304ce394c417876923d240142d592072392496c08a883f24fa1224203841f0836438271fce3f02ce4c4271fc1051c7e015c86f92f4a62b09ec12153138606204e1a191ff1085136e01f826300e9125e0338093086649f437d91bd23521f2c41f91e709be138c26d85b10b5a204c24b482d84360afc0b9803b039a4ba437d86fd201e46a4907918f00ae092c8f3826704d61a0413d882d060602e41a181b30f3604f43c9810f064d38fe9748e3f036a3ec2988c17302da4a747cf530f905a04f2927c101009a493c82b902120e6019c10d809122be059c0c08fbb036a044488b8087213a10ec02484d50e4a427a927c04d0202493c80e81d9234e059c0c0817f1f6e3fa40da811124da021a922c58509be08349228156a4db110421d907f2106012426a84e3027e055c8de871ea49f01340808093057e4c2c033821b249e469c0b3818102fe3eb49368fdd021e099c0ed876924d647240ab84e3205e10ec88692d9076e403c0238014a61b13540248724a617057480b530989d2056a97bc7cb23414a862d0823ea4db09ec13e8243201d493e03983a29dbb057476e827d25424112900c4d5027d3b7607f81d90436019c15f80930c3720bc13391e924b6186c86143a3820a01f40ae8edd0f46015407f81d90436019c15f8093240237947658115249e059c1d187190f8649ac8e4826702ae09ec26f80b9017a3c640e381c9090607dc24e91190afe1b1c35c43a38f463b2c08a8de500aa) (ReplayFast.packedGroup 6 0x3dd408a82d701260e84178827b04ce1c4c8dd92fb07b20ce47fe8f8a8e27013c7e9440383b21d742018ff5012e01ac16b82c70436024c033811525f60ce426281f7217e0f642aad29904cd1316163809300ce1312201c75d03b20b5c163821b00ce06cc738811b04f607dc13387692392100c7fa44c581e2467c1c54403822a055c26f90be87b31dac8d88115237e06521e0c27b04cd046e0358093012e485c078827b0912484a069c07d02160844163807d01a6409c76a811b1eaa0f047ee83d90aba403c8ac817f20450f660dd80831f590f0608d8f5503ba38a471282c70436024c033831d0aaa3eb402081bb108e043c394872f228a1bb4384918f23d2462c38b9281014e04fc129828707b213142c9840307821f822aac31d02363d542aa900f22b206048114555858e086c14191d904cd046e0cb831d0236087e03388470e5e462c8d541979fba420c811411b9f5a414c81140d384220b1c10d809300ce01f42aa81d9036e034c6f18de71e0a0cf439a90f30e5609ac08d8287041a1dac8f491b124b6210c10f819681a70b1c2ae82df200e411c3b291590e260b1c2ae81d904363fe408a92fb067e41047fc811503b23f2c0208e3d237a034a803c2c70aba086c8f5926f200e020c7e18fb120af05fc8ac50079f3e3f8c8ac81811fe9155610882c70436024c033900703b2415c782833d24de1cac1358ecb041a1dac8f485832362496c0cb851d0aaa3c648a78f1109263c6a82bc211043641bc108807d20e6415c84190a8a0af41cc82b90731ff20b1c10d90a9022a01340ec808721124244133827b242e02f495c82f0a1231da48e480d382ae138c0695089822a076492290cd009a4224133827b242e02f42a781cf074e0bea844c0ef01d604543b591b10e9e0654106851d210f160c2bc507384361cd4937811120e6420c0418fc2a10701ac0bf8844a0e73e7c8298ff4a0df3df439a926f02223cfc0418f30a0db42a410d873502223f0a835c0f103ea4c1a82bd0a920a701ac0c08844a0830604854502183c607847fc5007842201f48108eb5200e39c2810c1d9058e086c049806720423df47c791bb067a013c135876923d2472492d83d709263cfc7c2817b08760212810c1b3242e401e15585fe9f7747241eb4e718366485c05c80550e7706d4760421180fa042c03e8fbb04210fe616587c284231cec77283f91ec203d401c9053202e01f483382c9067a078c8038e710e561c1c37d80a5014e01dc13d8463083e042c108820d072e160c17880ef0969401e80b83f9036e3d821fcc07d02060fe47ddc2d724c2417a1fcc3f920a6405c8338fbb202e414c83382c907f21cec77280fb067a08441cb81d90e56083473886fb00fa040c0488077200e49c481b5007883e160c031821904d647a492d848909750fe603e810320be1d7403e81030366405c0da8fb500aa02e413d873b1dca03ec0ec9235206e417c01e90530432018c048906705920cf4132876923d2481c92d807707f2043408a8fe7200b05f40a343f9883e1224829913f076e0fe48a4906c9ffb07dc1c54fef80c61f2c8388555050a44027eace710df601d47ddc003000a1cd2738c33d05924bbc9078e71002209aa738c33d03c6064a39dd01700fa39c482f8f6101ee06dc08390530e76419c3aec3a11d051cee164873b0aba3ed481b818122b11cee0dc811105920cf40f191eb0326085410c873b206e49ac028875d04d13a0e16b82f89ce301f480b905320be39c474190669f1b0dfc07842a7854e180411282449ce70b5c7394f6f85ae041c9184ef38432099c8f8823e87f70fec105421183b2084276ec3b908113a668d389e3009e072a741c3a1020e0b5c178827b00d6024404b8845009a48e40c0817f010e40dc7da8fe70432011c08880651d060314133876908761104374906d077241aa741cfe71f6a06d408882d703b201ac922906f1ce707dc9694e71867a0b240ec806b108a01340c08fb5022206d497d8215043240dc1528240839b185415c407d839a01f48484e53823e0592399c7090e9501f60e6807d20e91bbe01c81b702c1186e251930082bb128c20d40ab8e461c2a03ec1cd204602ac0b3815d04360b0403e827f039a06dc74c83db008a3bf496d90b081570734811815d04360b0403e827f04ce49ac387876b0e9e03e40498067039a07640db8e99041a1c641ed80ab008a160c244846321623bf40848441096901f60e69023039a3dd40ae81cd00fa1bbc77e861b02ce05cc0b68fc324ca3fd230dc1d90e66041402a80ff01260b04033861b017202f40d9847f216200fc03a86fb0e0246a43e5874f23ce122410692c32186160c24984bb087242da30dc21b01260b04033827b0c3537ee904820c905b0f0c409c4a322911cce73f8e830e663f0a377c1cd1db90a2e0418ff4839b01f40e6828b20ae40848398f6f0122076407b882d1de61bbc01c8dfb1f761e8c4098fee9bf70b1c10d81b707b60a1c01c86ef01ee15740ec809100ce39cc738836902224bec19f8e3d0dc61f2c1db8489107e01dc20f83f91ca520fe07b87010e9e442c105482d9ede415c1639021036e03dc2ae9041105a06040288109234d20b67b79057058e40840db80f70aba3eec020817520ae0b1c0ec821b02224bec19f809100ce0da471e91bd0dc61f2c41681571fde07cc0bf8162905b)) (q (ReplayFast.packedGroup 6 0xf493c91f90df61bf43808323063646f497786e30ea61d3c0ab84c9044a064c0ca8339071607dc1464225836602e413d823d047e0c4c2c892ea8373407401d80750df64bbc1fe8f6703720a1c7f491f9063608921fec03b00ea1bf48c786fb25de407408883a105ae48e481c81b5027a0c3c1128fe9050f100c19c86fe844b00ec03a87010e9e1bec97791bd02220da40f08157032606541a0879f0fee439c106403781a641d40698211023601f480e907903c60b349538fe9006e3d9c01c80750dfa1c240db80a5014e09ec30882251f6e05f408f815f01d6036494886ee844b01d437e918f0df64bbc16681e305be0444326813d03260dac2008224806f41e4166901d03c64a9c7f48103050e00dc1fe8fb702fa278c4f881c706ae27bc1b5840124e240e2200c21724f2464c12543fd859a078c9538fe9050e044401d80750df64bbc8d481930c9a0dac1258215042e4a6c81c403782060e5c0b08037007a00fc81c907f054a1202143c1b3036a0ff47db411b81a6407403e8eeb023641d416b810707421c3c389828705e23fa47db8f6704f6078408a80410372029438587070e1a47548e492ef0e9e07dc0ab8195051b08342a99084850f1c4c7db8107036a1c3c7f4804d1d52021a112d12f082a0a3208dc0d320f201f4775821120ea046c08385ff0c2a0bea08dd01d0e263edc08d8f670372041c1cb8e990e4e05fc7f4411b8e263edc08881e3020e013484180871fd206d493640d3842201f4069811b044a0a1c2008f54899b042c17c4401807201d437d902304360b1c907826704f60b5c1d0919b26090a1e112902302060b5c1d09239201e0b5c163927320e108960ec840104360b1c1128267099a09ac1b4869f05be3dd437782871cfe442a266c21b058e0894133827b04d60ce416b83a10eb20bc2200c2c708021bec10d920f04ce09ec135869f0e021d3c71e8e911f8639fc2664e9185ae040c02a80b9036646ba747c06d03e603c271ec4010df60b1c10d920f04ce09ec08182d71c4f0e84178440182060b5c93c92e5074248c4822411b8236409c0ee84008eeb00e403a440181a6046c03e821108021dd4813481d80b64a5c40e47759eaa00e4163821b044a4a9c03a826b04ce3f7437d82832352403c8d5836b204605840d981bb0eea3eb2200d02703ba409c81182c70436100471386fb0e0246a4907874f23564a341354e27820649e403a900f006e00fc152902b0903483496044018206389c16381b3246a403c838827b017e1004241848105f638961d386b8823701f4085811a9bcf01dc6f1d253014d1dd602d811f200912167ae91eb1f6110061d482fa87fb047c02a90048237076410880d3058e086c049806702360894135833d1efa00e403a86fb0dfa1c043e587090e9e12240db80a7041a118c1e0c58309710896163809300ce1da48f492072416496c03a927d23ce122401f8039083e0ff42d58f8325f23e1208dc07d0422034c08d84012152100416383c11d263a3c242815105be13347e5805502fa02f44f88775208e207411288478c2618023bac2c7043649e437d91a9241e46ac8f3826b0d020cfc1938761a2e60e6a266c2c70436024c0338111007606d403a92fb0df61bf4380833f25de46a4371918f0e9e06548d591e70b26083426686811fde4bca242c397090a1d843778f7c8ec30b1c10d833d1faa477c13581b323761da4903807500723dd40be8774890b0e5c16384010c9a3f2c02a83c1017a02e40d98161007e11fc8644401858e086c0498067067a3f5413581b30ed247a491a92072416496c93c807524fa479c244803f083e0ff42d5904b25f2413208dc2c70436046c7fc833d1faa09ac0d98769240e49e403a8fe30072121208dd021058e086c16f8761063a3a3c749811b1efa00e40db807507b60a1c41f411b858e40843b0831d022a1004823811b24e110061638761063a086c0498067007a49e437d91bd23521f2c371815723ce12241db84010b564c04865411b872e0b1c10d811b1ff20cf47ea826b03661da490392790dde3f8c242d2351e7d046e1cb82c70ec20c7485483a9074e19347e586ef1efa046c1e0c27b054a41c4823411b9d22015405c80bd036607240b086b9007e121486440d3842201f4069811b1daa041c16b83c105f11cae8118713820e1c4a1e0c3a12045046e163821b0236036408381031d6a06dc0ec83c10aab3b2c77e87a308063b0419c811125f50f060ec82d7058e086c08a92fb06720e2c1d08efc8237046c1e043d98f46100c760833904d61dac8d886fe87831d7477e42a787820bc208dc2d702360f6438781b703b20b1c2ae821b208a01442aa874904160e5c15382f08aab483c2aa470f82fe48541fdc01b234d0f66163821b03b20f640db83fb03ee3fd408a9245217d13168de91a087f7086c16381d907b206dc2ae806b098a3fd400c802b05ae0b1c10d811525f60ce4822824104f6099c3b5874f07f513160ec82d7058e086c049806701e2122492d91e904d60ce426243d9813e0b5c1d0871305e246ec13d826724d61c3c0528041008a445c7e8411b858e086c1ec811b03b2020c8dd8f3102224bec19c8f75080707cc16b83a10715046e0f9806b05ae0b1c10d809300ce025c078848903b2046c38c8717036649ac3a7820b24ea099a1ecc2c70436019c0ec84031e7e) (q (ReplayFast.packedGroup 6 0x3fa6290844c9fcf01249004fe381360b6c0784fdd8c2617f27eac4d50a291c8621784d50e4201da7e9c10f022a3c7a390c721027d3f4609487949f9701948e34fc380be09127ddc6d70d953ede15f821904fa099a7dac4930b5e102a7d8c1ed1f5b048c0b24eb5893e3ad27cfc1db239605627c2c1ef06a20b6c1c54f8386a2447a7bac36904be0d4a155c2ab05f7040c05e42f385f6036c1794f6f8a9e02dc0ea4f5d95f63cfe2f18af69e370ed40f992cc9e3339cc1da480f8b1e1692401c80f10053c162a6858a829f1b7435c4149829e006c0a44efd8c0e210a775c6a30f420d12772c6690fc13b5608284b89d971b74760c32b0d293ad61e584169d531d1c0de43f58cd61f821f5c3eb003e0fd274fc7e10dea18ca74cc10501793a4e1e283ec9d230bfc3c683109d031f944144e7f87c611b2296c55f0a5939c61b783449cbb023c04987589c7b1a6c4f8c6090f6d211630486f0907f0bfc1b883268f371e6c8b1921c8feb09c48aa47ab8bc61a323d1c54708b214ea294c5570a511dae32583468ecf0b6c1c8446b8c1211aa3aec35f0d711d66173828e8e7704e40de4735a3fe1cf2399c2710bf91cae3fb852a8e4f210c18091ff068d1c4e13883528e1f1f6c3fa470786020d1a378c095011e11aa377c4c30a55193603387c723c2462c3e1800d0499157604a848f0f9502be2a780af06ca03c404b81d08aab151c2a0448584161ccc052448180b202ea221c05b048910761de842b082b102c9638078880701942748853228e056a200c1bb01490ff62cb85fa87b315340ea43cf807e109420592c700ed0de6214842f21350c8e7c785b91f090c6e02680ba854f02642b7856b01e2008c0d6428783da048c0d542118c2e121a104c0a50e6608320b0c10700a6110a08dc39903ba0582069c1e7063a055203ec1ab035e04ac29d403780fa00dc0b380d302363bac0b9816d1f6e48a47f441ff85ea03bc25b419380aa052a08dd0750e263a7a069c19301f6064c01b816700fa034c76a806b01ee21147aa40d38326034c01b807d023607fc77e819301e60a9c01b41ff81860b1c10d81670e2608240ff8ecb0f46047c782833d04d61dac3d3837902be07d478c86bd1e3507fe38981ff051a3c1208dc2c70436046c108816700d603cc42291bb0eba0a1a154c10b05e9064e01b8179032508962ce86f0843f14742bc420f893a15fa0c9c0d3058e086c01b807d041e3b5408d8efd1daa042c0c9875d1e09064e08581d90436019c0b3819303fe3b2c08f821f044a3ad40db929921e5089608f821f00da1224085809720d5087e075815e83ff086c163833d04d61dac3d38115063a1cd40ff91d282370764760873b02d2155408d420f81a60b1c01b807d041e1cac112420f82ce041c8f6816722b20b1c10d820f043d08460ba8fc2841f059c8ac810700d621148dd820f0eba0842153c16723d908960b391591f5a403c0b48fdd2046420c7aa81bb0ab9087e20e91bb1eea157482242119efa1574823420f8e6a1214088855d1e61034e01b816701a63b940b9816d1f6a48a47f34203879e0f3433140d380fa034c389905e8327024c164833d2421034e03e803702ce456481b8219020e405c7da811102d206d482f8fe70e6a1c3c8334037806e034c0c980fb1dd5065e8c9824c8327034c01b80c301e601f407b8f6703261c4c83a4193a03a3edc08881b520ea0134841808724da3fa2069c03701f600dc108807d01a63b540cb872b0326409c7b7900f1f5a011c8118f6f201e013416b80c501e60e84894911705e240cc815827b0b423bca0c9c72b0326065e07b8f5483273eb40cb831d043d034e01b821100fa034c0c98203044a1c4c10742038326080c77e828d85ae0e84266420381e6020c07980c50186414c02a828103720a9c03580971ce60b5c10d8ff5217e04541468202854f0e7c1d28e810d7106e615591fa832706e40c9820f81ee3dd20dcc1b91d821cec77e80c50186044410d92fb06720b5c1d083d91d960e2c0fb8f19041e0a368e4828b89be055a107c0c501e6080e3b482a68373025c16b821b01860314079806b032639cc0dc90bf1f8609ec17c81b504ce0e5c3b5874f0b0a083a0dcc04d05ae485c05e854f039e0e7c17b419385ae03cc93040d3806e084403e80d3032606e41468203044b03dc75a42038e26080a0dcc19301a6084401b80c500fa089477e87670371089682990a9040703cc937828a8327034c03e81b703263ad43898f74832701f4108803701e6034c73882a906ae080c77e80c501e606dc0d980830325080e0798e7105520aac02a80c50e26379478281b9067a080c0be8a2305020ea435c40d38422086c01b80c500fa034c08d8287044a41b2143c28702221cd4146c0f71ef90a1e07b8f30844b086c06080f300ce420c0268087044a3f2c08891170876432498690ca844b086c93792f10e69046e78291c51d81034e10d91bb01a60cf4135876923920f5c08d873b21061eaa0c9c21b032606e610d8f051d960cf41eb921f04d5064e7ba921704f6099c3b490a91f763fd208dc1b51f3d034e0da8fca806f084403e80d3023600dc83a8369203a397473082df03723edc3d18fe903c2064c7b3803900ea1bf438481b7014a029c308883e83273edc3d18fe9022a07841d082d7012239747308067020648e402a9039042e) (ReplayFast.packedGroup 6 0xfcc1ca89e107c60dcc7bc4523831e3d32057c037015e249c46383030d3e26b433485230f56182c04e809b0c2618042c6859721fa1a044ef486186d21b323d5c09d013212fc26185551399148e07180d5097102be05783650dba090407080df0d2a1a1445440af915a229405788ad04821eac07180df013226d42bc888c815f090443080af0a45218645688b110c122de2c7866721f922c634289b51376155c4e148ad915a1b7407180df11621a1445b85790d9522de1b28097013215240e848b186ca090436e80e101be22a2456c8c70482038c07080df01321eac2bc88610d0a0e54456902521560dcc4a9818f116d22b645689c70ab22742456c5530abe2762450c3bd234522360c7902490c30904291484f805646ca3d5c6dd048202bc34a45238dba1a52057c0e301be027404c86590d0a15fc2a14037806e252c278894e806f218444686650d3e00dc4ea860f0d461e34458893e806f21844468241015e148c444809d012e026401b88691356262430780a31e9a063c4d188910a7e213c4d8403790c2223412080af0a46222433b86650d3e21a401b86050d6a1f8c41a88a10f562652450c6df0482038406f80970132028c7a6818f11422244454c395075d228605186650d3e20a43ee89cb07c611ba01bc09d01360264300865d0a8200da435d0ed0d8121a604e8097005a006430988ec8a4721844468241015e22b42a585450d660c0c33b86650d3e00dc04e809b10d2228445484c30c02163487e403786061a7c33b866501c2027404b809b00560264300858d0b2e095c01b886b0c22028c3db90fd1e9a200429189a31396178c1f185a290d721ac4c490fd09862632456c6b3060619dc332869f013a026c4d388ad0a8e271c261860113aa163430790fc915b090445689910146269c04b802d003227541f983e31ee502be49a80af12ad22c611c912e90d3183c45840af8606199434f80e301c2037c01080970132072c057812f10d20c4c3c686a30c2221aa446c50309ee267243fc5790da12186120891510c2223404b802900320264484814d027221e67d281b71e51218649a8503124109068a3886111fe0904465887910fd23b624384ab07e121fe48a84f1123521e64638f3901c200ac8d983a1012e026443f81cb10f2222243fc12f2186038c07080df0042026449a80af219a42a4476487990fe3e9c19e88789e73025c04d90d105613aee2d28ea990121e224b2c2ff02660c4a49ec2ff062524e604b80990395090612088ca926b0d9484f489d9d521a8a43cc09701323ce47d3424184821acc43ac09d013617fa432c787225d090643088ff10ca090413d80e101aa44fc17a8875013a026c43c889d11cf184c2ff489d913a063c4c64875813a026c04c85410cba180a120c27b003200ac49a887511ce09047a2493581c209ec06a8097013602647a4913f20120a2417a901891cf025c04c828304fa3d2a448c09d013215ac29f487f9f4606dc7d18097013606d4792487991ce222404b809b0132063c0518f451e9609f47a4487584f64272435c60f132921961b280e301c2037c01080970132427c0e580af025e21a490e878d21461a7c332886490d324fc281893490c30cac805886090cb1844351486186562184432886b129613cc4a7486190c221e4434813910e921e609a8133126921864308891026e2282432c86500520cac00c8145228e026c04c887512ca24d418183130f061e3c4ce868302a624f419348659112232c014832b00320514070802b2366451c43288790606026c04c893906261e0c43f893d02a60c744da818f1f4124f67cb833d1f2924e604c893d1272063c0a98f9490ff0c0c3c791ff0686063c4da887b8d0645aa43cc303013221a443d8313031e1e0c7ca8fa123fe0c741a1486580520cac00c814501c203548d3914701be027404c887f0a7e21e42b5839510ca13cc4e183731f3605c475d487f8a8a21e643c887f09e626ea43cc4ed0a0a21e2805c0970052006404c814b03953d1604b809b01323d14804827f201544fe00c802b04813ce689f831d1f2a06ec79c514781be00a40b2513f812e02647d081bb1e8d43ce3f086f50c5d439e1b180970032026c01590e1848a0ae2412c8250fc1437e3f088090b453e8e04b809b01323d240dd8fa292a727441b98952883b122c20e50d1803200ac12250cd8c12181c4ca50858d3e1f8a7d3c097013242147d346f38de6215a865c609105142263c69088a1930c0489b484f8aa20dcc42750c3805200640a650bf8aae149a85bc03900ee494c41850b18cee0c0c18991f5064d42a618186650d3e140c89b8934a14726442818988a13f025c04c854d03a1427607080d505e9426e35b83b4a12320143f186410b49422641e868c9f4f3e9c0dd8f4ea10b06d40db8f2aa107016405e507f845a08bc331507581260afc38c50738442095a838ce9906ce02ea837c57f20db036425c506b89160ef420892b708a5419e08584b8a0a7123c1de85b90821413608a8fcaa097025424687caa08f0b340f587c2847b085c11e504580aa41060818297017940e60f78351035540de33c86c0a0670b4c17a502b893612da813c607101d21464288832a047130c29350219fc603c404c8358a02f0b9c885500f8c62401e37a883aa00b05c478e4ff9a442149a7fac6030c2611827f7c32d0d29))))) (q (q (q (ReplayFast.packedGroup 6 0x12ea012c06103b601b403881df20023864439802502e601ac097841f139a44642c380b9030638940ea885e80c3107c07480d7097621cc012817301f600ec0308e510e9901862c18873004a05cc07d80e701ca035c0388023041a084c0d981bb072e018480481ab01720d7c1a58f7b07320bc47b640b980e200944398061037605cc097841f017220e42178f80817301b40388f3d1bf201ac88c80b91f0d01860d9817300e201ac09780d700da005c05d847f08ea120c030842f1d2e3fec88c90d30173060c26f887680c3035c0d98017017206d40b980fb00760394038806f00da0184011829f055a0d7c0d5902f201a406c81490151fb60eec93c810f1f3a1bf2439c02510e625d27bcc1bb1ef13e76049821b0dcd3de607b80a692eb01ac038806d1d9205ac09789749e2b1c8c39b4f1388ca029a439c02500d601c40368ec902d204bc0c188728157010407b80aa9c4b03a406b8483096d276e14480a887530ea471249d18c3216ea48ac61906e240da438c0e500461e541b081ac88f71e3418b4025804a107c013801708f6152c2a683ed0046005c0a6807100d621c475f842f1f9d21c621484211d7911ee20f806d00d611ec0c1887088f7009420f80e901ae413425a402593a210a44e8841f00e201bc012842f203241a2012c47b122a274420f80e901ae01c40368061004a276c7ce8fed085e03f41608ffb088612dc7f08471007a05e40ef8fff00ea412c37d49db93b611ea786c68d22f60c4a785c0fd05821f2c7e586fb000601d24e8c9d108f53b16213842d1e0d2746038806d00d6274476489db89be23824e8c4dd11c125d60c18876922b11ec038806d00d62454762807100da01ac2148ff309be05c40c38876922b11ec48a83a913b5245e217843321a924562a8858b139911ee48b842908f5221610d824691030b1c8f3447b91d2245c786807100da01ac23d818713a221dc27d88830d2a1a1c3428881110a186485e483981d2035c866447b922e10bc474891508f6161c78690a3083e03a407380d700e212dc4ba8e9710720de426683a7224e0bd241cc07100da3fec0ed816d01f63a5c037906901ae03a425b8839063a431c7858397073a084c35c874d0906481c3ba8f809e1701c474b80d701d212dc07380e507164664038835f06923c2c45c907d04fe3e0223dcf0d083e01c421790d308f6162a786c42900e23c342c490b89e1b1b6c36f832e90a32144911491780e201b403589171d8b3bec76281872155245e20f80e901ae245c25b4f039e2a1084786498588423bc248bc8e9122a245c4ba8f0313093c2e06b801720153c0e038806b1bc210846ef4985883e039c038806d00d63c2c7648f0702de10b478a86130bea44644c28ef1074e13324c2c07100d6039c0728863065623341738399117226147814f0b80da01ac2108f731d8d3bd6342869292eb107c80c4917883e03a407380d700e201ac0128f131ef21084785844308f6162c35386ab0dbe13344ba84b71dea11fc17382bb122d11ee013801708f60fb2866c47d096d37ee6fd9278a18718fc189491580d601c448a8ebf00da3e740c1817110ee21ce2778872939b107c4e6491588522454035806d1d6e42ae0b784e310ed42a63e291e1228a1f0c0058156a147160c474504d8046005c2a7814ca04b02448a845d3859a4a9a2e7c5d30cae173a80cc027002e0fc2805c1c7017102ae0dd80aaa01306ec0da8f529f4b11642fd4f9f863a0b347cf4fa3877a11327d0c1e120993e6e3c283109f3308e430785a88157029c055813e9f2f008c00b8167029638727cac013000a10524efc36113bd3ae61f387bb0df93876036806b1d7126de17f8e1c930b0d7c1c543cf87720f3a4c1d02710fb3aa4188487190e221f44db850f130521f627c84fd130921c643e887109ea21da474c8e111d213b446d4f7980e201b40358ecd09c63c4a7b9c4e311c13dbe0b78ec49d733dbc75c806d00d605a47624f6f82da05cc7cc4f4b84a61cb40ad4f458046005c0a54ab38c321afa507c371103627961cd87b310b527861b38f6e93bf15240d281ce93b7039c06b82f893b30d741d849d58a921ae24e8c07100da01ac7f9816d1df5273607480d70975272e35890e0938f0b0412346e58dca09324e1c35f06a926ee1dc8421081126d610b89b1859e09324d6c40b01a209324d5c04d020202124d3c5970c05268e2cb85ca933b11e44cbc3c508c1265616280f90f8514d629a8794932345fc8d9498d86c2440a4c4c5210331255e0f0811502b5254e1e98662929f14dc88d494b858e094a49fc05d07e5249e080808692430d9c0e883d902421e5248dc91b1242279409b8ab2924304cc09c8a349237283c539813518952456036806b030524260378257005603c2479c35d0d7123b634486ca91971b7c8a548b3a5aa111a458c04f011122b632483149153116424348a58fba202a448c7e10fb611ba292c5570a4922368ee90e490d30d9c30b80b7056d18c600d92e2875b0eb416f863090cb19ac43248239dbe416c212905c8f5700dc04e809b0a4718542ff42419002208a0cbc5e311e502be0cb8078806f232c12080af0dbe00dc34a809d0136195c3014037815e24d446380370482249c45985230a9621a2291c0970132265c05187ab0a4627323d5c9db132e038406f8097005a00642a28891135a) (ReplayFast.packedGroup 6 0x43fa939c55f1b4936a62788da8a4e30f8c740526f8c9e19442e5526d803a44d20d3c1a7071214f432c86cea433163c3399218a4cb0bfc340871ca2ef0da48bb51cba396364292bcea9062d494627b8c44a49f13c42838d48a48b1a14365523b89e232aa91cc239246b0bfc188495387a2254a23dc47b0d4548c627885031b493a4674886a2a45f015c05d4d6789ee359a90fc2df0565343e6878d12a4230f8c09c882924020c4c3f2864b09ad483608280baa4031e2c3c687e50d46190c26b5047a08e135a6d6cdad1b7d44fe89f86cea1fb131c87e51fb86a607bc0d651f9a27216928fbc6870ba947d60768392a3e315646d051eb86c6053a870c6d521c1479e16d91df83de0e428eec109010d4766018801f029547560178794862b0bfc18a44ad895a03c28e9c66d0db61ae28e5c4f71b0936b62768daca38f19f41b886c0a38b1b6436551bfa2da125a8ddc69f219319ac86451b989ae1f94405517ba43a45ec91151af8d1217528d0c1ed024606b28a8c38122a1449e34d9126a1871f8c3db883522c6430c346519f8fca135a8cdc58f0bb2181c86f4e819d02135a559c679156528ae2828a2aa2e713dc2868d38a2d7007c12251698c9e1ae2729ce53030d456e17782baa2a31b64368414f8cda053a7e4c5d50b9a17ac8a44fc58bd617327decfbd1f921af47e2514f8cca19a462750378c3240da8a5d1631279449e3f188352445440e21c85d50bdd438634286cea1a704840a64d4f8a02140c2768d4e945714042768a2aa19b13dc5185071892a4622837d2470d81411e32583128e4f1a7c393502b8cd204e444e50278ce219dc6044fd78a02140c61c49838bb2260a490c54d1241082607b82089ef303e48dc42ad81fe0ab24e5c6ad1395274633c89d0932b023c4ca4f6d80ce411a2adc0fb0ab53bd624e906e880707a420142a783e20a9a730c6151ed9276e02189da922f10a448b498983ca2622454c547115108f601e823c9cbb042c815440180821002296c4c70a5938a60c0832c84cb0b24132485380d2214a426c03910990e3e332838e90931a64424497583e225d2711c0411ef137f608392de934b1764813499386e2206a493c10520e106e608281b8906303d441847df86ba456a095c1f102551f6636a8ef48e0f0134493428180aa0a02378c6d522d1181616c8fd6852316e4372428f8122024c38340bf917e264c3028095011e024c30a8e290d3a02fc48e89c9134208e41f182910fbe11b205fc8bf051e38a471186150fb2264c23186b50d4e025404780930a6e1bc47308dfd134a02fc8a5810306a20ec23efc7790fbd1bc64c98605034a452c3784e29917e19ac30291dd134b181445f86f113251f664c9866b0c0a025404787d90c2a269435187e10ef21f6c72e846d22a243824d2c60513261f648818615229e269404a808f0d361a74869846d1c5227741f189ae9c5315ac71490cca1a71f7c3ed8779224e3974869514f8de21f7c3bc82071cba222a881c6150fb2264c3358605012a023c8a78e5d21c2440c3f087db08da45461f18912a207181434e869f1c4624740d29102a29f264c302914e9c530f8c4d04e23812202540498e290bee388a3ecc9930c0a18543ec914f8eee1f7437851478d361f82147c8bf228e0a3a8a5c7df0fb61de48a547d9811e024c48790e512f90a3e30a89930d4e181404780930de21f643ef87db106e1de4893828f0d95249634d869d139d0a3e492828f05220b9c11c897ca28f22fc4c986050de21f7c3ed8779228d449e33587e10d36449a8a5c6150cd618143f0869f2205451e33586a70c0a1f8434d869f0c2a440c89383810da144fe32d8352a24f023c049892921ca2772881c08f012625ac48690e584720a42870c615124526964c98605012a023c0498615123e274c11c82910eee1f7423683e31349434e2b5891c924b19bc344868511ee24942ef868ca1a320dc34650cda1a2274a4c9d0cd0c26264a868c56b1391433686688bb0c2e2362866c6050126023c11c8291218f1dcc8b187790cd60c4432286a2a17b0b5412d50ab805e006c12250a3844209627facff50bf941360b685d2a097465403b502f87721032729c1631ca6062280cc105017d3e5613e877a8dcb3e54372494b8436252a80ac6d70d9d403602d814c9fe717947f94dc58bca17842f48dc4a017041c17c4fff986a34fc09c8aac9fef2d2c7f9c5e9171d35862ec85e50bc6359229acd630bbe3582095c12b0a693fb60268445124d092e10b82cd04950c6e080831a9fc3013c08f817b028d3f6e1ca839306ba0d627cec109088a02127c0c12b0a721e527b9c6130b36115c2fd4d1f9482295c11c8a429a1f343c68584f11a3d343e27684f71a1d3db613882b28b7b186436088570f26201c19286490b793cf627984f909fe364a728c60d0b4526c617f90fc90e316e44d8402590e20094214806d00d6107c21090191d8d38962a781d4855b06ec15649c7842e271a70cc6070b5127368c5824c92eb14dc0d6487383b603fc7e54485837603dc24248719ee6009242fc29705e920e63ab823e886311c425b439d83d20d2e274815685e311c41f642ad8512029205cc0f501710a7e2188e968173079c2e940618c0e1a8a012c41f01d2039c07280d700e201b403081db03b207740ef8ff31fb63fdc800802510e20e741a583910ad6)) (q (ReplayFast.packedGroup 6 0x21f67cd863b10f93e6e7cd868ca7f70c9419481e702ad1fee25084608acb15940ca91a50ff5053e309814e875b0da441083aca7f3117c29d51f3a06e47cc4d251278cca449a76ac4751da94fde36d86928a4f459c29346f38a42404a32ac67d0de6206a1aac36106aa19544c6c61313194fd630b82f2a7e7018c38a53f1807604440da80fb032a4e9403b53ef83d2137c6da49bb892226ea9f6c09b05b203c29f5c48b077a10229f4c43510594f9e08881d90329379e21784651bcd08be13c822f0bf54f962c281df0ab54f8e09189748e4300ec39053e183c2055a984c1e926114f7e082849908ea02ec00f8460a7bb03f403c436d86da0e6a9edc5970e654f6633d86f30d854f5e304888ca7ab19841aa53d38926085c8e053d1889217ea9e7c18f22594f3609c893ca7970c041a1532b80da4caa9e4c0fb0416482403b53c7a2723942803d0070d194f1634f83010e394f0e181836b06491c4e1af8712a7831ccc13892e8855b010415653bd82d24ef2730c35f1cc1276e07c89da9153184c45453bf8db63c1272ec4391cb9100607b8400a6eb15249ba4cf58d3633d24d8c66b1361101e0b584069f3f019c7cf51c380ca470a854c065215147062dc91c110e14ef60ed8db4a7771d7c38093b980ea001412652918cce4a42848c66721214ede17782ed01e14ed609c921ca76701741f653b1870a0e0c07853af8dae0e0c36653ad8aae206a8adc0ad22b54eae04b809d090d4ea604c809d0a814e9e32c865b025935761b080df01c20e4c6ae4101820202f29d2d1a50df94e8e1b283d8a74315442c54a1386de284a9cfc76703de074265cccb91a514e7601a81a1263d4e6e180939499eb1a7434f8cf4a733097c24b53978132026c1ac51d5a3aa09e29cac36f06854e4e107853ea7230dac604537583464dd29c7c57f0a7d4e3616985fca52f07b4091815ea51307bc3ca4db5821e055a1e8c3d108c1368e9788da30ab236d28a7c66b229d37ee07d81d91bf54a0e16e8256882f128c20b483f8cfa20fa7d0c4e91f4132e667d836b1971363e94b92891b1d331e0cf853c98f331e46634b3f962a2cac1b58b3e91a7234c9418b00a717036c06c8390a50b0164942538983ea061a9c3c49d0969234e1b88373162d009601288d29e17019c7854cc7998e0dcc644538586de45c49238344a0df0dbc83783448e4f19ac3934a3186de0dc46394a2586d62892515ca2b1461486e186921aa70701740a55381997a0dcc63f4c7986e20dbc63c537f8f26215a9bec54d23a54dee2a4853a97f70dc45fd516fa2de471a9bcc36f206d4dde30486a2924303c40568920a6eb134429e537386de2b9a9b8c6091d3d4dbe57884f115dd4db659884f116654dae2788b06a6d32fe41b98c0a8e6718543994f8d86fa3e329b3c6150a9a232a5e5c367015a0bbc15b4027802e009c035807107e6111a504c5e306e20e3a503c32f0309144e5038bcb0a262822503c4fb09fe281a9b2d3650a0e13c45e5536597b213ec5e4536381b603641c9536189822dba9afc2d707254d761b8839aa6b74cb442153598d0e1b6c7fcc5eb0d251afe33d855f098e3fe435f4ec18db63b0237cc3710df240da9abc3e307c234ba94bc4c3252d4d561c386cca6a712bc25380f09eeb3dd41cd487d90fa16929a8c4f70a062f62654c6750cee32a219ac16706694d3e2818b669473142c2788a389d774cb43c1486b9d761f6240fc86b103d4d3640687b326974cd41cd53498cf6131c2af8ff922e14d1e40089a4a68b08e457152c184724b028b7d16f24694d0e33d867d17fd1ec617390eb0f620e6a9a0c2410c654cfe99a9016a67b12842bc44ad894a12b275dc3110bae3aea994c2ff13053fbe36a86851fdd064e0e7819303a128c65188d3909f228a2516d3291a9213cc51647b18dea1ec299dc5d70fb14ce62a8924490ff1b6443f53378d121b3299ac3690de14cce1738b30a6630b9c59a532fa31e1f02996d1650a4d4ca62778509147128c627a850f14614c9e2ac8ab285cb19642a042e185ca0b8438b525195b60b9c59b51738a06494287fc2ff226d35ce2788d72a04743fc81150bf898642fa7ebc6770ce6328a2dec67d0b79318e17f8677064914362868c39264e318a286d1731fae143461651739866141c6244d5d8132008498f4d4f9aba353c8b99328a65701ac0c3524fa6360d4a6aed32b249e3572995cd831b2613ec69e4d5d9aba13bc6d353299b0e13d46a1532789ea315a992c4f718a54c8e2509244a64319dc33a8bfea63f0d541ab809b26354c7604c809b06ad4c6e184830b00694c6633b8675190144de3359136a62f041425d51918d4e1b3209fc13f232208328ebc06523ad4c5617e831093cb2794360500fa01e488a988d1c706e22792986c3611c494c2e097818b039d491636a9244936f0b9c11c89b69f3743e441a86491f3521f631f887ca60f183441453058cd61d043a391630d464c0e3228312a5f3183c97c51f18aae47c297ec3710d854bee11c8ada915b458c45652f984724b7a97ac5990cc54bce11c8ae0a5e3157c2ab8da6a5d708e456c52e98cbe0d4a971c0ff138d4b7e3358e90a5870dc488552c1a2c648d295cc66b0fc54a6e1b889b6a52f131c6c352918c1e1f8a946c6b70a9a06b41ac52898982368a940c239159d49fe33487e2a4ef1ffc3e352758cd2) (ReplayFast.packedGroup 6 0x53ae10c82c70499464e8c98078a9d33cc4a028f2ea9af13a4a6b54e79d6653960bc927ca937526c2c051298032035401091291e69538e035810701e153860ee82c30f95537e04982c90f8553761e5910ca9b7137479954d9858a3cdaa5dc1e903ca52eaa6bc1651e39500e00e82270442500c15854d384423c84a69801d280153567928f211e4e0ac413e8adca9a7089c792823301ba041c79382b104fa534c21e84371e6a527456e54d380664522a68d14901ba021a936d26d010d533e8c08f20a99b0ef41dd8f2f1e5a10dc4cb488581262212a65cf251f0a3c7aa64c1db03b252eea5d8f1ca98f147ca62c62b1e6952a62dc849323c2482c205801310e102be2d894a90002003405752a79e3a401495354c383e653060b18f29297f05fc2148eb2a97b0764a5dcfb11e3d52e60458d2582fe3ca267cc0210c563c9c16b884099ef16e41dc849308210d261a48367223d3316152928499870d9c05681d490f3331443c4cb986de2c72643cc8719f20dac65b4cb5996a34941b58cf698ef31dc6428373198531de1b8836f18e9289e643837106de31da512ca13144a289a509ca13144131e663c8cb8a40b03ec902538f86be4e3a663c549198d52de1dc8fb4a96b076c2718158a967043c8e154b19d623a8c2dc8e54a95f138c69354ad80be0fca85bc0f5216d51e602a814c80b30164a3c54ab80ba0532a3cc3c528f14b7600e92dca9530b3c38849e393d627dc09c89e2a94f19b4a538b6509e22e22a53c66d09da13dc5b554a596ce2e3ca51c4f116e53a96a5185b10b663a92a51ce570b5e393aa50c4f11a95527e24a9130a92f19b41978e86a71f45540f78352942b0f44230830d0cc5284e5098a14920b08cc730457d8afa24140784129825206aa940c5a11a7d345e6538ce706d63442677ccef195a0dac68b525f95d24a0459c5109820e265e02980868a5f041c045447788ee14bc4cb501780ba497a0cbc665221500860cb8020a01304e489b4fa78a9a0c6249cc67121dd241607180df013a02649c740218042038c01688c1260123fe1ae939691f3185c88448c7a2ce14aa460c09d0136269a444c65b0cbe172a427c60b202d008647f900901c2037c46888c7109e2224010933b072624141b88fa6909f24e4010c12f118e234401080df01c60354070884f0bae230417f83130f061f64876878f120a471c8ae85b10b9e23e2804c7ab01be038404d809929260e047ed865f292d228624588a09f5740247d5403781c2037c01b838aa93b3c842d08f2ca93715fc2a28540a9330dcc8ba5497813a026c3015495836e0832a49c09b01324b161ae835690a7214c9628988a9231a244d1430d806600c418652f58d124bd254fcaa1206e2a7aa47c35f052e0b5c1ac81ef01e152361769352a91709c41af8e610572494e08180baa42f0a5c90b4831a4a620c2a33c1391489319e2f185df18cd519695885cc849f085c12750898cee422491a4d279a4e2bc272fc05f1cbe0fc2693d465025e519c0c1948b1f62349a97dd2fb1709522e5b0813914a12296306846f114a16a2a44c6490621519ea338b6109aa522488b8e9aa9131114a43c66d0be952163df87eaa907181c43e52c7a58e4faaa2ac60f28a946368c685a2a903085ca3fc2c1049951f63848e22a8f74b1c03d547988f20fcaa3bc47f090151d621a84391d3551ce30394718b1e437aa37c6070c1235d26c9c6af0d4a07dc2c54abf957e04e46c9546d8bc634faa35cab5026e29d26cecd990bb23672a34c5df0bc6365aa33c66d16ee178c5b94a3b8a1628eaa32c66d13f22d842858b76a8c713545b054618c2a517e2cb85fca8bb04844ba521f86d643a41cd825f243d516e34f910aa8b311241fe545790c20e6aa2ac23910f9514e2ea899185ba2642a28c69d0f6d4d069a085a8a89f12841fe544d8d1217325e1cbc5206e2f0aa25c06301fa0afc38b51e587320b0c8f254498d661ad40e854478442110a560c5e3158104fe08781db027d51162a2854d035904060268100a887015c74c544186e60c0c1a0543f8c2a09c41ab83530cbe04a44ba86009e9b176430c86790979349e35886af039d33160dd8f4c990f349c6628373190d0a462498290a87b138c9de4eb9807e0eec2328eb901ea01e2a1dc49b08351e5e874836b0f2d50e636c93b10d9d50de1ef8e509fb316cc2dc8fd89ea306d40dd8f509f573eac79754359c7e50ce00f80869f5306dc7d44fab836e3eaaa17c493285d50c67968f231e5e124c10b942f877210848e04f4d836a3d32a16d429171e17645c9542b971e4bcc57d5007a00e18caa14c5e30bbe2e32427c84f01e1509e01e80769edf05e47b7542580720292a11c11502ad508613985fca83f059c0af541d86ca074283fd07f04f101f60f7835100f9265e2508996a793076c0b693c8a83741fc88f5419886a48faa0bc3bd0916102aa0ac03900ed2f3e3058607179d504e06c80ed096d0d0e1818342a82307d40b1540f812602447a452339e4e3c849198f24a43700cc018921aa57b076c95e8154a81b0144122540b86ce18549be5409844e0b648d951cf823e473aa03c04f0295501624f83cb2601500e08594018876021a9ffc64d08164ff60078013048d4fee24a86249b6b0194033832889b70ca49fd806509b51ba68e486e9099236d22aac4590aa93e6e2a2856b0a79))) (q (q (ReplayFast.packedGroup 6 0x16ce0ee8f2a81a30b4c068400f9e46085c79788710ec6482c3e4800f29b6059c114400f89260b3c2dc816700ce33dc2088f2d001e014c2d982291e6516ce0ef87c301e6021a1ebc44502163cdc043801f02c23cb428f8f2107ae3c8c10b942f1c7e3cba1ebc10b088a49b21a5c0fb00f10c860b38162852b3c9410a82658596099a125d0bd1e4508a61148f2f04963cd4213826505173c9c79a862b1e6d099624e810900163cd40108f2f25623c8c7ec85cf1699092e084849d04523cbc005851f1e42092c793816122523cb495883b908423c8c9e98f368497445c08482291e5e3cb41dc84211e52536407f828b1e3a076c271824b04a3124c79b424ba1521022114c813021250ca0e6c00b057a0b14a718f26815f462c4a5400780ee001c205400b815e3acc14a873100163c740e68f2f0876092a0e6c16f039a3c8ca5a82290695002e1288f27015e3acc794832100163cd40e68f2301b207cc82b817f1e563c848d382cd042e007c132824c86431d8c14ac7c90496002c79a80af1d660734791841f087611047978f2d0b6640bc26e84e307ae3cca128c00b1e6a02bc75981cd1e46075c16080ff0496107c21d84411e5e3cb42d983b927fe094424887631e661f240fa94ff081909962d585b3222a3cba125c0af1d66036496c800b1e6a445ca4e8f2d085a2d2a005c0af1d6607347918df304963c9c16080ff0015092e22280ed01b203ac17a84cd09760c84a09400b815e3acc22280d9001605660b3808a8017073479182951e663e54132809100163c7c0f681ef1e3a3cac0ac831d04950a5614a83d783ea3c7214ac1f11e3e07dc79581cd1e460c741eb824b8e5a3cac0e68f23015e3acc28f824b1e4109960578eb3088a0734791806703ae1c5c8a282951e3a099479981f703e23cac1eb8f1e852b0364a5c428b82fe022a132c1cd1e4605647e981ef1e56137c7cf415983ae0a2a057c1cd1e46019c0eb80af1e6a056479581f303de07dc58f8f1d1e3e3f4c79980fb0122099414a8f2f1f2a3ca4146923f1e4e3cb4160803f236d0a560ac8f2b03de3c7c04880fb03ee3ccc0f98f1d1fa62c7c0e68f2303ae03ac24884e9073a3c2c7d091451e4e0b1c3808f2524f203447904265883e10fc21c8f2d1e5e00fc825839c82b3073479181d701d60b340ac8f1d03da07d478f8f33012203ec0bc82651e4e3db48268749052941360e68f2300ce075c3e58f95892a3cda7b6c397099909960bc81591e3a03ec0fa8f3303ae0e6413282958b0a084a132c17902b23c7407d81ed1e3e02440fa8f33039a3c8c166806703ae1d243a787cb277612442d582651e5d05660b681cd1e460c740eb829507ae056478f81f109be3cca14ac72f23160734791831d03ae03ac2e9824b235603f47908f251e4e034614a82a8815f03ec06881cd1e46075c0578f2f0b6610ac9ff82cd1e562c7c114919524f902be0bc80ae963f07cc80240af815e3cc404a80d1039a3c8c58f8f33086649f437d9207237a3db479581f303de3c7478f84df1fa64f82057c1cd1e4603440eb876d083e3cdc16780ae9bfb165c2e640d181a23cda58fc1cd1e46075c0fa81f71e3a413479540d1818e03440e68f2303ae125479981f503ee4a9c795425181a2073479185b30922094479981f503ee3c741a5c31d1e55099624694051e6108a60eb81f303de07dc78e8fd306963cca0fcc0fd24f107360fc81cd1d6507e60fc80eb29ee08a40fc80fb03da3c7c0f98f2b01b203ac03a86fb0e06483c3c091b3281208541108f251e423e5413292991e4d08a6075803d299d07e678e81f91e6d073607591b3281208a4a698f251e5e37f478e84e3039a07dc0f88f2b1e3e0d6c19e8b1e839b502407591b30452036400e94d31e5e37f478e825b2302021c79484e31e6616145b89359088a07345bb8f350bc653526fecf2503e607b40fa8f2b1e3e0d6c799833d09ba2c7a1d3cd25234d073607591b3281208842668dfd074e0732713c4e9081d07e606c80eb2366502412d82211e4a3c8404982cb03f2500c7138eb283f3502479282cb012603ac8d982211e42007412d80d903f2021ca698f2f09c6445c2228f2d1e6a16845b941f99d6607e48988f350926171479741f99e6e41d475980fb03f23c7c0f895031e6612549128f21226245fea0480931e4908ae14a82f483f3540c0eb8eb3012207e479785af09264a2a0fcc151031607e4048950301da3acc6f99287006608ac11082271e424c042e4913122fe123ca808f30aa0703ac1658f25044e46caa4fc071004203c416b9074a8f716bc215947b081d500e0fb949f1e65389e113822105ba00ac00e91a7010e540c79785c5082610dc79a8e8f293a0614a018e2729a9540e00e8087083e469c1138f251e6e0b2c01785ab0926540c207950529f63c72a82c16705ba05440ed90a901fe3c9c26683a10309540e01794fb29fd54062998ff4a9ff138c78e54fd85963cdaa7dc1f302c953e6a048f24a9ef059c8d9802f24c553d61dd844ea9e741d479b54f1887650cc88a50758c563c9a7a5c5ab05b23c9404982d51e4e3cdc03282bd20ea1f2c3ff87490c4a03bc07586bb0d7a3ccc2bf8583073205bc109425383ce019418e800d0f86480c905801104a50036005800d1e9553be15e82d505ae3c8c795821b12af0c74129872d12ad53b6158827d15a1) (ReplayFast.packedGroup 6 0x36017800d1e4646d4795800d1e46049c79380ff000e3c740f4802f04b23d2c8d9400d800e3c74006831d066a3caa006c4031e4e034c7978f370b720d6c0038f1d03d213a47cf810d074e0034901433588063c9c0698f2f1e6e16e41ad855100263c7c0038f1d1f3e04340058f2907423e141c98f25248a024c19a80fb20163aca19ac1e909d20cd47e5435b81a63cbc0038f1d021a0b4c16b8f251e560c741ad930888073cdc07f80071e3a07a40698f2f09d23e7c2dc81998c9a4ff420840139e6e066479180071e3a07840698f2f1f3e16e42498013095a3c9c07f8403063a170c79544ad8026034c79781991e4616e40038f1d05a63c9427194ee8027034c79781991e4616e40038f1d021a008c014800b002603cc07f83a701e23c9c18e849d09323cac7948f331e620e8497f88528027034c797849303323c8c2dc80071e3a078404880651f3e1c6438d918b0f92100c2568f270b7e21c47598013000a10440a991b6895b001c78e81991e46100c794831d1e56034c797849303c23e7c04880650e321ffc2dc800b07420e4c35d86248807034c7978493000e3c740f08f9f0122066479185b922f90e9e0698f2f000e3c7408680230052002c07980f1093a126479984031e6106660cc828b805e09620ccc02f236a3cac1458f350b82034c7978f370926001c78e81e1012201947cf810d006200bc0938f2701fe46cca04925b01de3c948d2833d033214747fa428b800e034c0c585d7274e22242e5865d0259034e0038f1d03b60a2c7918029000e3c74069831d1e563e7c1d385ab095a170c00585c710823c9a2e3cf370c563cd40188b1e8b870b5c16d8f271e4a03fc442428b874e00bc2e29135051512b62568eb300624432256c0071e3a05b42e180c7091200c425645c38062122408680cf000e3c7437d91bd02ae452406984391e6a137c799815529e50fbe7958fe31e4905560038f1d004600a40058154874f00c496a41559ce6042c79592b1063a3c8a069c49b00624524003841f02aa4514380843b1d66034c793900501fe49f2190c439086a401479a91971e5905560038f1d03b6001c78e810d02de0552069c0071e3a0434018832105aa0b5c1698f371e463cac792914908723cd42d8894b231610ec3978eb3200a034a1adc72d12950c8601481e380162102093c2d504a9001e0038f36801f002c0b14007800e003c79382d305aa3c9479181270eb6078c2d5888083c7049c3ad8007001e3c9c16a8f2305a63c9410d81e310e23cba0f1c00701de00c4980412782463c7c003800f1e4e0b5c79582d31e4a0cf416a8f2304363e7c0f1400f800e03bc0938125006237cc0078f2306423cbc2e393008643003c79180ff074e3acc2498f2902463c7c00382dd1e560b64792833d024a0d6c1f780911f3e00bc12c85ab06421baca5f89ee874f001c06d801b074d16fe07f85b9138e531c79044ada4fa107c8a4400f8062003c2498f2f163e5312007c24901fe001c0778127024a00c400d8df3095a3acc3158f350a3e11147ce8f212286003a256c3ef00ce048c78f80911f3e1f0c00380ef0062002c2568f2f298252a2256d301229216ac20f871087df048c0ec8f1e800f17247978f370052008c00582550062001c24a8fa11e66165c58f8e3f21e251342568ef4800f048c78f81d90b923cbc2df8f31000e16aca02400784aa3c8c7cf80290046002c1f780f101e6172479785bf1e623cdc0038f2b024e04940188df3110a3c942fc866319f23cd42e193008b933cdc014802300160fbc07880f3000e3cac12a8f2302463c7c7cf85b90926205a2dfcf370052008c00583ef01e203cc0038f2b04aa3c8c0918f1f1f3e123c2df8f2f0b72205a2dfc5c91e6e002c1f780071e56049c09280311be64c0434486630b7e33e479a45c99e6e123c22480290046002c1f780f101e6001c79582551e46048c78f81271f3e04342e4949b1e65205e0ec94c327fd1726033809103ca1c5c8d88395067226221f7c3ef04aa048c093849d0932150c2e487fd81f63aca2e4cf1f09323cc424e8f330a42126c79b80ff1e4e17241eb85ce8b933c8c24d8f2f0b722dfa2b3c28d1e510fbea5e849902463c7c12a8f231e6212240488f9f00ce1c6c3e987c3240e0fbc290849d1e650fbe24480310036114c22883bd0776118c7978f2d07de107c21b94e683c747a4135400782463c7c0f182551e463e7c08680230052002c79b800701e603c424d849d1e5e3ccc2dc86bd0ace205c9fd4567893a3ccc24c8f310a42031c8d887fd032a08142b340079e6e17240918f1f01223e7c0f182551e46019c7d087190ffe00c40038f331fa616e42d88f2f1fb32c7c79a4fd38d7a3e7c9fd40079f4200c430d8f2f1e52095479185b900ce048c78f80911f3e078c3e1920723c250440b3817f297e001c7594fa18926123ca7445c99e6e09547918067024600c401180290016172432b868902c63e84244849509263ccc797857f21e238fa7d0c5ab1e6e3c7c0f1836901223e7c018801b004600bc38c87170ffe46c43a786250d7a3ccc7d084a1289e180c35a8615263e09e27d0c16703c6043400585810afe14742c1819906de084a2e4c127024a37cc2cb86628b8f171c2e486628643002c1904f9f857a00bc8d98f231f2b0b3c79b4f6d8d96195c2fd4b4da83e3c7258fc4391c7d)) (q (ReplayFast.packedGroup 6 0x3cc4244802901a63c8c16080ff001e3acc0cc81271e563f8c79285ab11021db48d486fb06410666003800b02c9056624c825281d33cdc0078eb30052034c79182c101fe10a414840d381a600a4074841f05b23c9404982dd1e563cdc15e80ff001e3acc3158f35087210fc7978f2d092600fc0ee93f281d33cdc01494c501d2455c79740e981a60b6407482dd1e5600a407f82df02b20e64919415984423f0a074c00f1d663cb421280e901a60b64792802905be428ca768f2081d3034c79b849305b203bc01480ff001e3acc2d585c101d23cc41298f2d007e0ee4212841481d3112430140d380de002c8e68f3101d2034c79740e980de002c24d80f1005a008479a85c508721062069c06f0052003c759800b01d23ccc24e80f11e6e056420f80d31e4223048394159801e3acc21488d481d300a479b94bb058a0ef4245809501fe003c7598063000e002c3e191e101d2535c20840e9858a03fc0078eb300c6157437d8007001616ac8398f21015e49e2014cf270016056479a80e9093608a479181e300e24ad4792821b087212ec0148f371cba066417993f504f6093c3ad91e904c9093e17994eb1e420a8c79491d3065d08a616a85c51211078e0ac8f3501d2126c21c8df3049e3cdc0058071256a3c9416580291cba118c0cc821b05ea0b5c1148f2b08e611f47988f2d091e0eec22787cf0fa2482c93587ff129609ac1b9862481d306640ac8f351e5e03a479b81e304aa12dc014828b08c6124c0078eb3045211cc23e8f311e5a109422792b708150a2e1de83b91e62094c7964255887e3cb41dc800f1d6610fc796803f083e124c20587c90e0a0d2a127c4b7005212ec125c6171195078e0f181591e6a03a4797800f1d66092c79882531e5a109479781591e6a03a41258f3104a63cb41dc824f1e6d094e21f84308497003c75980fb0495093e24991c127a6086c79080d11e49092e04a8f37059e3cbc249800f1d66018c2b382f905e60b4c13d85b31e4a1c6410d927a83c748dc79140e99e5e078c1258f23001e3acc07d848901de03a40718063000e002c96984991f2a3cdc7998f3103be02543e191e129ae414a125d2ab0d6e1acc115d409244a0ae2114cdf30451078e0f18f2e84530ea479441e382b2066424480ef01d2038c79a800b25a6126479b82f51e663cc413d84cd04523c8c0f18f2101a220bc7924229877a08a420887c123d244d4a0482948453001c00594d683c70ef413d89b5042e4f4c3ad841f23d217d413291eb05323c920ccc1591e6a3cdc0cc8f230b723cbc2d585f102b210e479a41cd8eae1c0a0ccc5ab217905660ac85ab049605642d88f3682bf093c01e919282b33ca40ac815f01ce49820afc00f1d6601bc791806d01f63c74003800b1e56079c05785d282b33cdc0078eb30016057c7918159256a3c943fe888123521beca72800f08663aca0afc021001e3acc00592b103323cbc9128f2101f6057a0ccc2d50042078a0afc00f1d6610ac01e8489000e002c20e80791e621bec25087bf1e66535c2074159859e00840078eb3001603bc244815902be2104797415f88561b920acc00f0ff9055602991a6801f3cdc0aa8f35001e16ac2d78f2f021253c2007c00f222e05640af94311e41057e0078f2f0926055479a91171e5a108c1dc840b0f8e462c0ac8f230212531c793815f11023c920afc2d3045505660ac825d1e4a42f48518f2705623c8413e8ade82b3003c797849302aa3cd488b8f2d08460ee420591e100d2001c00585cf02b2059478e92252812460c0ed8f271e4a3cac07f94de82b3055400785cf281205620adc2c50f8505660aa8f35222e5274790800f1e5e124c79684230772102c3e091e902123c94a6a821905aa0bd413d8264801f126c0aa8f350042002c0078f2302b23c9c08392b082b30554a62400f82aa3cd483a800f1e66056479586bd02aa3cd401081cd00d6002c08392b51e4a22043b187a927f505660aa8f350042002c3158f2705ae538a007c1551e6a002c00781dd19f23caa007c1551e6a41d40aa8f3500420734035800b020e4ad4a718f2505ae3cac0ac831d1e523c740bf800e82b322043af87a70eb61f3408380070016056c0af87a502b20dea0afc39711021d6c8f4821b06de09520adc00700160ecc1bb81599e3e0ce43ca851d0a6e3cc424794cd08a505560aa83d71e4d05560aa8445021250d20aad4d901fe3cdc22281551e3a04240ac82291e6612540ed8f2f0e4a13a400e805321523cb467b83b91e464a8c2084155800e002c692815e824f3c740f392a681a700f416280ff052201e479186fb00de483c00582c51f6e0a4479293ed1e45030e2718b44815f059c0af9004805312dc2a584ba80271e5478f400d88723cd4010800b108241d2003c0d31e5e094479b80d31e5e049c79185b9001a3ccc00980290516001c78e8f9f03b60662009c28b024e3c8c0698f2f000e3c747cf8013015e3cdc2dc82531e560b6c79288810ec61f248298cf71e62444479640af81de0a2c0938f23001a3ccc0698f2f000e3c7408680c301fe3c9c0aa82d302b63cdc792872f0b7202ba009cf3700263c7c0068f330a6e3cc428e828b024e3c8c0698f2f0b7241aa145c0d31e5e001ca7f4255a49609ec179412784aa0a2c16a8f2701fe001c78e82dd1e56079c7a54029804600a400580f325a1) (q (ReplayFast.packedGroup 6 0x3c32792c6652185316e9928c5a9e4746f49de43418cee0dac18190b106263c343c1878f23fe318c0b785df06813ade0b78eb69e43025c1584f1f84be518278ecca91e193aee0c78ebb2439313e627874c8a4f149c1a14f1997ee29dc09c8c7099cf306c54d813919cd3c2e5458139194d3c1650892ce9ca3181c7794c4fa3922622508ce5115420dcc53c477581ea1dd24f3c9e728d604d40998c4e93cf28dc4f3813914213b569c88c1a9d6b302c4138bf88c7f0dbc34d884322ea47fc31f93949d670dac1a14e5d8bc621f2728c36f06d62a2a713c139219137d6334866b15dd37ce3038b5898c331845398207184d32d68a5874098ef17e433148818cee326a396cc7719690d061a1834113121cb44404df1824a53ea361c3730d8537161b9881a995b19dc3388cac9b7b368c6de49a583b226923e8c5970fa116be0ec85ae88a300fc2284d878922389a6c1c35f287d35863038f4c9abb024ca254d5986ca456a6a9c48b1f45349636f8f048497152c1254d07812e4aca67cc597289916662cc942099ef03d4a0a4cc382f6473a640c4991da905ae0b593ee937713744dd4b4d836a4f9a511c02d1445159e36b8566963f023ca0741b183da06c251fc10528ed28f688185f4880f043c2034a3986c24e72519c669240128b63438fc89457183c8724a258a8a4a32511c0191ab9069e2ba81a69427351c6ac85591aa509ae29b826a934b03dca4a498983c2508a4a5c18111611c6613f942483cf01940f387188863126421843a583de3f8a1cfc39f074a1ae2484c423296d235616e825a91830b7c31948a18f260c9244ec55929311f3630c87cc911344842bfc49d01b215fa129c6df06ca3c6412948858a960c62438c18f26b5214e30b875c903f17ac8894817a22e060a3ffc23913051ff62ba87fd0a7e14ec0f786590da51ff635986a91ed91fb63f680f10aea50e23f6c57323891fae05190f505251f461fe86030c2a18123e7c6670cd234fa3e6c81f0c5d1f1e30c82408f5328ac5168d3d146613f46c147a78126484a3d2c05d07e11d8e92b89a48eaf3f940b68ede8e5f414419e90588e23163c16746f98cee1bae332922c8dcb2b542768ad68c9b1a6c37c45cf8cd61f8435188090f1a173a2e9c60f047220143c285cfa91216922e4c58d0bf9171e0cc85c38cba15522e0c36f0d8516fe0ed820c8b6705d47f345af82e64fc22b3c6890ade1b2a29ac48f29e914561019148819f0b747fe40c78a2a1fac3f687bf0e9a102406780c7041912b6248858509ba1024a42851488e712642304451885e4f94904834a889f0444390441d891a3fa220dc0ed20d910560e88055039d104604a88a088071edc32085a287df04840d643d780aa48321d9c05501750ea65188c80874f368c6e140139b8a004a1bdc56d198d0dde3098fa48497193c125408986a204aa028c05101110d6e30a827106be0ae219ac609224d0c86335910a859f0f8c72842a38c8243e214cc367039d0516018801f02890a5679e82950a1614446c142959e7a369c79e85051b0d0a2e35b83ae84ab095451f8a3709da28f2135c1f12679095612a8a391465095628190cc84a71b7c1b283ae84a3185c25b42418c0e17642c7862f0482168a127c78d0c161a8a123c32709be206a114c115209d078e30a82710c01066622c884683231a74334902282b703fc0ad4127942628941b88373144503a60dd91e481a70d941d840af83de072a009cd610a69003e08182972065003622a800b8c260ff2002c00b1e460014a7e94f880173ca40cc800f000a0b3479582c11e4e0e84003c183065900160028013000e3cc41288f2f01b61db40068f36800f123c79b400583323c740078eb302da066478e81db015e00147918007002603cc0078eb300c6034c8db40078026001c0058093012a02447928f311e3e089c1a890391f061e542988cc2800b066478e800f1d6605b40cc8f1d002603cc0078eb300c637c46fa81271e4e03a41cb80050df61c04381874f0f020bac0ed92050c161f2c048889c800b004c079800f1d6601d4a648001000903a605781991e3a03a40ed8005824e3c9c0cc8f1d002603cc06e800f1d66018c3e587c3236e3c2c37d920b000a49f4126841f07fe16ac20d8f2e824f042c00940e981260244a6540af83323c7400980f3001e3acc79581e702da02bc2e98f22815f003c75980af01a700f479082210026036c8d940af83323c7479581e7001e3acc031801301e6034c003800b015e46da069c1991e3a3cac8bf8f23063a2312014c4f70a06341a009c22901d23cbc12781271e6203a4797849b001601c411482470b663f8c79280d31e46086c0f180290582001c440875b23d21f341358339096e118c228851d0322004a123c1271e6202540748f2f0936078c038802901a63c8c16080ff0016094c442824707dd094e0748f2f0452093e2d5943a848f078c01480d31e460b040078eb301fe018c003800b048e45f4002831d169a46da114cf3701d23cbc01484392989049e069800b00523cdc1148f2b1e460b040078eb301fe001c0b28126845303a479783cb0936002ca4f8fd883c703a479780710052034c79182c1001e3acc07f800b0912066409390051e563f8c79281e31e6e15ec2478f2d1e6200fc75a807508721bec79a91a90b6222020f1c00b01d23cbc0388f37091e) (ReplayFast.packedGroup 6 0x2232116c22d134e01c411689a711b6148c009833f1a6e2f1c69a860b15450cfe4d383eb11b60d2430487cf11b6004c2f6831917a21aec46d84c307c6420461c902d21b2112c647833f0c0643742c6859b0596463420b90d50b6e1894a0b4c8f99aa13c46664c379a6e34cc69a86730607181c375422d845a1bc41814c2b91b63a02181c30314db34dc69584f11a590c0e116830314da1a248c883fc94db182446d8013063229b45e8cd431a822a8e33986ea94db0f8c5364625a4ee1892536c8db1d0244ec5e88239186d0c665478d3e8607097c1818c2b060618541fe88db0692097c53643038c2a0ff42f680130f9e236c1818d2f1a6e33246958d33154634d4261860706ce19cc2c783191c564a3c74a43198632140c69843499aaa34ec6ab93571d010c0e30a83fd0c12004c3e783030c2a0ff446d8349191b350c6a0867311b61baa1a4c6150bf6163489c82ce860734fc6b18aad06ce0c0c352864f0d990c0e18c85031ab508b612f8369069208b43368685283618541fe8303185734bc6648d3321ca30aa181c7cf0c120c0c6aa8c8d1a750c0e30487cf0606323466590cd185932361f188db10863a048ff8cd3092e30da181c60919a2433461a422d86920b6c1b4825f0f9e236c6468eef04f208b464783031dd5323e97a86ad07f90c0e16d82790b3a18241f587cf11b6004c2f685fb0d5a41fc33786c91872333c6478ccb1a7e350469c83030b1e43f2777c7cf06d2323446d861507fa29b4775cd551a76355c6a3c3e31d0129b630487cf14da351c8668cca9a8f182446d84c3027249c45474c8d91b634bc6648d33031e181c775434985b60d24356861520fe1a24342911d0d92236c6a38bc71a6630ac97c8c8c9a8f004c3e788db1a8e355469d8d5726ae51ca6a3c01307d6236c5368c39199e34fc5e492f9191d333e1f18a8e9873436c86c852120592a3e6a584f11ac529b64778c388a1b14846a3434985b608bc1b4825f0f9e236c137850d0cda1b5435c8349151e2a8c536849723fe3cca286c50d0ca217ea286c26f06d2097c77786d707fa236c2868d2f1a6e33246958d351a6630ac26183010ce63cba286c7cf11b61434304884323fe125c6658ccf0a063352777c6b906923cd455284f1154d387613892e903c52d265a483510aa92d2630984590bfd236e46d869b16a1236e46d88c3168f2d245a184ed168924061b089d480fb151c22c819900fa14fa120c3e3048123ee00b906d27f200d2461c545118523d632b88e2844b005c11248f38c560e6a477cc2f09e230b2474c2e715a1238e2b58fba91c3151c8cc48db8d3a2d1a46bc5470c2623ca461c56b209522f630a86b890c7165c2fe86a711d901c62f887d880db1a74880406b8b2e1854301860523ed005e035801700da0cac038406d9f2e4cac431406b80da01ac7a2406d80d6218c70e833300d723ec45e88ef00da01ac46181830cee0bfc09785e31e1923362f1945491731b7c1b283b49107154469248778c2a17f23c4c69d0dd50a4628e846081cf14740ca40d7817a072a00bc01700e3218c46d84f311c1009630385e30dd5005e00b802480df0bfc7934017802e236a013c36701ad005e0388017118601bc466806d00d6009c2eb82910cda17ac3488007025e0b9c45e88f5117223bc49e88f90b1e1e2446b8809059d035e05b86170575009e47484ab004d01c64708017118601bc07380d700da01ac17c832f117a0bfc4749359277e23d4255818300e2235c09789010c1215ac89b869d11c5008e8ca8988802f01b40358023002e05340c14291865e01ba038c07100da186414843938c1a163c9e3406f91b63e5c037932b09e221da037c06f1f2e01b4035818711050396343869480df009489189011186233407380e50726035c17c841f06e201ba148cff109c64282037c07100de01ac84590ad214e3bdc82c82e305d20a424c2c9851ddd450e2cb91aea2630ddc32e87a2a253163c2ec85a2a24309dc1ac51158fea197c3994e818cce466a5f3c6730cee2c42189ca33062619143258e8097bb4d445f384f117b9443697d8af4a2071aac0e750e58c0e43360c78726a1933fcc7434ff7a9a200748644ff39fe6178c7fb4ff39fe62d3a864d1b301de45227aac08f012a3d52861c09123ad0f4629984a107a1103e249840e995b19d465650b1877242a212ac29504a942a6034849323c541d626a84aca0d741ac2bc43e989aa01241f450738dae4cda836c4d1099e00d2835c5810dae1b3282bc4f10a062dc2829d36d1679413e57082e716794136110940c9f0b13340778f84a0971b5c2c550338d3a51ca811c0570489241616f890499f71a6c34f8cfaa00b18343934ffd84360b1c1334fe9969a4e947ca4ec383b2076c7614fd98c2a167413785fc9fa70d7c13892549f9319ac09c847a9f87137c4c4412983de0d3c0944f0581b203b425d4a119e0a284454d4dc1a4e637026a8c5570aa635427d2c38106a70d741a94fa38d364b7a7d0c23910c93e7e9a28afc828305040e54f9d8b36117c3014f95807603ec0b980749f0b042c25d4f4d94660c4a7a5cb0d1626140c5834f3d9aa64adc9f54f378db20e040694f3586ce296a799c60910853cc622c800a9e5f181c45b4c118d3a1a7c6084f2d8cce181c8424a6b984a29ac0c78c0a9e57459c2944f29927a45b47594f278cee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x91e33d82468233046437444038cce100a7ffc063236d104603484109fe3124ca3d4b4f812e2d3a6f3c0451bcd15960f28564880f00ec20342a38d420a8a227c177089d3f8e07f94e09f771854a454f9b8cd64992390c1770e41219634f8864955b4c7455641298cc204a47cd4fa58d1a3e8641e87b305ce515a473c2e724910e261c4838711cd3e7665686ea810315340404f978a9a4e8c090941c9a970d840ea4a0781b2352a06bc6a70d560aca040ca0703123ec403f80810532035a7c6c1f725990bee15282fa90e3131c2af88709e9b061c76094fa9e974ccc56a4f458cee2c22560c5df15813cbe8b98af49e53300c2818bfc9e4f1a2c7a54eefa4763282775c6750cee32aa760c189023e061a739c5e329462d9a713c5e3147535368f88d4c9b5319dc3398cb09a1744bc91a8c74990f342c2818da8944f289c6434dc1a462472a510c137144129ae5358eb4967f234c59f4db385fe04e41f18f4c9a6734cc159422d8d1608b26cac84321da16144c941298ad604a480a4d898ce21b026b9c4fb0a0e361223ec47d07d535964278ac89ac7015c02d81d49ab71a744274d578a9a1b7c8b04d3d81b603bc25c4d138a0635ca670d0571a79337666e84f719c1342e6ca84f71b1100a60148d1309e2342a699d22f056d28ee6998a3b1b0935562a286b89a9b37046d94d4b86ca15240cf8d49882a02f4a0e4d45845e17fa6a1c185030e013c8ee4d41830a061c0a180868a77197429d4d3fa5d62bca69ecb6109ee2d9269dc2b320460ada69cce8f030d34de0fb80f08fd718443f54d2d8dae34b269ac5450b1615b42914d3389fe13c451a4d318c125142697c6d70a9a34b6618852298731f8c8858855187134ae2b4845d0a7533fe34d90ee99fb0c048048a5699ab0d7c9e048838ce2220c1b48c9305be401a669c62d0c4e4c4209fc169027d33469d09174999f117c2fd4ccd9426155c2af8d4899970d9c05b854f03a133262ab917499271b7c0694c9182723c32116c06b045a351469f946d191908b6a5085e30459323e30386f8991b181c8934c398c561b0261bc5971fb9094e49a82531a49220e4418850986b0b9c9ae49a39346127c1fe414f829e0ff2619c66721bd30c62b8858a985f08943014037806e2aa2616d2890f2a15c480a4ad195a22baa615c795283924862b7857107062482568c23915a10c661b38318983b4b9c1594bd1a52e073a28ac30d0a292f3e078810507b10f4e0f781ce80d701ac1e983810de2105a5e6c3810db21b325e4c65b1f492f1e69285710b6d203e2b59150874b08cc4074017802e0e92129c01704a51fb600b87ec977f005c8e64b4f802e523a5a0c017291915f600b857c955f005ca1c4aad802e493a555c017276d2aa600b93b09473005c51c4aa7802e3e32552c01726a5248600b8920951f005c98d4a6d802e4ad250ac0171fc5239e00b9020911b005c73947cf802e4b822dbc01725a503c600b80f08a47005c8784035802e00d21e9cb43165a0f4c3e7852300d64f6c0384575844a1cca19fc56b0f45053e3b685d480d72d0c2db91230b6e0cfc58c87cf11b6053c2ba86070d461e34035888d09da2a9c9da8c2e911b30cc9da8aaa8aeb053c2ba406b8b6e1b54336806b11f2053c58c8bcf0aea223433688f9177e236c7d08c1c911b16dc3e7806b0daa19b447c8522867f0cac19f45759ab613b46a5406b80d616dc2ba86851d961ea22bac06b0b6e2d0c3428ec1067d01ae5a185b7169601ac44687cf0fb2175c2f88b4111b6181c3db88010aea15cc167858d0de20e2c06782db1f3a28b2446d2450b6d18961cd825f05be21a22dbcd4f029f230c035406da94234fa035c06b0f9e236c20b868500da16dc69d8ccb1a7e181c3128a291d8234e469e84c70aa621c40a78aa48c4b30b430388db0c4a3e845e446258daa19b41b1861711f2221455282011a79053e1b2854f029d16de0368417067e1a14765433f93e613cc5a2406d9686105c99d841700d61f3c58c85b700da355467e8c31179a08e430388db0fc2184c19f406d898601b45e7852311b62efc60e82390b9d148e5e78ad111b64cfa036cbcf11b630d40368843089247fc37883690a46125a2dbc66d0daa236c47c85b71aaa30c455486071c4d16de33686d511f216dc3e786250c0e130c46d933910e1189633688f9149516de67f8fff186a2ab40c78f291925148e12f88e688970da4427441796860f4e7f98b4f045b2a3c30388db0df208b219fc31f1012181c87185a504be172218cc617016e0ae2116c4f11921080e04f81ca80d701ac18c80710d0a19b49228597025607c47e8866280d708b432986590cba198418c86d5067e0f4c92283fd0fa201ac10184a314590f4e0388319863217d41a4d49119f2446c3e8431991b6004c61b80130c120c64646433f8cb20f44365431986320f8c46d8e811aca13c46a6422d845a1acc19f83490b2e0ff488d83d2869301c419fc22d0d5e1aa4359833f0d12165c1fe86cd2236514a19fc8db002630dc009822d0c1232342f6801307d6236c54783e3205a0d241f18c8f031e30ac19f43499d02355a19fcaaf0a9a12ca116c22d067e1a14991834880db4ce403643d38cda1a148fb89910de10d2623083d30cda285219fca6d045a446c19f85f529210cfe11680130c12236c5e8860908921f3c46d831907c6) (ReplayFast.packedGroup 6 0x181c2e74aa38cee3ca2167c27504e637cc55183630db218547a2868b059e2cac2b588ed0bdd2a8e1c0949315452cae37582cf1b963552566c7ab15470d8c36c86d10ade15c455583b094670d8c36c880f870209c46c1913e854f2a8c57c4275854e09d479787dfa8aa2f7213ac2a704ea2f5c3ef9455159a35ac56547df97ae09d45738d6b15c918c6a2a86eb0d3a2b6213ac68b04e60e0483985ef04e90a9e1538dc0866b0e041ae86d907610a9e5eb82a7164a1a7c77586ea854f2f5c1398381101e41cc6d4878916f909d6407838106ba1b6436886cd0ae2196c1a987df04ea06b415380310c620ec4083861b1dc50a5e67184f119d509ce51985e31b8228cc139868b052e3e642f18334852f18542eb93671ab2447c329864f0ca250b4176829713460dec300911b08c217440199134866b0cd45958df30d362c9467e8b66965709cc51980210d1639841ad8fbb1e060c6c00f8ff31dc2389a519d129190e4584894833504e62cac9b3860716be2db41f184f11a4e28ca595d14b22c244a419a860716561a7c1808a5d20122db28a5c27322520cd48a59167962a297461e8b6ca2c344a45c8515b86b6455e04b80b30e66197c11281a10fe90dee49a854d1a560dea8a5d3672277194439951398c1a4ae2894cdf3224d316633b8ca68f9f13dc62c433595fa1a2c7ae8c8d06690a5e176854d06c60a5c0e887cf1a49447e9b3861506c6324c73082b305b6364c1ca4ee185da1b7c0c48d3508e60e8470e43359e7e0cd461f4e7385463b843754c4198820f8c62642739ce609ca7ccc5e317213aa62f18adc945f28bc27c8d7484e709cc5b68ae317222d7c58a8afd07c644047548f98a23b2f7c5d28a63279a2eca880cae3172248e457e430d861a254a87ec099013a14fa803c4c1200d0f461e885fa9abf12c417a4d498a9a0d946a44c2b8a9a3e5c61549398cca24e260bcc1b182e24546054bc99abe24d42a68f371a5a4ebc1698bc89abf153436f8d5f1e6d30f633b8c3ca1e34c8437550ef82723c92519cf2514664c0a872c69f19b943768428c0c98a718245764a938c1218ca538cc53031e29c2418c69f15251dd64188774a1a31adc15d4fa983e203c25f8d33115b10d2631c90d084e719c434d92230dd620d413992910c1a2b4a139cadd0c222d62117c60717e103ae32e834910c617d430280eb0fa246bc13986a7223608ba458cfa91161218e43183d1134d053e2cb814ea1b7175c67c9428a00709d407843bf877e42a27fac6d9096212a401b86d085f7015c17d47d18d1223b436687d1200535e63048d78855715bc32b86c91926003c155801f1fe937ce3048df2a1b31b64344861507fa23b436684a1070a15e27a2c6751e891f462cb87d0a1ab182c3038adc8fa3104c25087d1235d433626193609b5b36b46cc50a78aaa19741bb4dbf8cba17ea1c9c3e30725348e30786111ae92b0e6df8ac3040e348a7d4c4b1234d335e6708b8916ee13b45b54bb98d3a1a7c5dc42cf8d1a1bac41a869d0c821a7c679880519be0b3c66b4a31888e12645184f518d3a1a7c5904ec5895611ca13cc6d728c223b4839826d04f133067628cf890074d1c3db46d38dca2fba1ffc3ff1005169e33385a687171a7434f8cc0800b3d447d4800484f315c41c542318a9219649d486571f4e15ac9bd88fb0bee08c2075c279223e03ac077906b0da540562fe85ff0b3611820d7c1af03de07c43674f039f7601541ad4ee3888e245c0354ee18c76368a762c5970d12181443185fd019e4642674c5df1961171e75985c721d1337666e84f10a0633a2678c69d0d3e337c2818cf091eb506c366407d8ad623d419f807d20292f0630586071781171e12f818b0b8d36f63f186a30f5a1e8490f4d178aa244c265dc3e323720b3a1bdc37b01e131e60858cba8753345c1d484f118f12fce305860717e535fe0bb8ef699774e3417b4c7da712394a637cc6f06e60dc465d4c6f98de0dbc63e4cef844a026c6a84cbf81de47d2401c58f0b76200c2d24a31821212e21d4c3a919dd228633e86c11142215a1d4c3a906e628c465f4caf8d3647ba3f5c2e70fd52f4e34d869d195d0f7e6bf860d0c1e2f4a1eec3df07ba36626bfcbdf0c2235b268bcd17197332e49c043dd87ba0f846bf43df87be0f846b84dbb8c12181c6bf4da38cce47e2679c69d0d3e33ca423d24d1b751f3633c87cc88af115c4234bd78c1618243038bd6874f368c1d38dbd0aa636c26afc58b0216283624e84b6922f245c7628f028a27144c50643f180620fc211ed4130479039636e80e4985f3b8c2108ee0847b12dc5df80e3185d07360e6823c9aa317f42ff809d04490a0e81a8f5f05064142666cf4d075d1dfe07e82c105d61dfc903920b2771284e6668a131aa2357a781c9171e05283650684fd17d9428624e858a83ff042c0ff50818212022a0a9cb0702a62d8268acd0d09e2345283fd39b036a4872836ccad0d19415e3468403906a20dc40284029ad71a7c37c4c918136025c15c4c3d85fe324261dcc3b0a0630f2477c8ef0a0e13ec6224d679ace35aa6b9c4c71f3501b66b9806ca05b06d47594c21a4fe308280ac659202923064608026a04351545d64de781ea379a618c6d71861401e33593c4806f0e0401b471981ea1c62151c639054504a632d81289eab181c8944e1d86be3872374c0911ea9)) (q (ReplayFast.packedGroup 6 0x170c46a8cf50cce181c3db48d588b2171c0058c168b8730a46058eb511aa112c0c585c28d93409c34688351e5a2fda2b5c1a7048e1b243468835106620f43c2879921da1e3c3d9856b28aa4b24470806f11ce23d48168c8d177923d6533888b03d324540f448e7978a2edc5e188e38b2e112a470cbb514be2eac83f8ba88ad7069c364868d107a1ecc41a824711c2238c303856a91c71e6447185c7173630d460d48e398522f0434d8c2091c32fe46048bf711ce2e6246bcd17132523565358c28901f163c7cd47ed8d3a2f6a3efc27715591b2633886770d92409a0d3c5e3034d0c0e5458abd0cee181c3c441a7834e0c0c1b187df0db2203c46a87ed0cee3c9a3f6c60711aa1f7c12386670d1a20d43f68cf10fc51fb63f6840387aa100a46ac2470fbe01f42a586171196181c22b8f510dd619d469348318d3a20c244ec6170a9644ec46547df991a459a181c1a706c61f7c36c880f0fbe0c0c12386070c720f543f68c1115461baa3f6c6d906c6185c22c88e11152439c32786510162180413687ec8fbf0c0c64687ce8607091c30b854b119619443998247191a0c0c03e8c110c0e43c20d3c89d0fbe22740d38b9f0a062e8a0d3c89d191a091c30788d50f9e3ca433b86390dd60f5434e8c5b06ba0e0498e86d90a8e069c8a888a911ae15cc082864f26aa03c23e7c7cf18c923563338f290cee1a3437588350d3e43742818c12913b091c44e945509564d9245ccbb517ca30f4533489d848e12ac4774303a04e306c34f83028d9351545da456b8cce1f8c8488c1104722ee2292d3d10a4914ee22c81e31c3a19745a4445b8cce4aea225d223106a1e64a20825f1fb9091e2f1824702520a5e1199482848f2bb409482330c1a397479f860d025208cc739412982521b246ba84f11ad904a63648129048e13c427b8d90848f1b240948da50a063612094c89d0c121b2405688b9048e235447184f102523e6414b844b0d3a2df2225c6650f6e458c33285df1b2e09e4839844b22390a5e36b868b0ad623b4a164129913a22e446a86c9048e238c30484f111ea1be434e8d8b113a1b2430488b9048e235447184f111ea116c37c869f02521b24775868d10761bd441a8785052e14ec875911c91eb1b2465048e38d9202b43328daf0dae238c2ef8dab04f223b48398be90ad60da46ad8da091c71b2430484570272361246ac247015a1b2444e8eeb0c1219946028c690dae2354633827911da41cc5d2856b06d2356c62e48d58d921be4346869d0d3e20ec62e8c150dea04a429d90eb1749091e364889d0c12199434d884311c623549b582ff06e2091a46ac6650d361f8c42a87ad224e235465548e38cca1a6c3f188550f5a449c60288d5a6ba18ac8e348b98d92227453986c9150e0bfc55b8eeb015a160c304866511722b1436b88d5152e238c560827911da41cc531856b06d2356c55d48e38d921be4346869d10762aec37a81290a7643ac53148d585fe199434f886506d60c8427887e321fe011c07f8791027e0c9a45cc6650d360dc41238842913b02b43648d14848f43b43c782468f5f20d43c2879920fd116e8938d9b08b631a226bc3e309ad0d2633287ad0f5e0d243f1456986d2516a29dc35b1f761fd43898e6101d6006c0f781ad288a1ccc2b4845d0a7521fe38991771cc1218e1f186388f57147488d4279a7b609e2364c5e30d922c1433b8a4d0d1a20d43c28aed279a2d4a364c5e30f5618343649455015a1a2c19791270c720f8c5278b070df21a7434f8dc9040e2c745b28b6d16c62b5436b85450c2a1d72364c0ad0f562c040568a490d922cc23d5c60d0c720f8c57741e9a1120bfc504883f26ba264c8ae861d03d24b8a31cc66520ae18ec31c90de8d9318346d946598d361eda318c4f116d916de55984dd13a1116e09c84579e4a18e43228f0c859f166c22b42ab8d363652153c66720650a16333918c84eb19ec44e411980ca0462139c54d039d08c649a8bc6844b1a7c74041c9a1fa23ea096c1e12185040e1428e5081d7040c5a740ad84e61b640758231070202b41c183850f562aac30a85b709323db2056c273059e09d40758231054e1a2c79c8381015a2aa409682ab21b217ba056c3651ab202b4359944903aa0484944412d86ca1a2c79c86d90c2a356415d8aa90166116c25084a30bf6197432f86510b3608948a683f3038a07241da812d066605fc771445b8c2a1b647b6845b08e50aae9b3856f0c9e4712153c27304620b3c13a80eb0706152430a8d59229a439c32787ec846303ac13982cf04ea456c30a86d901a60bbc56686cd0da2195c2fd84a1097107fe1b286d901a61b3494992ad0c9e3e9c43f40eb8d1609cc167827503fe0aac31886c90cb20e041c28bd70db215e425080eb17ce08c2075c0eb054d18c613982cf04ea07fc15586d911da4714337827307022f5c167823190c618c4118486397ae33cc375465987020e1461581051d32352400d928885570d9436c80d30d9a1b4494992ad0c9e15e45e48c2b05563e9a153c3fd134e1ab447a41ff84e60b3c13a868b03fe3382118c2a70d3e2b9a0ffc549140e0d9436c89350ad6238c7fa88ed0da24dd432c865b0c9e07fc46a83831a5608c445c8bcf02860cca167c6d90d1650b486d86890b2e502436688630bfa1ab44c8427584ea09cc1678df3146643947a286ea9657) (ReplayFast.packedGroup 6 0x2784097921d0f061e148ff87ad0c4a125a189c669062506363c6818c9127062c85f481f8d364b0a0cbc69b161e0dc466988930c56065a3fdc32b103d1c5e5c28b7309da2d9a233c0fb25ed098626e826085c317d48644261884226ec3e287ef0a3108d629b87fa84171c34233848d012a03dc2008717041608d413082e121ed238e24e8d3686631a2c01b833087f3024c1fc48e1848650ac72047358e6a1cea46ac1f7142922e68df921c915b19f4192937f1035053e30a94612812053a454d3631d0519263248b38913b19ec58443fb83aa0744090940682c7058c93180d907f5211e35586a705e6490453682b8874f0e9c01b88471a9a36ba449c69b1271220e20c89169007181c401438187023352440c7f50cbe078a43ec85b0b81145628a914888f719ac23d42af80ae249ca2182af2231211e6a68846906305d40bc8eb6905713cc27c8b64902309b415c480b89c6255a3fecad705ce2cca067c6f1019e49123f6c0ef253d1f7ea0490bd05610fc600d83f08f9f254c23047cd85ae1bc23d7c54d0db619b4a05919901791b2e0ae86ca8d931aa484d4673a0ba1244830464985ce2b72323c00508423eaa321c66d0daa23e22f3c7cd15bd14ce29985788bbb165c30285fc8b8f2b1463481391b35170e30a8cce8b6f04e45b544a78c1e129a2d1c4ed0a022d122ccc67b16e916364fa83e313ed115622a89e88ae71a9c35a83b487ff08e41ff43938cce0e4a1ffc5dd07fd149633386070cfe1864292456b8eda48fc24345558b1e199c2d194711016190c8cf45258ab232ba257cd8107c6367a145c6a90515129e34d822288ab08e44f5444b9a26359a111c2390cce088a201c4f10a0e2d121c5c61308b217ec32e85550f4607c4107438984de07221bdc81110aa16da19fc09b1e410c7667084ab045a13ec2838b608607179ca2a42ed83420d6211ec31d2579009e18c802704da1332118c1a5214d07262a49375039100de2f1803684471edc4568da283ff46741d7403799c201f41118231034e01f436f854f06ca184c8cc91070c9e0cfc11e856f095e00dc0ff423d926a12bc2538aae846301f4111823d0a9e02dc30b86df220a507449a889d1a4a07c41188b41192508f6111807d095608b4283823d28aa2f943038882847b181c4418c50846307dc1ca82db1fb9088e05682330446520c7974223844601f405a81a7834e0bb41184223815a08cc111823d0606181c87c867111010c0e3068cad21f108f631d864923f9088e05682330c0e409c3468835100a16a487c87f30c8e163490c80b500fa0d9462082230f9e30ec30a83e31892149462385491fb2358c12242238c2a091c85583650a9a4d9c6b18653048a088c2cc8bcb0c0208f41bd8ec4848f00cc8b5423797962a9a0d3c9351a4a324c4618f371241063690e930b279504663ef8a38816b090c056407d8bc6091c08c80b5031a01f40d386770d1a422411980b10606181c037813928aa1fb437c41a78cee1a34a2a9089106a08cc40280b10c0e069c3c48a60834f184c22c823707fa0f547aa8a6480fb0e240c680b50232069c123860700fa0e2c03786770d1a20d43cc902d0c0e04e437c869d19bd0e2e33b81a707161baa03ec6770d1a20d43cc806f027201f4201902d19b9100e7968cbc871302d433b8119048e181c1c488310dd50e2603e86f90d3e2a5427b8a90831b02d433b81a70d1a0464123818d0606181c33b868d10761bd441a86671ce61f8c119869d016230948758ba08607181c201823788b2151c30988a92756041489887fd0bfe15cc801418d816a046412386770c0e063460886ea831b19dc346883500fa3cb46098503181902d611b94550232091c0c683030c0e21f4119844b01622ec434e90ef204102c6309835f04e20d6c05a80b1059e025c5478aad071211542ff444b848e515422b81390a762eb2181c24714be181c9ed853b15122a0c3398788831b112c11b83030c0e091c309845702723c6464f869f031e1bac393818d1fad112e123861308b20ff45f3868d106a08dc3038f2d1e32115a181c60708ae18e426a8a7e846f069c08c824717f2181c11b8c010d3a43c211bca6900fa081c601418d84be517a08cc1a7048e04640c6823728aa0c0c844823305fa22e2181c18d0d36323a17ec35f04e239841ad82cf012e02d45478aad197e03aa11bc6770d1a20dc3338c8d1852181c11b8ba70a76514462f42378d1a20ec37a90ea831b0464123818d28aa32345da86070a762f4c7ce41e985fa08cc43f418da04e3024346869b0c0e20d493f8bfc8233069c123856b04f6170c364867700de1a3441a879903d204648168c8d19cd046633b868d106a1e149e688330f1e01bc84482370476199c65e8d110f320a3c34f878512ca0bfc33b8373089651044138c63064e16347fe818d105604643b441e9834e19dc346883d0f6620cc3c790ed106a1e6413d82471422318c3d781e90b8e43a44179037060507a654d889703d11ebe33b868d106643b45508a8d11c62a7a364c5c30ad609ec364883520d91b2683687850d9220f43d9889311aa1ebc9da8ca691ab31ec303869b24fe31c2449c7990f0a1b240d38a1114ee2a2c449839b10a20e3c24b912f01fe0b8c0ef861d046e1e9a364c1a7191631b453c917b027231fa2e1c1a7048e409c3468835106620dc3cc90ed0d92))) (q (q (ReplayFast.packedGroup 6 0x6cc3ab80230b0603dc22085bf0e961c243a691c90e92076c03280a904a6023c271815700060824053827b08c64ecc1e2905f096e122c07787cb05ee0b1203dc0f7015201ec7f28127028e078680980230b061d5c2178cf70e021d3c4d2414781063b7a093c95700f701140d980230b061d5c03d84e309be417483081270b7e1d2c38480a708c611944a7905e824f01140d980230b061d5c0938463028d049e01180450366160c3ab8127028f029c0a3870c824f05441298045013e06cc3ab8e491c8e392c232905f29ba162488d876d1dbe230ca2481871202107c42693c9024e213a03dc04503661d5c12a87c50e1a01ec053905d08c6119482f911b0a3a098480981e10451098624d81b30152253c8308451149a12da12ac1b30046160c3ab81478e9e16fa03dc3b908421024249906480471d5c130841f028e416c011807b0366095423184751ebe01141318edf088a10ec831905d07720a04053870b23c23ed4832428184aa008c23a80f71ebd098e67b80f51bc50956508802280f7008c054807b08ea0eca03dc07b1dbe02a4130843b20ba020c7f284e3088a294466b8b71221e07ee1038b3280f709847af8023093201ec130841f0eae008c24c80a90972118c85b827b103901ee20f8f5f0eae33dc37e8709015240d425c8463216e276c13d828320aa4a4c5364023828e416c054802301063b7c01f8261083e098c0fd8f5f0152008c0418edf028e416c82f83bb0df61c043da874f00f607d40f6906120264f9420e81b308c60eca03dc6fb03f63d7c011821f00f6418c01080a90046020c0a38261088e126c07882bd03f63d7c76f806320be06fc80980fb03b21574832421f823e51e20fdc0a90046020c0a382611dbe416c82f841f0eae33dc23286fb0f6a14d4832407b8152008c0418edf028e416c82f83bb04c2107c3ab843920ba122c03d8f5f19ee11944ba86fb09ba1ed4830844d093a07d410f407ba0be098421c905d0916051c82d80a90046020c76f803f00c6025420f809700f606cc0df901301f60d2c22881d90df641843e5849d03ea051615e80f080f7015494a8023a0be051c82d8261083e3f940118439088a417476f84e3007e4fac3e4870500f5008e82f814720b6098420f906300460154027805b1ebe3b7c81a85a11d71008e7f282610046137c271906120ba127421d81fb030e051412a9113260107ee76f905f028e416c3ab81b31bce3d7c14081bf030e095442482e50d2d008e7f2905f028e416c130841f0eae008c21d905d27d61f043e28709228a262480981fb036606fc7af804501ee3c4a0fdc75704c2107c21d905d27d61f148a289892026051c82d81db02ae000c0fd846308ca0c6c7af41fb84c2107c9f587c50fde1f043dd814720b60eec3ab8f3d07ce147403e83ef0a3207c40fd40239fca417c0a3905b04c2107c3ab8edf007e008c13186fb237a262453342639dbe01ee3ab807a8047051c82d803f04c2107c3ab81b31bce3d7c0df901300460d2a0a3c261083e1d5c22084351dbe41740a38fe509c6098c82f897527d63d7c3e28a3f228a06fc4c842639dbe41747f284e314ca28420a3c0a9028e11c45044147a0be098408f843520ba110476f805d083e1d5c1318a3f028e3d7c4ba84dd0e71098e130843520ba417c2208edf083e06cc80b82630e7331f4830426389ba298c9f242619a9e1ea483091230d161ce482d875701521614130905d0eda417c1dd848d21f63b7c01f842f01f601dc50986fb0a3a1ed4226846304c51ce6054805d0e724174534906109ba281a534cd4f0f531ea4891820f03ea350a533d0d3202529963ab847f08e23d7c4f2905e94c746b49f54a07968a10a4503473980ba1ce20a5c05d0242298c6a0814a94c701740a38997030d298626f881320c1293621d8ede942302a4504c4990971145ea428516940f021c76f49e982f64b6a4f2c42912e926464c4901292eb4b1c67b477da83241723abc16701521d5c76f877d1fca05a48f68fb28efb1df40ba8fb28efb1d5c76f80a901051d5e03981731f661df43ab4965822a3f924a9c5af202513160db851d07de404a162d055055b0b14832427f837613149de40a9815241920fdc58520c102a64a9905b0216415416281091dbe018c0828f5f0072023c079842f06961bec0549061092a077c3e540a981e6042c08481051ebe254c82d8edf007210bc1a581fb0dfa1c2482a80a9202606dc38c80a5089e414413d8fb300b64972054c6fd0e121bec4a9905b0216415416281091dbe018c0828f5f0072023c07982ad1fc61f2c82c81db1fca048c054846520be14dc9f181b103661c641a89050815302a4053827f036640e482842ad81b2036c06a8493091e417482f894f0a6e2a948a941fb8e061e0437e8709240e41541628edf00c640d415689db25da0a247d98465036606dc175905f202607ec090899512ea12548304953a8324174249810b20aa0b140848edf00c604147af8039011e03cc06c8965132a481c7ff8f9502ce254c3ab496583b2076c80989579f623f924a9d1db1f6524e63338efc924f383435c49218cda1b544c646818d020dc430c89e4922f069488a438986d6189215ac61506ce0aec15a80b3071123ee12182f3208504ce5278aef026627da47aca1520d5239e34e8e90831b19ac34f86091e661a8c8ff818c8c4b) (ReplayFast.packedGroup 6 0x11240548edf00ea03f482a849908ea078417d905d0852031c0d983c10089031e26e80031f661d5c51f812920b6135428b89ba810b01947af847500063ecc063905b0942020c80980651ebe021400f804d08c23b7c28e842f0b5d0216063905b00ca3d7c05480bb0366000c7d98083202604443ab8fe70e4603d40fa8084818f020c0328f5f000602a4841847705321202041c0651ebe112405484750106418406381b306360822063c0e70a7202a40328f5f0106418423a80c7198e0c6c51f8edf08a2416a063c0e70a62000c05480651ebe020c8308475093211247d980c7063602ec80c8a3f245e3b7c03a801b20b604a407e81ab09aa2ad482a835f0c2a474c83340c781ce02a40328f5f0106418423a809d08924dd4063814704133b7c07d8074828f013408081279fb200d2063c58500063ecc3ab83b7078a0f2c82d905d09aa108426e80c681cf02a40328f5f0106418423a849900063ecc3ab899d2236118482d905d076e030e26a84210959020e23a853703e208d4018801f0b361e5439980bc80cb000c7d980a9013e010407b81bb0106418406190130a6e07c48888bbf20b613540328fe5027e160c13540658a6e4f8c03281b106c20f6469e40c3810641840018fb3037604440ec808503ea03d439185b30186416c3a59111234a039a07ac74d028d020e22480f500063ecc3ab80f703be06ec2c2820d024e1d3482d91e11376020a07acedf01ea01d20f0c0031f6611d43b68435087210ec82d90631dbe135407e905505f640d42d08b6680eb01d482f41b980063ecc0f6895280eb3b7c054849900ea12e40018fb300761d5c231847508e23d7c82d842f0376098a03ac0031f663b7c3ab8075095611c482d8159885e13540c48a2880eb000c7d98edf00761d5c03a86fb0f7e46f40b58fe502b2416c4dd905d223614747d88fe92025056676f80031f6600ec3ab80a902b210c4831843520ba13747f8906482f7000c7d9803b0eae126424d905f20ba10a426e814da58e01da09ec27b206a0a2482a809f05060b4c05482f480cb468498681b080a7076c0018fb3021e01940dd80f7008202543ab80a91c8e392c9de827f0e5247248a285830e12463c3a68e23027a118c232905b00a611041f69387076e418410586ec8187000c7d981b502221d5c0618fe71dbe052e093905a828f02a45df849900063ecc39b86ff028e415453682d70e5d051e0018fb30222076439b81950a3a1d5c07f820d0b0612642c2857920c1049e1e2805308820bc2061c0031f6603ec9f2844f20c2416c9f4911120ba147421485ae810b07640018fb302223f940428edf01f6101c227873720b6065428e9110810b000c0c28fe51f6604443ab92db20b63f9c38f91bd287a020ea6e905c80bb03fc965404580063ecc08884910eae13742b2851d2222416c011c9bb265e3f9a001c02301063f9408f805d20b6000c7f08edf085e0212011c04520ba126c0119149000644aa011c0a90006008c25583b31ebe1c043a780831fca160c3ab89a51f62404a042c0030eae33dca3c8f5e81070544022905d000602a40a48187009e500203dc03f06950116001807b1ebe011410f8fe4808b0114011805d20b6108427184ab168901ee022805d20b6108401184ab00f60114011805d013e152c0428613090d011602e905b0842000c3ab80a907663d7c041905f08ca01147f28fe11dbe379c67b89e50df613743da90611aa607d426240458106417c24580a900060ecc7af805d20b6119402283b90842008c2c1875709c63b743e087c50f761fbc1f3807d0a31020e054800307663d7c1fb80230b061d5c0428fe509c6020c33980c328ba404a061cc4f1349021602e905b0842000c3ab8fe11dbe33dc37d87bf137641849f181e08107000c02e905b0842008c2c1875709c63b743e291450fde262428c901302520484806407b81863f9202ed41920ba445c76f8429222e3b7c0018a3f1ebe506482e805d0eae33dc37d91bd029a047c0908fe52026138c4c4400380f6416c0018f5f037e404c0ec80230366160c3ab80831dbe00fc07d820d0e9a481c21780768107000c7af81bf2026071c02a81b3004602a4041849b087602140bd8fe5096e04542c18e4908ea120c82f911920c2148426f848d0ac9020e03d905b00063d7c0df9013038e008c2a68e4920ba108404184750956120c82f911920c214fc26e850c810701ec82d83b900d2000c7af81bf2026076404881c700aa06cc01180a91c9202f409381b9054a410488c903520a24184025821913761f04373808312c9049e13d85830eae02a4724905501fe08343a691e10eaa26ec83082af093a446481a84b70542012c222905120c60864950407b80063d7c0df901303b206cc011941900f6029e88b8ede80f741742c1875701f608343a6874f240e01ec81a8429284d01ee942847f1c92331414e82af20aa41443398d5c8007029c80980031dbe01ec82d8023013203d40d985830eae02a4a0c905d085233dc37e87010e121d3c10693e503ba418482c849d002e2234828871920a9029e0018edf007203d404f80230a9a06cc2c187570152062c4d281d10e9a1d2c35592070e1233dc053841f08c628342c54003804601ec82d80f7015206cc2c18757088227a47f285bf0e9a4724001905d0786052c5308990800701ec82d89e91fca)) (q (ReplayFast.packedGroup 6 0x276207acae5159608e458740e79f3e2e42063c45513fd031668f910d040e497a055caa706a502a69148bd0814f19a43358bfc8013074420a81050011029680a8cbf19a90266303808580da12ac6e04083880a164c2dd408181fa3edc01e922680cb1864544405da9f60612029c0b3056d01362a591d2808b0b9c57440418076014c02280410c0e39ca01dc041009a443492f803b05ce014c303804500ba2b5403283e109562b42032c6070c710176569886315a9013692f803b05ce4d44020403b8076014c020804515e2515456b403b80a6181c0208045009a017401d812f08ae4dbc020404d808a0bcc2fa804c80bb13fc22a403b8082014c179824300760cbc18e807d010213dc88640538c920bcc029833713fe05d40bc816f1f723bb46618fea80a701742fa841f0bde1924022804105e60194041832f0b56090c81d8eed007a03ec1a5815f0df6000c3df85c5212a423c029840e81070cbc0c4812f00de2bda032c05d088a17d202ec649008a0bcc026405389e22d9a026c32f212501262a5854d02510116020914f285a3fcc7ae832f1d520bcc2f18b390c9228ec73585e3161e0bfc30585d70d46065c89b878d220204bca48843b03110106179904f048650ac01dc32f207500b6322886a8047036ca3240098906094474c40038082416c022905f00063ecc004802d202600ec022905f012a010482d8009091a077c011807b1dbe000c7d984d507761d5c20f843b095a417201dc095091a077c011807b1dbe3ec401d402d822206d429085b31e2a2d32011c0090152008c0168edf00920134a1a905c809b137400440498876014a016c023057a00240268049005a014e26e905c805b107c0018fb30152126c21c906302d600847f2802d01e10126020807300c900b6022905f03da1bcc0dc4023818a000c7d9804120b60124022905f0eae014c7f280231dbe0174016905d10460532016c2bd0152126c71f802d1d1e4164168906480cb3b7c82d80031f661d5c0ac405d80063ecc020905b009200243ab841f00ee1c043f785851fa9008e022905f0082416c1dd800900063ecc3ab8023083e10ec83a905c8047014c7f282ad20aa0af4020905b00063ecc0118111202602640f6884120ba10845a240238046414416590648047014c7f282ad20aa0af4020905b0012000c7d9875701364194168905903e6210482e802300063ecc0d981bb242e3d7a029c04520be010482d80031f6600249de804d1dbe014c7af870700063ecc087804520be12343ab841f0876019482e404da28a1c040018f951f65010600480031f6601047f2804d277a451438091171f2a3b7a026c4e90ef9010602091171dbe0134809809903da03ec031804520be002424681df012a1d5c054858502f60514233404d9dbe000c7d9804520be00242908fe88083000c7d981b3037628fc7af4009808a417c004848f20c900ee0018fb309aa011482f87571fca061408789ab014a3d7a004d065010a41640ee804520be02540018fb305a2002482d803b1ebe010407b804d27e6029a026c00920b6418420f804d1dbe10a4041404d80763d7c0018fb301ee002482d808520b20b440ee9061008a417c04a93e920ba01a4213925b20c61c2428f813d080100ee004905b20c202a4724803b083e12749428a3f08fe013201dc08520b20b440ee804520be02540018fb300ba3b7c031803b01f61c5202ec00920b641840548e49093a4a1451f847f088201361b38251223212d2004c08520b20b440ee804520be02540018fb30eae135403d8edf009a0024034905d014a3d7c02e843b1301029623280aa809b011482f8095010a41640ee82d100f63b7c0018fb3009a01747af80f708ca51f492d405d883e1c1a026c04520be0254042905903ba0b4403d8edf00063ecc26a804d01ee03fc7af90551fda418c02e87b90f7e242482e843b0eca4a0481a405d808a417c1dd80031f66135402483e907ca168423182fb20690136022905f012a0774168807b1dbe0eec0018fb309aa01243ab87c324b6157439187bd23d21d241f2846308ca3d7c026831b020206cc13d805d1fce4154008904104ca414203dc063085e03ec8c2807a810b418400180a903ee127450a9051010a416c0528edf0312018c21780fb00f6481c83283f903b2076c8098fe5024649a2052d06500063ecc042905b009241840fb80a9093a2854828804520be0b2c052888d0132025c80981cb10f23d7c42e846520490296022905f20a2416c0549055014a111428f90351f6e1dbc3e992bf0a69029682a862b20c50216053808508521df2042c0fb00063ecc01d906103ee02a424e8a1520a20d2c37e8709010a3d7c0dd80a50e3209ec82a82d70551021637e918f0df6483c90380fb00063ecc01d806303ee02a424e8a1520a20da43ab8097250a28fc471888d04f606cc83282bd20aa09941fc82691f6e00440ec930e810720b482e4075a28a4ef2032c39d09d21cc43e48edc808b01947af8045009a01d4041905b08f210dc7494083818e06cc03a83cb093e020c809808520c207940018fb3022201947af87571fce1c7c97781950a3a11d423040c780ca3d7c022804d0152031a03ac0651ebe011402680a900ea031e23a80ba80eb0214830905d008a000c7d98083202604443ab81b30046052a022c08520c2020c80980651ebe) (q (ReplayFast.packedGroup 6 0xebc0328005025e01740d98133026a0df436e86950cb606140c483b51f62041c43c885f06b104d689186dd1e360612032c065000a04bc02e81b315de0bfc09986b706ba2c741b98185046a05449ec8b6480bb01740028a4e80bb0014097825300ba2d9427c89f6800b05040fc82530dba04bc8928a43026a031c0c48185046a3ec42a586c90636058426a800483f3050409781370dba1a5432b9123018e061411a86b705161b2408581f305ae07fc0afc73305e905060a08af1026e04e40a08a51025e057a0a0c14103cf13b457a4141825e04e409b814102bf0174063414189da2952032cae503fa2c1c09c8a8100ca13b45424065828207f45728b0702721b7454080e500ca07e434a81e70cde057c53e84ab049629ec1548a5e83fb04bc129805d03fa32745b284f9143107f6129812f00ba2b9409b8a1b09da28720fccae5025e03946518139026e2a2402e8a1e8283448c6048f0b224604bc604805d1442329a02ec3650dba1a5432d912304123d341da818500ba0b5c0838fb103e6006c0a082f5199641047ed41e7980a04e4543405d8dba01741d741cda43a2c8a0dec5e319d104b6a348d9c823b178c5c9411794ae291c1128a5881470a1458640a1839a07e203dc6a30b4e1e34a444011a25e2c8a006c5590cf61aec34d8583001a118c30482290c32187430f81fd04c645d48428843105209d427684f909ea0dd43f487dd040a2114100801103160cec0db812d03ce11ac25f84c90892028422940118ab2003430485830cf6118c114861d0c3e1a6c0fe917504ea13e41ba88290fba081442286bb0c3213d43a28201210a1fa4276826303660ce4008846b08de06f4224807b21620eeca5984eb055e114c25f828701431f4c2a1899f0e3500462ac800d0c12160c33d84630452187430f869b03fa45d413a84f906ea210c8ff88290fba081442286bb0c3213d410090850fd20dbc3db81b306720284051848527e6004408b811d03ce136415782871dae43ec81842afa00243ec76641e789d60efc38e411d8d36156427a861f0c3219ec325830509d642c420893d6822f132c183811c8023079c8e1926b0022045c13383468403118c77a41fd801a118c2c186bb1dea003423186090452187c30e86190ab2160c259841f040208140fe82af093612647508ea7077a025485442af8966107c25c90670212041473a8de91bfe018c67b9207132908a62ac867b0d76160c6578ef51d5d003615782290ab2003416282d110aa37141728cb0858b1aec2c1838a801b081c1148f31058a0b2c2f58687045200342cb85590d761a6c2c1857705d2063c9e786bf0ff245943d08f731fba28b412f82d9068e18dc42186930c52189c36e84cd21490ba62f586870d261b7468c86670c0e09d464142cb858a08a4309833905960ba42cb800d0d0e3dcc516814f0bb90ba615782e509ea2d2a172c6670c0e098c2768d8c85a30abc34d87f308b64f3c6db42cb84521aec2c183770cba22243d142c584520abc27b8b930ab23cc416288551b8a32cc333860704c62e02162c4f70d361fcc22d93cf1b710abe11484f7264e149442a87f3279e13e42768d991b160ddc51a86571d96081c6864229858a156434d8229055e0b2c1688dc510aa116c6be87fb145d0b4627c8c970ff6285a165c3390ab219ec1658c6f22e10b2e34d885508b6081c6814229836613d411442c589ee13b46b842af8a4a13b46b642ad86f22612154c60f07fd0a9e3438ff8854b0d9c45e42a18cd60c8443286a305be08cc3d0939905650a760998135026e290a149cf6f018f27dc0638a0309e227e2063c2a113fe16344fb89f50c1a27ac3368293053a28042c783930aaa1a6c34e869f0c8a278c50289fb13de21ac2a483610daa22f4063429393fe0a844fa860d0cce175c3ec8a050d361f8c42a89f71dca205442182a7054a0a4a10ec69b0fc621543db8793103e0ba410e42a78d3627ac4ff8687140227e44f6858f1f36176455984e513a10a962eb93f6853b0a4c4fc9359053a0022150c293095600244fc829d89de27da14cc4ef00110a4e4fe89f709da27e2142cb01040e2912141cb3b040e2962041c67f010502ae47f80aa80a70d9c02942818c2a204213fd0a30fbd09a64618c2c84cb013c45842638d3a21c2130c5d9054d0956305875884a3107c28942358db606e210fc58f07c60a120dcc6990b1631f422287251a86006c40c4009968e00240358b508013002411a89f2801308a420b93bf1606154410f800906ca0d9c59681b9141d00269df849d0a9a00249be421f9606087c58c841703163ec44138d430f420cac42d89931659087e114841706c201ac5a3854d26fa4efc24e821e84130cac1044235968a13cc5a1422996062bac17f8a4b11b62d0c80486071695087e00481a5033a4aa210ec2ff238e264c7d1915d092a077c4e3420d831e231c738420b8c0e35e2104c6dd075d079634e86a30f4218fc9ca8e710ac208743d341e18cd6182c41441bb83c2183c11c82e7052619ac3c381bb062d078611c860f218d06e64748b2c835718642ef900e832f37b40cacea3084a3a6a0bdc9e700fa246a0b5d08913d5057e1f1858f0bb23d54402837a82b31a743f1414d8a96214a0a5d38d25c9051ea0491830565051678c8316827b04e4189412381f603fc77841118d9e37c433140f786fe) (ReplayFast.packedGroup 6 0x25b4132894281670d9c33680b3019b1b5410240b38a9200041b381d1016615fc2a4861503460004066812704de042c104412786ce0ae491e81d4819b15241b381d502863f640e440b792ee27041b78966816702340008549016e0d9c059814303a902de0d181270c2a068c67785c28167068c2a4800106ce075491e861505760a0417c400186ce19b405986d5040a000405b80cd0122024c0f281e3131625a4802893a83c7024404a869d03c61bba0f2c0910126261c4b190051265078e33387f703c64c1c49841e38ff21e843fb8667051e4c1c4b040cd8002024404a896b13922504147879f0fee1bbc4d440cb84a62112064c28f128503064ae828f125d02ce05b827b0182032406580cd0122025404981e30166000415a897b131e271459186091ce207943cf86350e550ad60488095011e024c17887d508d60bdc4b840b393ae0ba44cc4001800202cc3fa861504e20c2c6a841e3800202dc2a48c8108364e4a000c2b50d4e320400081a3016633bc2fd400199020ad436a81bf016e09ec0d98091012a023c04981e30362000417887d508d625c44cc82f792c2262c7958e7085e3024404991ff027e25e44e78e7112d104fe8ff91650122025404985290a561dac4b640018182000406480cb019a024404a897b131e275c4e28b230c1207943348e1b027e382a0f1cc81056a1a9c05981a119de078a174c091012a023c4e789c108d61c3c89642e588d6199c12942d1816606841388d50856b071433682a4851702fc35c41c1a81607020e3cf631f2616e47c341c184c602fc168828b0a9a1b6c9be83610952162c0e381c103e23eb415a84450d261f642c086570a6e17ea0e3c54d0db6162c1b0935905ca071c0808e990036206415ac18310620ad44f542e591ee024404780931e9218147a38f5b0b7216c47a984391eb10b46255828b917e0b4414542d7811e024c12a42d186c24efc2a882d105ae258c4af84ef12cd0b5e16b897712de13bc4b942d7811e024c15742d181220254049890f12262464486890b051e1a0c3cf93850fee24a437788c312390b2e485867d27090b1612a860b21e90ad6047809310de219c43682af851e0aa63ce8297863e0952145c0bf26f90a1e93a86ee850b1bbc3f8873a846f1854138823684eb28ac960877284cb1e6c1474263800a23f2129c7dd2195092e48889211219081605f89d4805300dc1028028846b1a2c0204223a1d220bc9e142058bc601f410282350c1a18e4739834907c608cc129869d0496098c22b812f0446277c5ed4263973e245c623424b8c1a18e41f1824a84a71be4793424b8d3e2c7211ac31d089508a603e8297044718541b0835b10fe3244059830b0ae908261b38549056a358c0e44205919a3cba0e6c1cd15e908065588d05040e35ea0ffd267057506f635186eb0f1a06f491a8c66830b2cf452d8207171105be0b7818483fb44dc1808b2883f3382435c41e78442408a0dcc3e31c3106267a084e31f0d054e0a9881282bf502485e82b282a7128c30d85eb109502a60b0814880ab1a746b94005800a0cac063815f1056001419580c700aa0a740a48df502be13f4279800902a62c1c5779359127a1a0c17f8b690f06458c3c7832910f60da40548b6d095638f45a940a9960e031c0a988c321c22d8c26387e70d061544a0884eb1c0616d47cd4055800a0cac063815f06ca13f427980091056237c2a68d2509624d642a88b6901524764132861b00aa07447cb81f12706148c2238b670d1e35849d78b6c80ab01543d740a9800a0cac1b2854d01524e8c8af8830830b05e47674161a2be0fea0afc0050656031c5b0818502c22d84255815e82c305845b941858a0a2dc20b0c00516aa2d84578832b018e1b740b08b750d0e1a4c2f5813482c30f8c09b85d90b1e1f1c65d850516f243344618b7082bf001419580c7026b14240044065848e52b4459405da2be4b5c15d4005800a448c57e8005026a27ac5788af700ba01946b0414195ea13b45774065800a15442ac806515e904d60028af1000a13cc5774133a15648f2002d12302662c540998b0f026619ac02e80050c0e04d41b180f50ec504d602e86190dba44942eb86950cde1a6c67f87e3075904ce0998583000a448c38b860721fe1a6c5bc84ed16d904ce02e80050dba44942eb8695224604cc5c58135170904ce12982ff02661a6c09a8a5716ce402486a824b1be504d634d860721fd04ce5bc8b6d172213042c78cbb0ffe2d7c1258ae281cf30bc217842920d1039607290d708523c3a072c421085e3c5a02ec6dd00ba00140729125224604cc13d8243028232dc6e380e705fe183c09a41418bae129c5c641338266017433580e522462e1c5ca8b7516222e340a0860704e9050636e869501ca2b7c32b8733164d04d671a91368267039436e8695026618243058607028235f407286dd0d2a092c5f5813509e6282a0a0cd6f04962f82099c0e5224604cc5ca41358a9608d2099c69b00ba0014072813321fe328a099c05d000a1b7489285d70d2a039409a825314b204cc1118b5b04962b7a09ac05d000a039487f8cb0826719ac908405d80ba0394626405d81ca31540f386dd00ba01940dc91230dba1a5432b828b0d92042c16b815f1f19019636e80e5224a162c35b8ccd088a17c202ec4f313d500160028b61000a448c5b686dd00ca))))) (q (q (q (ReplayFast.packedGroup 6 0x2bd202dc2630122023c095808900b625cc39d81391969016e095820700b6230c044812b0122023c0c4878b0e8a03320c4c8c3279a2d9202dc12b001a098c4bf820700b6275a044c00d0312016c4eb89af09da270202dc05b001a25b41af808911f906264618955129213b44a6412b8002221a02dc00d0002016c45a88c31156227c00080c989da228a02dc05b0122023c06488c315ea06245b240c9801a024404789af01921e7c3a281278e76250a064c00d0191016e103805a816f24cc276893680b700041318091011e049c44c400d8002098c05b812b1132016c29d895d001a25da02dc12b04c61a6c4b888450c121f6c02d41898e6a0a3a095c0b7040e04aa030c66700c104ae34d8001012a023c095853b11360b94457412b800202dc44b808d11461e8443e40b78c2a23f4336800104c6024404780b7113225ec36d85450eba2574093c92f051e1e7c3a280cb8e7625ca05bc6150d3623f405b835f0a76032c4c789d30c1a199c04a808f0fc21f6c23683e316c9032e2a291d2816f000405b8897125a1a6c048808f12c640ac303896a816f032c05b40cd8e762d92065c001110e19ac04880931ce21e8442d879f0e8a47fc34d808f0e76032c79989868197235c4a440b78122024c73887a110b64de447b879d0fb621147988930811b000413180910126225c73888988113151405f91d280b70fd4497400191fa098c0e0808d11ca016c0448921000202dc34e8091012a241c49889330c220a1a05bc05b0112000446e866b12421a7419c8091012a1bbc3fb8829016e182412540b78c222362044c8eb0002233c04688e5124a023c0498089016624a44a1866b05890226048809512b6242c044892a81670dc404880950a5248849d6408d80b60d8433680cd00b6000411888cf011a24a448389110d3619ac065408d812a023c049808d0c1609543bb87dd08d62664498866b228d02360478093052d02260f087f70a51016e044805b000202540478093071a0234059890d12da25141b890791efa0b9c84b82d324b102ce000805b011a02440478093016624a44ad836b05520d0a059c00100b6023404880931ce21e8442d80b312aa17044a640b38122024c73887a110b61e7418f82d7123e4bf448c408d812225744bf897b128e209c3d0885b0d8625da044c0910112154404680b312ba251c41392471b8902ce00080890aa202340598127119102ce048809305962432057c0930ee20952046c00100b602ca044c05b000202cc04980af011a016c044895d071a25141b8907a8113000402d808d012602dc048812b0cf64e14044412b92ee016c000808d016e049e1b7812a816f0244049890f121a0b2c494408d80b6000405b8127011a247c2ac8918811b000402d80b7024e0234591855912cd023602d8001011a000402d80b7024e155c0488093068a1e743ed812b12f2116442289708257024404983450f3a0c7c0478254824f0244047809312fe24a4093896c816f016c00080b712061564046412785520d12059c08f012625fc494896d055e250a057c0af0bf217dc05984991902023c7c980010c0a049c63c8f710c563e440c484b3025612ea0c4c08f027e10e40e388f6824f000402d808d033e3c14492813f11ee18644e7812713b904fe3438fc48257036c1bb91d48167024404780af19023d5a057c58500b60004046c091011e024c4bd89d71646247c1548e7080b7491402d86f0811324bc305872680b7016c0008089011a024c048901f015e02fc2fe40af8122024c2cb859d11ee501480d85b925064042046d3230d0a19b437881f70a66506a044c05b04d6491202dc6d5000219b402d80890de2000404880950126407416d80bf1a8902260e181c50515016e3788685011e02540498f670dd219b4a0d8089248900060959245011a000402d86e9011e02540498f67015e02cc7be938b002d02ce04a805b011e00047c780b3015e04ac0d18f8a824f04fc49c408d816602bc000805b02564914047809501de1ba48ef8f7d012a023c7c581a31f1d016e09580af01660004336808f00b603bc0769323093e0e44093808d03623f447c085f90cc61a1c0f188f704ba07940e3405b80b6049e09580af248a0e34047800101263dac09592451ed202bc05981a31ec9016e09580af01660004047924500b61a1c1c688f7280a097404681c70362072202dc12b015e02cc922866d00b61d9c0468fd11f0231da046c12b248a02bc05980010122023c7ab8f5b03463d3a02dc12b015e491400083670122023c0c4854f273e016c7ab8f5b03a63d3c35e812f024d016e1b38f731fb20004046819b1c4a00d402d8026839307940f141898256491405780b30002023c88d8461006207240d8928903c602dc0c481e5816e023c0d18f8909d23d0a0f1c08f1efe3dec79d84e9137227042ab89b2839304ac92280af01660004048808f1eae3d6c0d1838d1e9d068e35e80b713ae154c4e7412b816604ac0fb86f10aed04ae05980af00024cf4899866d0dd21e547e8812b005e198c2bc808f012a03bc2518597039223da057c0af0346067466541a3815e332c057892119aa0d449af8868815f02cc000866d03c602bc34293230f9e09c466a834f163d02be0d1800119aa02bc9af8fd283c700040478095012609c47b341c98646095c7b041a380020d6c7ec8442824f) (ReplayFast.packedGroup 6 0x230c3278ca11896362c34e809321121be411983df00920a9409440938d121a1409640858cae1cca032c03700ca370203fd0ab0159019603281a700ca24d405a808500fe0e0c552407f80ca02d4042854d06ca024c36c86cd0da2324c32d91690ade01fc06d82d30156120c61540858db20e1494980d280ff24d4552406580ca00dc0424065825208cc36c80930392074c03287d1006e1aec20f80b30d3a1a2c3328da9285a06f46299089038d01960f081c9012612ac09482430c2a3f64123824500fe11cc1fe80cd00c9078601b8a3a83a728cc01b80850169072601b806c838f182464a41c589da2bc20e1c67f200d05568e38993092a0dc417f87b30f1a1bdc1cd923522ba03fc0ef815483830d848e9411986c204620d8c585219d0006000821c83470004971419f80023f8a0adc00102b5066e00084da831300048d1415f80024fca0aac001138d04de0008872825700047e5412780021b8a00ac001002903de2b788f481b3428c0af40cd800a17ba058c6bb0161032e0f781f121c103260598b6f09de2d8a058cb63016203240598397083e2e0c06587d904f217c2065c0b30a022dea064c0b317061794064839717e202cc1f086070bca2e0c9a68d3f0b5103266238bdb05ce174c3d6934a817f00147f7402d8d4200b205bcd8b157604e478e40b3970602fc05980c315e6032405b8ca9004902de34f8b2100fa181c65485e30d1a0a8c119883d0f6620ec37a8835100a230405b82291a3634043888d088193362c2788da0818700dc5be40b3970602cc5c040c18ec2318a05fcb8315e602cc5c08b7d0c0e34fc72e40b784f200a2059caf3001202c41cb86d50d0a1f6415385d716c62df45858b7f0c0e0bfc3ff898315b208cc05b869f01662c849aa92e506b502de1c9900916ae190c52940b38d3e398459040b1800a2cd2057c1930291022e084808b010e265c02790b51f8e02bc862943521760ee40b380c2815f021c00f80af102642ea057c997216a0176210800880a301748af83630a5e01442b982ba80bb001406380af00ba0bbc8ac8155234e013c7ae80b3026e02c44f0829c81673ebc7df85a1171e02b4288850b09562d92058c0ad16d501768af8363076a0eac2b9805d056e1b6406d80d904e20e52057c0c70212469c02781751f8d029616d809b1a7102563428cd68127230c670401180222bd2048c5b715f5023e24e8fa881130d941bf819d01ee073c0e88355208a4b1202dd00903d23f22026c5970331003633486a28003003400088c5009a20d433b868d0bbe23dc2f1808927b6248a006c001001a231402688350cee1a342ef88f70bc61eb4173935d07360da44ee907300b5022604788c9009a20d43c88001001a022433b93c30d1a09242eb890319f2177c47b4089809a20d4000809101121a32048c0010bc62562047c04d106a000404792230122024c00680010ce241bc02687ad0c564922047c04d106a00040068945244621548e387ad0c564d72046c0b105f9016e4e984f71379013602d804d011a261a02dc04d00b6000418e809501221fcc37787990e7e023c4c58931051e1cec4b089171135023618e800080b7237402d8911120e025404887f30dde24743cc873f011e0a3c39d890d0462222a02dc08f015e0032026c771001a023c049805b009a0954491404d812a02443f989a90dde118c3cc804d04660232026c0010252272448b804c811b1e144a0923512b1016e3eb805b11b90036000800d006e23c2044c6751299016e04a808f0c1a39fa026c941051e25aa006c92f128e0134487800d12f901364be8001128e19dc048809500fa178c34688350f321fcc060891712f214ac2638976801b023c04982748003000413188ce8003000445d808f0126003414b8742801b04ac048808f11ba1cec45f4001809a0004131800d125e223c1038af4801b016c026800d04c602245b2820712e50226048808f0e7602243a0895122c64f32044c091012a023c142405b809a000445580c9113d01360488095009a1d0439e916322ca016c0068001114e24ec4d08139127a2542026c00d000202440478089009a229c49d873b1341022600082630122023c44c80cb125d0136000888701220254026805b8dde14ac263899a809b23743fc87a122ca1a7402680bf11fa19b4048808f012619a439d892b21d224b41af88851e6624c2026c00d0002024404a808f009a273c45a89af0dde1fe43a38126809b016c0268089001a2d944e28091012a023c37787f90e8e1cec57a404d811200341318091012a023c0268979011a1bbc3fc87470e7624ba046c26312e50136044800d124a02cc052899b016602940488095012619a437784c30ff245941068747011a3ccc02640b391fa185436d800d0122023c4d080b30a96262c304902b127502ce00688fd0cda1d744b4893b02720992052c091012a14b43fb88590abe131c049820d13264d241b48cd51289013630a88fd0122023c02680a50e7624c2052c61511fa01344c3408d86be259a044c0890fee0232044c00d00020224453408d8002185402d88ab04c6003447e879f011a0d7c138804d0149022604880950a5a228a02dc00d0002098c02d8899116a229c059889480b7098c02d820712fd016e103800d04c6024404a808f125e25e429487f90e8e032a006c00d00b6250c02d88c3016e)) (q (ReplayFast.packedGroup 6 0x1ce039800f290e025e0049419012d01ce0079487001e002403984291d4501ce007843300110136039804d0329025e219842f1d35023e01f803d1c7100ae015928500a3065c026c04d053e3782026c4230856377a015ce011bf210ac6e64023801e521a00cc66d1fe5003e0078019013600ac04b89cb2139003e3568651001e50242fe400f80460134066800e8047003c328864f004610f42ea402380460144358804d0d4a3332028c00f0b56014402683970046059c20f86af0d4a0e8407685830962162c17a8523088a10e404781f503ae060c7ec8443015e02e46eb8de11bba37446e982cd01b902e607d80b881bb085c40540b9a55e509a057ce211baa38447168e37022a03ec11e407f9b8236b2028c00f0ca2193c33682d51479013602682d50cda1ac4356804125ca08aa026c64f0ca24904011800f0cda17bc2ea843d065e394a011c6af0d6201340b0866d0666031c01180b8809b052435786b10d4a19b4356804d066607e2026c66d02f5008e6ed86af0d621a9435681c102e607b40fc811f015d003e026802302161944356800f1d0e4e3407880dd2851003e007816c809b008c336800f24820ccc01286af0d621a941d781ef033603bc0c984ab00fd008e007804d248219b4501810b0d621a94011816d00a20ebc0f981c082db19b419940dd882649ba05cc16d1bb50136007810b038e03c43368a030d5e1a94850829480670ccc719400f8216003a00ec5d12859003e32886ad271a0bd406e86510d5a078c05c800f0c9e1ac43368653285a268ca4885d115561ccc1159225281244d4300801d006601640d3804d039215b451841a78cda3d745b58d8f08c2070c18c81a7027207820e4ccc70f46494a0e1cec5039103760f180b9001e107c06e81c304f63a8c32886ad271a193c555873303ca16ac2e89409226a398c10a81e9040a3a54164833d04ce38ac3b481f11f6247847568d871c3d08161d08e8683d319b459441e58cda2e4c12d8e550b723ac20f1c6510d5a078a05cc10b0ca21ab467080b903c74e3417c40b98ca21ab425580ad01a217f2007c6510d5a4e340b386af0d621a9433680ed096212ac6af88410876162c69a8d930e66154404781f50bfa060c00780d1281204bc0e881291b1e07846f68e951c3e380405c8e5483c319b47ae8b29034e3aec5c040ef8d5e1ac43528653075e07dc0f780ef1d09074e0da8e2a834f19b452d40ef8a7a0722011c6510c9e19b494992ad05ea070c011942c81db19b466b40dd81da037407786510d5a069a0e4c66d074d07060e08e1482db1abc35886a50d5a05cc0b681f923b638520cdc6af0d621a9433686ad0292066a0e3c6510d5a4e320e1c66d11c107060b68dda837b19b4a1641a7977e17ea0cdc17b03f105a62a681c0826f45bc314929a825b1f8c351885502a9044e33386a30f1a1f8c42a87910cf2163c4d891c7127a20fc4c9881f0226188c310816909ce04da069c61921e5030699a910a816f4cd442740b3922a0552000c66b0c9a0002055c0f905120baa04cc309224100960128ce0810b2bd424b8b2280d7163c0e1402580ca01ac0128367213e026436b854d054a09e434580850bda525a04cc06504f21a2c00980858c2a15344618d2d095603bc1369014804b230c35d80250166141c0424025810a0264012869d09e202ac37586090c16034c5ea40ab80ca175c2ef8cc116e9026601280650cca19d433b931917ce2ebc63990730c160b9c2b440258d3a026401286750cee4c844668bae8133021436b804926aa01ac27889bf1a5e01b2042c6d700ca012459880990cea02146508bdf18960b9c7d2868b0bae04b467c907304920da4060408591860c742f186650d1a021441a409997b231144668d84810b201435d83df0fc61a743208d8b016650dc6b4406b80d612ac03e8eeb00d608b42f480990f12230c35d8ca9016617a434685071186021436b806500922cc47d08bda812b20e400a406b810a230c035807d025208cc032866518ba2e946138a73187e1a743f5406b812a01f4094823300d6230c05584f10d3a3682055c665246a1e34278946f0d45025603e81290466021446186651942362c1ef88e6810b0194345827900d650b403e8da9118619943468837010a3174698831d187d021603e88c31b520bfc84480b704661a7409480990dd501ae03e8eee8093193c342914f012a230c36b804900d602ac0cd8065034e02140498c531822210c8ff84f117fe308c6078a711d65069e0cd8095118601ac05586890cde319c5eb86eb0d3a2bca0cdc68500d62bea055c06b01561a1457d40ab812a034c024406b8092025403580ab01a712ac20140ab80d6012404a88c30d0a453c344866f0d76141c27880b316ea1a7426180ab01a6176ca2a839317a9034e278850b17d232ac69189b105fe1be487f88430b2616542d6813b02621e3c0cd40ab80d601242788065012a1b5c3278085012601f455b8d15195633ac09c834080d702ac069806b09de0122069c09511861aec20f80b30d3a1a146c786891726012433784ab285a36ec06982ff171e087c5ae40d38d0a2c4a055c68516ed0126342804916d5024e2a682a48093025436b864f009201f42a682a501264d94035830311dd024e18e80950dae01f42a6864f054a0f7c461866f0d76107c04987890165012618e80950dae) (q (ReplayFast.packedGroup 6 0x4c0198023007e007c01c8017087e017c01d8227236900ee01d86fb010100ee00786b10d5a0acc21f841f0f7e010c01d8e591cb60ee420584931cc9010e20f8e3b1c720ee4034403b8f7e018c20f800f043200ec7378e6d077240bc09384e3021a53ec709403b883e19b407e82bf04fa01e4381878105d60e5c01d4017883e003c73b8e4101fa00f400b4039803e00fc019841f0046004c0078439086a39dc720805f01fa005e03c86fb0dfa46f48d487092902395401c82dd1c82003c73b86b10d5a089c00b8105057638047c192ed036e38aa00bc09b11c63a3c00b8ead1c3e05bc7e18e2a803f00fc019841f0046004c00786af0d621a9435685ab008610e421a94751cee017c07e80790dfa1c043dd874f280a4c04755801f076e014449384d507ca118c2328e01020a02ec74c83d3142a0aca028ceab0d5e194c8ec912b02ce06cc6f38e01037e38ac2a0845103b23ab42ad81f7210d010e0198043088e16ac01180ed09564b749418050808716ac043403f9bda1944327866d147a00cc0098dd5001e1ac433686ad01da12ac6ed9409056602e41974033802619b42fa8ded1c82025c02c402b801e39bca408e4e804700ac2d58013007e010c20f80231baa390471d843f00be38e41dc80330df61efc034c40b0926390a019c00f1c5e03f4336807702ce00ca011c023008637b4015803f1bc210fc6ef83b900d2377420f85ab1bde124c20591e1001e37640ee815a8047010c20f803f001e1ac4352866d007a008c7378e8d01fa01e438187810762474401d4023808601cc21f80231d2901ce01e80630056010c20f800f00e63a2c73680fd00f21bec74e8493033d01ce1dc8073007a107c2d5800f01021bec3df840b092639e2040c41f069501ce1dc803d083e16ac32786a50cda03f403c86fb0f7e26ec205840d09261384a5384ab1be612f43668631172d013610b89ac808700fc0098009009a0024009800f00b237646ee8de1058601a42108ddf07d611c423f84631bca3734245804301f20a240ee918880b3002400786b10cda1ab421784291d2e39bc1f5847f08c60aec6fc82890eea059c128404d9baa10a471d403f802600fc33684390be900fe6f68097086a51d40768e41007a003c73b80fd083e01e438187810e021fbc3a78e950d5e1ac435286ad0b0612ac01f892709aa05dc28d81290366046a01fc12f007a003c73b8e950d621a941d8807280570134352802b0d5e162a01cc0811cc500ae0268013005612cc20f808700b100ae009800f0d621ab401582bb190200fa015c463009a004c336802b0072107c2f78059801e37b473b8e411d2a3ab475880fd007a0b0c0f5849502bd00e60268013001e19b425d85ed01e604146f68e771c823a547568e011d62018c01e82c303d60a24838402b88c60134009800f0cda122424d84a5001217b40158ded1cee390474a8ead007203e41448063058607ac8c4404d801e021c73b8ded002603f474a805900be1ac4352866d0762013404787030f021dec13d8040811f01e420f815c809b07740078e77058603f4751804d02be124c75840878cda17ba039c17901fa19b416181dd0732046c1098b31015606cc2c1850300e62b0c10084d30b3e32ea039ce8b1bee046c3bd81b304f6406202fc08f1bbe012c6ea40598cda15ec02c843f0bd901660098e411d2a3a8c011cded007a003c73b82c30d5e1ac435286ad03ba008c2458eab00b20f142388e01127e03a449340239bda003c73b80fd0852057a009c0230025014675294b0807f194435685fa8027004c039803f025e060c028403f807e19b4a16803f0bae194432785cd001e511c707862b1c0d0146009805100be04cc0ba8dce80bf05e4028c66d14060cc451d403f80a2107c0098233001e1abc35886a50cda1ab402f843928ea37b473b803f010e249c9ee86fb237a02bc91e811f0242387c7158171230e05ac50140afa35202bc0078e7702fa387ca238e5501fa076c1608063280a3aac2ae8eb0815f003c73b94471caa0b042d5824d042a110a043c08700a2017c009800f087251d40978ded1cee03f4057872103063ec40e940af821e01cc70f408780a2017c21c8ded02ee51d426a82330cda28d4501948313d5017e028805f088e004c33685ef010e0ccc0578151030502be328864f015d021e33685ef0ca2193c04380afa88e1752043c66d002617bc2d5824304f6003c35886a50d5a021c703832f06660e5c0b383b10efe051c70240878cda004c855800f0d621a940438337015e48541d840af8cda385c26a8177146e00dc51a40878026060c039d0ab001e1ac4352866d065e53ec1d8405f80a2107c009866d1bc2377c6f683b9215617bc2d5805f1ba201cc6e78d2709ba20646f5407382fa04ca02fd0ab0486003c35886ad09c6349c2068dcf0f8a04cc221900d228a059c0ff8989037e374a028c009290e014424d82472291004e0098e7b0047017c00786b10d5a090c123824507e611fc0ff40138ca2193c3368ddb00263a1c2fa85ef087216ac73e85d5001e39a407e86af0d621a9435694471d1207e42498177079d004e0078e690c563a22007c073001e002433680230be6004c6f681072212021c74d801f083210847514023804602ba05cc0b5285502be039800f0ca2193c33685cd24de02bc7f98dec815f041c043801f1fed) (ReplayFast.packedGroup 6 0x949a74017803a005c0128b8500624dbc056823300ca00943328b0f17222d6491a869b0041007600b8025170a009403684ab0169005e012868b15ee2e14587804105fe009459c801d0cee09ec1b3800f0dae2e4402a83712852006400b859706222c9411982710c2a0acc0a582b8804b178c031831d006e2cbc303806300fa01dc012861506ce0c7413d8c8d193619dc3468835106620f440287990f1e1ecc04d8cdb04460e9490f409b993619dc48b87890045018e03e80770cca1834050891700461a7404d85e300c5028604d80a10bc61a7c306866500c748ac03140a1963a026e30683e30bc618e203fc3650a9e026a03bc037046901c6171836c80ab488c41990ed016620f2025c9df004500f634d85571992210c31e932c8063185c2a58076800f1a1436d8005224600f40258031078e0f2488b80550a9a161ca5580af000d01563ec803d017e445c025868500fe00c46188165030610fca55847d02d1012e025803d087e1f62025c03d07e21e9401e80bf248a15c40b28816807b1b6c02582a7007a00143ec85d71186008c25586f106d21a746fa80590f622b245658add15be2b4c56b858f00aa3cca02cd25f16022ce457493291675012e378804b09361f6434286db248a0164365404ba2460a34004804b000a00f415687fd09de3d2a025c7d90d0a1b6c025843d0d961bc4922856700b30164055404ba2461f64461844521021c944a580090e0e05fc00d80a10176072c01e8d1f007a0014004804b0fb2175c36d85f1266e0da452087b100e22cc41f08a9c8177230c34280cb288a09a46a581ac814306cc32380cb035901c6179903f20923f7c27187fc8097090c01ec03d0fb2230c36d86f1248a460c2c382470096450c30a80a90be20a6c76285fe80971b6c0a9403d807a042c01e87cd000a0be201ec03d01861a14158804b2096230c2b880f68097001413c84b100e100f601e8587248900f636d800f067e1a1482585710ade012c06d86db26aa00f400484ab07ae15c48918005063602ec00d8165000d012e08280f0807b28fc05f833f0d0a107c825856f0156001406786db118606bc38381670ae2448c13d802301ce4f7c08288f501e20324097817d057a0ab401e8ec3009610847848ed11d8e122c07f811509c604aa025cec3057a019c0918ee91da63c4476d8ec91e0e086c08a83bb0096062424780e4807b1a74217842920fa41248148ffb254a00f4050810321fd032615e81670b06060c0b2810d055a032421784291f9e412481481b51bf503260648ebf1da63c1c26a81b5149d032603384211dce3c2475e8ed91da2086c1de848b01fe011c0ec818881871acc86840939186008a007c00f012502e6007830c8163003c15240af801e0442055c00f0a2902a600788bc8137003c8cc4097801e355a047c00f1319021e007839e8103003ca29407f801e486a03cc00f11f101de00788ca80e7003c1d1406f801e1ae2034c56b09364c5a031c02524463164346405f8a8e008a02cc00f0eda204c1e69141069a269a00ac9cd0029014600793668047008c0028b3515e62c2c0118b7d01622e0c026c60700731a6c335803880871784004403f8a1e0022014c36f0541008e5be800f004600fc0218bf106ce18549988b810052178c6548fa70d1a2e0c41a88330f3243b43c78b3516162454111805080872e045be85e3001e2e045be80291952181c011868d107a1ecc02183670c2a3e9c5c181ab009a4924028cb2127b62dfa026c03f1669010e020803f81862e02011cb0b0046032457980010c0e2df201dc3e10011008e0118b348073044c096402f801e0532011c005170201f45be40218f1a4dda00fc59d005e09dc1848099033247ea00ec01d004a3e6400f802500de01f400e85c6803f01f457b401d80fa007400f8207170a0dc433b80190d163fcc2558129046648d47ae401f80fa295a00ec37100fa19dc332868d071e214441a883d106e1ecc1cd85510d3618a44f8815916b244c45be40198f061e1487687ad11e61b0200bc5df002e20bc63188a10f2618ac8bc4017892e1e5c3d0862b10b63622009c6a72812517a007c00f002e1abc35880a90025005e00780190302004e00b8013001e1abc35886a50cda1ab4222843b24de50b47518e1f295e249a00bc013001e111400781630026003c328864f0cda05fc00b4013801e445c33694871fe6004c007894b00121abc35886a50cda1ab474d89270842007475183dd0e0e15aa00ec4fb1a4d006600786510c9e19b40098445002f10ec743801d001e004c2228e87088239ec82680391c65004e33682e0801f004c00b8023001e007c010400f802e008c009800f003238bc73680398b42008633694a48033005c00c80230026017c20f866d01fa01e437d91a9004250b42d58cd7095600e45c78b6b16ba0f8c71c94811c9900e633680ad065e0142010c0190026008c00b85d7088e008432886a50cda1ab43158e431d3a168403f84ab0bfa17ec88d82d91a6900ce2ec811c805713548dd4023802e006421a85d70ca2193c2e581bc8033006400b401f9baa16846ef40178066005c25480ec802f00fc01980230026007c01c8017087e017c01d841f06961bec3df91a90086107c007802b1cde391473683b9009900ae20f9481005639341dc840b0926395a028c00f000638cca408e688077)))) (q (q (ReplayFast.packedGroup 6 0x184c335869f0d461e3442191ff0fc61eb41b592df21d224f4038884f008e097c779945f00a9014603b866b006202cc34f86a30f1a210c8ff806d06d6058c96f90e9127a442c5a692431f6d012634f884323fe0124a20400b82fa002a024c25f186d00de08a81fb00c900ce00f86d7005d00c630394a4802f005c0e640238046160c66b402b812244da011c0f10056185436b809300461a24839859711da0ff40ac87ab0101008e03b8023028e024c09483010d3e028433f84c7116e5292015c041005603c401180310036024c19c86890ace41cc2cb83691172097c05c860280571b64011833915ea024c018868920e623b41b481130aa203e40cf84c70a4e1acc35a818b031e01f402981d08047008c059812900560cd4956806f00ee01b401b869d0126419a015c06f05e600cc094832f1cd6399c351878d00ee00ac036403385be0cd4090402380461a7402893db025252940a3858f00ee19ac3f080330091015e26b94a480a302fc07d866b0046032c30a94a50d3a0f8c03d93d728b2051a024c8090dea169448286328047024c30a80b300460e040a8403d9a76088406b403580d212ca00fc04919aa4d8c01e82710c2a21d4a52835f010a3984699823300ae007c1678a8f006a1fd49ed817700a2051a042c04919aa32fc13880eb0cbe21da024ccd526c63a0c7e94037a29e1a8c3c6802b812224f2008c0110a9e04a2008c06302de012403b914f00221acc01b819103161a7405991bb005604bc10188908093153c0564011812e15340b7854f0022040c2a9810c80231824354855100921b3c1b4914f0a9a05bc34e86b3006e1adc00880850aa6343c59182a115e902160b7869d0d6600dc35b811302360a8459940118d3a1a8c3c6884323fe02642a98d0f010a0044074827d221502660898b3301560b9c19040978a9a033c0b74053882a3a6201bc037012e335a01bd053006e182c036803d0242018c334881f00a603ba044c2e70f661de404e407b87c60982037ccd7007a010404c807b00de153435d86a70112026c2c5407b80f600f402080bb82c200c203dc0bb294a00dc11c80990c26183c037869d026601ea05ec619028d02767ba90e28133025c069406f8a9a0d840ba802301b20264037939706b217dc0bf817104e600d40a1819280df0d840ba80990a9a0364330830b02fe0274037409ba142061202ac80f028d00de01e809a804705d4029816f006e027406a80df01c2038c5118023012e15f201bc36102de014c01b80970132036402a817100df105401a405586c205bc06c8099007a05fc0be81d1082a02f49b18a38806f05bc029803702f636fc0bf403782de03641b08099082a28e4547803506b200dc2bf88d480a70d8402a817502de026403780d9020a027420a8052820b05bc0ba8361004605fc36393d481b305cc0bc817e80ab00f4093869d007a01540a394a50b1e50b40a240d3807a010202ac03d02c20102029c119006a1b1c01b40518d3a05aa01ec03d04f60d840d9861527b609c48ab942d01b217bc7e98381065e000c83b8f77058e086c1ed8f0120160e1c66a403d807a014488a819d0342335402a861514464d7c029408784e20d5a01ec03d02de05d41b08271110202c41ab809d02f608dc370403da22a03c466a8087025203bc0c594a50cce0da401e408f84e2054c30a8a9305be014e0298574810f09c430a854f011e21a4370808719a9008e0ba816f004500c60698031028e529400d807702561d8a069d4a5025250b40a3858f003602b4069809300c6130c65d40d38cce051c077869b01a5040609180e50752213a00dc01b000a024604880fe8037349409793a30a9a00141b281cf03e2014408284ab02023a6400d81651062060c0a54105a746041436f854d214212dc241809680f7199c03d40db962217645874019927a0dc400c40cf823a033c2a980da833f159c1fe80b981720a420cdc41f24f900262148008833310bc0044197884e00220cac42d0011062627a8008830b14742c040238a7e008a0bfc541004505f622c802282f71174011417988be008a0bbc1a9004505d60d2802282e7133c011417189a2008a0b7c549004505b62a2802282a70d840a9416b8cce200a0b4c6072681058e34f931282c31a245e640b58bca0022014c0290169057e58384ed161905761b88b0882b319741e8401d916600720a2c1451b45054e18582ec802f005c55f4151802e06120a6c0170da5024600b80908297005c5014149802e07f20a3c0171725051600b942a8267005c257412b802e4bca094c0171b75049e00b8bf28247005c67d4121802e413a08fc0171e69047600b92f08237005c6764115802e369a089c01718ad044600b8c98821b005c6bb410b802e3412081c0171af503fe00b8a5a81f7005c60c40f9802e301a07bc017191103ce00b8ca481e3005c5c440ef802e2e5a076c01717c503a600b8bee81cf005c5fa40e5802e34a206ec0171b01036e00b8db0819f005c6e140cd802e367a065c01719b1032600b8bba817f005c67240bb802e31aa05ac017153102ce00b8b28815f005c56340ad802e2d72055c01717d9028600b8b768137005c570407d802e29d203bc01715f501b600b8b1280cb005c55c4063802e2daa02ac35123cd00de9ba8022804b48d489781448043165ca048876803b220c0044017802e) (ReplayFast.packedGroup 6 0x53a006c6190d36004c658807b180a4f6c07a8bb31942182c7e48a8706c200343c693150111004e04380ad0102175c05a80bb002601b2043c6191621020657286070d36020407a85ce81031aec02b406d8c322c442cb8114804302b403e80211bf9015e7ec861506be09c466a80571a75017e273805280bb398466a873304e2040c32f938e8007017c001405b8302000a027c0b90005010e0578002807f05bc058403d8c5a1f8a01cc7f50e2609c485581ef144900d602d800280571aa4881401fa8ce2b92004c15d00a5000e004801f019237d400184ab17ae175c08c869b21e600e4015800302321a6c30c80351cce3a7c305822e803f00ac00f4039800601da01acadf05ce01ba00fc003023237d402c87170036181c00082ab15e9000e01c80351f62007c08c80d5000650449319229024a270c0638fbd01e235fa001c03f007200d400f8009007a3b040b3800300ce05940eb80ef023203540788ef7215a422c30e815b01fa481c0cd403f807200d47d8835f010d00e601a8fb1003e035407580d31be24a7404880a522a900d6062801f8012111408c80c90e2e181c00d80050072007a004c02b006a00fc00485f1019100fe01f85f1017900d601585f1019200d2015c0ad017e01f403680b301da00aa01ec03d2812010c02780ad00da079c06b404f9fb20962021c0ef01ee341a01ed40904fe02b403686a70d5608ac01e403f81ee03fa015c0ad017e01f403680b3001312cc00480d5222e43ec01588890e0e01740cb90b521664234084851f09ba12ec089849901860842015c009222e42bc0ca808b0e4a013c7e0802b28c500260048035a87612cc040847108fe00ac01f8b75008617c48608f77217627947804009815a01b435486a7006a02b403680811cbe0354782820f01021aac3538037096611fc15d810700123bfc0888eec820f423c08890b881ff041c3b2870701fd044608985590221046606a80368103020477d8199215d020602e80091df101260248ed5010100ae14c802a808319a43358040818b061c149401f82822bc2002c005003d005e0028016802300140624007800e004202cc00500b102de05b801081830304008402d805a004208ac13f0021044e00287fc82230014928410d854e0042051c0050145042e9fb8010820b00141414045800a0112081c00526bd0406490801081ff001442340fb800a192207cc00511f503de00287ec81e7190c00840f1800a2cfa077c005248103b60028f84811b00140464027800a009a075c005197d03a60028c6e81cf001446940e5800a3182071c0050e5903860028a2681bf001492f40dd800a2a7a06cd40b00210356891801081a700149b140cf800a32e2066d3590021032e3ec801081931a6400840bfa226004205ed125002102ee349801081731a4400840b38db60042057c68f002102b634380108157001458040a1800a2ce204fc00511a102760028b30813700145974099800a307a04bc0051a05024e0028a48812300141c64085800a3472040c005185101fe0028d2080fb17ac008407b800a321203bc00505e501c60028b3680df001459d406d8d2a0042034c005173901960028ace80c7001458b405f800a38a202dc0050659015e00288a880ab04dc7d140198cfa0062014c029149d014e0028b3280a32b941b8804d800a2ba2024c00526e64da2020c02914dd00fe09a803f16c900de5b68b79006e13b45c5403780222e440208b5f16da0f8c0249359172a013434e816d1eaa20343c686450db62bf4188803701623e7a026c01100822d7c5c8804926b22e546a38b6c80932db414c8b7880832db45bc84ab053100de52e8b6d0c1a0f8c09e40338c12181c64a402980522d940028207166100c6008800506be1b5434282710c2a4d5460e402b83122d92014c011000e2db45778b67000a2cc40268b06800b0014008402386c21854138835b05a20d5a00fcb31166613b459b401b82be2c2200bca571672081c5c2401180ee018c050801109da03c2008c01b0022005c01180bb095602fc14c811a803703bc34d8011003600c487f806c802f005c34f8031060200aa00bc011002e008c36c807e802f01bc00b80110036335a00bc12300620522008d053008200cc03b80110062007c30a8123002e02bc08f8028802f01dc0188033003e048c0318017027219ac41487e50d461e3480493b50c96015c065401780ee19ac0188033003e048c351878d00c604e441487e5208e005ca5284ab0075005e3c6801f0022005c2768036806700cc00880fe806701dc0318031027204f498291bb07aa012493f87ad294a06ec019805b016500ce06480330299012601186130d3a024c0be805f090e027c39d820703162c8c44080408067008c0198040802301bc03b803100a200440668b31000203ca008c03100ee02cc028801100da0ea4024866b0002040407340498cd603dc072867d00a6042c33e8049017a33fa029c69f0cd600347728cff0f421f6c30c8497028e097c2cb8603294a11241f18468802301441d480b30d3e01dc3358031002203dc072867d001a33fc3d08619092e3c7c0a3401180a20ea405980770022014c02a8625022101561b380110319014e1b38031071200040c680dc80a3008c059807700a22cc4079836b071203b44db94a480a3414c0598051098601dc018806d0046)) (q (ReplayFast.packedGroup 6 0x2e1b4802301cd000601b8df506e20bfc34d81670bae213c00086070016004400b88a122ba18a43b040178c0e0dc410b80170c5226d41cd875b0f5a1d4c3c2823f008e24f200bc1df06e219f4360931110aa215c0d194810f0a1e4c2b1875f127a01d441f401186e218642de903700ce085c42a88570f0a1e4c403893d107e011c087823f012a1d440418f228017181c1b882ff141e206c45686550c52215442b8067042e076c3c28807127a011c087823f012a1d448de91a902ae020ca3f40098022002401b800b00aa0044004803700160dc434d80030bae2bbc57b91f3002d002e026809d001200dc34d801105fe002c01090088017002401b869b0022002c13d809d0006013c2eb8027003602841f1913903722084406878d062a04ec31788a502d2187c7bc40098022000c0278019009a00240498027003e013443280630202026c04f85d70016028489c8821011d009e02686a10c12006c005400980320024010c6070141002602681b30012007e320802d014100660038011000600640108af5003e009c0048641005a2e12013c6071709007e0038af501e6082c00f40218032008407980250032008407980290022000c17f82070b4601f4082898314ad00860108029004e13b45aa40278c12081c52180090c8200b452b4025840e290a010c0190022000c01080190022000c5768df3003d00866fa804f0bae182400f8aef003a1edc40081b915ed007e96f804f003b1a7401f4019800e37d403b80190dca2b6a00cc0b705ce090c71840118032004200dc09300f2026a00cc69b0c8200dc572802d161d004e0098b10802300445724017a27a2be4009c07d0075004600185d716562c3a005c66b00ca093c91a4009805219ac351847b0f1a48d400f4003802e00443358089001208cc34d80030d4621943c6923515fd000e00e80030022022400482330c0e182468580190f06004c02a90ed012e02149d6800a8033181c00c801d00360044019807b0c4a31d200ec0e70111006e04480e70012090c00482330022009400980890d36000c335878d0d461e0c87680cb0122006c36086270c5242640689460803719f405140138f0643b404490370026166436040138f0643b404490370d360044335878d0d461e143d680610c520e6c03f40038022022400482330196042c056866f0032000c2a6816d003a006c012878321da45c481b8012803b000c00c810b0cb600e40044003803202cc0088089001208cc0658003003a0d7c054401d821619bc00d80208007042c0598073015a01e41b3824703aa52b4001801c804302cc012878321da4e848b8401b8d36006c012878d00c2038a00dc10b015a038430c80cf016601e4071824101d1006612180088023004400c8af5021602b4004823301122bdc8f98af8803302240658017009200646fa804d003618b4315934319fd006e6fa869b2216181c31393111809006606580491bea022434d8af70c0e24e487990ed001a161440d40178012090c06580568013022434d8009002e006433380b50bb2181c00d802115ca19f461c4021802e006400480890cce02d42ec860700361a6c22d800110aa003444e86c0803702ac037867d019a01c40109174803300640508089002e002434d8df501b62e3481b8681007a215200cc0a10112005c004869b0b5637d44278df501121a6c5878af716ce2b7400c812d027237cc0138a56802f0224020801700120044044809d0d3602d42ec860701ce02ac03782ff021a03348048071012624e487f9165025e00ac449804a802f0024044837101b602b4085801a8023014404440098012004408580ad01122bbc572804d15f2245442a880515ee3d54388803b09562bb2004c011021602b4044866b002e002401780410b1e181c34d87e306f501060508371161d00be588837100dd005e00b80350022042c05680b3019601040178079012201b40298fcd2256016c25587a50039014e09c84d5022d010600880170a9619ac085866f0166022486a8cd0802f004408580ad011237cc00b80d900b21ec42f340179be6032c335866f015a022434d80290f6e1a8c3f18cff22c621540068619279a055406e4011802e014c17f866b0082022433e801101961a6c03480010cb2210c3c991ff0c2a021c8ba832700be017438e85c904be5104031408786d2008c0784069808200440138df280a701040088053004e314a029c0531bea2bd40208089002e19f406591750aa2017404881b080a7010400880cb06d2008c02440418112005c03b80410d36014c1b8808680a7037c03480452085010686a866b002e022432c800122c6037c91a401781121a6c00b807701ea410c07d86070b9e2b9200bc089001a029c008869b004e00cc8794011802202245868a5516ca2bd409c869b21fe181c00b401180520044044804100a6291400080818c0e1c5a029c0930083081c27680528023004402282df0196022434d8af708b621545648e610092161440d800d0d89004602080890d364dc4040808b002203e2040c0cb01121a6c04c8c530102442a045c0890196010434d808d00920394303910b009902260658036810f37d46b2804c81032fec621406d81b200a2010c55900a5005610b80148027157c5ba400d801a186458880ab0d76004c07a8077048602440788acb05ce40f2009c0ad0042) (q (ReplayFast.packedGroup 4 0x8cc0018001000a2b24005803715ee001c57a8aef009a00341f18aed01e60092006c00715ea2bbc2d1807d15f208940188ae6801700045778af70006003403e800a801b2be402886190cf2181c6fa8cfe80170a645784005800201346fa860b008a001401b881f15c900165778007038a2bd2000c001000e02046fa8001000a002c003800d000e002437282390e2d00368868008801700241198003009e002c0148b0706ce003401886151b7a2c72006c01d0051002e00482330006013c006800b00620042005c00b00060024119800d000e013c007801306ce01e45828b1b0c2a36f2009c843148e295c52a85a300fa29640358a50801f0024119803080170024119800d001e08ec1f18313061e04c40188003009e002c008c69d0d3e00fc523400b800e000c2eb83e30012013c02187e301820e4c619879105c618ec2c8800b1b6a0054430832480172c340058b10801f001c38b400d800e04e48dd820700622c8a002c001000e0012005c07d0b4500066fa80090002037c01b80ab0cfa0bfc04e869b001208cc05086072012002c67f8003006e024c027861900de01e403e800f0965002e0058092800300d40048003000200445878b07006e1a6c6fa85d70c0e003467f863b0cf2004c6194011806e1a6c6fa85d70732003458786071049) (ReplayFast.packedGroup 0 0x12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33190 : (runProg 6 (evenMask 217) (s33190,get4 s33190 0) p33190).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6629 := (m.poolC false [34, 36] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  intro h16 h20 h28 h30 h44 h46 h56 h64 h80 h84 h90 h91 h104 h106 h107 h114 h117 h119 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33190 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,Z7275,(R u1 Z4 1)⟩,⟨(R u16 Z771 16),(R (R Z4763 u20 20) u84 84),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1776,(R (R Z5319 u90 90) u91 91),Z1776,Z1776⟩,⟨(R (R u117 Z2770 117) u125 125),Z6094,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z185,Z4030,Z7665,Z185⟩,⟨Z1080,(R (R Z4957 u91 91) u107 107),Z1080,Z1080⟩,⟨(R u104 Z1965 104),(R (R Z5434 u91 91) u107 107),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z3033 57),(R Z6546 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4186 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5089 u20 20) u84 84) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2253 44),Z5600,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3355,(R Z6846 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z586,(R Z4473 u106 106),Z586,Z586⟩,⟨Z1583,(R (R Z5170 u20 20) u84 84),Z1583,Z1583⟩,⟨(R Z2453 u107 107),Z5752,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3550,Z7009,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3827,Z7347,(R u65 Z24 65)⟩,⟨(R u65 Z840 65),(R Z4812 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u44 Z1820 44),(R (R Z5342 u90 90) u106 106),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2842,Z6238,Z2842,Z2842⟩⟩,⟨⟨Z265,(R Z4084 u106 106),(R Z7717 u119 119),Z265⟩,⟨Z1112,Z4990,Z1112,Z1112⟩,⟨(R u71 Z2018 71),(R (R (R Z5467 u91 91) u106 106) u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z3181 62),Z6641,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4228,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1360,(R (R Z5107 u20 20) u84 84),Z1360,Z1360⟩,⟨Z2310,(R Z5638 u114 114),Z2310,Z2310⟩,⟨Z3413,Z6887,Z3413,Z3413⟩⟩,⟨⟨Z631,(R Z4559 u106 106),Z631,Z631⟩,⟨Z1637,(R Z5200 u90 90),Z1637,Z1637⟩,⟨Z2576,(R (R Z5790 u107 107) u114 114),Z2576,Z2576⟩,⟨Z3596,Z7055,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,Z7516,(R u1 Z40 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4904 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z1857 104),(R Z5368 u90 90),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z2942 57),Z6394,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7757 u28 28),(R u7 Z302 7)⟩,⟨(R u7 Z1135 7),(R Z5042 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z5513,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3233 u64 64),Z6742,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z467,(R (R Z4291 u90 90) u114 114),Z467,Z467⟩,⟨(R Z1469 u30 30),(R (R Z5127 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2346 u125 125),(R Z5667 u106 106),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3454,Z6914,Z3454,Z3454⟩⟩,⟨⟨Z684,(R Z4619 u107 107),Z684,Z684⟩,⟨Z1680,(R Z5241 u114 114),Z1680,Z1680⟩,⟨Z2643,(R Z5842 u114 114),Z2643,Z2643⟩,⟨Z3644,(R Z7130 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,Z3976,(R Z7594 u28 28),Z88⟩,⟨Z1024,Z4929,Z1024,Z1024⟩,⟨Z1919,(R (R Z5397 u90 90) u114 114),Z1919,Z1919⟩,⟨(R u121 Z2963 121),Z6471,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4154 u20 20) u84 84) u107 107),Z7821,(R u71 Z325 71)⟩,⟨Z1184,(R (R Z5071 u20 20) u84 84),Z1184,Z1184⟩,⟨(R u44 Z2197 44),(R Z5544 u106 106),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3315 u120 120),Z6810,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z4379,(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R u126 Z1536 126),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2415,(R Z5693 u114 114),Z2415,Z2415⟩,⟨Z3505,Z6965,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z716 7),Z4732,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1726,(R Z5272 u106 106),Z1726,Z1726⟩,⟨(R u56 Z2672 56),Z6002,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3682,Z7208,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3780,Z7308,(R u1 Z9 1)⟩,⟨(R u16 Z775 16),(R Z4775 u107 107),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1787,(R (R Z5326 u90 90) u91 91),Z1787,Z1787⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6130 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4052 u20 20) u84 84),(R Z7677 u119 119),(R Z191 u84 84)⟩,⟨Z1088,(R Z4961 u91 91),Z1088,Z1088⟩,⟨Z1977,(R Z5441 u91 91),Z1977,Z1977⟩,⟨(R u121 Z3055 121),(R (R Z6566 u28 28) u119 119),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4192 u90 90),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u121 Z1279 121),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2257 44),(R Z5609 u106 106),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3373,Z6857,Z3373,Z3373⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4516 u106 106),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1595,(R (R Z5176 u20 20) u84 84),Z1595,Z1595⟩,⟨(R u104 Z2488 104),(R (R Z5760 u106 106) u107 107),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3568,(R Z7021 u119 119),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,Z7370,(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R Z4839 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u44 Z1827 44),(R Z5351 u90 90),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u56 Z2882 56),Z6271,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z270,Z4092,(R Z7735 u28 28),Z270⟩,⟨Z1116,Z4994,Z1116,Z1116⟩,⟨(R u104 Z2061 104),(R (R Z5473 u91 91) u107 107),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u126 Z3202 126),Z6665,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4251,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),(R (R Z5113 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2319 u46 46),Z5652,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3424,(R Z6891 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z644,(R (R Z4567 u106 106) u114 114),Z644,Z644⟩,⟨Z1650,(R Z5208 u91 91),Z1650,Z1650⟩,⟨Z2586,(R Z5801 u107 107),Z2586,Z2586⟩,⟨Z3613,Z7060,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,Z7539,(R u1 Z44 1)⟩,⟨Z917,(R (R Z4908 u20 20) u84 84),Z917,Z917⟩,⟨Z1871,(R (R Z5375 u90 90) u106 106),Z1871,Z1871⟩,⟨(R u57 Z2946 57),(R Z6410 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z307 7),(R (R Z4135 u20 20) u84 84),Z7770,(R u7 Z307 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2097 57),Z5521,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3256,Z6757,Z3256,Z3256⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R (R Z4331 u91 91) u106 106),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1475,(R (R Z5131 u20 20) u84 84),Z1475,Z1475⟩,⟨(R u126 Z2384 126),(R Z5673 u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3469,Z6920,Z3469,Z3469⟩⟩,⟨⟨Z696,(R Z4627 u114 114),Z696,Z696⟩,⟨(R u65 Z1695 65),(R Z5248 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2659,(R Z5915 u28 28),Z2659,Z2659⟩,⟨Z3651,(R (R Z7136 u28 28) u119 119),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3988 u90 90),Z7605,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1047 u53 53),(R (R Z4937 u90 90) u91 91),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z5407 u90 90) u114 114),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6494 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4162 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u56 Z1202 56),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2207,(R Z5552 u107 107),Z2207,Z2207⟩,⟨Z3321,Z6822,Z3321,Z3321⟩⟩,⟨⟨(R u16 Z547 16),Z4391,(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1553,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1553,Z1553⟩,⟨Z2429,(R Z5709 u106 106),Z2429,Z2429⟩,⟨Z3521,Z6979,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4751 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1736,(R (R Z5279 u107 107) u114 114),Z1736,Z1736⟩,⟨(R u56 Z2683 56),Z6017,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3718,Z7232,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3786,Z7320,(R u1 Z15 1)⟩,⟨(R u16 Z782 16),(R Z4797 u90 90),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1791,(R Z5332 u90 90),Z1791,Z1791⟩,⟨(R u62 Z2792 62),Z6178,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4060 u90 90),(R Z7691 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1101 u30 30),(R Z4970 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1995 7),(R (R Z5445 u91 91) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3115,Z6578,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z392 1),Z4211,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5097 u20 20) u84 84) u91 91),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u44 Z2261 44),(R Z5616 u106 106),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3382,Z6863,Z3382,Z3382⟩⟩,⟨⟨Z615,Z4528,Z615,Z615⟩,⟨Z1603,(R (R (R Z5182 u20 20) u84 84) u114 114),Z1603,Z1603⟩,⟨(R u57 Z2515 57),(R (R Z5768 u106 106) u114 114),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3574,Z7034,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,Z7380,(R u65 Z32 65)⟩,⟨Z859,(R (R Z4859 u106 106) u107 107),Z859,Z859⟩,⟨Z1834,(R Z5355 u90 90),Z1834,Z1834⟩,⟨(R (R u56 Z2900 56) u64 64),Z6359,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z289,(R Z4100 u114 114),(R Z7742 u28 28),Z289⟩,⟨Z1123,Z5010,Z1123,Z1123⟩,⟨(R u104 Z2074 104),(R (R Z5494 u91 91) u114 114),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u126 Z3206 126),(R Z6710 u119 119),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z450,(R Z4271 u90 90),Z450,Z450⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R (R Z5117 u20 20) u84 84) u106 106),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2330,Z5656,Z2330,Z2330⟩,⟨Z3430,Z6895,Z3430,Z3430⟩⟩,⟨⟨Z651,(R Z4588 u106 106),Z651,Z651⟩,⟨(R Z1656 u80 80),(R Z5214 u91 91),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2620,(R Z5816 u107 107),Z2620,Z2620⟩,⟨Z3617,Z7089,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R Z7568 u28 28),(R u65 Z64 65)⟩,⟨(R Z942 u20 20),(R (R (R Z4912 u20 20) u84 84) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1895 u53 53),(R (R Z5381 u90 90) u106 106),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u121 Z2951 121),Z6425,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4140 u20 20) u84 84),Z7797,(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R (R Z5061 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),(R Z5526 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3261 u119 119) u125 125),Z6771,(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨Z493,(R Z4339 u91 91),Z493,Z493⟩,⟨Z1487,(R (R Z5137 u20 20) u84 84),Z1487,Z1487⟩,⟨Z2401,(R Z5679 u107 107),Z2401,Z2401⟩,⟨Z3488,Z6924,Z3488,Z3488⟩⟩,⟨⟨(R Z702 u80 80),Z4648,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u65 Z1703 65),Z5253,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2663,Z5962,Z2663,Z2663⟩,⟨Z3668,Z7146,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4002,(R Z7622 u119 119),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1058 117),(R (R Z4943 u90 90) u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 Z1951 104),(R (R Z5421 u91 91) u106 106),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z3019 57),Z6509,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4167 u20 20) u84 84) u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1229 u84 84),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u44 Z2245 44),Z5559,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3326,Z6832,Z3326,Z3326⟩⟩,⟨⟨(R u44 Z555 44),Z4427,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1560,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1560,Z1560⟩,⟨Z2437,(R Z5715 u106 106),Z2437,Z2437⟩,⟨Z3528,Z6989,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4755 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5298 u114 114),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6029,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3733,(R Z7247 u119 119),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,Z7332,(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R (R Z4803 u91 91) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1815 u107 107),(R Z5338 u90 90),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 Z2830 56),Z6206,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4071,Z7703,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1106,Z4977,Z1106,Z1106⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5462 u91 91),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R Z3123 u108 108),Z6606,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4219 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1353,(R (R Z5103 u20 20) u84 84),Z1353,Z1353⟩,⟨(R u44 Z2267 44),(R Z5626 u114 114),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3388,Z6871,Z3388,Z3388⟩⟩,⟨⟨Z625,Z4551,Z625,Z625⟩,⟨(R u16 Z1614 16),(R (R Z5193 u90 90) u91 91),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u121 Z2548 121),(R (R Z5777 u106 106) u114 114),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,(R Z7043 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,Z7506,(R u1 Z36 1)⟩,⟨Z882,(R Z4869 u107 107),Z882,Z882⟩,⟨(R u104 Z1850 104),(R Z5361 u90 90),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u57 Z2938 57),Z6370,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z294,(R (R Z4122 u20 20) u84 84),(R Z7751 u28 28),Z294⟩,⟨Z1127,(R Z5027 u107 107),Z1127,Z1127⟩,⟨(R (R u104 Z2080 104) u120 120),(R Z5508 u91 91),(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z6738 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z459,(R (R Z4280 u90 90) u107 107),Z459,Z459⟩,⟨Z1447,(R (R (R Z5121 u20 20) u84 84) u114 114),Z1447,Z1447⟩,⟨Z2339,(R (R Z5663 u106 106) u107 107),Z2339,Z2339⟩,⟨Z3446,Z6901,Z3446,Z3446⟩⟩,⟨⟨Z657,(R Z4595 u107 107),Z657,Z657⟩,⟨(R u1 Z1663 1),Z5227,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,(R Z5826 u114 114),Z2632,Z2632⟩,⟨Z3632,(R Z7118 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R Z7588 u28 28),(R u65 Z68 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z4916 u20 20) u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u117 Z1905 117),(R (R Z5389 u90 90) u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2956 121),Z6462,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4147 u20 20) u84 84),Z7806,(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R (R Z5065 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2191 44),Z5540,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u126 Z3294 126),Z6798,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z518,(R (R Z4347 u91 91) u114 114),Z518,Z518⟩,⟨(R Z1498 u125 125),(R (R (R Z5142 u20 20) u84 84) u114 114),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2407,Z5686,Z2407,Z2407⟩,⟨Z3498,Z6930,Z3498,Z3498⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4672,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1717,(R (R Z5268 u106 106) u107 107),Z1717,Z1717⟩,⟨(R u56 Z2667 56),Z5986,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3674,(R Z7172 u119 119),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4016 u107 107),Z7654,(R Z164 u20 20)⟩,⟨Z1070,(R Z4953 u91 91),Z1070,Z1070⟩,⟨Z1957,(R Z5429 u91 91),Z1957,Z1957⟩,⟨(R u57 Z3029 57),(R Z6530 u119 119),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4172 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5083 u20 20) u84 84) u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u44 Z2249 44),Z5580,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3341,(R Z6840 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u44 (R u16 Z564 16) 44),Z4439,(R u44 (R u16 Z564 16) 44),(R u44 (R u16 Z564 16) 44)⟩,⟨Z1577,(R (R (R Z5164 u20 20) u84 84) u107 107),Z1577,Z1577⟩,⟨(R Z2449 u107 107),(R Z5732 u114 114),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3534,Z7001,Z3534,Z3534⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z4759 u20 20) u84 84) u107 107),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1766,(R (R Z5314 u90 90) u91 91),Z1766,Z1766⟩,⟨(R u117 Z2764 117),Z6074,(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3741,Z7259,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3775,Z7280,(R u1 Z5 1)⟩,⟨(R u16 Z772 16),(R (R Z4766 u20 20) u84 84),(R u16 Z772 16),(R u16 Z772 16)⟩,⟨Z1777,(R (R Z5320 u90 90) u91 91),Z1777,Z1777⟩,⟨(R (R (R u117 Z2771 117) u119 119) u125 125),Z6103,(R (R (R u117 Z2771 117) u119 119) u125 125),(R (R (R u117 Z2771 117) u119 119) u125 125)⟩⟩,⟨⟨(R Z188 u84 84),Z4042,Z7667,(R Z188 u84 84)⟩,⟨Z1082,(R Z4958 u91 91),Z1082,Z1082⟩,⟨(R u104 Z1966 104),(R Z5435 u91 91),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z3034 57),(R Z6547 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4187 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5090 u20 20) u84 84) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2254 44),(R Z5602 u114 114),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3357,Z6849,Z3357,Z3357⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4478 u107 107),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1588,(R (R Z5171 u20 20) u84 84),Z1588,Z1588⟩,⟨Z2454,(R (R Z5754 u106 106) u107 107),Z2454,Z2454⟩,⟨Z3563,Z7010,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3828,(R Z7356 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z4813,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1821,(R (R Z5343 u90 90) u107 107),Z1821,Z1821⟩,⟨Z2843,Z6247,Z2843,Z2843⟩⟩,⟨⟨Z267,(R Z4087 u107 107),(R Z7722 u119 119),Z267⟩,⟨Z1113,Z4991,Z1113,Z1113⟩,⟨(R u71 Z2021 71),(R (R Z5468 u91 91) u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6646,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4231 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1361,(R (R Z5108 u20 20) u84 84),Z1361,Z1361⟩,⟨Z2313,(R Z5641 u114 114),Z2313,Z2313⟩,⟨Z3415,Z6888,Z3415,Z3415⟩⟩,⟨⟨Z632,(R Z4560 u106 106),Z632,Z632⟩,⟨Z1639,(R Z5201 u90 90),Z1639,Z1639⟩,⟨Z2581,(R Z5794 u107 107),Z2581,Z2581⟩,⟨Z3608,Z7056,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,Z7520,(R u1 Z41 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z4905 u20 20) u84 84) u90 90),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1860,(R Z5372 u90 90),Z1860,Z1860⟩,⟨(R u57 Z2943 57),(R Z6398 u119 119),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4130 u20 20) u84 84) u91 91),(R (R Z7758 u28 28) u119 119),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),(R Z5045 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),(R Z5515 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3234 u64 64),Z6748,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z477,(R Z4311 u90 90),Z477,Z477⟩,⟨(R Z1470 u30 30),(R (R (R Z5128 u20 20) u84 84) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2347 u125 125),(R Z5670 u106 106),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3455,(R Z6916 u119 119),Z3455,Z3455⟩⟩,⟨⟨Z686,(R Z4620 u107 107),Z686,Z686⟩,⟨(R u65 Z1689 65),Z5242,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2647,Z5852,Z2647,Z2647⟩,⟨Z3645,(R Z7131 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3978 u20 20) u84 84),(R Z7595 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1028,(R Z4931 u114 114),Z1028,Z1028⟩,⟨Z1924,(R Z5401 u90 90),Z1924,Z1924⟩,⟨(R (R u121 Z2964 121) u125 125),Z6486,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4158 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u56 Z1191 56),(R (R Z5072 u20 20) u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u44 Z2198 44),(R (R Z5545 u106 106) u114 114),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3317,Z6811,Z3317,Z3317⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4383 u106 106),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R u126 Z1541 126),(R (R (R Z5149 u20 20) u84 84) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2418,(R Z5696 u114 114),Z2418,Z2418⟩,⟨Z3506,Z6968,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4733 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,(R Z5275 u106 106),Z1729,Z1729⟩,⟨(R u56 Z2677 56),Z6005,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3683,Z7209,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3782,Z7309,(R u1 Z12 1)⟩,⟨(R u16 Z779 16),Z4779,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1788,(R Z5327 u90 90),Z1788,Z1788⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6145,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R Z192 u84 84),Z4055,(R Z7688 u28 28),(R Z192 u84 84)⟩,⟨Z1092,(R Z4965 u91 91),Z1092,Z1092⟩,⟨(R u7 Z1990 7),(R Z5442 u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,Z6570,Z3071,Z3071⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4195 u91 91),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 Z1280 121),(R (R (R Z5094 u20 20) u84 84) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2258 44),(R Z5610 u106 106),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3375,Z6860,Z3375,Z3375⟩⟩,⟨⟨Z599,Z4523,Z599,Z599⟩,⟨(R Z1600 u91 91),(R (R Z5177 u20 20) u84 84),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2503 u80 80) u108 108),(R (R Z5762 u106 106) u114 114),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3569,Z7024,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,Z7371,(R u65 Z29 65)⟩,⟨(R u65 Z853 65),(R Z4840 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1828,(R Z5352 u90 90),Z1828,Z1828⟩,⟨(R u56 Z2885 56),Z6286,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z271,Z4095,(R Z7738 u28 28),Z271⟩,⟨Z1118,Z4995,Z1118,Z1118⟩,⟨(R u104 Z2067 104),(R (R (R Z5475 u91 91) u107 107) u114 114),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u126 Z3203 126),Z6666,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4255 u90 90) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1439,(R (R Z5114 u20 20) u84 84),Z1439,Z1439⟩,⟨(R Z2320 u46 46),(R Z5653 u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3425,Z6892,Z3425,Z3425⟩⟩,⟨⟨Z646,(R (R Z4568 u106 106) u114 114),Z646,Z646⟩,⟨(R Z1653 u80 80),(R Z5209 u91 91),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2613,(R (R Z5802 u107 107) u114 114),Z2613,Z2613⟩,⟨Z3614,Z7061,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3877,Z7540,(R u1 Z45 1)⟩,⟨(R Z938 u20 20),(R (R Z4909 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1873,(R (R (R Z5376 u90 90) u106 106) u114 114),Z1873,Z1873⟩,⟨(R u57 Z2947 57),(R Z6411 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4136 u20 20) u84 84),Z7776,(R u7 Z308 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5058 u20 20) u84 84) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2099 57),(R Z5522 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3258 u119 119) u125 125),Z6758,(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4332 u91 91) u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1476,(R (R (R Z5132 u20 20) u84 84) u114 114),Z1476,Z1476⟩,⟨(R u126 Z2388 126),(R (R Z5674 u107 107) u114 114),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3470,Z6921,Z3470,Z3470⟩⟩,⟨⟨(R Z699 u80 80),(R Z4628 u114 114),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u65 Z1698 65),(R Z5249 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2660 u119 119),Z5947,(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3661,Z7139,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3992 u91 91),Z7606,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1049 u53 53),(R Z4939 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5417 u90 90),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6495 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4163 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1203 u20 20),(R (R (R Z5076 u20 20) u84 84) u90 90),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2215,(R (R Z5553 u107 107) u114 114),Z2215,Z2215⟩,⟨Z3322,Z6823,Z3322,Z3322⟩⟩,⟨⟨(R u44 Z550 44),(R Z4399 u114 114),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1554,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1554,Z1554⟩,⟨Z2430,(R Z5710 u106 106),Z2430,Z2430⟩,⟨Z3522,(R Z6981 u119 119),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4752 u20 20) u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1759 u106 106) u114 114),(R Z5280 u107 107),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨Z2700,Z6018,Z2700,Z2700⟩,⟨Z3725,(R Z7238 u28 28),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3787,(R Z7322 u28 28),(R u1 Z17 1)⟩,⟨(R u16 Z783 16),(R Z4799 u91 91),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1797,(R Z5333 u90 90),Z1797,Z1797⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6190,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4061 u91 91),(R Z7695 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1102 u30 30),Z4971,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1996 7),(R (R Z5448 u91 91) u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3118 u108 108),Z6579,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4215 u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5100 u20 20) u84 84) u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u44 Z2262 44),(R Z5618 u107 107),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3384,Z6866,Z3384,Z3384⟩⟩,⟨⟨Z620,(R Z4531 u114 114),Z620,Z620⟩,⟨(R Z1604 u91 91),(R (R Z5185 u20 20) u84 84),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u57 Z2521 57),(R Z5772 u106 106),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3575,(R Z7035 u119 119),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,Z7386,(R u65 Z33 65)⟩,⟨Z864,(R Z4861 u106 106),Z864,Z864⟩,⟨(R u44 Z1838 44),(R Z5356 u90 90),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R Z6362 u28 28),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩⟩,⟨⟨Z290,Z4116,(R Z7745 u28 28),Z290⟩,⟨Z1124,(R (R Z5015 u106 106) u114 114),Z1124,Z1124⟩,⟨(R (R u104 Z2077 104) u120 120),(R (R Z5497 u91 91) u114 114),(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨(R u126 Z3207 126),Z6713,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z452,(R (R Z4275 u90 90) u106 106),Z452,Z452⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z5118 u20 20) u84 84) u107 107),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2332,(R Z5657 u114 114),Z2332,Z2332⟩,⟨Z3441,Z6898,Z3441,Z3441⟩⟩,⟨⟨Z652,(R Z4591 u107 107),Z652,Z652⟩,⟨(R Z1657 u80 80),(R (R Z5216 u91 91) u114 114),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2623,(R Z5817 u114 114),Z2623,Z2623⟩,⟨Z3619,(R Z7097 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,Z7572,(R u65 Z65 65)⟩,⟨Z943,(R (R Z4913 u20 20) u84 84),Z943,Z943⟩,⟨(R Z1897 u53 53),(R (R Z5382 u90 90) u107 107),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2952 121),Z6427,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4142 u20 20) u84 84),Z7800,(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R (R Z5062 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2138 44),Z5527,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R (R Z3263 u119 119) u125 125),Z6772,(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨Z503,(R Z4340 u91 91),Z503,Z503⟩,⟨(R Z1495 u125 125),(R (R (R Z5138 u20 20) u84 84) u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2402,Z5680,Z2402,Z2402⟩,⟨Z3489,Z6925,Z3489,Z3489⟩⟩,⟨⟨Z703,(R Z4651 u114 114),Z703,Z703⟩,⟨(R u65 Z1704 65),(R Z5258 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2664 u119 119),Z5966,(R Z2664 u119 119),(R Z2664 u119 119)⟩,⟨Z3670,Z7152,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z141,(R Z4010 u106 106),Z7637,Z141⟩,⟨(R u117 Z1062 117),(R (R Z4946 u90 90) u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u104 Z1953 104),(R (R Z5422 u91 91) u107 107),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 Z3020 57),Z6511,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z334,(R (R (R Z4168 u20 20) u84 84) u114 114),Z334,Z334⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5080 u20 20) u84 84) u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u44 Z2246 44),(R Z5560 u114 114),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3333,Z6833,Z3333,Z3333⟩⟩,⟨⟨(R u16 Z557 16),(R Z4431 u106 106),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1566,(R (R (R (R Z5159 u20 20) u84 84) u107 107) u114 114),Z1566,Z1566⟩,⟨Z2441,(R Z5718 u107 107),Z2441,Z2441⟩,⟨Z3530,(R Z6993 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4756 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5301 u114 114),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R (R Z2716 u84 84) u114 114),Z6030,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3735,(R Z7250 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,Z7336,(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R (R Z4804 u91 91) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1816 u107 107),(R Z5339 u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u56 Z2831 56),Z6209,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4079,Z7705,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1107,Z4978,Z1107,Z1107⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5463 u91 91),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6622,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4220 u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1355,(R (R Z5104 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u44 Z2268 44),Z5627,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3390,(R Z6873 u119 119),Z3390,Z3390⟩⟩,⟨⟨Z626,(R (R Z4555 u106 106) u107 107),Z626,Z626⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5194 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5778 u106 106) u114 114),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3593,Z7044,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,(R Z7512 u28 28),(R u1 Z37 1)⟩,⟨Z884,(R (R Z4870 u107 107) u114 114),Z884,Z884⟩,⟨(R u104 Z1851 104),(R (R Z5363 u90 90) u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2939 57),Z6374,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z295,(R (R Z4123 u20 20) u84 84),(R Z7752 u28 28),Z295⟩,⟨Z1128,(R Z5030 u114 114),Z1128,Z1128⟩,⟨(R (R u104 Z2081 104) u120 120),Z5510,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨Z3211,Z6739,Z3211,Z3211⟩⟩,⟨⟨Z460,(R Z4283 u90 90),Z460,Z460⟩,⟨Z1459,(R (R Z5122 u20 20) u84 84),Z1459,Z1459⟩,⟨(R Z2342 u125 125),(R Z5664 u106 106),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3447,Z6908,Z3447,Z3447⟩⟩,⟨⟨(R u16 Z663 16),(R Z4596 u107 107),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u1 Z1666 1),Z5233,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2634,(R Z5827 u114 114),Z2634,Z2634⟩,⟨Z3633,Z7122,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R Z7589 u28 28),(R u65 Z69 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4919 u20 20) u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u117 Z1909 117),(R Z5390 u90 90),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2957 121),Z6466,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4150 u20 20) u84 84) u106 106),Z7815,(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R (R Z5066 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z2193 44),Z5541,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u126 Z3302 126),Z6799,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z519,(R Z4367 u91 91),Z519,Z519⟩,⟨(R Z1499 u125 125),(R (R Z5143 u20 20) u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2409,(R Z5687 u114 114),Z2409,Z2409⟩,⟨Z3500,(R Z6931 u119 119),Z3500,Z3500⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4688 u114 114),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1720,(R Z5269 u106 106),Z1720,Z1720⟩,⟨Z2668,(R Z5990 u28 28),Z2668,Z2668⟩,⟨Z3675,Z7181,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4020,Z7657,(R Z165 u20 20)⟩,⟨Z1076,(R Z4954 u91 91),Z1076,Z1076⟩,⟨(R u104 Z1961 104),(R Z5430 u91 91),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z3030 57),(R Z6538 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R Z4182 u20 20) u84 84),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5086 u20 20) u84 84) u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u44 Z2250 44),Z5586,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3351,(R Z6841 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z574,Z4443,Z574,Z574⟩,⟨Z1579,(R (R Z5165 u20 20) u84 84),Z1579,Z1579⟩,⟨(R Z2450 u107 107),Z5736,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3545,Z7002,Z3545,Z3545⟩⟩,⟨⟨(R u16 Z761 16),(R (R Z4760 u20 20) u84 84),(R u16 Z761 16),(R u16 Z761 16)⟩,⟨Z1770,(R (R Z5316 u90 90) u91 91),Z1770,Z1770⟩,⟨(R (R (R u117 Z2766 117) u119 119) u125 125),Z6077,(R (R (R u117 Z2766 117) u119 119) u125 125),(R (R (R u117 Z2766 117) u119 119) u125 125)⟩,⟨Z3752,Z7265,Z3752,Z3752⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3776,Z7281,(R u1 Z6 1)⟩,⟨(R u16 Z773 16),(R (R Z4767 u20 20) u84 84),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1779,(R (R (R Z5321 u90 90) u91 91) u114 114),Z1779,Z1779⟩,⟨Z2772,Z6118,Z2772,Z2772⟩⟩,⟨⟨Z189,Z4046,Z7675,Z189⟩,⟨Z1083,(R Z4959 u91 91),Z1083,Z1083⟩,⟨Z1969,(R (R Z5437 u91 91) u114 114),Z1969,Z1969⟩,⟨(R u121 Z3045 121),(R Z6558 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4188 u20 20) u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u57 Z1253 57),(R (R (R Z5091 u20 20) u84 84) u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u44 Z2255 44),Z5606,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3359,Z6850,Z3359,Z3359⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4486,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1589,(R (R (R Z5172 u20 20) u84 84) u114 114),Z1589,Z1589⟩,⟨(R u44 (R u16 Z2461 16) 44),(R (R (R Z5755 u106 106) u107 107) u114 114),(R u44 (R u16 Z2461 16) 44),(R u44 (R u16 Z2461 16) 44)⟩,⟨Z3564,Z7016,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3829,(R Z7359 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),Z4825,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,(R Z5344 u90 90),Z1822,Z1822⟩,⟨(R Z2851 u53 53),Z6269,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z268,(R Z4088 u107 107),Z7730,Z268⟩,⟨Z1114,(R Z4992 u106 106),Z1114,Z1114⟩,⟨(R u104 Z2057 104),(R (R Z5471 u91 91) u106 106),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u126 Z3200 126),(R Z6650 u119 119),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4247,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),(R (R (R Z5109 u20 20) u84 84) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2316 u46 46),(R Z5642 u114 114),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3417,Z6889,Z3417,Z3417⟩⟩,⟨⟨Z635,(R Z4563 u106 106),Z635,Z635⟩,⟨Z1641,(R (R Z5202 u90 90) u114 114),Z1641,Z1641⟩,⟨Z2582,(R (R Z5796 u107 107) u114 114),Z2582,Z2582⟩,⟨Z3609,(R Z7058 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R Z7525 u28 28),(R u1 Z42 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z4906 u20 20) u84 84) u91 91),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u104 Z1863 104),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u57 Z2944 57),Z6406,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4131 u20 20) u84 84) u91 91),(R Z7766 u28 28),(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),(R Z5046 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2091 57),Z5516,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3235 u64 64),(R Z6754 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4315 u91 91),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R Z1471 u30 30),(R (R (R Z5129 u20 20) u84 84) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2377 126),(R Z5671 u106 106),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3456,Z6918,Z3456,Z3456⟩⟩,⟨⟨Z687,Z4623,Z687,Z687⟩,⟨(R u65 Z1692 65),Z5246,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,(R Z5855 u114 114),Z2649,Z2649⟩,⟨Z3647,(R Z7134 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3980 u20 20) u84 84),(R (R Z7596 u28 28) u119 119),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,Z4932,Z1044,Z1044⟩,⟨Z1931,(R Z5402 u90 90),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6490 u119 119),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4159 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1196,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),Z1196,Z1196⟩,⟨Z2200,(R Z5549 u106 106),Z2200,Z2200⟩,⟨Z3318,Z6812,Z3318,Z3318⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4384 u106 106),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u126 Z1542 126),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2423,Z5700,Z2423,Z2423⟩,⟨Z3517,Z6973,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z720 7),(R Z4745 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1734,(R Z5276 u106 106),Z1734,Z1734⟩,⟨(R u56 Z2678 56),Z6006,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3713,(R Z7217 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3783,Z7313,(R u1 Z13 1)⟩,⟨(R u16 Z780 16),Z4782,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1789,(R (R Z5330 u90 90) u106 106),Z1789,Z1789⟩,⟨(R u62 Z2789 62),Z6162,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z194,Z4056,(R Z7689 u28 28),Z194⟩,⟨(R Z1098 u30 30),Z4966,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1992 7),(R Z5443 u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6574,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z387,Z4199,Z387,Z387⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5095 u20 20) u84 84) u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u44 Z2259 44),(R (R Z5611 u106 106) u114 114),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3376,Z6861,Z3376,Z3376⟩⟩,⟨⟨Z602,Z4524,Z602,Z602⟩,⟨(R Z1601 u91 91),(R (R (R Z5178 u20 20) u84 84) u114 114),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2507,(R Z5763 u106 106),Z2507,Z2507⟩,⟨Z3570,Z7025,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,Z7375,(R u65 Z30 65)⟩,⟨(R u65 Z854 65),Z4842,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u44 Z1832 44),(R (R Z5353 u90 90) u106 106),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 Z2891 56),Z6350,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨Z287,Z4096,(R (R Z7740 u28 28) u119 119),Z287⟩,⟨Z1119,(R Z4996 u114 114),Z1119,Z1119⟩,⟨(R u104 Z2069 104),(R (R Z5480 u91 91) u107 107),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u126 Z3204 126),Z6702,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z436,(R Z4259 u90 90),Z436,Z436⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5115 u20 20) u84 84),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2321,(R Z5654 u107 107),Z2321,Z2321⟩,⟨Z3427,Z6893,Z3427,Z3427⟩⟩,⟨⟨Z647,(R Z4584 u106 106),Z647,Z647⟩,⟨Z1654,(R (R Z5212 u91 91) u106 106),Z1654,Z1654⟩,⟨Z2617,(R (R Z5805 u107 107) u114 114),Z2617,Z2617⟩,⟨Z3615,Z7062,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,Z7546,(R u65 Z62 65)⟩,⟨(R Z940 u20 20),(R (R Z4910 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1893,(R (R Z5377 u90 90) u106 106),Z1893,Z1893⟩,⟨(R u57 Z2948 57),Z6418,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4138 u20 20) u84 84),Z7784,(R u7 Z309 7)⟩,⟨(R u7 Z1146 7),(R (R Z5059 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2100 57),(R Z5523 u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3259 u119 119) u125 125),Z6761,(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4335 u91 91) u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1484,(R (R Z5133 u20 20) u84 84),Z1484,Z1484⟩,⟨(R u126 Z2390 126),(R Z5675 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3471,(R Z6922 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z700 u80 80),Z4644,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u65 Z1700 65),Z5250,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2661 u119 119),Z5954,(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3663,Z7143,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3995,Z7612,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1053 117),(R Z4940 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1949 u46 46),(R Z5418 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6502,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4164 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1210,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1210,Z1210⟩,⟨(R u44 Z2243 44),(R Z5557 u107 107),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3323,(R Z6829 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u16 Z551 16),Z4419,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1555,(R (R (R Z5156 u20 20) u84 84) u106 106),Z1555,Z1555⟩,⟨Z2431,(R (R Z5711 u106 106) u114 114),Z2431,Z2431⟩,⟨Z3524,Z6985,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4753 u20 20) u84 84) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1760 u106 106),(R Z5283 u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6022,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3727,Z7241,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,Z7325,(R u1 Z18 1)⟩,⟨Z811,(R Z4800 u91 91),Z811,Z811⟩,⟨(R Z1813 u107 107),(R (R Z5334 u90 90) u114 114),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6194 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4063 u91 91),(R (R Z7696 u28 28) u119 119),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,Z4972,Z1103,Z1103⟩,⟨(R u7 Z1997 7),(R (R Z5458 u91 91) u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3120 u108 108),Z6594,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4216 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1312 u28 28),(R (R (R Z5101 u20 20) u84 84) u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u44 Z2264 44),(R (R Z5619 u107 107) u114 114),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3385,Z6867,Z3385,Z3385⟩⟩,⟨⟨Z621,(R Z4532 u114 114),Z621,Z621⟩,⟨(R Z1605 u91 91),(R (R Z5186 u20 20) u84 84),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u57 Z2522 57),(R Z5773 u106 106),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3579,Z7037,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R Z7491 u28 28),(R u65 Z34 65)⟩,⟨Z869,(R (R Z4862 u106 106) u114 114),Z869,Z869⟩,⟨(R u104 Z1845 104),(R (R Z5357 u90 90) u114 114),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z2936 57),(R Z6363 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z292,Z4119,(R Z7746 u28 28),Z292⟩,⟨Z1125,(R Z5019 u106 106),Z1125,Z1125⟩,⟨(R u104 Z2078 104),(R (R Z5498 u91 91) u114 114),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u126 Z3208 126),Z6725,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z453,(R (R Z4276 u90 90) u106 106),Z453,Z453⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z5119 u20 20) u84 84),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2334,Z5658,Z2334,Z2334⟩,⟨Z3443,Z6899,Z3443,Z3443⟩⟩,⟨⟨(R u16 Z653 16),(R Z4592 u107 107),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R Z1658 u80 80),(R Z5221 u91 91),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2629,Z5821,Z2629,Z2629⟩,⟨Z3620,Z7101,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R Z7578 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4914 u20 20) u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u117 Z1900 117),(R (R Z5385 u90 90) u107 107),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2953 121),Z6442,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4144 u20 20) u84 84),Z7801,(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2151 44),Z5530,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 Z3291 126),Z6773,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z514,(R Z4343 u91 91),Z514,Z514⟩,⟨(R Z1496 u125 125),(R (R (R Z5139 u20 20) u84 84) u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2403,(R Z5681 u114 114),Z2403,Z2403⟩,⟨Z3491,Z6926,Z3491,Z3491⟩⟩,⟨⟨(R Z704 u80 80),(R Z4652 u114 114),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1712,(R Z5259 u107 107),Z1712,Z1712⟩,⟨(R Z2665 u119 119),Z5974,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3671,Z7161,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4012 u106 106),(R Z7646 u28 28),(R Z162 u20 20)⟩,⟨(R u117 Z1064 117),(R Z4950 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 Z1954 104),(R (R Z5425 u91 91) u114 114),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z3021 57),Z6521,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4170 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5081 u20 20) u84 84) u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u44 Z2247 44),Z5565,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3335,Z6836,Z3335,Z3335⟩⟩,⟨⟨(R u44 (R u16 Z559 16) 44),(R Z4434 u107 107),(R u44 (R u16 Z559 16) 44),(R u44 (R u16 Z559 16) 44)⟩,⟨Z1569,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1569,Z1569⟩,⟨Z2443,(R (R Z5719 u107 107) u114 114),Z2443,Z2443⟩,⟨Z3531,(R Z6995 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4757 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5312,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6031,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3738,(R Z7251 u28 28),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,Z7337,(R u65 Z22 65)⟩,⟨(R u1 Z828 1),(R Z4806 u91 91),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1817 u107 107),(R Z5340 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2833 56),Z6211,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4080,Z7706,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,(R Z4985 u114 114),Z1108,Z1108⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R (R Z5464 u91 91) u106 106) u107 107),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6626 u119 119),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z410,Z4223,Z410,Z410⟩,⟨Z1358,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1358,Z1358⟩,⟨Z2295,(R Z5632 u114 114),Z2295,Z2295⟩,⟨Z3405,Z6884,Z3405,Z3405⟩⟩,⟨⟨Z628,(R (R Z4556 u106 106) u107 107),Z628,Z628⟩,⟨Z1633,(R Z5195 u90 90),Z1633,Z1633⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5781 u106 106),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3594,Z7046,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,Z7513,(R u1 Z38 1)⟩,⟨(R Z885 u20 20),(R Z4874 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1854,(R Z5366 u90 90),Z1854,Z1854⟩,⟨(R u57 Z2940 57),Z6377,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z296,(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R Z7753 u28 28) u119 119),Z296⟩,⟨Z1129,Z5035,Z1129,Z1129⟩,⟨(R (R u104 Z2082 104) u120 120),(R Z5511 u106 106),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨Z3231,Z6740,Z3231,Z3231⟩⟩,⟨⟨Z461,(R Z4284 u90 90),Z461,Z461⟩,⟨Z1461,(R (R Z5125 u20 20) u84 84),Z1461,Z1461⟩,⟨(R Z2344 u125 125),(R Z5665 u106 106),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3451,Z6910,Z3451,Z3451⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4599 u107 107) u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),Z5234,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2635,Z5837,Z2635,Z2635⟩,⟨Z3635,(R Z7128 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3898,(R Z7590 u28 28),(R u65 Z70 65)⟩,⟨(R Z969 u91 91),(R (R Z4920 u20 20) u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1911 117),(R (R Z5391 u90 90) u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2961 121),Z6469,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4151 u20 20) u84 84) u106 106),(R Z7817 u119 119),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5067 u20 20) u84 84) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2194 44),(R (R Z5542 u106 106) u107 107),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u126 Z3303 126),Z6800,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z540 u91 91),Z4371,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u126 Z1530 126),(R (R Z5146 u20 20) u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2412,Z5691,Z2412,Z2412⟩,⟨Z3501,Z6953,Z3501,Z3501⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4691 u114 114),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1723,(R Z5270 u106 106),Z1723,Z1723⟩,⟨Z2669,Z5994,Z2669,Z2669⟩,⟨Z3677,Z7182,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4022,Z7660,(R Z166 u20 20)⟩,⟨Z1077,(R Z4955 u91 91),Z1077,Z1077⟩,⟨(R u104 Z1962 104),(R Z5432 u91 91),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z3031 57),(R Z6542 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4183 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R (R (R Z5087 u20 20) u84 84) u90 90),Z1235,Z1235⟩,⟨(R u44 Z2251 44),Z5590,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3352,(R Z6842 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z575,(R Z4447 u114 114),Z575,Z575⟩,⟨Z1581,(R (R (R Z5166 u20 20) u84 84) u114 114),Z1581,Z1581⟩,⟨Z2451,(R Z5738 u114 114),Z2451,Z2451⟩,⟨Z3546,Z7003,Z3546,Z3546⟩⟩,⟨⟨(R u16 Z762 16),(R (R Z4761 u20 20) u84 84),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1771,(R (R (R Z5317 u90 90) u91 91) u106 106),Z1771,Z1771⟩,⟨(R (R (R u117 Z2767 117) u119 119) u125 125),Z6079,(R (R (R u117 Z2767 117) u119 119) u125 125),(R (R (R u117 Z2767 117) u119 119) u125 125)⟩,⟨Z3754,Z7266,Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3778,(R Z7282 u119 119),(R u1 Z7 1)⟩,⟨(R u16 Z774 16),Z4772,(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1782,(R (R Z5325 u90 90) u91 91),Z1782,Z1782⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6126,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4051 u20 20) u84 84),Z7676,(R Z190 u84 84)⟩,⟨Z1086,(R (R Z4960 u91 91) u114 114),Z1086,Z1086⟩,⟨Z1975,(R Z5438 u91 91),Z1975,Z1975⟩,⟨(R u121 Z3046 121),(R Z6562 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4191 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1254 57),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u44 Z2256 44),(R (R Z5608 u106 106) u107 107),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3372,Z6856,Z3372,Z3372⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4515 u106 106),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1594,(R (R Z5173 u20 20) u84 84),Z1594,Z1594⟩,⟨(R u104 Z2482 104),(R (R Z5759 u106 106) u107 107),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3566,Z7019,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,Z7364,(R u65 Z27 65)⟩,⟨(R u65 Z849 65),Z4837,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u44 Z1826 44),(R (R Z5346 u90 90) u114 114),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u56 Z2879 56),Z6270,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z269,Z4091,(R Z7734 u28 28),Z269⟩,⟨Z1115,(R Z4993 u107 107),Z1115,Z1115⟩,⟨(R u104 Z2058 104),(R (R Z5472 u91 91) u106 106),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u126 Z3201 126),Z6661,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4248,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),(R (R Z5110 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2318 u46 46),Z5646,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3422,Z6890,Z3422,Z3422⟩⟩,⟨⟨Z641,(R Z4564 u106 106),Z641,Z641⟩,⟨Z1643,(R Z5207 u90 90),Z1643,Z1643⟩,⟨Z2585,(R Z5800 u107 107),Z2585,Z2585⟩,⟨Z3610,Z7059,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,Z7533,(R u1 Z43 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4907 u20 20) u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z1868 u108 108),(R (R Z5374 u90 90) u106 106),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z2945 57),(R Z6409 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4132 u20 20) u84 84) u91 91),Z7769,(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),Z5056,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),Z5519,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3247,Z6756,Z3247,Z3247⟩⟩,⟨⟨(R Z488 u106 106),(R Z4319 u91 91),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R Z1472 u30 30),(R (R Z5130 u20 20) u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2382 126),(R Z5672 u107 107),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3458,Z6919,Z3458,Z3458⟩⟩,⟨⟨Z695,Z4624,Z695,Z695⟩,⟨(R u65 Z1694 65),Z5247,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2655,(R Z5856 u114 114),Z2655,Z2655⟩,⟨Z3649,(R Z7135 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3983,Z7599,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1046 u53 53),Z4936,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1934,(R (R Z5403 u90 90) u114 114),Z1934,Z1934⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6493 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4160 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 Z1197 56),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2202,(R Z5550 u106 106),Z2202,Z2202⟩,⟨Z3319,Z6821,Z3319,Z3319⟩⟩,⟨⟨Z546,(R Z4387 u107 107),Z546,Z546⟩,⟨(R u126 Z1546 126),(R (R (R (R Z5151 u20 20) u84 84) u106 106) u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2425,(R (R Z5708 u106 106) u107 107),Z2425,Z2425⟩,⟨Z3519,Z6976,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z722 7),Z4749,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1735,(R Z5278 u107 107),Z1735,Z1735⟩,⟨Z2680,Z6007,Z2680,Z2680⟩,⟨Z3716,Z7221,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3784,Z7314,(R u1 Z14 1)⟩,⟨(R u16 Z781 16),(R (R Z4793 u90 90) u114 114),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1790,(R (R Z5331 u90 90) u107 107),Z1790,Z1790⟩,⟨(R u62 Z2790 62),(R Z6166 u119 119),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4059 u90 90),(R Z7690 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1100 u30 30),Z4967,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1993 7),(R (R Z5444 u91 91) u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3106,Z6577,Z3106,Z3106⟩⟩,⟨⟨(R u1 Z389 1),Z4203,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1296,(R (R (R (R Z5096 u20 20) u84 84) u91 91) u114 114),Z1296,Z1296⟩,⟨(R u44 Z2260 44),(R Z5615 u106 106),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3378,(R Z6862 u119 119),Z3378,Z3378⟩⟩,⟨⟨Z609,Z4527,Z609,Z609⟩,⟨(R Z1602 u91 91),(R (R (R Z5181 u20 20) u84 84) u114 114),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u57 Z2509 57),(R Z5766 u106 106),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,(R Z7026 u119 119),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3841,Z7377,(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R Z4853 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u44 Z1833 44),(R (R Z5354 u90 90) u107 107),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),Z6358,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩⟩,⟨⟨Z288,(R Z4099 u114 114),(R Z7741 u28 28),Z288⟩,⟨Z1121,Z4997,Z1121,Z1121⟩,⟨(R u104 Z2071 104),(R Z5487 u91 91),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 Z3205 126),(R Z6705 u119 119),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z440,(R Z4263 u90 90),Z440,Z440⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5116 u20 20) u84 84),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2323,Z5655,Z2323,Z2323⟩,⟨Z3428,Z6894,Z3428,Z3428⟩⟩,⟨⟨Z649,(R Z4587 u106 106),Z649,Z649⟩,⟨(R Z1655 u80 80),(R (R Z5213 u91 91) u107 107),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2619,(R (R Z5806 u107 107) u114 114),Z2619,Z2619⟩,⟨Z3616,(R Z7085 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,Z7554,(R u65 Z63 65)⟩,⟨(R Z941 u20 20),(R (R (R Z4911 u20 20) u84 84) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1894 u53 53),(R (R Z5380 u90 90) u106 106),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2949 121),Z6422,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4139 u20 20) u84 84),Z7794,(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R (R Z5060 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),Z5525,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3260 u125 125),Z6762,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R Z4336 u91 91) u107 107),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨Z1485,(R (R Z5136 u20 20) u84 84),Z1485,Z1485⟩,⟨(R u126 Z2394 126),(R Z5678 u107 107),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3472,Z6923,Z3472,Z3472⟩⟩,⟨⟨(R Z701 u80 80),Z4647,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u65 Z1701 65),(R Z5252 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2662 u119 119),Z5958,(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3665,Z7145,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3999,Z7620,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1056 117),(R (R Z4942 u90 90) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5420 u91 91),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨Z3018,Z6506,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4166 u20 20) u84 84) u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1222,(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),Z1222,Z1222⟩,⟨(R u44 Z2244 44),(R Z5558 u107 107),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3325,Z6831,Z3325,Z3325⟩⟩,⟨⟨(R u44 (R u16 Z553 16) 44),Z4423,(R u44 (R u16 Z553 16) 44),(R u44 (R u16 Z553 16) 44)⟩,⟨Z1557,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1557,Z1557⟩,⟨Z2435,(R Z5712 u106 106),Z2435,Z2435⟩,⟨Z3525,Z6986,Z3525,Z3525⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4754 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1761 u114 114),Z5296,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6026 u119 119),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3729,Z7242,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3822,Z7326,(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R Z4802 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,(R Z5335 u90 90),Z1814,Z1814⟩,⟨(R u126 Z2818 126),Z6202,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4067,Z7699,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R Z4973 u114 114),Z1105,Z1105⟩,⟨(R Z1998 u40 40),(R Z5459 u91 91),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z3121 u108 108),Z6602,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4218 u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5102 u20 20) u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u44 Z2266 44),(R Z5624 u107 107),(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3386,(R Z6868 u119 119),Z3386,Z3386⟩⟩,⟨⟨Z623,Z4548,Z623,Z623⟩,⟨Z1606,(R (R Z5192 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5774 u106 106) u114 114),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3589,Z7041,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3860,Z7495,Z35⟩,⟨Z873,(R Z4866 u106 106),Z873,Z873⟩,⟨Z1848,(R Z5358 u90 90),Z1848,Z1848⟩,⟨(R u57 Z2937 57),Z6366,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z293,Z4120,(R Z7748 u28 28),Z293⟩,⟨Z1126,(R (R Z5023 u107 107) u114 114),Z1126,Z1126⟩,⟨(R (R u104 Z2079 104) u120 120),(R Z5502 u91 91),(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R u126 Z3209 126),Z6731,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z456,(R (R Z4279 u90 90) u107 107),Z456,Z456⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5120 u20 20) u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2336,Z5661,Z2336,Z2336⟩,⟨Z3445,(R Z6900 u119 119),Z3445,Z3445⟩⟩,⟨⟨(R u16 Z654 16),(R Z4594 u107 107),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1659,Z5222,Z1659,Z1659⟩,⟨Z2630,(R Z5823 u114 114),Z2630,Z2630⟩,⟨Z3627,Z7112,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,Z7582,(R u65 Z67 65)⟩,⟨(R Z966 u84 84),(R (R (R Z4915 u20 20) u84 84) u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1903 117),(R (R Z5388 u90 90) u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2955 121),(R Z6446 u119 119),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4146 u20 20) u84 84),(R Z7802 u119 119),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2161 u46 46),Z5534,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3293 126),Z6776,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z515,(R Z4344 u91 91),Z515,Z515⟩,⟨(R Z1497 u125 125),(R (R Z5140 u20 20) u84 84),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2404,Z5682,Z2404,Z2404⟩,⟨Z3495,Z6929,Z3495,Z3495⟩⟩,⟨⟨Z705,Z4671,Z705,Z705⟩,⟨Z1713,(R Z5262 u114 114),Z1713,Z1713⟩,⟨Z2666,Z5978,Z2666,Z2666⟩,⟨Z3672,(R Z7162 u119 119),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z163,(R Z4014 u107 107),(R Z7650 u28 28),Z163⟩,⟨(R u117 Z1067 117),(R Z4952 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1955,(R Z5426 u91 91),Z1955,Z1955⟩,⟨(R u57 Z3022 57),Z6526,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z4171 u20 20) u84 84),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R Z1232 u120 120),(R (R (R (R Z5082 u20 20) u84 84) u90 90) u114 114),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u44 Z2248 44),(R Z5576 u114 114),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3339,(R Z6839 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u44 Z561 44),(R Z4435 u107 107),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1574,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1574,Z1574⟩,⟨(R Z2448 u107 107),(R Z5723 u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3533,(R Z6999 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4758 u20 20) u84 84) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,(R (R Z5313 u90 90) u91 91),Z1765,Z1765⟩,⟨(R u117 Z2755 117),Z6070,(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3739,Z7258,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R Z7342 u119 119),(R u65 Z23 65)⟩,⟨(R u1 Z830 1),(R Z4808 u91 91),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1818,(R Z5341 u90 90),Z1818,Z1818⟩,⟨(R u56 Z2834 56),Z6226,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z247,(R Z4083 u106 106),Z7712,Z247⟩,⟨Z1110,Z4986,Z1110,Z1110⟩,⟨(R u71 Z2016 71),(R (R Z5465 u91 91) u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6629,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4227,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1359,(R (R (R Z5106 u20 20) u84 84) u107 107),Z1359,Z1359⟩,⟨Z2308,Z5636,Z2308,Z2308⟩,⟨Z3412,Z6885,Z3412,Z3412⟩⟩,⟨⟨Z629,(R Z4557 u106 106),Z629,Z629⟩,⟨Z1634,(R (R Z5198 u90 90) u106 106),Z1634,Z1634⟩,⟨Z2570,(R Z5788 u106 106),Z2570,Z2570⟩,⟨Z3595,Z7047,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,Z7514,(R u1 Z39 1)⟩,⟨(R Z887 u20 20),Z4887,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 Z1856 104),(R (R Z5367 u90 90) u114 114),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u57 Z2941 57),Z6379,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z297,(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7756 u28 28),Z297⟩,⟨(R u7 Z1132 7),Z5040,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,(R Z5512 u107 107),Z2083,Z2083⟩,⟨(R Z3232 u64 64),Z6741,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z462,(R Z4288 u90 90),Z462,Z462⟩,⟨Z1464,(R (R Z5126 u20 20) u84 84),Z1464,Z1464⟩,⟨(R Z2345 u125 125),(R (R Z5666 u106 106) u114 114),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3452,Z6911,Z3452,Z3452⟩⟩,⟨⟨Z683,(R (R Z4600 u107 107) u114 114),Z683,Z683⟩,⟨(R u1 Z1675 1),Z5235,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2642,(R Z5841 u114 114),Z2642,Z2642⟩,⟨Z3642,(R Z7129 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3974,(R Z7591 u28 28),(R u65 Z71 65)⟩,⟨Z1023,(R Z4922 u91 91),Z1023,Z1023⟩,⟨(R u117 Z1914 117),(R Z5396 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2962 121),Z6470,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4152 u20 20) u84 84) u106 106),Z7820,(R u71 Z324 71)⟩,⟨Z1182,(R (R Z5068 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u44 Z2196 44),(R Z5543 u106 106),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u126 Z3306 126),(R Z6808 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z541 u107 107),Z4375,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u126 Z1535 126),(R (R Z5147 u20 20) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2413,Z5692,Z2413,Z2413⟩,⟨Z3503,(R Z6961 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4704,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1724,(R (R Z5271 u106 106) u114 114),Z1724,Z1724⟩,⟨(R u56 Z2671 56),Z5998,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3679,Z7207,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z182,Z4024,Z7661,Z182⟩,⟨Z1079,(R (R Z4956 u91 91) u106 106),Z1079,Z1079⟩,⟨(R u104 Z1963 104),(R (R Z5433 u91 91) u106 106),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z3032 57),(R Z6545 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z4184 u20 20) u84 84),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u57 Z1239 57),(R (R (R Z5088 u20 20) u84 84) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2252 44),(R Z5592 u114 114),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3353,(R Z6845 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z580,Z4467,Z580,Z580⟩,⟨Z1582,(R (R Z5167 u20 20) u84 84),Z1582,Z1582⟩,⟨(R Z2452 u107 107),(R Z5741 u114 114),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3547,Z7006,Z3547,Z3547⟩⟩,⟨⟨(R u16 Z770 16),(R (R (R Z4762 u20 20) u84 84) u114 114),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z1773,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1773,Z1773⟩,⟨(R (R (R u117 Z2769 117) u119 119) u125 125),Z6089,(R (R (R u117 Z2769 117) u119 119) u125 125),(R (R (R u117 Z2769 117) u119 119) u125 125)⟩,⟨Z3756,Z7272,Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33190 ok33190)
