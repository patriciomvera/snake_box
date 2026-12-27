import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s33496 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391859) (lf 936857585284857894) (lf 90117)) (node (lf 10805813393) (lf 9150485875051465343020) (lf 10805813393) (lf 10805813393)) (node (lf 57729259987013) (lf 138002669191194) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835899593) (lf 8781316788803793485836) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 79791760605864921497911300) (lf 94567328989228) (lf 999917878088810570) (lf 79791760605864921497911300)) (node (lf 102816082665643) (lf 8043699252721969889338) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854109071898132676) (lf 1130534359763107882) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121147479) (lf 972859992816402452) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715081) (lf 15436144742) (lf 10805715081) (lf 10805715081)) (node (lf 12550824099) (lf 868438) (lf 12550824099) (lf 12550824099)) (node (lf 12765696389844703002650) (lf 1130534363252768862) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326217) (lf 8191093041535610290198) (lf 3326217) (lf 3326217))) (node (node (lf 85232590831888008332066826) (lf 112155286732840) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691421857) (lf 138001058463756) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108474425541) (lf 7305649318299359805448) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162431) (lf 7305658338692754096160) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335429) (lf 3441021) (lf 118761215836202) (lf 1335429)) (node (lf 15235063971) (lf 9150611975841031946284) (lf 15235063971) (lf 15235063971)) (node (lf 119311039013061) (lf 138002669240352) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449960551) (lf 936836692818788364) (lf 7449960551) (lf 7449960551))) (node (node (lf 80999653353768227677749252) (lf 12483354682) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 105560230494272) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040730831) (lf 1130511271360757822) (lf 16040730831) (lf 16040730831)) (node (lf 136904835801273) (lf 7231871355800711905300) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7748434236364146507923) (lf 10469310492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855785096216887446) (lf 138000118751274) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1826911) (lf 8190984947447971807240) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 972881983183503382) (lf 3227927) (lf 3227927))) (node (node (lf 18143888187405) (lf 1116998268757737512) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 1103469879568367636) (lf 15235326147) (lf 15235326147)) (node (lf 57731273252903) (lf 7453250292487068925960) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457353) (lf 972885282389524512) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483101701) (lf 1116978478823964700) (lf 999907981276201030) (lf 2483101701)) (node (lf 94569074278532) (lf 109956800512052) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979639883) (lf 138002669273124) (lf 58829979639883) (lf 58829979639883)) (node (lf 1007715) (lf 828755799320117260) (lf 1007715) (lf 1007715))) (node (node (lf 385041) (lf 13422878792) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 981894675970048072) (lf 3154468903) (lf 3154468903)) (node (lf 941365585509941392) (lf 1130525565414785092) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056381) (lf 936857584076898324) (lf 2056381) (lf 2056381))) (node (node (lf 10671546515) (lf 105563585773596) (lf 10671546515) (lf 10671546515)) (node (lf 105016045559979) (lf 1130494775062216712) (lf 105016045559979) (lf 105016045559979)) (node (lf 123710025212121) (lf 6124994647185017716744) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244321) (lf 6051252716781923729434) (lf 3244321) (lf 3244321))) (node (node (lf 8117414157133615939732) (lf 123151745466408) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125907571876035) (lf 1130534358286712852) (lf 125907571876035) (lf 125907571876035)) (node (lf 127008828350631) (lf 972885280778911752) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424599) (lf 7305658340891777351716) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221798021) (lf 126453166161960) (lf 936859785918758974) (lf 13221798021)) (node (lf 22542605918217) (lf 14630469684) (lf 22542605918217) (lf 22542605918217)) (node (lf 182524098199564) (lf 134704671277094) (lf 182524098199564) (lf 182524098199564)) (node (lf 2056419) (lf 936857583540027404) (lf 2056419) (lf 2056419))) (node (node (lf 1433735) (lf 136348770959446) (lf 1433735) (lf 1433735)) (node (lf 532527) (lf 136347495612500) (lf 532527) (lf 532527)) (node (lf 65427317907527) (lf 1103509465611436106) (lf 65427317907527) (lf 65427317907527)) (node (lf 3162371) (lf 7010456384819777716246) (lf 3162371) (lf 3162371))) (node (node (lf 14564139157) (lf 126454307012636) (lf 14564139157) (lf 14564139157)) (node (lf 12684992669) (lf 1103503963624030216) (lf 12684992669) (lf 12684992669)) (node (lf 9445746397716005126304) (lf 8781343808202534502408) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3457325) (lf 7305793443383040573466) (lf 3457325) (lf 3457325))) (node (node (lf 10805829783) (lf 1008900880973856812) (lf 10805829783) (lf 10805829783)) (node (lf 47834058006599) (lf 138002669158422) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274569) (lf 8781695088973470040072) (lf 7047274569) (lf 7047274569)) (node (lf 3424613) (lf 999917875538673700) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286727) (lf 3375481) (lf 999913477626380326) (lf 286727)) (node (lf 123708011454621) (lf 9150503889449974857772) (lf 123708011454621) (lf 123708011454621)) (node (lf 1477237857281687620) (lf 1130534358689366042) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1117020816129425608) (lf 7453160222693544607756) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 900799099506311300) (lf 105557411659787) (lf 1044957173837004894) (lf 900799099506311300)) (node (lf 783720904639398026) (lf 981886980462428218) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8707854107422429315212) (lf 108864000188486) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023655) (lf 7305604288900155785236) (lf 2023655) (lf 2023655))) (node (node (lf 1543675923) (lf 868363) (lf 1543675923) (lf 1543675923)) (node (lf 11363716796102272647188) (lf 1117012562409242714) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 120410684874907) (lf 5534653800828964536328) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260685) (lf 972868789043773462) (lf 3260685) (lf 3260685))) (node (node (lf 102814874558611) (lf 125351036878888) (lf 102814874558611) (lf 102814874558611)) (node (lf 1153027620231151800) (lf 1103490769752735756) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 130307766132901) (lf 828753600028393480) (lf 130307766132901) (lf 130307766132901)) (node (lf 3350935) (lf 7305676353091263610912) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 3383707) (lf 114361961480254) (lf 1335431)) (node (lf 12013887651) (lf 126455380754476) (lf 12013887651) (lf 12013887651)) (node (lf 119310502109321) (lf 1103509462792863776) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040902862) (lf 828752500785184780) (lf 16040902862) (lf 16040902862))) (node (node (lf 112710479126669) (lf 105562176667712) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739076749) (lf 981890278997311552) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 138002669486142) (lf 14966972615) (lf 14966972615)) (node (lf 9187586568371679461560) (lf 8191102047635353419796) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10182836931262867980292) (lf 774704904928591900) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1107989974287171734) (lf 1103458883646619656) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 12913153249393488019486) (lf 828743704423596040) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3162395) (lf 8191237156723686408214) (lf 3162395) (lf 3162395))) (node (node (lf 88521223397525) (lf 1026930672914726952) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161633475) (lf 1130494775867523092) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 882806691161735176) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260747) (lf 936857584882204704) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630618117) (lf 94560953106443) (lf 1044946176573243466) (lf 4630618117)) (node (lf 1026915284114751620) (lf 112155958018100) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385855918090) (lf 1130534359360454692) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811059) (lf 8560054939110678544396) (lf 811059) (lf 811059))) (node (node (lf 647199) (lf 112157300195339) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 123158724870216) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 134704134668358) (lf 1728595) (lf 1728595)) (node (lf 2105533) (lf 936859783100186644) (lf 2105533) (lf 2105533))) (node (node (lf 14563860629) (lf 109961632350236) (lf 14563860629) (lf 14563860629)) (node (lf 105015911211163) (lf 1103486371437723656) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025179297) (lf 936831194992132104) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162407) (lf 8560009910810986151962) (lf 3162407) (lf 3162407))) (node (node (lf 1302559) (lf 1026943867054456872) (lf 1302559) (lf 1302559)) (node (lf 125907571875973) (lf 1130493676490096662) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805189808295) (lf 8560181037701221892104) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473755) (lf 972870989006585892) (lf 3473755) (lf 3473755)))) (node (node (node (lf 188423) (lf 136348770959400) (lf 936859786321412164) (lf 188423)) (node (lf 57727112241161) (lf 15033172020) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082829) (lf 1130531060959739942) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859763) (lf 8191264172823892541452) (lf 1859763) (lf 1859763))) (node (node (lf 1695919) (lf 1117012563684425818) (lf 1695919) (lf 1695919)) (node (lf 532525) (lf 15033172052) (lf 532525) (lf 532525)) (node (lf 12618104422856248672326) (lf 16846094544) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227907) (lf 6051252714582900473878) (lf 3227907) (lf 3227907))) (node (node (lf 14564139145) (lf 900814488306286632) (lf 14564139145) (lf 14564139145)) (node (lf 11732417495893935505438) (lf 666609718516678668) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6778806339) (lf 828750301493461000) (lf 6778806339) (lf 6778806339)) (node (lf 3244337) (lf 936859783502839834) (lf 3244337) (lf 3244337))) (node (node (lf 12819095707) (lf 7084387488397454164012) (lf 12819095707) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 1103509462121775126) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258185) (lf 6051198665889813790732) (lf 7047258185) (lf 7047258185)) (node (lf 3359079) (lf 891813892429758502) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548875) (lf 3473785) (lf 8560289140584953397286) (lf 548875)) (node (lf 2617548835) (lf 1026915279752052780) (lf 2617548835) (lf 2617548835)) (node (lf 119310502125765) (lf 134702523744288) (lf 119310502125765) (lf 119310502125765)) (node (lf 61030076604459) (lf 6272586616372495335436) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 352267) (lf 7113965579) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 1035930175990972474) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 16443375800) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161204) (lf 7305631310497920057364) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10403094675) (lf 774704900767809564) (lf 10403094675) (lf 10403094675)) (node (lf 12819308695) (lf 15033253984) (lf 12819308695) (lf 12819308695)) (node (lf 9224362949183415074970) (lf 6124949611188743929864) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244303) (lf 891813891356016662) (lf 3244303) (lf 3244303))) (node (node (lf 8043492070650799079562) (lf 981886979388424232) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1153027620096901280) (lf 138002669076492) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 9003074085041039229092) (lf 7453232278088559411208) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227973) (lf 114361558630432) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597579) (lf 9060384779) (lf 114362364133444) (lf 1597579)) (node (lf 29140078370853) (lf 12482723892) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107132035209) (lf 1130496975964553252) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407076245678) (lf 828753600296828940) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112711552835717) (lf 1116998269764829248) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062952877763674252) (lf 9150611986836148224064) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 123709085573325) (lf 1103509464806129726) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007707) (lf 891813891221798932) (lf 1007707) (lf 1007707))) (node (node (lf 85771907383428) (lf 7527109337371195686940) (lf 85771907383428) (lf 85771907383428)) (node (lf 2039993) (lf 1103464381204840456) (lf 2039993) (lf 2039993)) (node (lf 123160269373598) (lf 936830095480487944) (lf 123160269373598) (lf 123160269373598)) (node (lf 3293467) (lf 936859783234404374) (lf 3293467) (lf 3293467))) (node (node (lf 103914386186389) (lf 112155823800360) (lf 103914386186389) (lf 103914386186389)) (node (lf 46734143692867) (lf 1103486372243030036) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805726957799) (lf 118759604944904) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457357) (lf 118761215754272) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000343173) (lf 105562176487464) (lf 130855843856494) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 136347495596084) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416439491) (lf 1130507971215212582) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056437) (lf 114361558466572) (lf 2056437) (lf 2056437))) (node (node (lf 1187975) (lf 125353386082388) (lf 1187975) (lf 1187975)) (node (lf 16040452267) (lf 13422641224) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 1130525565549002822) (lf 14698569923) (lf 14698569923)) (node (lf 1941725) (lf 999913476418420756) (lf 1941725) (lf 1941725))) (node (node (lf 12416376969) (lf 112160655638556) (lf 12416376969) (lf 12416376969)) (node (lf 9224227824150619963546) (lf 1103490769484300296) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890961617) (lf 5903651732698609958920) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309863) (lf 936839992293244954) (lf 3309863) (lf 3309863))) (node (node (lf 6375612447) (lf 15301640232) (lf 6375612447) (lf 6375612447)) (node (lf 8412634141899923931268) (lf 138001058545686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076843046387410583718) (lf 8191264170624869285896) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3318163) (lf 114361558663204) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1237127) (lf 94561490010123) (lf 999917877686157380) (lf 1237127)) (node (lf 7046766601) (lf 136347495776308) (lf 7046766601) (lf 7046766601)) (node (lf 130305886871693) (lf 1130511270018580522) (lf 130305886871693) (lf 130305886871693)) (node (lf 991349) (lf 1071971069919608844) (lf 991349) (lf 991349))) (node (node (lf 2214731789) (lf 15033491552) (lf 2214731789) (lf 2214731789)) (node (lf 532497) (lf 136347495776340) (lf 532497) (lf 532497)) (node (lf 16711950553) (lf 134706148016238) (lf 16711950553) (lf 16711950553)) (node (lf 3318163) (lf 7305631311597431685142) (lf 3318163) (lf 3318163))) (node (node (lf 972878684649324680) (lf 1008900880973791272) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953575611) (lf 1130488178260787212) (lf 12953575611) (lf 12953575611)) (node (lf 15369789603) (lf 7453205256490795139080) (lf 15369789603) (lf 15369789603)) (node (lf 3424565) (lf 6125057710773940551712) (lf 3424565) (lf 3424565))) (node (node (lf 14966841503) (lf 864785692092792876) (lf 14966841503) (lf 14966841503)) (node (lf 127007486189767) (lf 1130494776270176282) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121032777) (lf 7010429357724455305228) (lf 8121032777) (lf 8121032777)) (node (lf 3457387) (lf 999900283486847014) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 972885283060613162) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 9150566939844758159404) (lf 2886000675) (lf 2886000675)) (node (lf 128107132035271) (lf 891800695001890848) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676941) (lf 8191048000041778364428) (lf 15906676941) (lf 15906676941))) (node (node (lf 1400971) (lf 981886982677020730) (lf 1400971) (lf 1400971)) (node (lf 3020201997) (lf 109964048269376) (lf 3020201997) (lf 3020201997)) (node (lf 7449862223) (lf 138003608961118) (lf 7449862223) (lf 7449862223)) (node (lf 136905775456473) (lf 828752501322055700) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013723795) (lf 85767678656540) (lf 12013723795) (lf 12013723795)) (node (lf 12819259543) (lf 136354743648356) (lf 12819259543) (lf 12819259543)) (node (lf 14832853149) (lf 7305541231908302716936) (lf 14832853149) (lf 14832853149)) (node (lf 3195157) (lf 999900282413105174) (lf 3195157) (lf 3195157))) (node (node (lf 1286173) (lf 981890277923356712) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 1130534357749841932) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 8781397851398063046664) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 936853186835628064) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7158066364012550996100) (lf 864776894657298443) (lf 1071964475802632260) (lf 7158066364012550996100)) (node (lf 88253503491431971867082756) (lf 105560230330420) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8560262138234951729288) (lf 1103489671851704356) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1007735) (lf 936839991353720844) (lf 1007735) (lf 1007735))) (node (node (lf 7527046280383705464964) (lf 109960223178824) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 385067) (lf 12885770304) (lf 385067) (lf 385067)) (node (lf 123709085556881) (lf 134704134651972) (lf 123709085556881) (lf 123709085556881)) (node (lf 25502367860) (lf 936856484565254164) (lf 25502367860) (lf 25502367860))) (node (node (lf 1252047977422446598) (lf 102265050841116) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 34638576050203) (lf 1130491476527284232) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 8781316786604770230280) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 999917874599149590) (lf 3490077) (lf 3490077))) (node (node (lf 121506840682645) (lf 125351037141032) (lf 121506840682645) (lf 121506840682645)) (node (lf 55531042054213) (lf 134704671129620) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805324288167) (lf 7453340364479616499720) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473749) (lf 999917875270238240) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074117765) (lf 9328836648) (lf 1044957171689521246) (lf 11074117765)) (node (lf 15503515811) (lf 125351037157428) (lf 15503515811) (lf 15503515811)) (node (lf 981896882577490058) (lf 1130512369261789222) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056439) (lf 7305766414088694906892) (lf 2056439) (lf 2056439))) (node (node (lf 1302667) (lf 119855827861590) (lf 1302667) (lf 1302667)) (node (lf 1071961176664260774) (lf 13690912844) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1531287650685304852) (lf 138002669584458) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 17249018081) (lf 1044953870738718740) (lf 17249018081) (lf 17249018081))) (node (node (lf 12416458901) (lf 119857237147676) (lf 12416458901) (lf 12416458901)) (node (lf 12685107373) (lf 134704134160392) (lf 12685107373) (lf 12685107373)) (node (lf 141302345375905) (lf 7231817306008113594376) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244331) (lf 882806692369694746) (lf 3244331) (lf 3244331))) (node (node (lf 4228112407) (lf 16643981352) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 1130511268676403222) (lf 1630279) (lf 1630279)) (node (lf 7047274597) (lf 1071971069651173384) (lf 7047274597) (lf 7047274597)) (node (lf 3440993) (lf 936856485638996004) (lf 3440993) (lf 3440993)))) (node (node (node (lf 40134925950981) (lf 1026915282100977708) (lf 999917877820375110) (lf 40134925950981)) (node (lf 32438747488291) (lf 8043645209526441345082) (lf 32438747488291) (lf 32438747488291)) (node (lf 121510062301325) (lf 134704671309866) (lf 121510062301325) (lf 121510062301325)) (node (lf 2040053) (lf 6124994653782087483412) (lf 2040053) (lf 2040053))) (node (node (lf 270353) (lf 15301927012) (lf 270353) (lf 270353)) (node (lf 3557187603) (lf 14630469718) (lf 3557187603) (lf 3557187603)) (node (lf 52232909905995) (lf 127557845344360) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211529) (lf 8560009908611962896406) (lf 3211529) (lf 3211529))) (node (node (lf 50031738724379) (lf 1116987273641295912) (lf 50031738724379) (lf 50031738724379)) (node (lf 864796144299262110) (lf 747674512212148236) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731139018789) (lf 8560009900915381501960) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 7305649331493499338784) (lf 3391803) (lf 3391803))) (node (node (lf 10625612834976808796176) (lf 9150449846254446313516) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1035937878814244998) (lf 1130511268944838682) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108807751456828358694338600) (lf 936830095748923404) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3441009) (lf 936856485773213734) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 155653) (lf 3424627) (lf 972886382303821862) (lf 155653)) (node (lf 12953329821) (lf 109962706092076) (lf 12953329821) (lf 12953329821)) (node (lf 40136939708425) (lf 138003206062106) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425608) (lf 5903633720499123699724) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9740205152082650513412) (lf 1116987274916986924) (lf 122060287901790) (lf 9740205152082650513412)) (node (lf 102815948431523) (lf 1116994970223018042) (lf 102815948431523) (lf 102815948431523)) (node (lf 8117504253868195217548) (lf 138001461477438) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986798679) (lf 8191029990041315360788) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940553) (lf 15435874315) (lf 14026940553) (lf 14026940553)) (node (lf 12550824083) (lf 16643981398) (lf 12550824083) (lf 12550824083)) (node (lf 12765696388194831515674) (lf 1103512766159634536) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178765) (lf 828753600967917590) (lf 3178765) (lf 3178765))) (node (node (lf 85232590957989897477251082) (lf 5637570600) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691389089) (lf 1103486371706159116) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108474425509) (lf 7453223270889304653832) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244351) (lf 936839992695898144) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597573) (lf 3473789) (lf 1071975469979385898) (lf 1597573)) (node (lf 11476983971) (lf 125355869110316) (lf 11476983971) (lf 11476983971)) (node (lf 128107132035269) (lf 134704671227936) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960527) (lf 972865489837752332) (lf 7449960527) (lf 7449960527))) (node (node (lf 81000833945388945089052676) (lf 12482723851) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460059277) (lf 1116998268757901376) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893198023) (lf 1130512370872401982) (lf 13893198023) (lf 13893198023)) (node (lf 9445854497302812360920) (lf 7305658332095684329492) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1220629) (lf 774704901304713244) (lf 1220629) (lf 1220629)) (node (lf 1107989974287270054) (lf 16443179131) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 53332690034775) (lf 5534689829625983565832) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277079) (lf 8560145016600784257046) (lf 3277079) (lf 3277079))) (node (node (lf 1279039888305635340) (lf 12885426216) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13624729795) (lf 1130491477332590612) (lf 13624729795) (lf 13624729795)) (node (lf 61029808365607) (lf 936842190108573704) (lf 61029808365607) (lf 61029808365607)) (node (lf 3162443) (lf 8191237162221244547104) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630585349) (lf 10470088732) (lf 1044943977549987910) (lf 4630585349)) (node (lf 125355869642914) (lf 1026930672914726964) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829979607107) (lf 134704671260708) (lf 58829979607107) (lf 58829979607107)) (node (lf 1007699) (lf 7453250294686092181516) (lf 1007699) (lf 1007699))) (node (node (lf 647185) (lf 13422362635) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 13422477384) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322190992) (lf 1103509465208782916) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105589) (lf 972886381095862292) (lf 2105589) (lf 2105589))) (node (node (lf 10805764245) (lf 900805693153017884) (lf 10805764245) (lf 10805764245)) (node (lf 105016045559963) (lf 1130496974085505032) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025212113) (lf 828744803935240200) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277089) (lf 828750302701420570) (lf 3277089) (lf 3277089))) (node (node (lf 8117414157133615939724) (lf 704552) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125907840311491) (lf 1130488178931875862) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941383) (lf 8191237149027105013768) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359067) (lf 936839992964333604) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7231862348606289805445) (lf 7113867275) (lf 118761216000062) (lf 7231862348606289805445)) (node (lf 57727112241189) (lf 1026943867054456884) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724082885) (lf 138003206160422) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056403) (lf 972886380558991372) (lf 2056403) (lf 2056403))) (node (node (lf 1695879) (lf 1106006) (lf 1695879) (lf 1695879)) (node (lf 4362444841) (lf 704596) (lf 4362444841) (lf 4362444841)) (node (lf 52232641372183) (lf 1130531063375659082) (lf 52232641372183) (lf 52232641372183)) (node (lf 3187075) (lf 7231817313704694988822) (lf 3187075) (lf 3187075))) (node (node (lf 12416458889) (lf 10469851164) (lf 12416458889) (lf 12416458889)) (node (lf 864795044787617948) (lf 1130525561388253192) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9445746397715736690848) (lf 6051252706886319079432) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3522861) (lf 936856484967907354) (lf 3522861) (lf 3522861))) (node (node (lf 12819112095) (lf 94565113954348) (lf 12819112095) (lf 12819112095)) (node (lf 56630151028807) (lf 134704671146006) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047274537) (lf 5534689831825006821388) (lf 7047274537) (lf 7047274537)) (node (lf 3457381) (lf 828755801064947750) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548871) (lf 3408249) (lf 1044949473900167206) (lf 548871)) (node (lf 15101075617) (lf 94563772039212) (lf 15101075617) (lf 15101075617)) (node (lf 1477237857281687560) (lf 1130493677161185312) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 136355080093896) (lf 936831195260567564) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1138699) (lf 109960223064116) (lf 1071978771601277022) (lf 1138699)) (node (lf 837765199746654346) (lf 119859250413626) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8707854109071898083468) (lf 138001998348358) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2039929) (lf 936833394820726804) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 16644104312) (lf 1812111379) (lf 1812111379)) (node (lf 1387172460461588500) (lf 14630600794) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9224371956933029675210) (lf 5682227753418909384712) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326221) (lf 8191102048734865047574) (lf 3326221) (lf 3326221))) (node (node (lf 120407060603027) (lf 126450682724392) (lf 120407060603027) (lf 120407060603027)) (node (lf 9445602264933595545760) (lf 1130512367516958732) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 128108474179749) (lf 7010510420318724866056) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522881) (lf 8560054950105794822176) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597575) (lf 9060024331) (lf 118760007991358) (lf 1597575)) (node (lf 15235113123) (lf 1116987273641803820) (lf 15235113123) (lf 15235113123)) (node (lf 128106595131529) (lf 1130534359092019232) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040902830) (lf 936838891842076684) (lf 16040902830) (lf 16040902830))) (node (node (lf 112711552868493) (lf 105558888153099) (lf 112711552868493) (lf 112711552868493)) (node (lf 846771849111306380) (lf 119859653066816) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040714439) (lf 134704671473726) (lf 16040714439) (lf 16040714439)) (node (lf 9445854496202495295672) (lf 8560036929110215540756) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10182981046450943836164) (lf 94568469331996) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1107989973884518550) (lf 1130480481410842632) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 12913148743045081579550) (lf 7231790284410349322248) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195163) (lf 936857584211116054) (lf 3195163) (lf 3195163))) (node (node (lf 88521223397517) (lf 1035937872303685672) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235375299) (lf 1130496974890811412) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777123) (lf 891813890416492552) (lf 131407277777123) (lf 131407277777123)) (node (lf 3293515) (lf 972886381901168672) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630683653) (lf 94567328481320) (lf 14497218744) (lf 4630683653)) (node (lf 125355869642884) (lf 1026932871938015284) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291233317385788735498) (lf 1130496976098770982) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 679987) (lf 882806691430170636) (lf 679987) (lf 679987))) (node (node (lf 647215) (lf 1117004867103031372) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 9150611991234194735176) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 138002669551686) (lf 5839167571) (lf 5839167571)) (node (lf 2007277) (lf 8191264177221939052564) (lf 2007277) (lf 2007277))) (node (node (lf 10805764233) (lf 918820091662532636) (lf 10805764233) (lf 10805764233)) (node (lf 102816351084699) (lf 1130507969201946632) (lf 102816351084699) (lf 102816351084699)) (node (lf 141302345490641) (lf 972859992011096072) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211559) (lf 7305649328194964455450) (lf 3211559) (lf 3211559))) (node (node (lf 2214846491) (lf 15033172008) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311429) (lf 1103473178237517846) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870068535266394310) (lf 8781541966586139164680) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490139) (lf 8560054952304818077732) (lf 3490139) (lf 3490139)))) (node (node (node (lf 319495) (lf 1105960) (lf 972888583340376132) (lf 319495)) (node (lf 2751766537) (lf 1117018059967332404) (lf 2751766537) (lf 2751766537)) (node (lf 121509793849541) (lf 1130534359494672422) (lf 121509793849541) (lf 121509793849541)) (node (lf 1728691) (lf 118761215590412) (lf 1728691) (lf 1728691))) (node (node (lf 7600842271574581133446) (lf 14630838362) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362412049) (lf 1117018059967332436) (lf 4362412049) (lf 4362412049)) (node (lf 12618104422856248672278) (lf 138003609157726) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3252619) (lf 6125039690877872898070) (lf 3252619) (lf 3252619))) (node (node (lf 828750302433935496) (lf 94563637493800) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11732417495893935505438) (lf 1103463281961631756) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 7181492323) (lf 7010483398720960593928) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 118761215705114) (lf 3309873) (lf 3309873))) (node (node (lf 14966579355) (lf 7379535393577343860780) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768226848774) (lf 1130534358420930582) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7047258153) (lf 6124985642184786214924) (lf 7047258153) (lf 7047258153)) (node (lf 3228009) (lf 909828290939273254) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 286739) (lf 3506553) (lf 891813892698193962) (lf 286739)) (node (lf 2885984291) (lf 11543429164) (lf 2885984291) (lf 2885984291)) (node (lf 128106595147973) (lf 138001058627616) (lf 128106595147973) (lf 128106595147973)) (node (lf 13355992209000575549514) (lf 828747003226963980) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 614411) (lf 1105972) (lf 614411) (lf 614411)) (node (lf 3020251173) (lf 126456320278586) (lf 3020251173) (lf 3020251173)) (node (lf 7449731147) (lf 13960151163) (lf 7449731147) (lf 7449731147)) (node (lf 206716307144808) (lf 936836693355659284) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 12013707411) (lf 85765396955164) (lf 12013707411) (lf 12013707411)) (node (lf 12416508055) (lf 136354475212896) (lf 12416508055) (lf 12416508055)) (node (lf 9224371956382669815962) (lf 6272523563778688778248) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260687) (lf 909828289865531414) (lf 3260687) (lf 3260687))) (node (node (lf 8043618172539944263818) (lf 102261695397928) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1597507) (lf 134704671064076) (lf 1597507) (lf 1597507)) (node (lf 9003056068993060733092) (lf 936839991085285384) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162439) (lf 118759605141536) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 9060401163) (lf 118760410644548) (lf 1335443)) (node (lf 55528357437477) (lf 900825483422728244) (lf 55528357437477) (lf 55528357437477)) (node (lf 128107668906121) (lf 134702523777060) (lf 128107668906121) (lf 128107668906121)) (node (lf 131407076245678) (lf 7231871351402665394188) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112711552966797) (lf 12886007872) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 9150620994035402981440) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573321) (lf 1130531062570352702) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007675) (lf 114361558532116) (lf 1007675) (lf 1007675))) (node (node (lf 1237015) (lf 8043618171436002656284) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 1130485978969063432) (lf 16711688377) (lf 16711688377)) (node (lf 1008928926708908190) (lf 972858892499451912) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326235) (lf 118761215672342) (lf 3326235) (lf 3326235))) (node (node (lf 103914386186381) (lf 1026932871938015272) (lf 103914386186381) (lf 103914386186381)) (node (lf 55530505150531) (lf 1130507970007253012) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407277777095) (lf 999900281473581064) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375445) (lf 999913477223727136) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074084997) (lf 112155286634507) (lf 122060287705182) (lf 11074084997)) (node (lf 10847144904496058220550) (lf 688180) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8043708269824413548682) (lf 1103489671985922086) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007267) (lf 999900281742016524) (lf 2007267) (lf 2007267))) (node (node (lf 1302673) (lf 136348770959444) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 136352864600136) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 1103509465343000646) (lf 14698569875) (lf 14698569875)) (node (lf 1941693) (lf 1044949472692207636) (lf 1941693) (lf 1941693))) (node (node (lf 14563860617) (lf 1026906483659014172) (lf 14563860617) (lf 14563860617)) (node (lf 9224218816401005428890) (lf 1130512367248523272) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709890896033) (lf 6051225685288554807304) (lf 123709890896033) (lf 123709890896033)) (node (lf 3457321) (lf 972868789312208922) (lf 3457321) (lf 3457321))) (node (node (lf 2080595991) (lf 1117019159478976552) (lf 2080595991) (lf 2080595991)) (node (lf 1026930679425286276) (lf 1103486372377247766) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266164902) (lf 118761215557640) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342687) (lf 118759605174308) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1368199) (lf 837764097751072812) (lf 972888583474593862) (lf 1368199)) (node (lf 10920940888539839889416) (lf 868404) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 121510062301381) (lf 1130512369530224682) (lf 121510062301381) (lf 121510062301381)) (node (lf 958565) (lf 999917873928060940) (lf 958565) (lf 958565))) (node (node (lf 139277) (lf 15033171979) (lf 139277) (lf 139277)) (node (lf 11215908652483279650832) (lf 868436) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 16711885001) (lf 138004682899566) (lf 16711885001) (lf 16711885001)) (node (lf 3449251) (lf 936836693489877014) (lf 3449251) (lf 3449251))) (node (node (lf 972878685320429704) (lf 1026915279751708712) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953575583) (lf 1130491476795719692) (lf 12953575583) (lf 12953575583)) (node (lf 15504007363) (lf 936836692550352904) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 6272631663363885400096) (lf 3473717) (lf 3473717))) (node (node (lf 1318945) (lf 8043645201829859950636) (lf 1318945) (lf 1318945)) (node (lf 127007486173379) (lf 1130496975293464602) (lf 127007486173379) (lf 127007486173379)) (node (lf 8121032745) (lf 7231790286609372577804) (lf 8121032745) (lf 8121032745)) (node (lf 3285391) (lf 1044936279760633894) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 936857585553293354) (lf 1106053)) (node (lf 11208532131) (lf 119858310889516) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614601) (lf 891800695404544032) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676909) (lf 6125039685380314759180) (lf 15906676909) (lf 15906676909))) (node (node (lf 1663115) (lf 1026922978950807610) (lf 1663115) (lf 1663115)) (node (lf 1351104630041640972) (lf 918839882737614912) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027448523) (lf 134705745166440) (lf 14027448523) (lf 14027448523)) (node (lf 141303956185305) (lf 936838892378947604) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14161207443) (lf 1008892084880736284) (lf 14161207443) (lf 14161207443)) (node (lf 12013854871) (lf 136354877866086) (lf 12013854871) (lf 12013854871)) (node (lf 15101305037) (lf 7453115184498247565320) (lf 15101305037) (lf 15101305037)) (node (lf 3227925) (lf 1044936278686892054) (lf 3227925) (lf 3227925))) (node (node (lf 18143888236565) (lf 1026926274868150312) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 1103464382010146836) (lf 13356277955) (lf 13356277955)) (node (lf 57731273482311) (lf 828755799051681800) (lf 57731273482311) (lf 57731273482311)) (node (lf 3293511) (lf 8560145022098342395936) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1089541) (lf 918820094950866972) (lf 909835988728627270) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 1116998268757737524) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8560262142083443769480) (lf 1103490771363348516) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 974947) (lf 972868788372684812) (lf 974947) (lf 974947))) (node (node (lf 7527046286980976582794) (lf 1026930675263766600) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 385063) (lf 136352327729216) (lf 385063) (lf 385063)) (node (lf 123709085524113) (lf 138002669535300) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105595) (lf 972885281584218132) (lf 2105595) (lf 2105595))) (node (node (lf 10256777031044682629126) (lf 7379562406379015110684) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11585104751532957909034) (lf 1103472077786349576) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 23623114846) (lf 5682272789415183171592) (lf 23623114846) (lf 23623114846)) (node (lf 3522845) (lf 1044953870872936470) (lf 3522845) (lf 3522845))) (node (node (lf 103914386137229) (lf 7114227752) (lf 103914386137229) (lf 103914386137229)) (node (lf 55531042086981) (lf 1103509461987557396) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608413863) (lf 936853185225015304) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490133) (lf 1044953871544025120) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221601413) (lf 119855827861544) (lf 1071984267011932264) (lf 13221601413)) (node (lf 15503581351) (lf 704564) (lf 15503581351) (lf 15503581351)) (node (lf 981897982089117834) (lf 1130514568285077542) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023651) (lf 7305793435686459179020) (lf 2023651) (lf 2023651))) (node (node (lf 1433739) (lf 123154362794070) (lf 1433739) (lf 1433739)) (node (lf 3154485289) (lf 123158993305676) (lf 3154485289) (lf 3154485289)) (node (lf 1531287650685190164) (lf 134704671572042) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 17249018049) (lf 8560289130689348747284) (lf 17249018049) (lf 17249018049))) (node (node (lf 14563942549) (lf 123155772080156) (lf 14563942549) (lf 14563942549)) (node (lf 12685107357) (lf 138002669043720) (lf 12685107357) (lf 12685107357)) (node (lf 9445746397716005191888) (lf 7453178234893030866952) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3260715) (lf 891813891624452122) (lf 3260715) (lf 3260715))) (node (node (lf 6375596055) (lf 864785690750517292) (lf 6375596055) (lf 6375596055)) (node (lf 43435608825923) (lf 1130512368188047382) (lf 43435608825923) (lf 43435608825923)) (node (lf 66527500755045) (lf 999917873659625480) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490145) (lf 972886382169604132) (lf 3490145) (lf 3490145)))) (node (node (node (lf 40134926016521) (lf 1026915282369413164) (lf 1044953874094161990) (lf 40134926016521)) (node (lf 90067113590792198824411146) (lf 864793390150582330) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323533) (lf 1130525563669954602) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007269) (lf 7231799298206673846292) (lf 2007269) (lf 2007269))) (node (node (lf 9731940489) (lf 15301640203) (lf 9731940489) (lf 9731940489)) (node (lf 1532083) (lf 15301640278) (lf 1532083) (lf 1532083)) (node (lf 52232909840411) (lf 134706148081774) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 828752501456273430) (lf 3227913) (lf 3227913))) (node (node (lf 50031738740763) (lf 11543085096) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581121) (lf 1130494775330652172) (lf 1581121) (lf 1581121)) (node (lf 13134604255219359170628) (lf 6125057697579801018376) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3440955) (lf 936838893184253984) (lf 3440955) (lf 3440955))) (node (node (lf 10625756950164884652048) (lf 105564659515436) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1035941177416278150) (lf 1103490770692259866) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136904835916005) (lf 972858892767887372) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457393) (lf 972885282792177702) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 286725) (lf 3506547) (lf 936859784308146214) (lf 286725)) (node (lf 15100813469) (lf 8412634126500250615852) (lf 15100813469) (lf 15100813469)) (node (lf 57729259986953) (lf 1130525562596212762) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355080093924) (lf 6124994649384040972300) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 9740205152083120300038) (lf 11543830572) (lf 127557846040680) (lf 9740205152083120300038)) (node (lf 102816082649251) (lf 12482936890) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707800064226900869260) (lf 134703329247300) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16712130791) (lf 8559964871516177481748) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027071633) (lf 15436177510) (lf 14027071633) (lf 14027071633)) (node (lf 1387172460461703204) (lf 125358956118106) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 121510733373595) (lf 1130534363923857512) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195149) (lf 7231871356900223533078) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897410068490) (lf 5771788328) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 141300197744801) (lf 1130507969470382092) (lf 141300197744801) (lf 141300197744801)) (node (lf 125909316706469) (lf 972867688592605192) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277119) (lf 972868789714862112) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1138823) (lf 3506557) (lf 882809992917844030) (lf 1138823)) (node (lf 12013854883) (lf 1035922479409578028) (lf 12013854883) (lf 12013854883)) (node (lf 114912455598217) (lf 138003206111264) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927727) (lf 8191075021639542636556) (lf 7449927727) (lf 7449927727))) (node (node (lf 81000834017446539126980612) (lf 12483387450) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 12885590080) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 1130514569895690302) (lf 14966972619) (lf 14966972619)) (node (lf 9445854497302812360888) (lf 936839991890591764) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 29139004465171) (lf 7084324429206577840156) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107989974287270038) (lf 16443441275) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 105784551419033653416149022) (lf 5903624711100845686792) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293463) (lf 936856484699471894) (lf 3293463) (lf 3293463))) (node (node (lf 1279038238836817932) (lf 918844280247222312) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161600707) (lf 1130493676355878932) (lf 14161600707) (lf 14161600707)) (node (lf 65428391780391) (lf 8191120055436793167880) (lf 65428391780391) (lf 65428391780391)) (node (lf 3195211) (lf 8560172043696106668064) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409392645) (lf 10469212171) (lf 1071965575314260038) (lf 1409392645)) (node (lf 1026915284114751620) (lf 13422362676) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99739700883462732043010058) (lf 1130525563267301412) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007667) (lf 972870987395973132) (lf 1007667) (lf 1007667))) (node (node (lf 253963) (lf 112159246417996) (lf 253963) (lf 253963)) (node (lf 7449468971) (lf 119860189937736) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322158224) (lf 1130534361507938372) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105581) (lf 8191246162823429537812) (lf 2105581) (lf 2105581))) (node (node (lf 10134659209) (lf 8043681221830785957916) (lf 10134659209) (lf 10134659209)) (node (lf 103916399583387) (lf 134702523547656) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025179345) (lf 7231799291609604079624) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293473) (lf 7010483408616565243930) (lf 3293473) (lf 3293473))) (node (node (lf 8117414155484147122316) (lf 119853881704488) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907840344261) (lf 1103469879702585366) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805726941351) (lf 936857583271591944) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391835) (lf 972868789983297572) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1105927) (lf 9329000488) (lf 1071975471321563198) (lf 1105927)) (node (lf 2751782921) (lf 123152416636980) (lf 2751782921) (lf 2751782921)) (node (lf 121510062301387) (lf 1130525563401519142) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056371) (lf 8560181039900245147660) (lf 2056371) (lf 2056371))) (node (node (lf 1433759) (lf 704523) (lf 1433759) (lf 1433759)) (node (lf 368681) (lf 14630469716) (lf 368681) (lf 368681)) (node (lf 65427317907479) (lf 1130534361910591562) (lf 65427317907479) (lf 65427317907479)) (node (lf 3195139) (lf 7305604289999667413014) (lf 3195139) (lf 3195139))) (node (node (lf 14563942537) (lf 136349911810076) (lf 14563942537) (lf 14563942537)) (node (lf 1564735) (lf 1103509461182251016) (lf 1564735) (lf 1564735)) (node (lf 9445746396616225063072) (lf 6125039683181291503624) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3178801) (lf 7453376403172240179226) (lf 3178801) (lf 3178801))) (node (node (lf 14966595743) (lf 1116987273641361452) (lf 14966595743) (lf 14966595743)) (node (lf 56630687899719) (lf 138003206029334) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273269289) (lf 5682263784414951669772) (lf 57731273269289) (lf 57731273269289)) (node (lf 3506533) (lf 855785095410728998) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 155659) (lf 3424633) (lf 999917875672891430) (lf 155659)) (node (lf 8265006124671624773776) (lf 1116987273641623596) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1477237857281671176) (lf 1130494776672829472) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 136355080077512) (lf 972859992279531532) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 106507) (lf 112155286732811) (lf 106507) (lf 106507)) (node (lf 837764100167843978) (lf 123157785346106) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1695823) (lf 138002266783818) (lf 1695823) (lf 1695823)) (node (lf 1693419988264583272) (lf 8191048004439824875540) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1812127763) (lf 16643981323) (lf 1812127763) (lf 1812127763)) (node (lf 12416606375) (lf 136354072559706) (lf 12416606375) (lf 12416606375)) (node (lf 9224371956933029675162) (lf 5903588682303826657288) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162383) (lf 936842191048097814) (lf 3162383) (lf 3162383))) (node (node (lf 120409073885339) (lf 136347495333928) (lf 120409073885339) (lf 120409073885339)) (node (lf 1153027620231151776) (lf 1130514566540247052) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 130307497435301) (lf 7231871349203642138632) (lf 130307497435301) (lf 130307497435301)) (node (lf 3547567) (lf 882806692772347936) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 105562176487435) (lf 891820490707484740) (lf 1204363)) (node (lf 8338730055520019054755) (lf 11543593004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107668971721) (lf 1103473179177041956) (lf 128107668971721) (lf 128107668971721)) (node (lf 131407076245678) (lf 972867688861040652) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 95118293049477) (lf 1035933476740448320) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062952877763674276) (lf 123158187999296) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040845519) (lf 138003206357054) (lf 16040845519) (lf 16040845519)) (node (lf 2056315) (lf 936842190913880084) (lf 2056315) (lf 2056315))) (node (node (lf 10537312403) (lf 1026906483658752028) (lf 10537312403) (lf 10537312403)) (node (lf 1581241) (lf 1103463281693196296) (lf 1581241) (lf 1581241)) (node (lf 123160269373646) (lf 7305577260705321746440) (lf 123160269373646) (lf 123160269373646)) (node (lf 3244315) (lf 972886381230080022) (lf 3244315) (lf 3244315))) (node (node (lf 103914654638235) (lf 1117002666804314152) (lf 103914654638235) (lf 103914654638235)) (node (lf 8338874188302428700867) (lf 134702523645972) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608643271) (lf 909828288926007304) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342667) (lf 8560181050895361425440) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630814725) (lf 3489988619) (lf 122059750834270) (lf 4630814725)) (node (lf 1368103) (lf 13690830900) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 134702523793446) (lf 120410416455883) (lf 120410416455883)) (node (lf 111830139851395718072385586) (lf 891813890684928012) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81605370723245044590002182) (lf 13690830859) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 125357748158536) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 134704671539270) (lf 6107603027) (lf 6107603027)) (node (lf 2007261) (lf 8560199058696801173524) (lf 2007261) (lf 2007261))) (node (node (lf 12416458903) (lf 918820093004709916) (lf 12416458903) (lf 12416458903)) (node (lf 9224227824150620029098) (lf 1103489669972656136) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025113761) (lf 8191029983444245594120) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227943) (lf 828753601236353050) (lf 3227943) (lf 3227943))) (node (node (lf 2214846487) (lf 1035953265466703912) (lf 2214846487) (lf 2214846487)) (node (lf 1026932878649893058) (lf 1130494776001740822) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9076870068535266394278) (lf 936859782294880264) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539291) (lf 882806693040783396) (lf 3539291) (lf 3539291)))) (node (node (node (lf 581639) (lf 1138728) (lf 118761216049220) (lf 581639)) (node (lf 7046766629) (lf 15301640244) (lf 7046766629) (lf 7046766629)) (node (lf 130305886871749) (lf 138001058709546) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224480056518695862450) (lf 999913475881549836) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187857) (lf 14630469643) (lf 1187857) (lf 1187857)) (node (lf 532521) (lf 15301640276) (lf 532521) (lf 532521)) (node (lf 136904298930377) (lf 134705745363048) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260675) (lf 7010483406417541988374) (lf 3260675) (lf 3260675))) (node (node (lf 972865490509791368) (lf 94563771711528) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1432179870104141854) (lf 666609718919331852) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 15504023779) (lf 7231844327605877866504) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 1044949473094860826) (lf 3375413) (lf 3375413))) (node (node (lf 12819095703) (lf 8043618180232095678508) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768159698950) (lf 1130491477735243802) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500738633) (lf 6272559594774731063308) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359083) (lf 114361558679590) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548883) (lf 3539321) (lf 1044936280029069354) (lf 548883)) (node (lf 3422855203) (lf 8486484153190006341676) (lf 3422855203) (lf 3422855203)) (node (lf 110514274869385) (lf 1130507970812559392) (lf 110514274869385) (lf 110514274869385)) (node (lf 13355992209000575549482) (lf 7305604284502109274124) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 1155211) (lf 425995) (lf 1155211) (lf 1155211)) (node (lf 3020251149) (lf 12483117114) (lf 3020251149) (lf 3020251149)) (node (lf 6375989319) (lf 16846028984) (lf 6375989319) (lf 6375989319)) (node (lf 141303956300009) (lf 8191075026037589147668) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14161191059) (lf 837755296490520604) (lf 14161191059) (lf 14161191059)) (node (lf 16577405095) (lf 9150621013826612281444) (lf 16577405095) (lf 16577405095)) (node (lf 15101305051) (lf 828739306377019400) (lf 15101305051) (lf 15101305051)) (node (lf 3293455) (lf 114361558548502) (lf 3293455) (lf 3293455))) (node (node (lf 8043618171440365453450) (lf 12482723880) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4765294659) (lf 1130525561656688652) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 972868788104249352) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211591) (lf 999900283084193824) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 774704907143184412) (lf 999906881764573252) (lf 1597587)) (node (lf 55528894308389) (lf 105558753935412) (lf 55528894308389) (lf 55528894308389)) (node (lf 7969930299079227113608) (lf 101166076616740) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 909417) (lf 7305658327697637818380) (lf 909417) (lf 909417))) (node (node (lf 6346382602072256233604) (lf 12885426187) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062952877763625100) (lf 126456722931776) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 123709085556937) (lf 1130534361105285182) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056411) (lf 7305766418486741418004) (lf 2056411) (lf 2056411))) (node (node (lf 1252017190627065862) (lf 837755299711893532) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1531963) (lf 1130488177992351752) (lf 1531963) (lf 1531963)) (node (lf 123160269275294) (lf 8191020976244990836744) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391773) (lf 999913476552638486) (lf 3391773) (lf 3391773))) (node (node (lf 121506572230797) (lf 1117004865827602472) (lf 121506572230797) (lf 121506572230797)) (node (lf 46734412161093) (lf 1103489670777962516) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777063) (lf 1044936277747367944) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391829) (lf 1044949473497514016) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221568645) (lf 9060384808) (lf 127557845844072) (lf 13221568645)) (node (lf 10847144907794660253702) (lf 119852807929908) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 927853687049044106) (lf 1130511269750145062) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007251) (lf 1044936278015803404) (lf 2007251) (lf 2007251))) (node (node (lf 1433745) (lf 1106004) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 1117004865827668044) (lf 16040452263) (lf 16040452263)) (node (lf 119860928987282) (lf 1130534361642156102) (lf 119860928987282) (lf 119860928987282)) (node (lf 1810621) (lf 1071971070456479764) (lf 1810621) (lf 1810621))) (node (node (lf 14564139159) (lf 10469670940) (lf 14564139159) (lf 14564139159)) (node (lf 9224227823600260169882) (lf 1103492968507588616) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345441489) (lf 6272586614173472079880) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162411) (lf 7305676349792728727578) (lf 3162411) (lf 3162411))) (node (node (lf 4228112411) (lf 15435874344) (lf 4228112411) (lf 4228112411)) (node (lf 1026932878448541828) (lf 1130507970141470742) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870067985174806694) (lf 999913475613114376) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375457) (lf 1044936279626416164) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1630343) (lf 94567060373548) (lf 118761216065606) (lf 1630343)) (node (lf 1400875) (lf 16643981364) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 1130514568553513002) (lf 130306155323589) (lf 130306155323589)) (node (lf 958549) (lf 5903633724897170210836) (lf 958549) (lf 958549))) (node (node (lf 2214731785) (lf 125353654567012) (lf 2214731785) (lf 2214731785)) (node (lf 3959857203) (lf 16643981396) (lf 3959857203) (lf 3959857203)) (node (lf 136354476007624) (lf 134705074339934) (lf 136354476007624) (lf 136354476007624)) (node (lf 3482023) (lf 972865490508840982) (lf 3482023) (lf 3482023))) (node (node (lf 972878685320413320) (lf 1035922479140667432) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12819325103) (lf 1130493675819008012) (lf 12819325103) (lf 12819325103)) (node (lf 15504007331) (lf 972865489569316872) (lf 15504007331) (lf 15504007331)) (node (lf 3522869) (lf 828752502127362080) (lf 3522869) (lf 3522869))) (node (node (lf 53328528777233) (lf 8412580083304722071596) (lf 53328528777233) (lf 53328528777233)) (node (lf 927851487757353094) (lf 138001058578458) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7047028777) (lf 7305577262904345001996) (lf 7047028777) (lf 7047028777)) (node (lf 3375473) (lf 1071957877524906022) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 972886382572257322) (lf 1138821)) (node (lf 11476967587) (lf 8412724198492798189612) (lf 11476967587) (lf 11476967587)) (node (lf 119310502125705) (lf 1130512368859136032) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906480301) (lf 828750301761896460) (lf 15906480301) (lf 15906480301))) (node (node (lf 1155085) (lf 102263910383674) (lf 1155085) (lf 1155085)) (node (lf 103915460059301) (lf 8412634137495366893632) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448519) (lf 138004280049768) (lf 14027448519) (lf 14027448519)) (node (lf 141303956185273) (lf 8191093040436098662420) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013756563) (lf 1026906483658653724) (lf 12013756563) (lf 12013756563)) (node (lf 12819161239) (lf 16643981418) (lf 12819161239) (lf 12819161239)) (node (lf 15101304989) (lf 936825697433911304) (lf 15101304989) (lf 15101304989)) (node (lf 3162391) (lf 1071957876451164182) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236557) (lf 1035933474257109032) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 1130485979774369812) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616135) (lf 7010528434717234380808) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342663) (lf 7305793446681575456800) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 85770967351324) (lf 114362498351174) (lf 872488965)) (node (lf 125905692565667) (lf 12885426228) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 1130514568150859812) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 8191102043237306908684) (lf 974931) (lf 974931))) (node (node (lf 7527046286980775231620) (lf 109960223342664) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 516143) (lf 1026930672914825288) (lf 516143) (lf 516143)) (node (lf 1008921229322191048) (lf 134704671522884) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056429) (lf 8191237155624174780436) (lf 2056429) (lf 2056429))) (node (node (lf 1237139) (lf 8043645193033766928412) (lf 1237139) (lf 1237139)) (node (lf 11585104751532957909018) (lf 1130493675550572552) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 193520556818464) (lf 5903633718300100444168) (lf 193520556818464) (lf 193520556818464)) (node (lf 3178785) (lf 1071975468637208598) (lf 3178785) (lf 3178785))) (node (node (lf 6936696433977169445004) (lf 136347495596072) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 97926090784102505085681668) (lf 1130531059751780372) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143526599) (lf 7453367386077380771848) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539285) (lf 1071975469308297248) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074183301) (lf 123154362794024) (lf 936857586895470654) (lf 11074183301)) (node (lf 1035923583015338118) (lf 119853881704500) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 134704134406182) (lf 1679437) (lf 1679437)) (node (lf 2023635) (lf 936856484028383244) (lf 2023635) (lf 2023635))) (node (node (lf 1695883) (lf 125353654517846) (lf 1695883) (lf 1695883)) (node (lf 4362461229) (lf 13691076684) (lf 4362461229) (lf 4362461229)) (node (lf 52232641470535) (lf 138003206455370) (lf 52232641470535) (lf 52232641470535)) (node (lf 17248821441) (lf 5903651740395191353366) (lf 17248821441) (lf 17248821441))) (node (node (lf 12416360585) (lf 9150611967044938924060) (lf 12416360585) (lf 12416360585)) (node (lf 12953559213) (lf 134704671031304) (lf 12953559213) (lf 12953559213)) (node (lf 8302034753247350751392) (lf 936833394015420424) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3309867) (lf 114361558581274) (lf 3309867) (lf 3309867))) (node (node (lf 6375858207) (lf 94563637559340) (lf 6375858207) (lf 6375858207)) (node (lf 47833655337027) (lf 1130514567211335702) (lf 47833655337027) (lf 47833655337027)) (node (lf 57731273498665) (lf 1044953869933412360) (lf 57731273498665) (lf 57731273498665)) (node (lf 3514795) (lf 118761215787044) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740061023700435124228) (lf 1035922481624170540) (lf 1071975471858434118) (lf 9740061023700435124228)) (node (lf 90068884478223274941366282) (lf 105565599039546) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793800333) (lf 1103509463463952426) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023543) (lf 7305586274501646270484) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 15301959780) (lf 10805715085) (lf 10805715085)) (node (lf 1466531) (lf 126450951569494) (lf 1466531) (lf 1466531)) (node (lf 50033349713947) (lf 138004682965102) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260681) (lf 936838892513165334) (lf 3260681) (lf 3260681))) (node (node (lf 50031738707987) (lf 105557411659816) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362592289) (lf 1130496974353940492) (lf 4362592289) (lf 4362592289)) (node (lf 13134604255219359170596) (lf 6272631650169745866760) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3506491) (lf 828753601639006240) (lf 3506491) (lf 3506491))) (node (node (lf 10625756967207516225552) (lf 900814489111822380) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1035941177349128326) (lf 1130512368456482842) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608659657) (lf 8191020978444014092300) (lf 128108608659657) (lf 128108608659657)) (node (lf 3482023) (lf 8191237165519779430438) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 118761215803430) (lf 548869)) (node (lf 106113677893777) (lf 8486421102795223040044) (lf 106113677893777) (lf 106113677893777)) (node (lf 57729259970569) (lf 1130531060154433562) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 7231799293808627335180) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 13490069641) (lf 11543085067) (lf 130856380924014) (lf 13490069641)) (node (lf 6862972516324592599178) (lf 8265123232001670463546) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132620) (lf 134703463465030) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2040055) (lf 828747003763834900) (lf 2040055) (lf 2040055))) (node (node (lf 1204243) (lf 136348770959466) (lf 1204243) (lf 1204243)) (node (lf 1387172460461703188) (lf 126458467762266) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245001371) (lf 5460866824533992112136) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 936839992024809494) (lf 3244301) (lf 3244301))) (node (node (lf 102815008792731) (lf 123151745187880) (lf 102815008792731) (lf 102815008792731)) (node (lf 869299194305118368) (lf 1130511268005314572) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 130307766132933) (lf 6272640657369000624136) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309887) (lf 8560036935707285307424) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1204359) (lf 3539325) (lf 891817192172601406) (lf 1204359)) (node (lf 15235080355) (lf 9150620983040286703660) (lf 15235080355) (lf 15235080355)) (node (lf 128107668906181) (lf 1130525562998865952) (lf 128107668906181) (lf 128107668906181)) (node (lf 61030076833839) (lf 6125057699778824273932) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 81000834017453136398098442) (lf 105558753935371) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 103915460010125) (lf 12885606464) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714443) (lf 134704134602814) (lf 16040714443) (lf 16040714443)) (node (lf 9445854497302812229816) (lf 972868788909555732) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 46732801187861) (lf 8412490002516081475612) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107986675349635222) (lf 138003608412254) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 12913153249393756454942) (lf 6124985639985762959368) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326231) (lf 972885281718435862) (lf 3326231) (lf 3326231))) (node (node (lf 1279039888305586188) (lf 109956800512040) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15235342531) (lf 1103473178103300116) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 855785093397463048) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244363) (lf 7453376406470775062560) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483134469) (lf 94567060045864) (lf 114362766786634) (lf 2483134469)) (node (lf 125355399856260) (lf 112155823800372) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291179273090748661770) (lf 1103509463061299236) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811091) (lf 8191120057635816423436) (lf 811091) (lf 811091))) (node (node (lf 385055) (lf 1026932874287022156) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 1008916274808094792) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229187940496) (lf 1130514570432561222) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105565) (lf 8560181044298291658772) (lf 2105565) (lf 2105565))) (node (node (lf 12416376981) (lf 8265042150715703230492) (lf 12416376981) (lf 12416376981)) (node (lf 105015911276715) (lf 138001058430984) (lf 105015911276715) (lf 105015911276715)) (node (lf 141302345490649) (lf 7453160220494521352200) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195173) (lf 7305631313796454940698) (lf 3195173) (lf 3195173))) (node (node (lf 8117414157133615890572) (lf 14630469672) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 112713432342661) (lf 1130491477466808342) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407143297191) (lf 972886380290555912) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440987) (lf 828755800930730020) (lf 3440987) (lf 3440987)))) (node (node (node (lf 73735) (lf 136348502523944) (lf 972886384317087812) (lf 73735)) (node (lf 7046766631) (lf 1117015860944044084) (lf 7046766631) (lf 7046766631)) (node (lf 130306155323595) (lf 1103509463195516966) (lf 130306155323595) (lf 130306155323595)) (node (lf 1859795) (lf 972888579582279692) (lf 1859795) (lf 1859795))) (node (node (lf 1695903) (lf 119856096428122) (lf 1695903) (lf 1695903)) (node (lf 4362444817) (lf 1117015860944044116) (lf 4362444817) (lf 4362444817)) (node (lf 65426780905495) (lf 16443441360) (lf 65426780905495) (lf 65426780905495)) (node (lf 3219847) (lf 972862191973908502) (lf 3219847) (lf 3219847))) (node (node (lf 14564139169) (lf 864785690750451752) (lf 14564139169) (lf 14564139169)) (node (lf 35738356244527) (lf 1130534357481406472) (lf 35738356244527) (lf 35738356244527)) (node (lf 7181475939) (lf 6272613635771236352008) (lf 7181475939) (lf 7181475939)) (node (lf 3211569) (lf 972886381498515482) (lf 3211569) (lf 3211569))) (node (node (lf 10671579287) (lf 11543150636) (lf 10671579287) (lf 10671579287)) (node (lf 98530627489893313900199942) (lf 1130525562327777302) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121032805) (lf 5903624713299868942348) (lf 8121032805) (lf 8121032805)) (node (lf 3539301) (lf 882806693175001126) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 286731) (lf 3449251) (lf 1044953871946678310) (lf 286731)) (node (lf 1335331) (lf 11543412780) (lf 1335331) (lf 1335331)) (node (lf 114912455614661) (lf 1130496975696117792) (lf 114912455614661) (lf 114912455614661)) (node (lf 61030076801099) (lf 8191029985643268849676) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 221195) (lf 125351036878859) (lf 221195) (lf 221195)) (node (lf 837765199679471754) (lf 125356808634426) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5302214727) (lf 13960151157) (lf 5302214727) (lf 5302214727)) (node (lf 1693419988264583272) (lf 828750302298767380) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3422740499) (lf 16644137080) (lf 3422740499) (lf 3422740499)) (node (lf 12819308711) (lf 126458870415456) (lf 12819308711) (lf 12819308711)) (node (lf 9224371956933029609626) (lf 6051162634893771505672) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211535) (lf 882806692101259286) (lf 3211535) (lf 3211535))) (node (node (lf 6862900449933387776138) (lf 426024) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1153027620231119008) (lf 134704134193164) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9003074085041039229124) (lf 7305658325498614562824) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178821) (lf 891813892027105312) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335435) (lf 112159246352395) (lf 909834889216999492) (lf 1335435)) (node (lf 1351717) (lf 136350985551916) (lf 1351717) (lf 1351717)) (node (lf 119311039013001) (lf 1130494776941264932) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040706222) (lf 8560027917512914272268) (lf 16040706222) (lf 16040706222))) (node (node (lf 112710479093893) (lf 105560230330379) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062944631225090188) (lf 1026926275271098432) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912858317001) (lf 1130525565012131902) (lf 114912858317001) (lf 114912858317001)) (node (lf 1007723) (lf 882806691967041556) (lf 1007723) (lf 1007723))) (node (node (lf 10537312389) (lf 85769020932124) (lf 10537312389) (lf 10537312389)) (node (lf 16711688377) (lf 1130484879457419272) (lf 16711688377) (lf 16711688377)) (node (lf 1008928926708908190) (lf 7453151213295266594824) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277083) (lf 8191246163922941165590) (lf 3277083) (lf 3277083))) (node (node (lf 86322065875085) (lf 13422362664) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 138001058529300) (lf 1613893) (lf 1613893)) (node (lf 128108608643239) (lf 114361558433800) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375437) (lf 936859783905493024) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9463472261) (lf 102263909990440) (lf 127557308973160) (lf 9463472261)) (node (lf 10846892702916925472774) (lf 125351037141044) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 120410282221763) (lf 138001058676774) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023669) (lf 909828289194442764) (lf 2023669) (lf 2023669))) (node (node (lf 1187979) (lf 9060401236) (lf 1187979) (lf 1187979)) (node (lf 12819226795) (lf 126457259802696) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 138003206422598) (lf 6107619411) (lf 6107619411)) (node (lf 2007229) (lf 118761215655956) (lf 2007229) (lf 2007229))) (node (node (lf 14563942551) (lf 9150503880653881835548) (lf 14563942551) (lf 14563942551)) (node (lf 9224227824150620029082) (lf 1130511267736879112) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345490593) (lf 8559964864919107715080) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260711) (lf 7305658335394219212826) (lf 3260711) (lf 3260711))) (node (node (lf 4228128799) (lf 1117018059967332392) (lf 4228128799) (lf 4228128799)) (node (lf 918844288368394372) (lf 1130496975025029142) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8781695141208057757862) (lf 972888579313844232) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3277151) (lf 891813892295540772) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1122439) (lf 94567060111404) (lf 999913479639646276) (lf 1122439)) (node (lf 57727112224777) (lf 15435874356) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713566560397) (lf 1130507971483648042) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007157) (lf 1044949472155336716) (lf 2007157) (lf 2007157))) (node (node (lf 1140957193) (lf 1117015862219309152) (lf 1140957193) (lf 1140957193)) (node (lf 335889) (lf 15435874388) (lf 335889) (lf 335889)) (node (lf 15101272265) (lf 138004280246376) (lf 15101272265) (lf 15101272265)) (node (lf 3285391) (lf 7231844335302459260950) (lf 3285391) (lf 3285391))) (node (node (lf 972878685320429716) (lf 981879282806915112) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1432179320012783646) (lf 1130484879725854732) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 15369789635) (lf 7305631303900850290696) (lf 15369789635) (lf 15369789635)) (node (lf 3391797) (lf 1071971070859132954) (lf 3391797) (lf 3391797))) (node (node (lf 14966579351) (lf 7379562415175108132908) (lf 14966579351) (lf 14966579351)) (node (lf 127007083520195) (lf 1130493676758532122) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500738601) (lf 828743704692031500) (lf 66527500738601) (lf 66527500738601)) (node (lf 3441003) (lf 118759605190694) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548899) (lf 3187075) (lf 1071957877793341482) (lf 548899)) (node (lf 6644080675) (lf 981879283881033772) (lf 6644080675) (lf 6644080675)) (node (lf 119311039013063) (lf 1130511269347491872) (lf 119311039013063) (lf 119311039013063)) (node (lf 13355992207350703931434) (lf 7453178237092054122508) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 1269899) (lf 1138740) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 136351925076026) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 16443441336) (lf 7449731143) (lf 7449731143)) (node (lf 141303956299993) (lf 6125057704176870785044) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10403111059) (lf 85767544438812) (lf 10403111059) (lf 10403111059)) (node (lf 12819259559) (lf 15301689444) (lf 12819259559) (lf 12819259559)) (node (lf 14832853197) (lf 7231754255613330292744) (lf 14832853197) (lf 14832853197)) (node (lf 3326223) (lf 118759605059606) (lf 3326223) (lf 3326223))) (node (node (lf 8043618172539877081226) (lf 105558753935400) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033730115) (lf 1103509461450686476) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041038983332) (lf 8560036922513145774088) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227975) (lf 7305766425083811184672) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597603) (lf 85765396856843) (lf 1044942878038360132) (lf 1597603)) (node (lf 55528894341157) (lf 1026926274868150324) (lf 55528894341157) (lf 55528894341157)) (node (lf 8560226109437932765320) (lf 138001058660388) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 24696963176) (lf 7453232280287582666764) (lf 24696963176) (lf 24696963176))) (node (node (lf 7526974222789667537028) (lf 918844284206678088) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 1116998268758081600) (lf 1433647) (lf 1433647)) (node (lf 114912724066449) (lf 1103490773510832196) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056379) (lf 7305793440084505690132) (lf 2056379) (lf 2056379))) (node (node (lf 10256777031044682629126) (lf 9150422815860589019164) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638576115739) (lf 1103469878763061256) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610177917086) (lf 8559955857719852957704) (lf 122610177917086) (lf 122610177917086)) (node (lf 3440925) (lf 1044949472826425366) (lf 3440925) (lf 3440925))) (node (node (lf 88521223348365) (lf 13690830888) (lf 88521223348365) (lf 88521223348365)) (node (lf 55530505183301) (lf 138002669142036) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805324288199) (lf 1071957875511640072) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424597) (lf 1071971071261786144) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10000375941) (lf 9060401192) (lf 130856380727406) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 123151745466420) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981897982156300426) (lf 1103490771497566246) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007219) (lf 1071957875780075532) (lf 2007219) (lf 2007219))) (node (node (lf 1695889) (lf 688139) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 13690896460) (lf 16040583343) (lf 16040583343)) (node (lf 1531287650685304900) (lf 134704134701130) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 9445858999802391134396) (lf 999917874464931860) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 10805747849) (lf 10469687324) (lf 10805747849) (lf 10805747849)) (node (lf 12953559227) (lf 1130514566271811592) (lf 12953559227) (lf 12953559227)) (node (lf 123709622460577) (lf 828747002958528520) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195179) (lf 936842191316533274) (lf 3195179) (lf 3195179))) (node (node (lf 6375596059) (lf 868392) (lf 6375596059) (lf 6375596059)) (node (lf 1026932878649892996) (lf 1103489670912180246) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1908841) (lf 1044949471886901256) (lf 1908841) (lf 1908841)) (node (lf 3408225) (lf 1071957877390688292) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122313) (lf 94567060389932) (lf 999913479773864006) (lf 1122313)) (node (lf 58827831877675) (lf 7379562422871689527354) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724033677) (lf 138002669322282) (lf 114912724033677) (lf 114912724033677)) (node (lf 958517) (lf 6051207677487115059220) (lf 958517) (lf 958517))) (node (node (lf 139273) (lf 1117018061242564708) (lf 139273) (lf 139273)) (node (lf 3557187619) (lf 119853881704534) (lf 3557187619) (lf 3557187619)) (node (lf 1794139) (lf 134705745428584) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 8191075027137100775446) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 94565113888808) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 747674511809495052) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 8191075019440519381000) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 7010501426313609642016) (lf 3359035) (lf 3359035))) (node (node (lf 53330676293661) (lf 8486367059599694495788) (lf 53330676293661) (lf 53330676293661)) (node (lf 8486430125394151096454) (lf 1130507970409906202) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500509225) (lf 7453151215494289850380) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408241) (lf 972881984257245222) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 936859784576581674) (lf 1204357)) (node (lf 12013838499) (lf 123156845821996) (lf 12013838499) (lf 12013838499)) (node (lf 128106595147913) (lf 1130514567882424352) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 7305631306099873546252) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 1116994971498381370) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 981890277923520576) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 138004682702958) (lf 14966989007) (lf 14966989007)) (node (lf 141303956054201) (lf 828753600833699860) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161240211) (lf 1116978477548240924) (lf 14161240211) (lf 14161240211)) (node (lf 16577257623) (lf 134700107522068) (lf 16577257623) (lf 16577257623)) (node (lf 14832738461) (lf 972854494452875272) (lf 14832738461) (lf 14832738461)) (node (lf 3211543) (lf 936853186164539414) (lf 3211543) (lf 3211543))) (node (node (lf 15944730714125) (lf 105560230330408) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 1130488178797658132) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616103) (lf 7305676339897124077576) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408201) (lf 936856485370560544) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1409359877) (lf 85770967367708) (lf 118760544862278) (lf 1409359877)) (node (lf 125905692565637) (lf 918844280247222324) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 134704134389796) (lf 58829979623499) (lf 58829979623499)) (node (lf 974899) (lf 8560036924712169029644) (lf 974899) (lf 974899))) (node (node (lf 253969) (lf 1117002667811340360) (lf 253969) (lf 253969)) (node (lf 909359) (lf 13422461000) (lf 909359) (lf 909359)) (node (lf 8265082710607389065360) (lf 138003206406212) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056413) (lf 7453376399873705295892) (lf 2056413) (lf 2056413))) (node (node (lf 1302679) (lf 864776897476165660) (lf 1302679) (lf 1302679)) (node (lf 11585104749883086422042) (lf 1103473177297993736) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 23623114784) (lf 6051207670890045292552) (lf 23623114784) (lf 23623114784)) (node (lf 3211553) (lf 8560289131788860375062) (lf 3211553) (lf 3211553))) (node (node (lf 8117288054694580748428) (lf 688168) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 97926681079912863791333380) (lf 1103512760522489876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526567) (lf 936856483759947784) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359063) (lf 828753601907441700) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221666949) (lf 126450682626059) (lf 972886383914434622) (lf 13221666949)) (node (lf 2751782949) (lf 1117012562409111604) (lf 2751782949) (lf 2751782949)) (node (lf 42336231399437) (lf 138002669289510) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 972885281047347212) (lf 2023603) (lf 2023603))) (node (node (lf 1302663) (lf 136348502523990) (lf 1302663) (lf 1302663)) (node (lf 4362461225) (lf 136353133035596) (lf 4362461225) (lf 4362461225)) (node (lf 52232641470487) (lf 1130525565817438282) (lf 52232641470487) (lf 52232641470487)) (node (lf 141303889002688) (lf 828747003898052630) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14563844233) (lf 125354795368476) (lf 14563844233) (lf 14563844233)) (node (lf 12953559197) (lf 138003205914632) (lf 12953559197) (lf 12953559197)) (node (lf 9445746397716005191840) (lf 972862191034384392) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3440941) (lf 999900282681540634) (lf 3440941) (lf 3440941))) (node (node (lf 10805829787) (lf 94563771777068) (lf 10805829787) (lf 10805829787)) (node (lf 56629748359235) (lf 134704134275094) (lf 56629748359235) (lf 56629748359235)) (node (lf 8121032807) (lf 8781650052977196253192) (lf 8121032807) (lf 8121032807)) (node (lf 3391845) (lf 1044949473765949476) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9740205138888510980100) (lf 94565113888779) (lf 999913480042299466) (lf 9740205138888510980100)) (node (lf 90068884532267569981440010) (lf 109963645616186) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886822541) (lf 1130531061228175402) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147495) (lf 936831195797438484) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940557) (lf 1117019160754192486) (lf 14026940557) (lf 14026940557)) (node (lf 1466515) (lf 15435874390) (lf 1466515) (lf 1466515)) (node (lf 12765696389844703002698) (lf 1103509466953613406) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3293449) (lf 972867689532129302) (lf 3293449) (lf 3293449))) (node (node (lf 85231410240267290920763402) (lf 109955995041832) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926223028256) (lf 134702523580428) (lf 175926223028256) (lf 175926223028256)) (node (lf 13134604255219358924836) (lf 828752500516749320) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3522875) (lf 7231871362397781671968) (lf 3522875) (lf 3522875))) (node (node (lf 10805829789) (lf 8486403088396713525292) (lf 10805829789) (lf 10805829789)) (node (lf 1646665) (lf 1130514567479771162) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 8559955859918876213260) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359091) (lf 8560172046994641551398) (lf 3359091) (lf 3359091)))))))
set_option maxRecDepth 524288 in
private def p33496 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44c4604808f229644cc07c8c2b1456327a8a5c6b7059e452404a828f0052450424687fb01d607c46805133857601ac888d119019928568a485e5053e320404882b9142a07240f881ed03d2078c6808beb181230ac3fd806901f2033438886eb0e9a441c6358a2501f209945b38c9f222244ca891d1230e9144460b1815d1856066c5e04a15a2962d9c50a8265220e31aa50ad149142a30ac0d58c0922962d9c03385e5053e320415c914f0dc61c743a48a2518d60c745f5911122a3074c09a514fa29217948a58b6701ee019c50a8c2b053e320415c82910d6e199432c86f70eca01f48a782f3007e0dec5e0837902b20b4c19341ab835644a28a7c067028601f401f8bc0a29728546158163193d44b62fe8246942b28545b38c9f02d233f250ad14b05a631ac8a485e504ca0a7c6408219057244b450a50dd85e64374127514d902e1d228a5c1f30d821aec35b8379065a0e428a4d1430bc9451e40c872aa2871b0435e86b705620ad404c82cf228545062f286c10d7a1adc06780d522820ac48a2c2b522870874147514181fe33ca89fc46919e544f625285368f27205c3c9513b90321c3a005c1810e561cbc37386ef0e1e1ea4066800b088917962f28c9ea2731cbc3f987a8a26b1cf40fd5133821a01a489a5119a2321c524b4c6c10d761adc4b4512f83f20334500873ca2531adc35a8193812e064a4ffc9ff033a02545cc45e5a25228ac2f2512b8dc61bdc03e4a2b8d6e078c1c183788bcb447464085e50526312414a8b9900b2025415c91290d6e1ad46158a2b22662d9c8978199016a034c0c98311061e30245f58c6b021a0864895512f80ce03e451582b9012244bc0f881ed03d234045f58c090ff644de08680cd226b1c3438787110dc61b9c375873d0e561c840fd81810a4604da897c2b901221adc1bc830f06f631ac10c912ea267016404a86c10d7e03ec12080b5006605740e0913183d24432897c26501f228ac03581f90e7a1d0437186eb0e1a1d2437d80cd04a2021403e859907c6010c66a8cf30a623312894c0d501b6447464085e50526312414a8b9900b202d41698c6b04320adc072831122522faa896c06b049e1d2437186f701ee28ac895800300f944a602c82410066443460481d3021a44a4895815d16cd44ae0358265026a093c39187f30e9d44a6604810d03a601ac36086bf178207040b18b67007e099407b9127826a01f4892c71d2247205c37b51218e7e1c6640c87188bcb327c4bd85e50486312412f830f18d5447e22e8444a23b1adc125c0990495446e2348456a223041c0869110a233093c887c6f10ea144163a880cd0de21c52504c6b70d6a2822125c2cf0515090e1218021049528ae0e486b70d6a072c0e68c0917d6289e04b8a08944b08641274a198a6e340250ad10517d5282608b8196940f0bcc06687651403205c38649ff8332066c0ce8bc1173227e602b80b48ff71ad424a849119aa437c67245e58bca1aec32c86510ff60cc435247fb8bca33f43508c9e8deb01cc169821b04b91bce37a87fa8bcb1794379897905da27e41968c9e8de71bcc3408a1292d303543fcc39106f11bce2eb868d101a1bcc3fc86368bcb33f42f28a011a0a194435e86610b1e19642ef89ff0b9610444b449ff8d6a27fc43e8a25142a0f141e0910f140d28062f88d048bcb198432886bd0b1e341432c8a09140225e42f28a27220e1732504c8830d6a286451583c50782282288bc07507360fe288ac023006e0902889c055215544468868c089037206c35c4a099412443e22c843f19c9443635b86b52217025c0cb5109895214da883c30f193d44161888c9ea207039c1bc476d8eda1dda113c225044e19b2880c0a9091543fe405876f903e1dba87ec6b30d231a4437988210ce21ae2348c6810ce2203434850fb8cea132c26c50f981d214d287bc68721eb19e436d832f0d4d1db6414876ca1930c1c3b8c6b921921dc2879c6710d21200e401864c8f6f203c3db47c390521f0a3dfc8290f7d43c635b834f06a20c0414450ef901e1dc2876c2cf050d43ae1668288a1d314ec263c80d101e1f6225ec4bd01ae131a4b4c5f10be625a2873c6750996135a872c01f006a0f3a10fc21f043a436a871c34f21b6026410e82cf0511438610e829d050d42c61d190b0a1bf026c25183a308b543763a488170ec90d4e35b835906a5436e35b8352a1b3034c06b852e8f03205c3c050d786ba1b5a86ac07507e9434e3cc90d18fe61c8a867c5ad0b6e19b2866c0dd01c600e2865c6b90fc2432640788208443087c110866ca18f01d425183f4a18b12b407550c383ca14ba860c6850d5142fe01a8130a17b13dc85490aca177034406f820ca17301bc21880888d5719e435550b78a9a42d624f84c4a1671adc54a50b18136128c22945538ab2154c36b50af8a96150c36b50ad96ae13ec5b150a781360e748534531893a01d4207839b07ed14b629880e70a59428e24e90a2a15701bc0818425011142a60f2854d093e14ca853c4630936114a852c49d08360fd2851c41b0989428630e86630caa427e28f83610dad427628f86d6a1371ae43e190999052206a84bc223050d425640587df903e1f7a849c6b1087e140a25dc115023e0702259c4b3097603aa848c6710d021a42847c11f0321423633885f70d2513fe3588523099e13fa346c6710d19) (ReplayFast.packedGroup 6 0x30c64bd832d05da27ea5bacc3116ea2df28e3c6b518ea437c6395133843244ca8e2c099059e1adc147820f2265470e35a84572352117401e80a2a38308642d38256a37f01ac51282550b4e31ca8dec8070e9946ee09a8bcea35f03dc0798b2a967b097c1328b3c98630a6414a8c30a3571d0437dc8070df5468e35a8b5721be2d4a8b4c06b04ca468a8b1c311001245a48d586b5179a458c0e681db181a31948548c5ea2d31adc045808f01222fc462581e922d146ae07c91af1819458e0048bcd235601a450a91b5057e42f2375c6eb22c546e60348134a36f184462d51b58d6a124c24b91b398b6437c62c51b180d204ee0668765027546be07b8163168146ae083810d235546b635a84e30a6e31923b6c3050eda0cf23bbc8290eed46ae8988bf0a3531ad404d90df08ae2e2c2348ccaa34f03e407b8b38a34b058c5a14b7585262dd28d1c03f00f94686332865914560c9a8cfcc5b0b4e331a8cec8190e09466e62f89c516f5466635a8bf117fe169c86f8bfca133193435c90990ffd465e665918d19d5465607f80590169464e40c87568ddf1bbc3a6519184120e428c7c06b22e14636254916aa317072c0ce80cd0146462638688170e05461e04a804f016946160a281c0a2371b0435f804f00a207124e2c49b22351bc62498497198d1b8e3a487510dc61bc437b879b1389460e37591818e2203328bfc0cd0e1a1c4437186eb0dee1e5c4e2c9c5010145f606683e90e2245ee4038796a2f31d443e8879aa2ef01ac0368c58a2eb083c1475173862232628b8c21904a1446e04a86b5223545be3328659064d45b61cc84e307d945ae35a8536a2d34434167916780660a3a8b2c2cf051d282604b8a089103437c66840098012450c88e830f110231b28b1c7210269458635a849918ee42a463d49f9820e04348988bf29103285418782d30d821aec35b809111020e441bc831d039207c40f489f8a2bf2ff486f8bfe9703043485e4881942a0024187914305a61adc0f18379063a22045c0515980fa000c09a514980a642e2440cbd100e645240e9810d00d203cc14a82c5012222048ac80eb091a033438886eb0e4204ec64a849f093a32648adc4e3191545660828c949103026c4408611191945265fa820322511d9e05082f30e0a20643b3514181362bde24d80ea80130c3c1698a15001207240f881ed03d2078c57b51078eca033285ec6e70199304e403872095ef02548838ba513f30afc5e88c1317ea01a408680f9026a45243b2c7210ddf201c38846e78dde1c4a004c2d30ff21b9c10d8059012a441c0398a150d821aec35b837901d60dec1c8831d035627e41488ba5001209748a08bf500e6198432c87650b9612741f8808916b609c464e4765857e123410d80730b761d945e88069021a2bdc07b80cd19161c4437587210276138c64a849f19312bde35a8b5316862d6c24d849f217a2d5c5b1861109c62bda3b5c6f10ed545065e881d317e9002635a8009226e42a460081d317c144de6058c0503b62f0a605c1d303ae2f9a4e2c00707d100265d2848d043601cc3308659001203dc4e28b4318ee42e424e85cb04b9271635a89c521be12742548cd91802457c67549c581ee086c03986b50cc2196412e85cb0eca2cd450b849b217a2d5c30889c48ecb44b40444009857e1ad41798a070eca0024034806d0dc62f3c5ed875521be09f43088bdc974b023c0488bf2942f03dc5ad49f98436016412046e785a602548838073142a1b0435e86bb0d6e199433182ad142e1b9c1bc837b061e0c743fc839101d606ac5d289f90242302c6368bd117ea0b140e9808f091a0254331866100d2281c07b8c95168e013c24d849d0172433423b83ac9817302c61b49f9812a06dc4fc4c0b852631b238ec8170e392e96187915b009e4562373c6c10d7a0b4c04a9107055a285406981c903e207b40f481e32282024416286e717922fbc6058c4501f2126489b80950332066c05a80571749457e30884fb138944de0349136a2bb01a402080f522af01f4500c0cd14021bda373ca1505a6025488391410426078c0f481ed03e2072407386c10d7a0ab4149830f0dcd4556271813aa2932f4464c806909320332373c0950d6a2f4464a80690dce446c6465141861e31b250bc6c10d7a0b4c04a9107055a285435f86b5004200cc01b913122aa456c06980e7039207c40f180b9016a116c0e0845d0332285c0f69148942f00cc898820f0d821af41699107055a0244162915700d2285c8a0472f8fe61cba50bc26b05261b9c646815d16ad1b9e16280910d6a124c3088a1704fa1d5c373870f019a03e45f684fb184d45065f78c0b188a30f408680f92281456e36086bd05a6025488382ad0d761adc1bc830f0ff20e4410180b4a2b330dc1358b46a2af0c3c18e8bd0a29345245e751558d821af41698095220e0ab4187897b13ae452c63647f98d821aec35b80d301fa1fe28a5c6b704ee26528a4cc0f17e631ec63a80f9057e023c0869141893213ec00551078d6e088c1474a15a20e179650a8c492292450463585e504c2098c5b38d0500de013c044843319f9179650a8c4918d6084403585e505221b0435e86b7229602fc06381c9055a0b3c1bc915386f643728a7c6eb0e9a2892377c6ef0e4604d28a5ca15189231ac1089149012a179436086bd0d6e0ab4167828f0066)) (q (ReplayFast.packedGroup 6 0xb2403380f7019a1c44403874d04a2188455c508d81ca04cc846916f021e46845f6826522e9495e0f281f1182948161fb83ff0101200640f88010c9945d68b7908d0266039c07291a122ea0b24902517580ce07248ba87510fa21c949075255980a07945f652538aae494620b84c4a2df423409980e50cca196460691a106554236925908d0266039c072916f0c5e458a927c39b079d49360338261008201f2925c13323d5490e073923f81ca18ba91ac6fb0ed147b607280d90d6e083c10c91eca45f30bc020826b00f948ae07a8c8aa11b03d40e48c8b84ca0aec893410f8cca196450481e90656039c072921924962e8c921810e97470244046809316fa31d44e28c76821f48640ef81e90392019c0878c6f181e03d46458ba30199322e90c80e701ca0b2c3178c80974748d40ef9219181e03d40f4922b18dd043e5d1923503d20724033810f0006322c09a82c3220d043e5d1924b246a07a40e480e701ca037c06c80670d6a1adc0878195006600d4083845b026a1c8c3f987130f32033416182c504ba329465a85990b8e45b46514ba381de48fa087c1df00ee469c15c81992496072403380cd021e0a54926410fa46a077c0f48a090392019c35a86650cb21c343888713102e201c3f986f70e4201f403f81350212043c5d1922f064a0cc45308b0d0cee0c1c87f908c97472dcc61b8ba2a47f05dc3b681df01ce039407a8c2116e6271491f8c1ea49b03bc925923503d2072407380df00ce028490987070e0a0ffc40388190e421c3c09c80cd09c60b0c1628ca3196a171c1fd524ba43248d40ef81eb03d207240338caf184e31ec07a80910586492c066922b8e1a1c4440b88070e7a1c841be922aa49707ac07380e50d6a492466f90df19a2125c3178d00a493039c072848f0926334468092478b8e18ca5d4c03d007e2dec61b8ba8a48b019c021840700fd46ce35a91b2a487126431787faa4830b2c640523f8c22481291ec40307d148ee2cc825ca46b28240f58be7245a07a45ea9235179a48645e782c303be2f1c07a81c900ce024406687130fe61e141be836ca473039c07292378b6a18ca91ac1e91412199432c824d065545d607280d90d6e28941279175181d449e03391590fa21d441278013000a449a8acc0670dfe1c948ac523389321fea377c6ef04a948c660f90df183948be3a187230392036403386b50d6e04d409c81070a4606540cc81faa457072406c80670d6a1adc09a81f9020e48aa916c6b5092212545ee90df17b548ae0cc8194a4531244066522798261cb289dc019019a44ec372475d8fa21d72911d2231811489607484c4a4470ce46404791900e1e42910c21d05611e763c4879ca43f1f443985189a312033290ec059053e0874120521b8e1e033290cc0992405485e8d581f8a42b01748eb521380ce03bc050807f24231bec383520f821a04d2906c33904f5482e26785230a01481e048827a8ea71d4c40851d9a21a04440e3476d94e624bc8ec81df03561adc54a92071412025c9058a2d0d82199432c86ad0d7a1db41b2832b24060ac2905c1df221a007c01981ab0522456c904c24116e9481e13589d6a4071adc90151d993ae1adc54a8a730cee0bd48ec826b060947664eb892f00ee47645398331163a19dc3ba878d102a09c434951d99412199432c816b23b20c92902c62f18551de640f87789807019c07a81cd03f204d45cfcc130e8124be601892f173e05845fa43f580ea12741cd83f4954310641fd492f97ea24bc49fc167180524be36086bf024607045f68bf5065a275c35686b7154224bc49f893506fa1db45fb825f061e2fc2550cbf5065a275c1768a39024e2a82901c223059a0a3a900c40317f11a3e34791ff8d72202c40f881c8ea71ff43a951fd803e013c0e38194a3f718bc5f544c7898e14f28fcc1e3226206ac019801f228609023e2c81f0f8947de20c84c0901b203c40651f58e2a03328f9cbf714122f528f8cbd114122fd23dac81f0f6947be33b82f5060d47b61478c6ea3d7199432c832aa3d309fc3ac88070e9a479e8b891e58b3218a28f1c2f50609472e65284931969456e04b86b7051a0a2c01980e5221932768e58bc29413079c5044c37812e1ad435b8c369917025c35a86b7007a00fc5c28bb3186f04440d7819498630b5c4b7c4a10c5d0bae175897a92d32fcc3088bfe85d70bac0048c31189e097c1328267186e2d1c64e896f01a604044b4496fa2923252175cc310d82199432c86bb0d6e0b5c17583790722322c193896f189e09940a58b46a15b42b459a496f85d6196433282d71862322c1938a090d6a25bc31784a7094212b46758cd909f63002645c2d718620c7431585c719162f4464c915b1425322e256862e85d70b5c618911d0d821aec07381c903d207b40f881e30c662e941c8916f0b8e27ec6458c9912f6125416f82eb17a22fd4271810d2361478625080eaa3bf0ae415d8c4a93f301a463d8c7313f2076c8aa51b3892a12448d951dd81f6461a8edc2d70c5d47660889130a3af086c1204b71a3ae47645b7819b16e147660d0819d173d475e5d18bed033e2dca8e8c6b723a11db633b876ca3ab039c31751d3891a18ba8e8c32d06f1473e60f81cd17b91db617a876ca39b072460781cb039a2fcc5048bcea39704d40868109173d472613e80cd22761d5a3aac8170ea9) (ReplayFast.packedGroup 6 0xf422e918b24ef0adc3175275894249ce168862ea4e313ec35f86b50d7a1adc66c809b094e115c22d8037073a122c04e926505a20a3a937c7110df60202936c557098949ae68084e317d549a635a8bcf18f6138c57c5267972a2714675524b995e32a45c284fb2495499663d8b7d18ee13ec4e28c74821f03dc08747178e2e0332931c33924c31adc3088a94a4bf2f9c27d8bdca48345fc92052578d6a328c65790df09f6329292ad1c709f631ea920cc6f058a32d291ec45d08ad48ee90c8c76a463019c09b52238eda25a64b48c08a4031844225517f858649028b0c711100e1e5c1c9803700ce100c91d83e8993f2fe4021840300fd2f5622d8c7497a30c3c64c444385860ce400a8017030a110c13f4bc985862f22087c0e701ca18bc08749ff84e210143fdc06722fd1bae19c8a7c89bf033438987f30f0a0da2087c9ff243200248b786eb021e2e940e480e701b2019c35a8bd109be3024615922303c207945f58d01021a1fec066870f0e222064403872b0f2e061427d8ce521be116c66a8393073a138c1f384031989137e033810f13fe1bac004921922de2f445d281c901ce036435a8c9f09be18445ea80cd0e22201c3cb916117da49545ff81e121be116c5e18bfd07260e74271920107cd2f5635a923109322f528b0c339021e27fc90c8ba50392019c859c0cd09cb1c4c3f9878506dd137e5d281c90d5a303c5f98b2122c207840f280cd179e31ec38787110e26043440c88070fe61cac39087cf09be45548e344df821a13ec30781850a560cdc27284df2131327e5d281c90d6a24bc64f8c0f22c207840f28bcf18f604348d884e3161613ec8e34c9f867242ca5eac49703ca22025e8d219174a1ad492b8c1517ee32d46378caf03c22f540868bd103922e7435a8ca521be328c5c0c4e323611bae4ff921901ce039406c86c10d6a1aec35e81f30c5e00241c6916f24ba1bac1be82ed196a31bc641863519662e0401b821b08b60ab4652861112ed2e064ff810f17ee48645d281c901ca037c033825d0b760c4c6518bd5092e2e02375c9ff01ce039431780090d761b040f9838d243245bc91e925f13fe48640879223181207240338c9f06260da45f58783021a1baa92fc10f13fe48645d281c900ce497c06687130fe61e141b6523d821e27fc90c8ba50392019c5fb8cb524be48f4066525f8c462ae292ec2e505d2268a91ec711247a201c5ea8721241d1bc63788cd5091e339292dc70d0199492e4e28ca493d30df419c89e8a47b0c4c641516f85720af463749ff81ce039431789fea2bf2e945f9821917b1441635a8491092a457a5cec6b50922125465290df194527fe5ce81ed13fe2e1e5c382c9059631425c3cc6b058e32d24ffc0f7173a07840f6925b021e072407280d900ce1adc5c38c6b181230ac65a8d010ff6023c0668711100e1d344ff8c81051e083c10e8c4904c2093a4ffc10f1812023c0e480670ff6033438788190eae1cac07380d301b21ad419c821904f60a444ff817f0306000c27d8ce508ae11748c58b8b973227146794b8781ee2e740f6925b021e1ad45c38c65195e30145c58c7b0672441424984971103220466f5105971631ec10c810f180a023c0e480e701b2019c35a80cd0e1e1c4440c88070eae1e5c13f861119be437c22d8cd107260e742d3923d19812e2e0878c05011e072407380e501be036403386b50d6e0a3c01b820f043a116c6228cdf04c201042498bd9019a16642d3870d19a2205c8464b8781ee2e740f081ed0392019c36086b50d7612641c68b87220a023c0668711100e1e5c5c5916f181a31449258c5aa3db0df4555516fa3da09948b751ed8d761b040f681e1071a039406c86b50d6e083c8f6828f181e31d4925c37d240b13ec555516f89320724033808f2221441635d86c1173a07b40f0838d0932043c0e480e501b21adc5f88bf717da2fcc132837d051e22d4107916e970f1aec3608b9d03da07841c68499021e07240488b8717e22fdc5f6821904ca0df48b7508d8dee481260bc6b518ea13ec5834b8b81ce039406c80670d6a1adc21e845b006e0e4c1ce828f18e2312c8fd91c6970f126407b81c900ce023c06687130fe61e1438888070e9a1e5c38688170e062e740f081ed01ce036435a86610cb2423486f845708b6175422e8393220a0e744e28c17245a2e1c5c5819d238548b60478c5516f6010c0ce80a2970f023c03385a722e20fa403c840323162e1a60bc067181a307460b91fb8b4e48f2882cb9d03c2308492d8b9d03c21aec35f856101b2039c0f684990392019c04780cd0e261fcc3c2908d0e1a205c38186b719520ce41b58a93151a07dc8e185a718bd42360e486b517922f446524bc986720dba5ced25b211a043c0e480e501b2019c35b8bc3179a2f9c047924b245a2e745e7828f006e08745e4826124862fac164910501ee2f62882c0e701be16642d383fd17b52f668828250973b423407380e523f642345e682c124b62f9c916810f17861ad45ce8bdd17a313ec3088b0a973b492c0878bc3011e072407380d900ce1ad486f845b17b60e4c1ce85a717b2010c20183e90f2a1e5c40c88070dca1c4400c80cd021603d45ce8bc702b22f4292dc6650cb207c492cc1ef0655492e07280d90d6e083c10c828f179d48c635a8493092e48c2846d08d249545d63088c6ea2df))) (q (q (ReplayFast.packedGroup 6 0x1ad486f809b2466019c066870d0e1e205c40c86f70eae09ec5e48295073a2e642378458814f05f405383bf2432002463743bf82fa029c2208279013648cc0eb808f0d6a0efc3ac80e9056e0b3c22d925718a20e742d380f704ca49ec6504759877e05f4053844104f203dc15f86b501361adc147803708b2117422d849b05160a4432c90df0cc2175491981d7011e019c066870d102e1c0c6248b9108de3312220ca1519690efe05386b504f2437c0be923303ae023c0338c81189631bc16480f723061c844fc8bcf062231b2053c279013605f491981d7011e019c36086b50d7a110407482b708ae116c22e803700460e4c1ce80a7243249546388043080603dc93280cd013a1c3415888170e061e3c05283bf16ea15dc12240a784f2026c35a844101d2116c01b82b70d6e1d6414680f7052205f432c86b504f2437c33085d50136116c1ce84572466075c04780670d6e033438688170dee2f2466289c519c6023c03380cd0e1a205c381809b0d6a115c22e8179014e470c5bd85a704ca1bba662c6bf0d7a1adc24580b321662a825e4c06718d6335466282650086100c040475982fa32043ac80ef24c9110613c809b02fa48cc0eb808f00ce1ad407b844100e6486492a917f019a48ec853849b18e2458422d444182fa0d945c386590d6a09e486f86610baa026c91981d7011e019c35b80cd0e1a205c38184410eb20a2c147803708b6116424d8bc9216705e4671ca950c422a4a624c03d01492f2622e829100ce033438688170e06196433085d5014e2e440598aa192c618844b0475982fa48cc04781d706ca2e1c03380cd0e1a205c38186590d6a09e486f86610baa026c35b92551896169c549817918ee499424d803d247a028a220c09b011e1ad435b8c8105160a3c1488037043a1164624845d227e01040528b9884f313ec0be923303ae023c220827918ea1d6465282d301ee44623acc4fb04f231d422082b702fa48cc0eb808f00ce0ce407b90b2829b199432c832b029a0c8a13cc17d2466023c0eb8441056e019c27d80f701b6480c62d826519ca03a407082790dde16642cf919f1542338a377c6ef019911060be84fb19ca110463a82c52466075c04780670eb203dc066475982fa13ec672844118ea0b140eb80670e22201c390874d0eb232943fc920f18b51d6638987f30f0a1d62220c17d09f6339491981d7011e03dc2208bc8a233316c846c26522652f2603386b70132480c1478c5b005200dc107821d059230f4066826100821c345ec88170b3242348cf47f980ce0994512475983ae2f22220c0dd02fa13ec672923303ae023c03386b724060a3c62d820f043a0b2461e80cd04c244620bec08f00ce1ad40be87f90882026c86f84a724f2116c6688c7b073a3304021840319d627145ca80ef24fe0adc16a8c65052a0864132827b01021bec3ac44418ff205f4047806719be45cc2509283056e0b5416b82d118ca32bc63d80f7043209940ea9287088247a2943c4a100ce3262941c96f22e54a0607b848f13fd45ce3fc8cea981745cc605520f863a483c92f527d8b3218aa3fcc08f0d6a075c27d87f901b603a415b82d505ae0b4493e928118de495c652845708c6116c07b839323ca4a22940d27d0ff20b4416a82b701d2036c27d81d702fa023c35a928721be115c231845b07264a0407b80670c521664944928318b14a2603384952306315603387970e9a0fa42018c5504320994128528189f6075c047806724ca471c6258c7101de00f424a826525014a1e16882d5056e03a40338c7518b64a0e1329282a50b03dc24a85a113fd4a0e10c86290b3209443a688070eb21e0c13d82e906d549f63fc82d5056e03a406d84fb0d6a336486f845b073a479493e5281880649be93780cca4fb075c0478c5f199632ec13280f7092a49ee20187faa4e309945ec4c99a3ca2f62515c6b701320a3c0148a2a8ff325bc3fc4bd5852a27a2515c6c10d7a1adc04c828b051e03ac10e927a8ff349fc13cc4fb19b105f60bc817d04f22f5451582d70ff232ba515cbe7021e1adc3fc8caf06f20dec6018c27145632625eac17902f6023c0338bd524e20adc16b82d1249631bc5ce80ef007a0a548c480a0a4e349fc5ea84fb04f205f40bc810f0d6e497c65282d706f20dec6018c1f145632325eac4fb0d6a1adc19c92710052009401580e101c60a3c5ea427984f21fe48b98cae8ff30ce463d82d112de33aa13cc07124e209e492b82d7250109e6038927109f605f40bc817b011e019c35a84950ff249f42508c3124963294077803d0136115c22d845d0726028c3838705100e2064374870f003209e4066527d89f601c493886bf0d6a1af493e809b094e115c22d839d0916027494082d724954a0627d927d24ff129c31747f98ff2128493a91db18dd1fe6038810f0d7e1ad435e927d0136129c22b927908b631bc1ce82d70622122c3fc80eaa4fb32941888c8ca4e313ec19c927124aa0b4493c8cc719b21274317527b81fe0ad293cc6b701320b4414780370d6a129c22d5271867213ec0bc817b011e043c03386b5092a49c493c8105094249d463a92650136115c077803d01d6117405182b7231149e627d810f0d7e1ad435e8cd90136129c22b845b073a122c07e80eb05a231da938c49509f6023c03386b524e2128493a8c75181e499404d845701ea) (ReplayFast.packedGroup 6 0x30bc0478067170e033438788190f4a1adc06e80e9093e126c60b8b8b051d305e64085a30b4e305a5bdc6590cc20f642ea86b518be33f46794279985e023c13c917318e20ae46718b7b23f631425bdc08f00ce033438788190eae1cac8b980a70d6a1adc19c8899030a060c009819904f60a4414a829323d22dea671cc2f011e31c415c827922e647ec62f4c71985e09e48b98c7124e631ba638d22d185e09e48b982bd24e6471c62591e507fe023c03380cd0e1e20643d29173014e18bc31480d518aa130400b911e985f07540e58cd122c109e613c8c710572029c04780670d6a1adc066870f10321cac3ab8ce318a20ce444c81850306004c0cc827b05220a541498b7b96f646546174ce38e22201c3a684a100ce09948f34c71814e1ad435b8c5f238232a213cc0a7011e019c35a922d094249d493b8c6f03aa03348f2870f07fe100c40c8c710e561e948538ce30c5e09e406a923b888a48be22e84c0a45b1adc62f8c7719520b1c04c82d1051e07545c5c20f1715483e29c80d50d6a2c2c24e86610cb2131431084190b9a2c1a8e0c265238127e613289f89717023c03380cd0e22201c3a68b8aa3f708648f4cc550c5147960478c4b04ca479484c45e5970e0afc2f251c381d2037435b828f0516083c14890dca3830ce44c8519fa31a333a8bad175233632a424e8ca2a3371ad435b918386722a2a8bacc77093a31ca8b9c4a10956332a1b5c4ad094233aa19bc33706d5168e053808f1a0231ec2d1916319bd2e7e5cf81fca2c70e64900516183aa075c657513f893e3082899c2c11449239e35a809922ea239a667c6b5091a043c2998ccb0a8a333a631c52b160e0f942ce8c63158a10b4634510990321e92859c09b08ad426603380cd0e1a205c37b8081000a2f62846cc51088233f62d38b0699c70754053808f002a0e640c2833904f1183e8ed8440814f029c35a810f0c1e14da668c6b5195242a460a4cc58d6a29de04d845a8c1f029c53b860f014e12b422084a9093e198432c8ca90012317c2ea8cbb8b4e09944ea4c1da31a307253bc49f0952332a307c0f70c1d0efe66c8cf30c220f6433086590d6e0efc62f49eb81361ad4252845b073a043c2998457067209d41b286c10d761af435b8cbb138a42a42a284b505620e3465f89eb05d229da65fc403197d32ee161806718be32ec13280430806020437b88170e922892307c6b5014e043c89e860e99830b549234cb586fa29ea3acc6b5021e1234299848f0eb13156033859924e1183e053810f0d6a183c29b475999ba151466c460f8eb2183c93180a7093e3362622c4ad18170b543174a918d6a14dc3c7c49f095a33ca3acc0a70f1e1d6249dc09b0d6a129422d839d021e14cc22b843d06ca05dc36086bf0d76471c638840318ee271485484b516fa070c607838d033a0df449d478f8d6a043c89e4759814e043c1b78759014e2a4490c878e9733043c8b54a918c1e029c3c78a91014e07540478b9917a3043c35a910918b12e661658067019a043c35a8b2701321adc147820f0e22201c3a682cb00ce2e2e132824e95230b2c0ea808f00ce033408786b515222a4c593c0e90a6d2a4e04c870d102e1bdc03386b7051e08749174a918132019c08786b50d6e169c29b80e9051e083c938478f821e1ad463b8785893e14da307c0a706de183a3acd18d0de1183e08786b519fa33cc2d2c49f0a8a14ca27ec48f04f10dbe35a810f02f909e663a927519b105f62568536814f1ad40be80a704f2437c668836f0b4a168c6578c0b1a0213f41628497011e019c10c85a724e1168e2d2808f03aa168a2d2c0ef24cd168e68082c50d6a437c66884970136019c066870d102e1c0c67589c5093613945ca436f82fa029c68086b504f2437c66884970136023c63d920318ca0b242d380f706de32bc0ea809b240631942d186b521be334413287fa8b471ad486f8cd1080633048538cea84f303dc13c43bf8baa169c548427982fa029c6808cdf04f232bc1b78c7b0c220efc27ecbd118c90efe13289d686df043c03386b70132480c167911d18ca0a3c1bc82910592083c10e837b188a098486e427982fa029c68082792432498c63d4279814e31940be8d010926023c0ea80670596033438987f30f0a13f459386ad04ca09e41b7436b8c1e426213cc08f03aa0b2c19b86ef0b4a168c84c40a782fa029c1df836b04f203bc004924a84f3029c0be8279077e0dac22082c5013648cc0eb808f00ce1ad4066870d102e1c0c0048ca90eb2492a272c29509c90dae0eb808f067203dc161923300ce033438987f30f0a0dac35b82ed13291d6614a849b09cb48f462443bf81ee05f413c80a7077e1394220809b0d6a03a422d839d07260adc86f923303ae023c03380cd0e22201c3cb87590f1e4a242d389f88eb305f4220806724ae31448fd8ca089cb1ad407482b70cb2437c33085d52466075c04780670d6e0ce427280cd01de46a45c58a930b4e466a272c2b703ae13921dfc0f7014e05f41df8441058a1ad413c90df013648cc0eb808f021e019c066870d0e22205c40387030e9a1e3c3ac89c5214e126c22b845b08ba00ac1c980eb18aa04142d3922d181927e68b18c4e8f1f423462c4759858a019c8e08c5e877f05f432c86b504f2437c33085d5014e075c04786b70672338c1df80ef17150efe63582190586)) (q (ReplayFast.packedGroup 6 0x14dc29587590ff2025c08780f70d6a1adc0cb80270c5e0b4401a82bd00ce26446258c591752319404883fd236616cc0668c690e1a09c489549918a561d643fc80971412043c07b86b50d6e065c013862f05a200d415e8265132227ac1fe8999224e2f724f5d12717b5266610c809100ce166462a917109221d445f387d122b126468938bce8ff30af4053810f0d6a2ffc5f88537014e49cc5f98219012603dc1b58c05220a47a23acc52b181614ac3ac8a09127603dc15e862f05a21fe462d8bdd128b0994893493b814e043c35a853706d51fe62478093057a1ad435b8097021e065c0838a0900ce03343868711102e201c37b87210e9a239c3fc8bcd235a04da473c6b50d6e025c087819702222eac8b48c4a8eb314ac0538bff1816043c35a8537014e2fc4132862f05a22fcc10c848f01260af407b806706d63262295c0a7021e019c35a86b701ba03a424684a1095a12ac295836b11ce28240cb8033020e0a3c8b78759198e2f6c04990bc8eb31adc07480dd0d6a043c473819700660a3c8b780a7095a0dac25080e30eb209742cc85b519de31dc66c809125011d6635b80e901ba1ad408788e7032e00cc1478111020e282405384ad06d61284295848d00ce0af43ac8091019a1c3440b86f70a56317c8b48bb691cf029c44cc4a11801220605392228f4b2f3c6018c0e8f1f03a406e80a70eda043c35a86b7093e1e3c2528c0119b2065c3088033051e31da3b2ca0906551d6624680e901ba019c2728093019a1d948dd4715941247aa356c1d917d62f742d1c611179d14ae053810f01ea03bc6108b910356300227ec7930ded0dbe053810f0d6a1adc5fb8c6f012e0dba272c0a7021e1ad435b8bff18ea0dbe8b3819686d707640ee8be714123012053c0f7014d02ee8a38794814f029c05d836b06de28540048b7b23690dbe1b580bb091a476a1b5c0a70d6a1adc1b5918306dd13861be8a7886df02ec1b792330d6a472c2208caf21be125c667436f81760dbc16a91d286df02ec246810f0d6a0dbc5ce84578a6e32ba1b7c45706de0dac053810f0d821ad435d86b706721384854838d14f20df460e44e189c21adc35a80a706d60ce463282651321138605d91b304ca0dac19c86b7014e1ad44c8445786de0dac05d848d014e05dc08786c10d7e1ad4247849509c232bc652853319a242a404d89c5214e115c2a284b503862e1465f819d1289138605d8495091e029c19c84e113d61d62270c2750d821ad435e86b719be27141588b95052a27b21b7c36b0176043c35a8ca906de332c86f8cd90922465a1b7c0bb091a302c247849519b227ac675436b8176029c087836b24660dbc27084970926467c35a888089c31b0435a86bb088232046808099240642a4635838d185609941be899886df02ec91986b519e633ac24b8493199e437c66c436b817609e4637836b238e12441b78c7a86d7125427e893b18f509e624692728177029c05d8279001227e435a89c6866f019c13291c284f302ec16b827905720cdc4b7808f18be0c746058be122e60dac08681d317010cde13c82b901760b5c047806704ca28943a887d10e2a03340eb836b0c5d09e605d82d71862043c35b837906f6019c63b8099240644741478c5f0522083c13282bb21b902ee053808f00ce1ad46178279243245bc066870f10321cac3ab87a511320cdc270919b1952110465190df194a239c30892010892005400b845d030209f40cc8291052a2e1407f80ba89c30cdc44c8c2f011e019c13c921922de033438788190f4a1c3440b8703014e1ad42708ca90882458c652809b138a126c2728b8489c30cdc35b86b5014e460a19bc89904f248640538c8118ee31b419b917518e6137431a8c7e89bb01cc20c85bb07f50cde19b8279014e043c90c86b5062614dc934433784f248645908c7718de22646408c2f011e019c8b780cd0e261fcc3e7870f10321e9405386b50d5a1adc24f849b0b4631d429584e109ba2a2c19b8b0a913330bc047806704f248648b780cd0e1e20643ab872b05aa2a2444c8ca9094218cc66085990b6a328c4ff8cb291330b54053808f0d6a1adc19c8899030a060c009810b033209ec1488295052625bc5db8b911882302c02e80d701692a2616a921918ee12843198cc10b3216d463989ff18fd09e661780a7011e019c35a8279170e033438787111032201c39587570f4a1d345498b8b151232a46518c510882437c1328ca522e248042cc83970a623282544c0a704ea45d45c38c2f011e1ad435b833915120614009827b052a46a43fc91b718d52e2e5498c2f011e019c13c8b87019a1c4c3f987cf014e043c5c58c6b18b2312c5e88c5f093a3194515920f0a4d2e2e0538b7b8d6a09944e34a93985e023c0338279170e033438888070e9a2a4c5bd833918a2110413285a722e12dee05386b50d6e2a2a549c65904f219841ec85d5014e1ad484680a704f22dec32c866107b21754617808f00ce2e1c06687130fe61f3c35a8b8b18d6312c5498b9918c63192549c0e915252e2e053827916f630bc0478067170e033438888070e9a043c1328b8b182e28ac06a86590cc20f642ea80a70d6a33f40538b7b07b2023c03380cd0e1e20643d2870d102e1bdc35a8b9917923404853928519ca34141cc84232475305e1ec91bf19012e2e053827916f6196433083d90baa) (q (ReplayFast.packedGroup 6 0xa545b944e18d6a2df46078c7b033a0df427d893c8307029c35a86b716862ce4856833909c105f609d818302fa058c627417d8306312c19c86c10d6a1aec35b838d181a0df453c84fb02fa31920c1c13b04f6060a307c6650cb20c8a13dc6650cb2058c191418382760af435a860f02fa03ec03581d5011e31dc19c82190d5a1c3c40c872b0eae09ec14891870c4606640c1817f021a497a356cc2119d603e4914462381f61b0435f9185230d183e35d86c1071a1afc35a86bd090e070c0be86c10d7a0ac435f86b50d761adc2b08c77067233ac27d893315022a1c53c89ed013e07dc5b945e589f6466a295c5650a5913960ae81c088b705445fa4457893e03aa1b7d1eb0cca19640a8832286d746240524337809e0222103c969125d065e27d80a70d6a1adc8c18b4a8277029c5ad410fa4fa095a053c10f014e0dbc09d410f8276029c08786b705a60c3c1bc92190d821aec0cb83910356450c17591f916e9065e09d80a7063a48641039137188a2202053c13b021e1ad435b836b0136029c5048197006a116c07484a506f246841bd8456814f0dac04d8207017e031c09d80a7021e1ad435b8bf109ca2fcc1678379051e0dec01b833708b513960538bf104ca1ad41b590df087a04ec3b686610cb2139450a85d52332452c4ba9143138a3002272c13b05ae49fa1b5c13b021e1ad435b836b012e065c01991650d6a1adc1b58097021e065c00f8033141204ec2728a150a5606ac8a1920905d514ae10380a70eda473430891ce89cb04ec0878a090d6a1adc16b837923420dec0be84578d6a1adc04b810f032e041c89481991412081c22b8c0303b6309a22bcbc703a22f9a1b5c207017e031c09d80a7021e019c35b8bf104ca0dac04c911d059e0a3c1488379041e454a1b5c0a70276220416b88990c5d081e09d820701ee0dac1b7c74900110dae103809b021e1ad435b836b032e00d422d80e9091a129c2f2836e86d7081c35a90df0276029c03386610cb22fc45fe8265057614ac50a85d5092e169c8af885f2389081e07b813b06d6043c35b82d3061e0de490c86c10d76081c22b912904060e4222bc0a705722fca103c13b06d6043c35b82d3061e0de403980670d821ad435d8457012e44a40cb81070722081c075848d0c1e0334048809309c9183e0338711100e1c8409a813b061e029c8f8445782760dac18780a717e90dae07b810f0d6a1adc1b582b708ae025c0cb8033051e477a22bc0a705762fc21b5c36b0276029c3b684570c46285222bc36b091a476c09d436b86d604ec1b782cf08ae02440498c7488af029c3b6813b06d60dbc16782d7142a019c066870d102e1bdc473861122310dbe35a86b7012e043c0cb8107006644a40cc8a090276019c1bc91a1051e0dec3d28091019a1c343888817100e1cf439081f9026a2f1a1b5c13b06ca029c5ff8bf106d61234249860e86d709940538bff012604ec03380cd238a1c448a78bf28277029c08780670d6a1adc09d8bf723e6025c504819701ee00cc01a810706d6329486f845b194603a424684a7093612941b7828f248232bc04881db0eca03321b5c0a7027647cc5fb86b50d6e025c0878197020e03dc3b6809306d6314490c8c6f22de184422084570b46076c6228cae8b47019c37380cc88af12342478cc119450dae053813b23e60dac0ed81cd19a232ba1b5c13b014e2fdc35a86b7012e043c0cb8111176603dc8b486f7102e1c3415d809300ce0334246849108ad04ee053810f0d6a04ec356921922de1d241b586b521be026c053810f0d6e168c5fe8197006a116c24d8cca8b471ad404d810f00ce1adc3ac85a3032e03dc01a810708b6123424d84a50eca2e8c066476580ce1c44403872117c2455467545a3814e043c03386b517862e9460480f7092e033438888070f2e168c6628393073a2fe420183e709c614dc6024759814e019c5048ba5181203dc24b80cd0e1a205c37b85a3198a0e7464f4749894e302a356c6b50276029c08786ad06d744f41b546ad857a1ad409d90df014e1ab45fe8c5901ee282413289ea8d5b04ec33286590eca0af4295843d014e019c6048bf12332125c07b82650b4633141ce8bf908064264371800f04a1168e053849b180114ae35a90df014e043c03384a724f2331401a839d221a2fe45fe8bf117e6010c20180f704ca020437b88170e92479a09dc0a70eda14ac2d1921911022824356852b0b46486444086b50d6e025c0878197020e03dc504917f00ce04ec5ee8c7501221b9c066848d246614dc66f46e780ce1b9a09dc52b0b46486444086b50d6e025c08781970222041c01a80f7141245fc09d806701261d64066848d0922124c50c4759814e1db490c80670e22201c39087590c2246ea3acc70d102e1bdc03980671782335401f807d00fe09c41ff8d050b760fe22d1c52b170e04ec38a80a7021e30245ff8bfd17e2024c24985a3231a0daa2d1c26501ee029c3b680670c421bba09dc52b014e1db43ac92191102282407b86ad22fe04ec35a810f0f1e14da09dc8810d6a1adc04b810f032e041c50483d90de2029c3b680670276024c0668711100e1c842d187f90c2249ac09b47f980ce455463d45a38b462faa09dc06718ea2f7466f809109c604ea3acc52b0e2a0f6432c86610baa029c6048cbb17e114ae2958c0b0a5624ec295810f0d6a) (ReplayFast.packedGroup 6 0xa2e0348093020e04d609a87230fe61c4c07c80cc82fb043c35d86c1071a48648b7827b02fa01cc04b86bf2252071c07d8089066e0a2c612433780e6123407582d50a56106c378428b821e44a40cc921922de09e40ec8069012603e41be912e84f309e4087427b8126282405391a716662ce403481d906fa09ec5978109051607ac5b1849121790a2e0538a09166601a404986b5225206640fc87430fe61c4c066848d092214dc5b1427b814e2d0c36086bd186e2cac158829513f509e65048be4840f042409a4197814e2d1a0c1c715021d05f602880970d821afc35a86b723f9043e087921902fa2ffc103836f17fa123c1df9219174a2fdc5f681cf06de2ff40368bf3058603e40668711100e1c840538b350cca19640c1845b0649060e1b78bfd00da029c59a815d02a232720bec1831906060c272817c830705f43328659030605f408792190d6a0a2c13d41838296058c192417d821e486403980a70d821af40be8b4b194a31bc0c184410c22065c081827901120144029804f22360ab45ba8b71125109e622080a7169610c43ac419782fa32a20c1c2d512de32a20bec6bb0d820e3408792190d6e05f460f8c7506fa1baa0bec10f0d761b041c6817d0306138413c833908860cdc04a817d0672110c081921900e61b0432886b50cc21af485580890862163c0cb860f055a02e425a852c8c1f086c12343378d82486435e82b10672040c03986510cc242ac04484310b1e0cdc93086c10d7a0ac435b8c2b16ea27a219bc21b048909e608186bb0d820e3490c916f00e63204607837d0c1e106c19b8c0f0d821afc0e1827916f9183e90c8c0f06fa1ab463d80f9092607545d286b518e601b4066870d102e1cf4307852c8d5b1ad4902452b892633ca270c10f0d761b041c6817d2432060c63b83390886138429586b50bcb034c06b85368a57486435d86c1071a138403986bf0d6a022429586b509de14b2270cc77032f179419c8c2706fa065a0c1c10f05aa25bc0c144438d7e1ad435e86b700a2013c88d805516e212244998935087e24c20c1c10f06de0b5435d86c1071a05f40ea921922de2e9460580d7095a138463b874d009e1ab438787111032201c39587570f2e110c315836f0e9a01cc2cc818307fe02220c1c76507d2332a0bed219030631140be4765891e332a3a6c06d19950dbe2558cc0821f0dbc08783bf927e2fd21b7c10f17e201ac5ff809317ee0af449786b717da073c1be80f90e9a0efc1038c090132124c600836f140e0a44310828d041e2f623a6c10f17ee2fc415e8bed01f2073c6029105014e2cd4600836f0eca081c60480990e9a18d4603476580d61284317862905a216648af436f814e2cd4081825f04ce2fbc8a48c06821f043c1b78c8309cb029c0b18b4a86df043c652808f182a072c1b791cb0eca320c60a80f918a201ac15d80cd0e1e20643ab8441014e2d2c0378ca9020610c4272808918de00743a644e58576029c5a586c10d7e0864308827d05220a545c284e5230d1d9622087598c6a32ca3a6c10300de1b0435e86b7086245240448021009e0ad4146436f98a20efc1b7474985a218ca311c06f00a602221dfc4ad247e45aa1b7cc1503961aec360838d011e32bc24884fb195249d425080f900d60aec0668711100e1d34637836f057601ac17691e686df31bc0538b4b02060aec03586c10d6a1af435b8a79155209dc4f98a07055a099c8a48cb2851742a409d414d89521752087c14d021d09ee0538b43215a466a087c10f0cca196492c836e832f1ad435b8a7914f613ec3088d00821f1aec360838d021e0af40ea808f0d6a09ec62d8c1f00d60df407c8197077e337c3118537091a0a2a311cc1f0d821afc5c681c304f10efe60f81d5011e1ad435b9233019a2aac53e870d02f2205c39e81f884f71ad413d836f077e188c89f85368c470af435a86230a6e127c62f462381f20df40ea808f0d6a2a442498537051701ac04c86b701d2127c1458291053e281c12f8c408c1f14e40fe436f8d761b041c6836f014e1ad459c90ad23d90efe35a8b2705b3026436086bd0d6e4514145427b8d761b041c6810f05b2188c0be806f04f6025407d80eb093e12a463b8339077d09ee31186b50f0a043c35d86c1071a1afc0e1827b0c461ad429b833909520efe1df8cca84f7303c5be837d04f306744a0417d814e1adc5b38b431672184419c8cb4821f043c0be82d123a9043e35e86c102fa026416886b705160a3c10e82b5021e03f401482bd03aa023c13c80eb094212ac8bb827b0d6e0b4404c828f043a029c5a08a17167a49f4377410f82fa1adc1688099051e08741458291057a0754047810f18b630f460f806b04be0df407c8279140d043e0be82d123aa1af4360809905a21adc145828f043a0ad4107802905220af40ea808f04f2043c25680eb01f6183a087c2bd03aa023c30780fb01d61284255917718be023c0ea82bd0d5a1c44403874d021d183e0538b411672469c59e806b06fa281a0bed243014e05f45ab819702c632320cbcc7506721b0435d838d183e0df435b8a7c82fb05f43a4860f04f61ad485480a7032e2d8a307c60f014e46923a4c17d09421ad429b86228dcf1c4c06646238d761b041c6836f0305138636086bf0d7a1adc15881c309c20ce431184fb184e2f545ca46238d6a1adc53c89ed06fa))))) (q (q (q (ReplayFast.packedGroup 6 0x20226fc2bd06fa137a5d2c0f308be01240524ba381e6117c024836a973b010c20183e909fa01fa5ccc04f016d2e56250862c9723079c08b818e971b18742444b8b81ae0354317456389de15762b186c70ab92e161be81cf08b52e060ec91b896fb063c0c9811f0a152dee029843301110ca6216832896e701040404b7189ee14ba2e1c49f0a6916f62de85c30cd90e9e1d383a50cd92d9e2ab84bc96c70e841e74b5f893a0fda5adc49f085e13125abc52303f50abe10882af24992a4654882528827104c1fb4b53833a07e25a7c07103da03aa4b4c05d12d21fca5a5d21101452d1e38e913496670de41ad8b32968714e42974b4188ba028a59ec0e9097d2ce62a6820c966b0ce40ea817e96670bec86d4aa983e22aa2597c39507cd2cae03083ce89cb07b403884e4964f07ec051919d0e7d2c861d083d295530b5c8624a9389520fea548d17907d52a2638d8706950f46ac0fd4a81820642e24f4c9e90e0d29f601b824694f7127486a49eb8b1627aa00cc13721a2006253cc49d097d289615482a70dad28662cc860a942f1ddc40d4a0987364352503c4e3026d27fe3d1913493f3151426249f3826e489c0c049ed80520902157c6f7229a093a155c2af0da60aaa4f5c39b08260f4a4f4d1bd049d26662c583d2932307ec4bac53909e925a60198130927f1c1c60991b8927b03fc23b80b892770e6c1e949358d721e2c1bf43a187420e7c336493380fa44943d6493190421f6c29d476781e6011c14c8766925f041425f43298d42182a190c3210cbe0ca2494c25522f20fa2005c0930015239e01190be8ecf02343b3436b811a0daa44cc06b17b11bbe03586ee910303c48c5485f80be42fa414c0932501209e15d92848dc701b43714825839a4572411c0912419207e0499162903b12448b64819811a484a40bc6b721c5081e0e68206901f07349184807839a48aa401c08d18911ff605390ac8fe70174120408180ce020203ec06700f9020e033808280ff019c03f408580ce021230bc6af0c2d185635786148c271abc309417f811e05fa127c06b049d029604680a484fb024413e4181811e06020c2c08f03090fa603683e88143023405044478126111a1f3c06d07cd0fb603683ec87d701b41f5425380d6094a12bc06b04ad0946035825084ab01ac12a413780d204da09cc0690271111604984448893024c22440a3811a028a184c67706110c1e33b8306861719dc18544db8cea136a26cc67509b10c1633b830484ff024413f444b8126112a19dc6b30675140e35885028a031ac4280433f8d660cfa19ec6b306791a4e338869289af19d426b457f8ce615fa2bdc6730af515f6339857c8fe3203c40147c1901e1f023f0c80f0fc11fae40f881c8e6b207c39a46e9900e1ba23eec8070fd51c6e403871a8f47205c92d46e1902e1b823c6c8170f451e2e3c6878a8eff1e343bf47758f1a1dd23b1c78d0ec51cee3c6873a8fb71f743ed47cb8fba1f2a3ddc7dd0f751ce63ee87388fdb1ff43f847b18ffa1ec23d0c7fd0f411f8e3fe87e28ddb20a437647e990521fb23e9c8290fd11e263c487d28f9f1fcc3e747438fe61d0a372c8190dc91d1e40c87468d73209c35c4821904a1ae240ec81d0d71201641186b88fff208435c464d900a1932376c7ff0c99006637680188dd31ba400c46e58dca0062370c6e10031116e07a806708b51fe619c81d505860da23e8c06b22651eb6086806922a111060e5844089bb127426e47a58cee478a3cbc6b124151e3e04c90ea8f0f026487647858cf243023b6c09921c11d9603a90a48ec3040c8514759820a42da229c09b08a502f604a80bc8173025405c45918cf6164222ac09b08a9116604d845884bb01cc12e428f81320a3a143c099050d0a2604c82888eaf026484b428d81320a321a7c6b7069d1a8e33c86a28a1b1ad4286450f8d6a143a288c6b50a21142e35a850a87ef01d41fb40b7812a02da05ac0950169163e33d858e8b2f19ec2cb45938cf6164a2cac67b0b29022603780888d4b19e435246a98cf21aa2353c6790d4d0d5635b835486a31adc1a8434d8d6e0d323a8c097211d064604b8190831f025c0c74195812e0652289c6b50a250fe603a83f887f701d41fd474d814e468a395c3a3218d1ca608191488e47029c5b34721814e2d8a38ac0a716bd1c4e0538b568e23029c5a9470f814e2d3a386c0a716851c160538b408de3029c59c46eb814e2cca356c0a7165d19460538b2a8a57029c59a44e585ae4782270c6190dad116e90b807c88870a441204441811e042c0cd817e87fb11dc26043bf8ffa1d820dfc0f722d106f60df86d503790e3e30e82ac870f0af407c837d05e50dbe03a83fc866f15240f2853485171f443c3427ba43e1d4213cc6c70daa0e220d5c38f0d920e1a0d4c1d9224d060e3c487ac821f205c39440cd821e0334332865914120c920bec08d01e60a6402380a0819b043c053817d02c62d5c5a5809303be44a40d481990356282405386b5166646bc5958b2f057a01a40ec80450306028438288190e1e03345ad849121522d8a0c1c0a705220a548ad8b4282fb029c0be8b4b02d232b20bec0a702fa2d5c0b48cdc82fb060c90c916f0d761b041c6810f04f605740b4827902fa07ac19b8c2503b203e41be828a866f1244924428b80d2024c04b86b50d6e0a2c0ca8199225d) (ReplayFast.packedGroup 6 0x46a62e9919f07fe038c0688075235205848d6c4c520e946a620285d3233e0ffc07180d102c21f6626290848ba70ffc07180d10fb2174c20291a7898a3b4a8d2c76f0615174e1ff80e301a201d48d245cf8ba6196c2e747d987fe038c06880750fb246962628ec08fb30ffc20185051d7201cc752915b13323a6c13087d8a34700ac00d867b07a62ed28d0d03f080a41528cfc3ff01c603448c584c52095466e8cd84070806410a8cdd02d080a40da8ccd03d22c7100c81849998056006c4cc485584ca458a3ecc8670fb221528cbc1bb01694656013801b036204c28aec58b22b93d1e01e893f01452a260d08a889c2b38547a3819f1c3d38560d0819b1c29463630e80b30915462e1ff9189a2b613d28c3c3990889110606f802703224274885433b899a135c3d987c30eee14040cd844103f20d9c19d518590161dbc1825183a30634340cf8d50a30706840cd8d0aa2ff08dc2bf4a8981462a240954bc9802e00145e4516986b645a28bcc1cd0f4545d6015801b0b0e0f4a876c687065e43b27e0c61b0dad2e761ca8b9c9b1f01d4039806f1b1e09ac7e04fc380e601bc6c9826b1f85456e198915aa2e71dcc182516f80de376a8add15b20a6038c06f8534a2b745bc35080e301be13cc29a915aa2df0cc48b751718c5e174a8b7c0e101be01cc03883210d0e0c9c87682fb06f145b600d80290c3218741244c6986c231a28b4c519031a07028b3c3e510ad459628c86d6a2c701cc0378d8904d63efa8b0c56d0ba1457e03a806f1b5609847e7515d803600a412347d58a761efc3ea515ba09a141607180d109891196071802b08ca14142294369839e0da2371c6e304a14556333866b0459454e147828905f645461ac834e81970fa4065825087ef12ac1fb514f8b7633428a5c2bf01e6460284ec35b2139452627d8184a28b074c0868136a27f0eac33650b18a0e42c212bc2c104ad44f602f83d493e7074c086819b13e544de07d808898bf06c462f4c6b86ae31aa89ac07304ba00bc07551338d6e0d5c36b512f8cfe1a3286bc6dd21ad44ae2b3857a8f7b18f431f87bca253078c64e511f8da61b440e181c100ae02e2871c56d21c531462c8858f00c23142309c6210ad6184a88dc3610c3a02cc158511987820f2401c40bd80b602f23b8c6770ee1441e6c48fe708063fa247fcfe31fd618447fa486991fe178c43451058d0a43b636d86a4a1d71fac32184d8a1c717f42c750e18532390286ecb410a79431e1058390a18b1eec26b50c18a3e121a743ce8f1d0e06746f74c158246305285fc09501320ac4155861b180d1dce3f1877284130d7c04a8097041142e609181c48ee31dc43d250b78ace15f2856c5f30d19082628e82090385305633888210ffe1eec60a50ab8bd615f2852c4cd09b11ef626c83070eea1ef2851c5eb10d1425e01e807c8b5716ac33646f3900a1bcc31b508f900a1f8c2bd4bcd891e2f32603c01d005e091a30acc070c29423626284869a0b0bd48644d01807a01fc908880299fb025404b851d040a070a679c095012e05240a781bc983b30743ff4cef9896135a675c6d507213396338868d10161f7c3f586410af9338e166822304b9337e89291b89373016c05c49a7937226c41db89a699bb18ec32384e899b308a4115866c99ab1b2436186bb060219b411590da99a3086c12e4ccf98aa0d8405b4ccb81a6130a663c06b04221b82209c39b0825330604984910f4532fe16381dd230132ee07980f91a1932d60f48cb38692063a657c1e301d532b60f280ea995312ac1fd4b21893a1302463c061164122ee64e80eb012e436a45bc8bb116e0ee446348bb87760ed445d4ca5820a03f46fc4ca389f61112650c72f0e12028a0bfc1d3021a05fa64fd21101412d063ed8820967303bc01e8b390a9a12fc0cc8b40993b026416780ea993304240868de4991b04748854c838dca1be2640c2950432481a63fc061007131ee2b98c778d1219b263ac35d0c3a02ac1584c7381d2035c12e8021011131662518c5898e30734637d107027131b61a487868fb314ec3eb87d90f6a203426d84d9080218f43464c6b86e20bec1a64c698a3e02cc0e34c658abe158427784c0931326244c685eb14d526262f985e71311318e36d86d698bf04440c74c5b81fe130a62cc3a307ed0f5e2bd87e10fdd0f361e6802307ad315607f80b898a30e741e74c4b8f762082624c7b50fbe15ec32384d6988306340e247ed900a1fb430b4c3d8cce16442c78061073e0f3a61bc519184930ae39c8820984f1f5c29d4c25831a143260fc571007130763db84d8982f0b3c1bc4c15901a136431e90f2981f15c42b78038981b0d6436b41a5824e0692603c7ed1009301639b873b101a300635c863921e52fe640d82f50eee0cfa3e4c7b10f912fde17a833e97eb08741444beb812602445f54bef901a1fba5f6d1ff21e5068e047808d03ee068a5f5c5670c2d2f9e26685028f3701ac3cd917b221e003e8c0800f04a12f9604984930f452f8600f824097bb072c08684fb00152f6e28b851097b30e6c20890d497ab016c05b4bd180ba091a59cc10516712f3e1388bcd873210145e4c3e9178f13f4040445783ca041422b4bc380d2138c40e90d3026d2f06022806901e22ecc1038bb78e3a1c0a5d9c1a101410da615e837d06d12eae33d82469753010c07b8271080e)) (q (ReplayFast.packedGroup 6 0x419c203907a8a8701d40378dc688831014842436387fe110446887f30a9e100c1b18d0f20e2150c83643638fe60d8c22088d10a9637741b1844111a21fcc2a7840300e601c441285591f423c9c4038ffa8ba7086444c455986c6110446887f30a9e2094202807300e215647dd900f100e3cea2acc363088223443f9854f1cbe209403980710052156477a8f092366099415d8eff0ba637047068299108d174e03880731e12084407a80df00ca0d6462f8ee7011e072c92686f7229a467c3d1455986c6110446887f3104a174c039802901ee15647c291b3039a3f14020826b00fa1bf43a181fb03fa0df47fb885106b20d0c6e08f53033a38ea428c0df00e6317c4998f52904b15340ac90528ab31fcc2a788d106c63ee422e84630ab211dc14888251f2a024c73345598fe609941b18e230ab221427dcc3ff2395388e1328846904b0aec132802908ba118c7ca8e231cce46cc24788251c593e561328ecb81ee00f47654e5f87fe100c78c854b1cbe377278ccea91979397e20180a707fe038c07080d100e601c403280290dae394c8388f271ff6153423380f705763e84260906b039a117430e847b091e0a2472f8f19203137766ee904a8a9f23442a78f5f80ea41d279cc2c1231d153e468807100ea3cb422087f30a9e15347d58073100e400a729c0e301a2394a78cc03d1d71214617488509db7009c00d81309db30a64765c803242201f26c7c2651b1d1566013801b06be04c22a7c07520f1152e1ff80e301a201cc0388065005203dc7658403080a3b64132854b20e2420c79c9089236615642608fe11f72117423b8041039a0f8c739454b80e2153c2a58fb1100e3cca76cd00d0a96401a765cd351dae01d44038eca9daf01d40388f2c9d9741e42a78faa8fe723443f98ec580de374a6eec1590ac9343e015801b0a360f3a3f9c8d100de36c41ff80e301a21fcc260486f86b2063a3f9c44106c623448b7886f1a1e1fca1f1c2bb04220a641f14dc181a2006c8cb43e386d602941f18707237a0942687c06f16b91fce3f9845d0a9a152c2a18ed707fe038403a807100de01940148dc71a9635d46c28dc1039a01342008ddd1a1e1b5c233861d08f6373c1448d1f091e3b2c0788ec506d5343e369833123511fce76b8027003600a48b687f31756343c857486f88820d8c468916f1dae0ffc23a8ea9215e21bc013801b00521fcc687c361026121be1b1844111a245bc23a83ff1d523b5c8578027003621bc1ad813090df11dc687836307fe3aa423a844111a245bc76b90af004e006c098836110dd3b5e07180df22d53b461ae82b49d9701cc03782bb0572361a687c0e100de00a4148828710e73b1468782931a2521be43a887310de19d43598d049d8b0a5414c8d7c9d5300ac00d867b07a5394e23a84c091a311041b1806f1ca623442a28ea89d730a541b54ea982c236ca468ce5300de3aa41b148c5831a0bec1a748b7916e23141db88d09d5305846d74e5388820d8c7548e5288cf038c068846709813aa620183af00ea3ae42a28ea89d7301d40b091989ca7029c220836307fe01d4039807100ca00ac00d8e530a8a15242a085471d7203d40b0903107a63af433d86d7232a40f478a8f5d1fda1014047810d209e26647e880410422493437b871d0dc20f744074ebd8056006c1e98619079d3ae60b08f909ca7394c0b0815b1f293aa60b090409ca70ffc75485510aaa394c0b090349d5b130430c860c9ca703d405380710056006c1e983cf0cf6186422e84770dae05848ca8f5f1e32394c08681d31e8d3aa60b0904c9d3b40c42a290348883462c2204e9587fe13d23ecc2611fa1110603791bb0ba63a541ff80e301a2101474e87d901c603440398999098a401c2208fdc9d3b100c1ff80e301a213148364e9587fe038c0688075231646b2746c63f060d34d603a807320050d8e1b180751a6a3b02745c80b0f6a136a741c02b00360f3a69ac07506c63b1435685451d851ab61ff850486c70ffc07180d11a6a10141b18ed91da627e476d43639a6a174c1ff83630a0a100c75c86ad22ba3a6a356c0731d4a1106130885c86c70ffc69a8403234601bc35685d301a201cc038802b003611047418e7f1d4a3ae476785490a82151c74980f5039a26648ba83d31d361b5c2bb80410422098492686f90dfa1d1c3a1823b03f607f4148819906f602d41b18df9033a0a5c74583451d593a0e038806f0a8a15340b64441a34601bc356807300e23b5c7688ea91d063af42ab85551d2a03d48e5845d08ea118c8e38ecb1d1a123c1cc844109ee11143d389990df6493474e51cb81c6034426051c7821a073407a845d08ee37f47a3c19d1e8d46fe03780730576349a69ac06f1a5234d469281671a6534d60378d3500e207cc0b6918b0a8a34c22e9c3ff01c6034403785390ba646fc8e2c4c51a61470e3cc917b21a246040068136a37f14e48df51c1880236fa8dfc5d307fe038c068806f237e13146d751bf82c2174c03791bb81c603441ff84c51ba546de2b68590a35f009c00d851f026146a6306860b0ada1652888c2bb00ca44428cfc3e304a1220604788808ba7174c8d48161233d46a68d485d7235e43a434951b5858e449a8d7d1af080646a42e983ff22b6038c068807300521314803906d23663f741308866a367162c5e851af87fe038c06880752359) (q (ReplayFast.packedGroup 6 0xffc037885b1a56100469b84f11a45353e0f9806f00ca0aec65d8716990f12540f9852101c60384037879d07da16642d38c870c62378269cc5511a6131be038806f1a9122de1ff88b68ffb004c3f985591a720d8c3fe8c6f0dae1554698c16111b301bc69847fd8a42038c06f807100de00ac01386b50dd6331488684e30ffa236269cc06f02c22cb2691c6c50da234e42b04c8781c6034436286d10ac2130430c860294570ffc038806f0dd62cc46a284011a92353c2a885550d4228aa637c07100de321c63781611a45321e037840102c234aa637c4e3092a07446438dc100de01940b08d07237e02340788c6e9bbb434409c4dc1803600a41538240990f1b4c1ff8ddd00de058469b4c5f8fe61564039806f1b120584693494580de01cc59f870514551fce2ac807500e61fcc4a28fe902c23a8a515cd390dad251651580430fe6029c2ac836300ea37047068e230a7215442ab85551c7607444a28eb1190e1b5c76d80f5003600a40cc8361150e09048af494582c201d40388e7d18be03d44a24e3b80ea3a440b08f8e9c471ab4706c7f30ab201d481e81611d812a1e543807c9bbb1a848d44dc19456101c3f9855907fe370442d80751d823b1c3508d389b8328ac02187f3002615641b183ff01c60384068807500e2019401491991e22119c69781db098240ec7c7845d0c3a11ec24880f50512393480982c11d7134e607180d11d5934ce14c80a49a5f155c2824a2b80ea004c3f9902d0ab2058475b48258ada163a3f9c40306c6004c2ac87f3104a01cc4288fe6904b0d8c2ac801308061fcc039816110a23a823f9c0711e1e058473d401387fe00ac00d83cf0fe615640b0801287c701c403781d103b634f2009c363104a12542ac807300ca34cc1f181db09c6004c51584051da63aac2318ddd1d9928ae0ed849501c60384039806f00ca34c46938a2b1a6e118c23b85570b4234bc6838d25103a03c48bd9181059218bc69c401386c620942ac87f31a660f8c27183af0bae1a84009840d0f42204434988de802715643f98363104a34cc1f184e303b612540398dc11c1a11dc23780131d49383603980651bf237ac2318df71bbb024c4544dc187c61a8404684e303b612541ff860d0b1601cc03288a91d2e09ac42b43e388ba12540388e7f08ee155c6f18e7503a201c40378d2301de00f42028e8500e639e4032801b0052099415d83e306d6377473b4d33904a0ffc1b180711a66138c2828e7e9a670d8c412849507fe01cc0388d33080a37042828e7f1d4a076c7068df908de004e76480930576099407b9111002646c2706c3ff0a0a1174077803d00e63a94032801b0052099415d83e306d63a6c6eec2910b1609126e0c0e301a2469a699c06f01c603448e24a2b811a024c683846f1a5d209603a882514563b0262fc07300ea0aec7514a2b8fe6216e0b08558904b1fcc2ac836307fe1ab40b0855100ea01bc3888ea91ca6155436b85570056006c7488825079d211e06f8027221620ce1ad8190904b01bc03a8d2d00e239f407a81db0a72148406f845d08c611dc75f8df50126124401e88251d1220cc5be8199164d20ce03780751a5a03d403283350686137c75a482581ea20923f9c3ff1d5215641b180e301a201d4038802b00361fcc4198e53079e117423b88471d623c4472681db10b61312467c7750615216e03780751b5603bc0388f11032e155c2aa8f8f0dae46544128f5a908f20cc1ff802b00360f3c2318e530fe601bc0cb8ea90ab20d8c2908071108e34a46a18dad09c614142aa86d7232a355c28784fb11b1211e1b1883307fe156407180d100e210144238f1b09c6233c2624847908e101441983ff0056006c1e784631ca61fcc03781971d5215641b1852100e601c44cc85050aaa233c36b84e3232a3c4c7818edf1df6143c27d826110b5233e1d784f1119e237c43bce8b0d25211e41983ff00de156407180d100e213142ab816a906701bc2ac836307fe01cc03888331d6636bc78a8fed080a076c271904f1332056c7e88f910082098407a807d0dee1c7409c483380ea40f23f9c3ff0056006c1e7851f08e6009c0988eb28ab315641ff802b004e006c3f9851b0a3a0f3c09888468fe71fcc2ac83ff01c6034425f84731066211e03a806f1a663b0c2018eba906715641ff87f301c603448d784be904b04347a347f386c601d476790750a9e01cc03880291d8a100c83690071e6646cc2718fdd04c2215a2acc36300de15647678dd31ebe01cc0388029092a1104201906d200e3ccc8d981db09c603dc1328fdd10660844888455986c614841ff80e301a201c40328029104a029c43b86ad1456100c2028f190fe6211c7408f271e76156407b82651ca646cc2a98eff09823bd4020845d08ee07441f18e0c908f0d8c51584e307fe209443b86ad0806101442387f38a42038c068807300e23a9c7848ffb201e156427187f2945701d4039900300ea01c45158f2c8fe71fcc2604b75852a4072515c2bb104a099407b836303b6449a468c68d21fe0c1a454c0f704ca0aec3d191b10dee000c03e4877904a01d41b1807300e240fc78b8fef10a3138c423c26510ad20961b1807500e201bc6e38d4b09c6238a3f9c0e301c2037c0148ea91ca646cc23b82b510ee1fcc36b8a2b16e91fce36e82e91151156636481590abd153e2208ec48a97) (ReplayFast.packedGroup 6 0xe640df86f7198e45747f0446b835206b4273852509c611aa292c4e70706456c3568073200e099443344e787fe038c06884c503520e0c201906d00e6401c2a7840507fe149427184e70d1a204c3ed89991fba098429d885c8a4b004c1c181a9080a048c038806f11b61a4c0b6881303e611b63ed853e88d70cc446f43838026048c038806f02da01bc6e981a900260ffc07180d1098a042406f80d100de009c00d85390a9a376c0ed849509c60dfc39382050f1220fc29284f70322357c0cf84fb1a3e373c23480b6835b01bc0d683831b5d0ff60228109039a24fc458436381c603441fe41ad81ee004c0d681a9080601cc1b181bf1fcd0d8e009803f035a01f41b1915d10a90d8e0d48405035a004c03981bf1fe506b60d48405002600fc1ff80e301c2034403a807300e2019401486f9233a06b48cd91a11fe63c6c8278c3b0aae042425f845d08c611dc8248e55073202945938291051240520d6c6f70e3a1be40d4801300e20d8c61d838320963c540848b812052152c0d6854906fe41320d6c01307fe3aa48ce803f0056006c1e780df004e1174236846b08de39440518199033e42ec7ae83850359152e00981a900e23c5408480731fda1bdc01f83ff208e024c1cc8cc713323f421c1cc3b07fe038c068926d00de004c091807102e10dfe0ed8a0686c71bdc38e81a90806004c038903320623c3c08483630aae3a747c684e3101d0d8e0d484030d5a40c20d6d133031d06a60d6807503520dfc1ff8d2f207906b603a903f035321d41ff81ad1d520dfc009836300ea03dc0d483831a6a099415d915d055e3f6a1c1c07500de1c441ff80e301a2006c38c90750a9612fc667855283533b5c1ff807520ea398c4f480f701c6037c068807500e6019480181a920e60aec0df83830dee1be48ce8b3910f241e24f4c02b0036118c1e7487983b6330243ac16706fd1e2e10882bb13d21d5614c80a0835b0d8c03a801306fe06b40b39074835b01d41ff80e301c203440148d2f035a34ac26086190c3a0a243aa887910ea0ee4833475580ea2dd473141a981ee01d403980711e5a400c82f8265057606a20d6c07500de1c441ff807300e2059c6668f2d200604240df86f70e3a2e0482f85050aa606b43d68f668a970ffc03a90751ca6152a38cd07508ee152a1d8c407196d0dfe009807500e22e24778810900e63e041b180df004e06fc15d86f70eaa1c745c08f97076206641bf8e1f1c2a32d40c78f89066a32021bfc01306c62e2403a83b1033201c4778810900e63e040df86f70e3a2e0437f876b0576099407b80d1003602d414882f306fe1e2c03a8c1918361ae21d8c07500e23bc408480731f0206fc37b86f90e32467407b803f07fe01940958fa919163e741da83b101462c9c70f8f89243a3de46638093105e11a47d34c8b80ea00ac00d83cf08ba11dc0518e1e97132e241b180f500ea01c479581cd00e201d479580731916400262bc1bf0576280261dc013024601c4037816a90df037c0688027003606cc43780b497132e240e6807100ea0744797801300de048c356854502d92e261ff80e301a22e242624bfba42206fa5c4c363002603d401f812301a2006c5c487410df601f45fd8c3b199e315c05a82a71b1d315e00d802918d209046c74c3b8df601d4037871107fe01cc61d8c5718be400a61dc0f500ea01bc388812307fe01c49268c3b02da317e2a88d36987701d400d8029175630ea5fdc363002603d401f87410df61cfc8ce83ff01c6034462f8bfb245e028a4f6c01b13d92fee03a807317f5317e03a807303422fee0df8e34971314e41b1801301ea037c03a802703f607f40cc81a117f638540c78b8906860df472c4b8981be0664013807500260d8c5fd8e15032214540d08e4d07fe2e247298e5b080e398c73285450d42348a5c4c075171201bc38886d70aaa398a5fdc19b0332037c0688027003602dc28d847708d2317c5fd819101a2006c05b84690a3601d403787111a4a195466685450a153496068801b016e146c09183ff00e201bc69b816c97f701d4037871107fe2fec69b8f6698bf03440cc801b016a066c07a803f01be01d4039807100ca009c15182a706b2063c7b28f4b1eaa3d847a78ee5072e49340848b270df122c60d088b0964f024410c86e491b30114458c0f10145204638d872c835b037c01381ad0686063a2a1c1a1164d102e00d8029144a09021b1c3630816150c278807500de37242f8807500de37242fa8866881701bc03a840b1b8d1fce02280f11511102e2eb806f00ea36ac350840b0f422044349832d10ce0bb4458436380de01d46d5833100de01d474a8dc680270ffc07180d1002613143f9806f1b5e1fcc1b1485b80de35ca2acc07500de37148e08dd686c7216c46c40138fe61564009836300de34c42ab81611a491ff62908d2286c7004c3f9855900de35a42ab8dae8027317c3f980130ab20d8c1ff807500de07443fe8197168a34a46d58da9092a0e546d785511a72370468a8d3703763b6a6e0c70b01c603440378065004e023407880490e2e0b1c16084c11b4e366c22e80a30332067465a8d569a7301bc03a8dab00e2350c271849501c603843ce83ed0b32169c3188db68ffb1fcc2ac807500de1ff40b08d2c9a6f155436b8d2b81c6034423d84c08ffb0d8c29081f30ab2004c3f98d390ffa)))) (q (q (ReplayFast.packedGroup 6 0x5fa1a0c291053e2ecc68d421386821db2005c1ad08d606a41c1800f042a11940b380130212034403780650036123c1cc85250d921b3c36a852910de333c22e800b0096102c109871f040e1eb46a8421380e601bc03286e50a96153c10c82131af5153e039806f1b0e08446be454b81c200a415182888017123c08480e301be01cc03780651b1a35b46ac81cd01f20aec0cd800b07be2f7427b81fb1686370a294c6d50da611940b3810907fe038c068807300de122425f85450a5236346e182bb09c635b42a3c1cd01f246c2294c6d30daa122406f8027003600a445b8529108e0d0c285818f0cce0d842a0c2410b2914a6091806f230606f441e83b5107514960d481ad08d60e0c007821508ca059c00983ff0a4a1414235846502ce01bc2a885450aaa13c429481cd03b635da294c5290dae0ffc0378fb908ba150420085471af21ff46bb454780e601bc2a389451b2d151e1cc848f00de0ff46a78d2109c6321a2a0c06f1ada0ff468b452980de1b2c33d8b4d091222da292c48f02120ffc039806f0d5a151462f8b61166e2cfc27cc1db09c603e415d91b088d7038406f91d101991196071806f0056024c2328cc50e251196232834501260ffc07180d100de11ac2348b5518be1312235c34507fe038c068806f097e20bc62f8831076a2d32232c345011e024c04683ff01c603440378b290ca2342c68d846508ce1314221c5550dad0d16047808d0122038406f806f004e00a42218d0b1a260d141438361031d110e047809301a201bc00d886f199e11a46ad42178e3e085c90d42158352003c1c181ad002611ac10a82bb02ce216c07c81cd0212037c037802708862e043928c1305161d041b481f9066a06640cd818f1ab9110e0378dbf00960e540b3885b042a36ec19681cd021201bc032882d07be07f40fc853909f2110c6d18b27243511ae037800f0352038c070846b092e18bc6ec446b801e06a41c181ad0026059c42d837d042a0aec07c85590d42073408483ff00de01946df8dbb072a012c23583df24362c9c6d1899109f301bc0138199033632d46ae446b85da20aa221c06f01c6037c24a85351ba90f7e3a0873d18261e8c10bc3e1026d0856039806f1b25003e1c181ad02ce06a400983ff0806110c007821700e60d8c7bf81090429085e00781a9080a100c009803f070606b40b383ff00e6085c7c38f7f1c36457474180ef1ee211741358ed8842f003c2218383035a06a4009821701ee0ffc741845d02ce042407180d1037e1bdc38e837f07be27e471243df837e1be48ce803f014a0a4408481bf0dee1c745c086f9233a101401f8065004e00a41ef80a3052a06640cf846b22ba3d247cd8c6d1f1511ae7bb8f73196a3d0210bc00f088606a42018013070606b40b3810907fe085607180d1037e1bdc38e837f13f23e8a007c44307060ffc07180d1001e1544262400f8352004c032800f039a03d422181a9080a100c009803f070604241ff80730a0a15142aa84f1042a085c1bf83631ff9085e29c80f5014e0344039801b18261d040fd8199016e02d423d84771ffe314c51291a8842b0e0c2a28539039a004c08481a900e608547198ffd03422d1c1bf42158706151429c81cd002604240d483ff00e60194015801b079e1174231846b0a4a26642a18b7916ee38dc71e8e27091e0e64271837f11be1c7c393869322121b943ce880b088a085c10a881d09f219fc4004525821238fc80888b1176e0dfa235c08d012638da221c1a9080a100c009803f070606b40b3807308d614a407a84430a4a402c7fc854100fa45747e14541880601cc7fc810907fe038c06f86f70e3a1e341bf880f1d0640241ee83e108ba11bc297900509ee1112292c065001f073407a8109037e099415d86f70df61c748a6880f07ca0f8400744438806101429284431cba45747374443834203d401f8065003600a4103871f233a110c050452581ea101401f810900e601942a0852520160f7c7ef454181ea038c06f80731c7238ac92686f70e3a0dfc29a8e6c87bf02341ef452987fe100c202803f021201cc0328f9f1f063ed42948e21011a03bc8ae8f7b07bf08441ef924d07ba320a294c52922ba3dea294c0731f0600fc03282111d0611bc7d780930732320c0df43df8422098404680ef249a1bdc38e914d198e04dc1ef80c704a114963508e9488d7100c0b383ff01c6037c015802708d6145428d8d0f0a3a15040c884531f3e41bc7b1906909c613ec4f9446b880a100c1ff846b00e609948058fc313323fe2235c40502ce01cc235900b100e3ed2235c0f7007e01f437b840302ce01cc032846b22ba20ac42b8ff91f3e0f8415d917888d703dc01f807d0dee453438e810907fe01cc2358ea90a4911ae2018ff91f3e3f6415d846a8a4b042407b803f00fa1bdc38e837f0df2467429c80a707fe01cc015801b079e3af422e85251f0640240e68a871162151c0cd8e390dae21bc7a8452581ee0aec40382af1ef511ae407821107ca09421c1c1a900e60e0c201846b0a9e401c83680f704ca0aec8ae82af1fb911ae009812300e201bc235816c89cf1bdc8a6825488d7139c235854d070606a420180731ff6214483844e7802611ac2a6853907fe06a41c1810913d20d8c27381db092a138c1bf87270f1214a2273c1a9080a004c01f8073211240347399081011a) (ReplayFast.packedGroup 6 0x1c6638c878b01711e3e8598455006e0ea4612828c8f1700840118789851203a422a476d8b4e11aa3afc18d0a1d1d560c687498a1a19ac86d471b811e02445fb471981aa035c144803708a91ba62d385d512051b8e2548bd88ab3156448486e30d5e19dc049808d100a1ec423046e38dc6186446646e391f61ba4371861d11922fac2b387ef0fc218ac42946e98122023411b829b0ebe43bc3b18677060a191435c46e390fe2fac2b387ef0fc218ac42446ad85f60c8a315c235215518a60f983908ab31564446861d0c511566315888f0126023423087af0fd21562315c61b0c5321c4172884c8ab32fac44845538066007c123454f97de43ca2a5c0f708d5150e33583268a53449403f452580a6475a282c293070d13e6253874888d72f2437142578432095a233c05d02611196341868116350e0e2f4838288872b3c3108ad088831a242b685ca8817374c220907487ef0e0c56585f313510e0e2fa85f1139d0d161dd83b9134906a601e81a8868303ec5cc42a1843a091214ec575007108562d983f6837f088c3c741ad8b160184122860d053a0a8434d81350dae11cc25e41a981de327c03e40c7894a141c299406580ca031c4918235124d031e118823312590196488891d046e244a009c62901d218aa005c065001606a4009807100e6031c78484051e76100c793915d1dfe084415d8265037e0d0437b40c780e201bc6a54065801606b4063806507fe038c06884c500e2059c7794065818e01c400581a900260ffc0398345007e0e0c22e80650a0a3c1c7058bfb116101961c183ff01c60344262845d01ea01c407180df00e6019410a8f0708de3cc4049848f07320aec0df86f70f1a1e8c22281d109ee14cc79a438387fe038c068802b003612fc1e7821486c7147c0e3434580de002c03880c70d5a352219dd1ff0d250abe0d08754818f002c0d4801307fe0cec1a28403018e0abc01f85510a8a15542ab853900e201bc37580e301a21b5c62f8e531dde3ca470380f503a248bc2a142af80e23aa45eb40c7880a100c01f85450aae0ffc03980710706031c05f836303a23cfc7948f0b22ba3c0413282ae86c702fc03880df00e6009c7778eeb1df23bdc1b1915d03ae07747018ee91dba3bb41328343031e06643c54383880600fc2a2855700e20ffc039806507063bbc7758ef706c61254701808d01de0ff613282bb22ad0f8e37b807c8707100c2a283ff00e601c403280f50706472c1f18f291e0a381c24a886f1dc60aec0df808f14010f8e038807300ca0d8c2318e051c1e382424a809318ad0e0e07a803f0a72150c22e8fb8868b0cec2a2855700e201bc00586eb035a06a400983ff166234f46a683e3070604d4205834507fa3422205c49500e201bc068801b06c6333c4378d4508ba11a469d83951a8e042c0cd84fb088a44e40c043fd80e201bc005833b0352155c2a28d4d07c6125469e8013008a03c40d0806f00e201cc6a080650576486c8ce8755014234fc14889ec87070ffc3698e5314550cee038800b00de0cec6a44341a29a459c128433b87fe06a4005821500e206b400980e100e600ac00d8029007e101479b8f0702ce3bcc07a83d3133215dc77e82610422493437c874704760a4414982891e1908560388c6f08063c92094c4cd09ad003e022854280170e0c00981ad0352003c00582150251085e35084f48253059c1ff806f0056006c10b81291ae60ff422e83ce8253085c1ff83af02ce3a0c22e812885ef2d0429f4129808a0234084807300de01941a08d651b2207340d080f11162123c1cc8a890e0e1c0c384871b18261ba4087878d0f461d0c094837f05ee111415c833a868302741ff806f07fa35c465d82bb091e0d040ed8d770a8a46221a0c065011a042485e421782ce04241ff80e301be01cc037806506820d8c7418d1b1a1a344422e8093091e0e640e680f90576151c10b84e322123484222854516e10d060b3806f1ae607340378dcd091e024c0398d930212019407c8340842b002c1ff802b00360f3c005846f07fe27a4007806f042a023468e421580160ffc1c189e9001e06b40b3806f1ae6002c237845d07fe27a4007806f042a34721efc507032108560e6800f002604240d4807300de01940d080f111b2467410b82bb1b25002e0078383035a004c0d4821500161ab40b3846507be042429c85450816012c7dc81cd00de11742348443018612542a18d2088870734084807300de03e42a18d1109f23482205c1cd00e601bc6c68dc3057603e4271849523610f7e08483ff01a201cc037801b166e359415d83df0a0a15146bb81db092a138c8d88cbb08d2333a1efc4670056038c66280d1050f131409ac5510885002e0d48383001e085423281ad02ce004c084807300de01940058287091e0e641ef8d8d1ada0aec0e6813487bf0424039806f00ca012c1ef8d651ad60aec0ec8b81217a1c7c65d86e5164e08446b3921d1ac50f7e0e6840102120ffc039806f00ca03e42058d971b161a841be82bd07be25d40fe440b81f20734084806506830aec85e428787fe01cc03780651ae236446dc81cd01f20aec1be83df03fa14e4282400b83520e0c007821508ca06b40b3801302120384039806f00ca00a40058d711b2236f40e68395009603e415d8217228e46743728b27042236846c1834118da0a1c6ad83350336)) (q (ReplayFast.packedGroup 6 0x436c13a87ed0c7619241ad8c5f004219dc3ff880d0d1a30042eb81231a7e34aa56bcad715d21ac433b8af3087e3062645c22f191534f61ad84cd1a7a2fcc26c8177075e048c6a0c8bd102e317c2ca80211a7f1b4469c4d3d97ce293421f8a729a7307040e280fd017134de2648bc29a6b2f9c56f843f163934ce26690929a63223c1448d2f804200dc1e74d2b917a205c2c84c778cf615b463b43bf8d5e0efa692c8150eea0c14322863f17d9344e2b8856f1a25087e1ad88bd0c32163c2c883c3043e344a68bc58f0b2e15c41204c6f8a3e186401180af07962ce245ec6690ae2317a142c35b050a063445e8bcf0a3e186429a80dd01c6113425484ad117e2f6c1e183c507961974333866b09a600e486d81bf045617543054bcf81b2320a45fc49f089a120245ec619179e1d7a45cc0950136033c06e908c90bb22f442e800b0d5e22e463788be804b025c0128d16998f00cc26a8cc69a3b0c041a642858c32349414283c507960f0c1ad82fb18d6348c0df8c1f0d123474305822a9a3b34746894d258dbe31c2691c097005e317a2a0c105181100ae068802a850b18642a08c710dbe147c30c8b39012a02bc1428c6a8057038c01584c509010a1644780e1050a344a2a0c037004615bc2a04acb8f2e148c5654a5d8d621abc52e4d21894a14d268fca610a46296a68ec0e10511346e2f885f312fd0cee338833a9a2f0d3c1a880990601344e1ad83010072062462f430186020c0c01c4d0f812e02540e24c018cee4322584c6b10d5e2c2240ac81518013436322863f17112ce659c84889a171224682c0ff098933be095912103f5333e1ce8454998f19ec35b83010ae219b227fc523159613fa65fc5fb0d512bf65db8c6b02ee06fc3cb86ad0d122bf260fc371183d32ee11883049793163c5e485968617048c1854cb78ba2173425590d4990703940f890f0933318644cc4c718cf618645fd450382ee140a1dfc6b116150c2633b87ff100a43bc1df83090536027485c4927824607cc0e048bb924e33923aacb110eaa32dc1d48c3718e11d5628f835b190606343aa844d0a1a19ac1a78c5f059e00a4467837711752fce3588bf295732ae41748a2c996f116428c87890ea9322e2eb8592990f14643aa87890c322f3a641cb1118e319dc21e8c71161532061ce84588f8f1f043e34c718d6220843e584ff160131be3408b8898db015c05a4971846e08d44b84c63846e08d44bc4c5fa1b60d3c167828898af19c45f64c539fda09946d74c4b8ce21a3a61dc233131d272611889c8924f18fc4934c2785f60dd41a64c258cf21adc17d86870cd9223e4478288983f0cb43564a0b899e282a570c4ff15c1306e17d8354983320843e584ff15c51f9689590c50fc9259e11b823512cd303636a848a9813147c8804c05a19644aa447c571111d2ffe1dd8bc297fb0ee426b4bfb8d6e42725fcc06107a52fce2668bc296eb08dc5ba4bf18c9e194c2e54bef85f631ac1b88687065e06fc1914bdd846a25ea5ebc5970b220f2c60f4bcf86b6145c226818d0eaa1434333866b102e0d3c2ca82cf08de0a240e188cf005244a25e4c669102d2f0e33a8cee919f02a410081c28eab14641ad87548f1f0ea489f478b919e1ae23c4c7890f161c640df878f06b606340e18451219a14340e282290cba050c0ac8326976f0d5c17d8371069d1e2601980350f112ece09389448bb7176c89749458f7a25125ccc4f51fdd232609387bd11912e2633b8bec89b7312c26d4b818d6e0bec63d4b798746128c22a4b7786ee0d325bac6af0ace2dc6865857c96c30ea408f90cd14ed2d5635b8c0c9687126c2624b418d0a1752309c0d501ae184a464c8c921e52ce653b849b09152cde1ae88b0917b002c45e4b31a352165a594c033006a0a3c0748a76964f0394073861295971f146134a8982ee2fda543c5f50c6d27ce25b80ea805700ac4f94a2b8cf21b6436b4a018d022bea4fcc1ff01d527ce0718a7693db0eac53b49e98d6619dc68249a58f761f92115c22b043a1642309c28f006e29da2a7c67f0a9e184a4ccc3c521c52646192897583ce045c0c84945a1e60c1e405876f0f6a0c1a49fc1050989249e8c2869292472034349491d8bce0cea489c7eb0ffe202c8778e8d0d1923662fd856d11b120962fd882491bf1a846b448db86ee0c9246cc6850b9523268d2880a916f008c12348b18cf2318a448c62115dd16a61f285a8911f08742ca488d824e43ea445c3b921cd21fe2ea85cd0bfe435243cc061091521d61e5823f0b2921c6338867514a10cfe324833e861708bc185486f80d231c23f6c6af0fd9219e196832090bb002c445485b82de10a40b548578ce6213242ac223059a0a3a429c11102612136357884c860f1364325830690a31acc5fc484d8ace1fb2424c68117d9211e3578a72907f19c4602483d891e2f3a157c0f9055d003e078800e907702348a5483180d632fa417c1db178520b60238d329057075c8a44823808a2eca40fc2c310452076247881e903301b440e480f807a20623afc5190ebd031e0f580c687bf07ac1ef4803808a22c2400c51f23191ff607f8cce840f01a410347e181de200a374c08f0d6a024c5ff90df17fa02445f9921917e249e460486610cb21ba23edc6b50d6e065401a819301ce29dc0f480cc84270b3c10947b1809e44da3abc2cd0ead) (q (ReplayFast.packedGroup 6 0x50c3578285005629b45008b88850b0bec142429d8ae60a72142c28509b2050c3398773143d13665348285828619c426c87c7077e0dc41428b0b0fd6206c40587c30bb60cb457e42858fda1d7c14287548fdb19c42f38b7518761d523e3c7c709b3050c33884d9077e24723afc5ef12f513660a1867109b228b43b98a7289b3050c52e835b031a436c13a85190ce21abc3ff884d0f6e10f4288875f0992148426c414382861f9e10183710fcb0cb40d547c7831a2eda0a1c143145e050c3c4c2e915751dce11b8d248ec71e3438147558d26425485b4501899e1f1c280414397de050c4a2457f815e0d8a21ac2370509050e5f7814285371dcc315428597ba279a0a1c29b0056050c1df828502ee2bec58287970f962084184c67714d90a6e339828502ee050c1df829b1426205450d429b8ce60efc40d87c3053629843cb8a5a853719cc14d879716022dd434383310bae17a435484f315850a6e3398b0b16ea1a1c19885d70bd21aa42798ac4850b050c1ad867905f61a1c2bf41458ce61faa0a1c1450a3206341ad83090cba19ac62f90db004206fc69c8789179e14d406b833101720c9c0a181c2828b051428c818d00560d6c493865d0cd6134462f90db004206fc1e98285179e14d445f83310ec60c9c0a7814903810a161ad818d124e19ac62f8519119e0d3c86d827500521324015850f089a44a40e08123050a0a6c28c818d0a1e10f442b429b8d5e29b433b8c1d15d90a163aa8a72828b0a6c28c818d00560d6c184865d0cd613446918c5f21b60d3c0108029037e0b3c2798d3907aa1e245e782850a6a0cc42548327028a10d23c4c519031a1e2428743098a3206341ad8c370a222f3c690429b853600ac51187e509e6249c3b1829b06b60634335834f21b60b3c62f80290a32233c69184c900562bb41848c9d095e113424083af0fce0ba455747e78d5e2f0a184c18d06b6249c33590db037e09d4691865d09a2199c33b85190056039c64192730a1e21fc21e87550fda1abc324856b061208c44e647638cba1b1419886a685370d6c0c689270cd60d3c86d82cf09e6197428c88cf04ea317c0148d230fca277464e84af0662113435486a70ebe175c36288bf090e0ebc04e829b0cee28b43578c04853708dc8bf829b0ec61f9a4eec18d06b6249c33590db04ea348c3f286770a32320c287843d109a1d523f2c7e5005629b23f2c35b031a146427982fb0d0e0cc46918c5f21b60d3c35486a70052335416783770bae1b1446784c9095e03ac2268481075e27bc4f187e513b927be1748a390fca28d2493c18d06b62f6c61b844d179e14d240bd173216d205684d87968f8f1f1c27544af895e27ca3fbc3b9147d15fe35b8c5f21b600cc2bf463f874e0dba2bfc03709aa336210fc9a50afd00ae10f802b14a50a1662a84570385087e31f818d00560d6c142821f0c32211c40a421f8c7e205c10f47f581ce12fa3a4c2ed13dd18fe31f8bef0056279c1748a3c80570a145f787f70056087e0c6835b050a146452a852122b6087c17d868718be34ac01086c514ca34e40ac86a480572ae43fa8677050a00ac3a44871a232163a3a4c3bf10421f2c1ad874902ee21c450d82e9155500ae63786190fee0a1401583c51a2d00ae1ad82fb1a4600ac1d78c6f0c320efc5068ae511d6344c4934a0d97e62972015cc6f0a3e18640158d130b1d249e2c78c25075e34da45ec3310d5121c63cb8ad91a662b8a26cc4d9124e43723fbc28515721abc2fd86010cee1fac3fb88bd05d2280c4bd8871145122f64d18a99156a21c63108a86902f0a14198835b031a2954142860105f61a1c52f86c50b0e2994353815b1831205645e82fb184a205c2648595075e2f0a3fac28517de25123e9c7d30fe91d2617d868718be00dc66342e785ce0b74373421f8a3e18641ad8bc9078a0f2c45c821e8e330cc43524285850a18fc3a48871102a299c53886af0e312056506835b0c7e06343a488710a322954290884714a6205442390dc94cb0d6c5e7911f14af035c29a4a0d8e922994357887114ad1d2631f818d176e1d2240ac1f3182a07023a4c677102a283456b47198fd61f5c0c6851906b60bdc29d81f30a42070c3a487190a1d2836142863f141a2952551c6af16392836506835b031a148428c82fb18be008469c81230a761f5c3da90ea941b28341748aa295af20545894ad5894a115252fd0db069e0b3c698481586b618fc0c688bd0a320a1452a8521128a205452eca0f05d22a924a2caad05d2287a40ac6771a1a251440a81230eea34e40e281c100b607cc2638c8a94ab063428c8c870a1d18fe31f887115aa297c52e884914a92b5617d82850c7e21c45298a5d10421eec3e58d3c94af212452b463f850a18fc5868ad50cee2c2441087bb099a13640918bf3075e1f2c69a817705f6306256acb090cee20843e58ae715e22b5421f8ae08c7f2b5c5728677077e18fc31e8bec8c7f19dc1df87ff101a43bc5e183af15b618fc33f8b070ada322a56dc3bf17112b5e1428ad716222b6a645c69319160c1269fc56d0b252c4658882fb099a1ac433b882117e61eec3e583af09b2048c60c81770f2e424c5804b1185f61334358867710422fcc3dd87cb075e13640918c1902ee2c4260cc35b1a812c463cb8ad895b70bec358867710421f2c58884cd06b62b6c21f909302ee) (ReplayFast.packedGroup 6 0xe2699c28306a522ee11a88ba9a63186c2c844d98bc2136268ec06701ee0ae4373476786fa0af43b34029806e00bc014802106b63472691c21b17a12bde509826b15ed33be08481cd19dd2c5628a851d0321274e36886d5056102e602780b88ad3016462a43b3895a476a11dcd2313a62c52003c299002e001c3a5919d0e8e20b411d85690766423a695c6cf0d9a0702691c1a1162921fe32e887e9253168416389288edb125c3b64d1781de0202672c2d1051d337624e83fa999f29ec0118088962b38740cd8e1293a7067c7a145e3962a178c4e785d913a525e64e7898d046e25e2535c231046629aa58ac5f30bce177c4e645e38bd6178c58a4a138082284a62dc2710109028601e80a0844308845e84c37821a06025fbc1cd1a2d2e7e27b819096e3162c1244af7a46a0bca578c49b09812b560e78ee0942709ac03e452b8fb614aa48ec40f07e9242e1cc848f07d1240601e807e91f3126c66748f1863a0c4c0d548eb839a2e7c8dc48e380a6091c120861b0b1d23560818431098a1ec425e849b091123062b685fb0b21128e25183a306dd22ce3cd83e91133004400b88988493018412448a18d8a2092449c6870d4922163398ce50c7618e45b8486b8cce143428883ab15a9219e1968203035521260308aae908711a462d481380ee1d5448e47f189f63d323e0c5a70b3e410a2a5c2bb0a951ece140802a8f13077c04b810515ed1dee0ef818e8cfb019c937464d81320254155884a882716ec209463f807e042c0cd80f503022c4403f459b861a0c5431f453d81320b3407543df891e0e641f343858216072c0c04381822e0f7a19ec38507021b5a071c42f020615144f940e18f6a1e7a005c89301c60cf400588e301c2059c0b088f111aa2ecc421853d11d645a487e88a08a7b43a4848446d81ea081c01f852881c30384848880b0f6a348a070c0e100e601c423687888017002c485446d85f60c9a005c33d09e6002a19ec33d01c601c4037816d03e611b448590f509d322cc176886a88db238c478846d21210cf6471812311e201c403788d521f61eec3da88130fae13a40b981f3067a14f2274c8e321220cc448540e38d0e038c485433d80ea01c481f84e31e2d038e07188b3067a23ac4788893067a166c0fb85210cfa43cc40587790ede210c274886a8b3719f447890f308db11b4409433d867a23c2274c65d186e1464450850d0f4a284c0bb822f046a22145fb88f906c2186c13a82ac867b19f487490f281c7038c4248893118219f4344832d10ce0dc4578867111c6235448088a10996348c17a87b30f7619343df881319ba166c34640e381c605dc42488931182238c46a8867099619c433e83650d120dc448088a10d660bd419e877b101a1f043f8868d0b3613a2071c84901c6037c29a865d0a1a1464013801b0262224c478807100de0cb40b581f30a7a1f5c3da8d2311c5219e039807110cd0cf617a833c9093238c46086711a56228435988489a572304848880b0f6a23ac29088930cba30dc4218d2b21f62352695c12711a9348e038806f11aa43ec091812702d6080c4214d21899613a268bc0f503f246ac03f48c18d0e242a005c00b1181344e7f48d0d89c63fc2376c6b305ea1bb266ac5c713dd0abe02282ae8f8f02cc3e348758c3a21d2416c0f31059208e07888228ee714643b94afd8c362bf2532c6b714c9331e34386d906622fba0d6c4230359322e03490bc89bf073c26f448580d2470a241c4850da2120a643c1cd14e1320e3a786fd187701f4002825089b719d426d4c198ae6435260ac7b10555301609391ee97df13c43534be180be0f3a5eec05b00be06f25edc095013612225e7c097013614425e4c49109f6461a5c4c13d064d00961ad80970132036406d8b33004902e607d80b896eb165c2c8856f079d2c4e334865b06492c468a386f88b8b17143364b098d12174257ec571047a1642115c22b051d26060ef910a8ebf062c09681c488cb11943af42eb85d619424bfc98312fe0ed44c04a958d661abc54a4af18d621acc5454ae7812e026486d4ae1a1c23f1a557c09b155d2b062658ac095b72b6c14982991c892b6e71682951f912b662e1850e8ee7062c3b94ad78dae47640e14ab98a6a143a3fac0d30fe90bae88e82eb052a1c3255ac03317c12abe1ce8038950f11642b7839d0b2929c6084813694cf0b3c1474a65806e00cc35a910b2262039c52fccc5019929566d882651fdd28e61918155065528d6169825c8f871464269818b0f862b5428847c38a321f0c286845503164332514c65d196d287e34489f90cd925164a28d7f04ca3efa509c2310f492836193811b0cd9282e06a80d306f127e617e89f8927b016c49e4a01827a05b24fcc2ff007127ce24f84be93df0b5412e48a980d622a24f1cfef1fa609846d849dd8a462aaa4a2c26b04be3622475c8f111d6148c47149279b6a24761328ff2919f057c0de48bf8166430243fc66b0645214633b8850909b40ac1be8f92822b14745154113822604543364815840227e23f6c1e306f11f1e28f8b8c8f871464285478980e2037c1bc83208ee7134c286475f8cfe2bfa3aac26704e23622351c2050ac9176e34485cc8b531a0462544ed8d5e2bca26cc6210b5112e63c48a2e89631a1436c84ed0bfe1a8a142c4cd1415050e25c84b101d500ae0158285162e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38046b58d7c8003341c07a81c91af604e40008003057e322a09cc01501ea072409c807d001a337a09cc067002a072407a893322ae379416581e91be1005647c80e51a0e0054668826b1bd100566c18dff1a0e16642da85bb0b7238046fa8497002a378c0f08de701ea2e746f980df01b22dbc5b5825904c20c6c0a08c7f1bd100566c18dff0b6a38042dd8df5092e341c00a8dfd03e207944378de6802b37d42718e010b32072409c87270f3a0fac1f6807b002200546458d87859635926c1c2711a0d3606072825d0b6a35ac6ff4d7da47237fa6bdc497092637d46fc8df71aef105c39543eb89c60faa6b9c42d24d921be6b58dff1a0e03d46f880e716de2dac6f792391c0221bc6fa85bb0b3521be0e482cb092e21bc2718dfd03d6379464c808f191521be242886f012200446f683ed0b32338a6b8c7ad1bc935ae31a92431c01359e5098de88b47043404781c90b4535964938df09ac70c6c33683a11ac3046c26a4d5f87320fa26aac37d0f461cf48fa828b06260da43fc8de3066a379464588dd020e34626a9c1cd1aa535366a68de29aa7378c0e78d4d863a37c26a4cdf7094637d26a3c3111bdd351620b8dfa9a8337743cc4d3b9bf234b62a28dfa9a4f0cd468cc199031d34460e782bd0f450f8e25083e28ecb0e8c3b2426184c234066f783131bd531fe1d08c7e98a301cc5b78b6b142601f46f4803b0436010c01c83a11be525f64be8dee96af053c6fd4ab99a0e274e0b28dfa92fb0c4c6f14931862637ba493c30f1bdd174e04885d2921f07240e88dfd093e0f8e2a2853484ab0954377914d00020f8a482c6351bfd23f6133825f04ca37fc6f48d070e5237e247ccdfb02d237ba47bc46311f123d605f81d91bc6052c0428d0691df37bc0aa8dfa8b6305446f745ab8b6216aa470c23b1d0d237607a81f891a719ec30748ad81de340244ec05b0cf62272452c05f026122761ce8d409137074c868872f0e8604dc5ab818090fb12ac1b74873a3621214137c01507cd098e1318fd51fe609846da426384de09a41318d7e84df3efc1378d888eab1d5449345338a661934075486d92fa259c4cd47198d0e1c62434c34314152166198832090970154044483589e214b22eecc51079909261e98037049112c6010803707a510fe207858e852f18bc2204277852e17cc436409f813e049c0d3417984ee026c04a8099012e027c7218e11087e05e444e42978bba12c414b809b012e234c41a884b10b223a428b850e90b3177446985dd120e1abc25888ef0cea238429189309097241c06e803106de232c35788ef01ba033c04d8031012e130c42588e90a26143c86a84c90da22f0c1d783bb21c623da425c09b087e41fc29188e0906b177448388d30962148435788ef0cea24c2326c0dd01b2026c04b8ab88bbb0a5c06e803106de0374018829721aa1a142eb85dc89630a5c06e8031121e4354258836e8767187484f4297852e09c44364297906a0ecc4348cc70bae193487680dd01b618b4017825d01b2033c04a802d003a026442c886113a6147c10682410262212c14b887c90c3186444d4859805e036c12e80dd019e130c42c886105da22b242cc87310b2366244dc8b9078a2f6a43dc2fb15cd21ce2cf859d200121662d08dca906b0ecc2eb8d5f08810a5e04a8099012e216441a85a11b3e360414b8d2c906b025404c80971b0e35ec6938297852e460c41a48599a321684688484b812a0264439482f8a2a14421d9c3b30bae359c326c687019e007404485dd89e622f21d9c3b3120a23f42ee886c876719346b183b30b32212c04d8d5f113620bc6e884e310b217ac46e482f812e21ec3088ddf105e358243dc099012e21ec6aa489b90ca17ac47a464d8c9a026c04b85d71136143c28986c70cba199c2e8830f0d4a243a44dc89b0136025c2eb85150a2219743338d5f0b950ece32680dd01b2026c04b85d7114a358c29a85150a22197433383b30b9534260ce81fa914b229432680dd01b6175c344831d22e122962cc884b013600c400e80970bae34ec6a68d4709f612541cc88a5088a1e9c8bd83e907fe10041e98d44914b353404d8d47012e34ec27d80951a1200c400e845d08be35246a288a507a2359447448a58136351c04a8d0901ba033c018801d08ba117c6a283d10962130a326c64d1acd226e06e889781b214d2417c10d105d19363428095003a026401780970bae306c19886a50d8a1b2415882450c9a367400e802f048e026404b88fd114a21b444b82351aa60ce46be43518132025c1ac83508177206405d882a90f704344178da48c9b025404c82ab0c9a17ac47a887b04ee226a326c8650c9a09dc4274d67a14623da6b2c09b012e143c06e80cf0062007428a851709860f5421b4d6381ba036429b4d5f81ba036c317484b812a007404c802f048e360415580951a3202646cf829704da212a5ebc61917ad2b8e30c858e91771abc3f545ef8bde22ea53ec6af18ad255e571812712ad1fde3fb8a4a943b053c19249e18a0e430a4c3c98714c608cc4f049c980c229f41e9497192e2272450e46498c920c126aec67b0cf218326adc1a100c9356633d8053048e087412186cf0d961ec41584d5189fa0f7a578c46901fe2bc26a7c21104a5352e27e80829a8311bc1ea4d3d88ee2f52297c6cd0caa03745e7852e9a6f1a241954d358226) (ReplayFast.packedGroup 6 0x44d22d5cdfb0a5304142508d728a4f130428d84c4866f379c6fd81671bdd09ee8858de48233074466040c3892a37d420c8016817734b424680010a6900b616a88071bd5005601a81191bea030c6f28015091a125424785291bf900560a080151bc637ec13d8dfd004e00b405d81cd1bce0cdc22b8df8866f03a419b40bb802a378c05d8107191609ec6fe80c31bca00d40498df7094a149a294cdf70a4f141c53b42e3894a278213dc141023237d408380151bc6076c27180bb11ca46c212bc5a711fa093e3cd889907d9030e061814104f637ac12780151bc6009c0168001091a03ac09ccdf90206329409c8d068187050412b8e0104f637ac00a8de303a604646fa80bb020e00d407482d705a237c46f6833901861d3c12742578282046412b8df484f705040bb824f023237d400a8027005a00042468497092a38046fe82d501d60bfc09084d30bc9095e24b824f802a378c04781d3020e02ec64541ed823a047c29441d78b8e07b208cc119093a37e208cc0351bf2351486a40c38e620a2c3ae872d237a086440f824f05c61fe200ac035002a380408c85c50186005470082d51bd6075c1688ded0fa209942d88d0683af030c00a8e0105aa37ac03581171bca0b5c6f882d11bda0ce40a081d701d2023c05d8107006a1d2c8de91470e9e460208cc0c3002a380416a8deb05a237b410c814105ae37c407481171bca046c08c80bb16de2dac2cc85bd0b5637d46ff82670eb609ec12840159a0223f401a8015092e37e46fa81f5858e241200ac141002a075c08b8de5011e02ec06180e9006a07d46fa85a70ddd07d61b790d50b320ffc84c41d7818603a406a81171bca046c08c80bb006a009c01680bf03ae072c0ea8dfd1bce37c455489d305a638046838deb04ca07d46fa876d07fe34ec2628df883eb2dbc5b586351bfe433c1b740c38186351c6f840c3822e379408c810700660d9406185270e5e07d425684a70b9237f20fac5270e5e030c12b81171bca0d944988deb023604640198b6f16d618cc2cc85bd0b5637d46ff826703ea1d6e0ea80bb020e00d419c85d30e9f061424784f714ee37da319c633018517266fb882b067207d22e2c87d1be9149e08c80c3022e37940ea808f017624c46f5806b04ae1b9c016802700021234075874f06ca00cc6fc81031a0e099431685991e7207d212bc027005a0004076883101d5030e08b8de503aa0d9408c8107004e00b401980011c02095c07680eb1bf2127424f849b1bea37f46fb84fb1bf6030c3d4881d03eb17046f640c39bf2127c6fe849b1bee13ec061872f0f9e060429381f5029e379a12bce010b8a045c6f2808f017607544988deb00d617248fa910f006a095c2d3859f1bea37fc1638df884af0d944988deb0232045c01985c104ae37b22e4c497092635222e2c6890b32380408b8de503aa0d944988deb00d6046c08c80bb003e00cc5b78b6b0cda15b42e08ded06aa086419c85c5103e09fc14886111bee17242e982451bd208cc54745c9806a009c0168001091a125c22a8df91bea12bc53d45c5811e02ec083875b23261cbc90d8185092e124c27b8df521be37da2e0c28f22a20a22294c5c10b9219b205dc5290176361c70041378b8a04da05dc0bb106312846fc45c5a1a60f7a05dc529056e00cc05d828f1bda0b0c6b240bb805a0adc0138529006a007c0198b6f16d60c0405d825d0b7e171205dc035066a14a415b81070002046c269811f1bc629dc6f28df70c6616642e38df5017614dc6fe4529857637aa251c1db03a2378c5ab8de6890b076c0ee8d4c858f106453d426f99a2359a001c1cd020e000c64c8d1908b509a6132808284c3097c1338de90e5237fa10ac26f06fd07b631a8e0083bf12141f34001800237e200bc49503be37d2000c001002b23e46834001800237ac03581c9002a37fc00b8df103c607b40f481f11bce378c6f28c991bfa03d4047821504c237d40ef83f51be60aec132804322ad077e24c84911c02077c6fb4261802e37c40f48de5011e07c46fe81ed1bc600046f581c9092a138c454421587fe108c20c8df31bea010c294837e83bf0e8c10a4017802e378c0f08de701ea00546ff80011bd6072407380d304ca0df40ef81fd0a7213142168dfa83bf005c6f181e11bce03d40f38de5011e07bc6fe80011bd60b1c03581c90e7a1d0c3d18c83092a16640ef8df4844b49b46f34139900e379a00bc0011bd609940008deb039203dc8da4015800237ac251801501ea379c0f08de303ca37f40f18df1002e37d407380d324a637ea00bc2690b4210142718929002e2a4200ac4a3000237ac13481c9002a37d42d0840511660b1c6f88139224a021200ac2611bee00046f58269044a37f425180e71bf600549228bd91be5005604980011bd61bdc37d871d106200546f845a399b20a3a251c0011bd609a406182251bfa12546fa84911bee09866bb8dfa844b00046f581c903de07c46f191b51be1077e24884a31bed069e20b8cdc828303e407b8ab91bcd04e60e481ed03d207c46f18c99140e37f206fc0f7142500560f681e91ae2378a000c93111f2378c6838015000237ea00acde703c637c40f28dfd03be379400a8d811c02126416580f70b4500566f381e31be2077c6f2801501ce039406f80d916d22db411282231bda0d5419c8815122a30ac0d340018002)) (q (ReplayFast.packedGroup 6 0x18b604891c88bb3155c49745d380be0f4a2e4c35b031a317a2e2c325064e0b4c11345ab8b0e181a2bec6751839153e11a8677100a1ae43f187750c9215f22a5c4290799150621684bc8a7b07340fd4195831e06540f5850a868b0d1423589b289bf027414a8ae089bb0e9c86a44a5806600dc6978bd707a5128e5218485947e0eec520446b934e0d141da89a8868b0d144d344498dba44ca209c26b17090e2e201838a87fb124465143ab81ce332a1d1c05d00b207121c5cbc707bd0da603383fc866f1ffc320857a866b163c2b78b38832304440c8405780ae02da194c3290bb217844d44329935617a44e64181809203c40ce8ca103010b8e1d5845884ff13cc34386a884f704fc17d88da84e717cc856875304e509be363848a84af0d840e0425590660d32128c6390675089604d84a51959000e0018e2f05263922111c6c50da60e2210bcb0115fe153c58141f586ae0e2a0ebc65d0cd60c920bdc35f06ae063a0a0c61d098100b6039802c8273186c2ca40d1825a31a2064c4cb0776135a062c0d10a82041442484868187187401540bb81fe02d203ac61d117d005e16b8cae802b03e41b4400583421d9a001c299052a3f2a000c001057a37c415d89271bd5000600080031bd623bc6f18139002d000e0028df5002e23e468380151bd237e46528de704d6000c11184dd1bfe18d466a8e00802b005c06a80051bea453c6ff821b03ae0972002c4950b5637e2000c0051bd6249c000400591fa0054002801711de378c0e68ca51bcd001647e88ef1bc6005c07680d711f2341c03387a32302455c45486f7237a0014042825107fe0f942cc83fb1be900564778de3002e03b447c8d07018a449a000c0011be100362a482e2800301d40478de5001a23bc6f181d9002e23e46838015000232946f3837d2372300c392819905160ca203ac8ef1bc6076400b80ed11f2341c03387a323021cf460988ef1bc6076400b80ed11f2341c0338015000232946f387ad06fa137c6f28d2711b900b610d8c7e802f37e401680c91bea01d400b8deb057623e468382650282019c000849d0176030c13b80eb05a237b4048817b2302174c37d8599175214c46f9417b817603246fa8075093a0004061827701d60b5c6f882d11bda23e468380171bd6099410b81cf07fe379c3e8912311e902ee0fa80c91bea095405d8df71c0203246fa849d000201d40fa8225042e32746f68611002e37ac10c802d057623e46838265002a3ce43a59193221209fc19a84c108ba112427b817b04f5089605d8df7012608940648df503ea09562cc8cdc844b00b400b8deb057623e4683826502821bba10bcdf103ba073c6fe87591bcd07d670080c91bea106448240bb9c0203246fa83a303e900b66fd88ef1bc612340648df500ea23e468380011af6380405d8dfd092237e46fb8417228200b411240bb817637e2064c255019223bc10b4255802e37ac6fc825711f2341c13282bb04aa05042358dfb07fe243c6f3814f1bc6076c3ac8dfc84ab005c6f58df904ae0aec47c8d0704ca050412a42578b4e16840618e00842f37e400b8deb057623e468382650282085c2cc82571c02030c20984950b55095e47c8d07002e37ac6f18df9057609940a0876d092e095c1ff84e31bf637f42a290b4842f005c6f582bb11f2341c1328141042e38042d3849712061bba10bcdf9002e37ac47c8d0704ca030c2d084051206152c41385aa802f23e46838217059a37b41698df1002e0cda10bc073028223e46838067000237e48a08df7012612146fa826f091e0e64138826b1bfe030c6f48def1c0233441878313057e16646f88de303b246048bd83e910320ffc6fe8dfb1a76085a242cdf900e6000424e80eb006209dc6ff85bb08322d7a137cdf900e600041378dfd093e14f40758ded04ee030c2e2426f9bf223e468384a3080a030c7008485057e123c049814111f2341c033918122f609bc40c897c84df0afc0a088f91a0e019c5f286f70b3209ba251c48f012637e4039814111f2341c25180c31c020afc24287fb0cfa16640208cd11bd1128e47c8d07000209dc07584a11c02167415f84a310511716700861110c9149e2608527098a187486b45b18c42275a113c22704b9104e202846a86d30afc8c0432986d2063a161c41f0b7631cc1fd4017858609d40488d5301ea01cc03380150002000c138826b1bde37fc6f48d550436123419485b100fe005c6f98061082516c62468073002a00ec0218df308272abc2098df7091e37d2194c37d0dee0ca43c08369866a0da200bc3ff0806005c6fa8dfd0b762a4a194c01500021bdc37e87810e861fe446e8d191bc9000e6a98141002a00044938df106fa16c41948def06260c541868de318a2000c66f45b19be237b404b8de518360ce442743299aa6050400a833505f60da43c1828b0df64564628831f1bc509861898174849f16cc31640c3849e040c6838dff094237bc1308deb04ca0aec0a083290b3216cc6fa8dfb085a1a8430680c308d6100c6f9858b1bd20844128914d0dee284a061c0c30b5702ec6fe43299bfe37bc1948dfa84c3035491b424f894237fc00085c5057637fc1308def0b56379c0a084a11bf610b435084c50c1615142cc85b31bfa37d406181d1049e138c0aa8de284c3128400085b11bd609941308d068b8b37ac2d8c2d50b6a) (ReplayFast.packedGroup 6 0x58c4718661181e166c083823920ca408c83e8fbd03b2024407c837d0f5223ac24a85390a6a422a11cc24d0471085e10b821b06da09cc21882c304f227bc8434279946a338c83a9063092e07647679021021202443d482f105de268a10bc21b06da338c029825d048e03a40728a3504e604cc039832d10ce09040d584cf044609e41ae8165041610c4161860105620d0429a8481087a41d484184e3042d0c7e1ca831e86db086c029912d06290a2e83a84e3210509ce039821b051609cc103821b00a601bc12e813d048e036c60788e284e70a2c1b6827f043627bc51a8073045e093403b84cf02c60cb40b48f3d04e6134c77c837d1e45134e039828b06da086c51a84cf02d227bc31a8f3c84e709cc559899d0be63cea139c4d304e6188455b44d38c42267a139c67f04e508e611c846509a609cc2d844d384e62752267cb1311c50db61458314863f01b424b917c85170a2c0438b7b08623cca145c28b0436134c12e80db146a021c5bd85d700a6234c037814b06260c7c18d88f1027a091c6078601094e213455d84650d1a20243df8aa706da132c2678a9e86db2774275428b8436134c12e80e901ca036c51a808716f610c402988d300de091c2c1828b02960c4c18f831b11e2129c29b8563109a2ab2145c4d30436097415b8a35010e2dec218855b0b7e3c8407c81cf03fa1d14145836c8b7f0df478f455b88623c540b18ef289a7014c0f144a78d6a19b4214c4d30851114e102851d04ad10a62688038862b01cc10d820780a6091c2b688e283c7086c8964073843610ac2298073222627bc214890280e7086c037842b08a609dc3079119078a129c1a0812d00a610a44978241053e096c18a8073061e05bc0f18203166501ce10d806f0856114c13b860f2232014c1e089f9078a129c1a0812d125e0c54432819922261a2420a893904820a7c083825b0b1a01cc2cc83ff064a058c0e991b90e3e1c9c8a3879d0ab6242c7d482071d81156e7b49061166a407a253c55b00a6086c0379113085210ac2298277082a24e430783c113f209042c685bf11a60ac490c893304b6086c25385c090b7253c348894a8ab7444c029821b00de10a4215845304ee021c4978689082a24e430783c1223227e4120835d0d921b541b085bf11a61b04487855b02c60f14499830f03a6096c2c68073020e16641ff862f091a21948dc87270f3a216c7608d5f1d91219649788648ab70c940b78aa90ab6078c106493984361104123492f8856114c13b821b00a601bc497482f8ac620bc29b492f848e04f488c48658852444c799485b840e10a488988651f61081e18a8429222607cc0e990631e663dac0cd837d01f2081c0fc44a7861e412a18ac21b00de114c13b8053048e446408e811f0b0a216c25384292226234c18a886582c6412a18acc2102de0c54336485b83e6129c22982770852014c037885b06ca234c10d824702de16142c683c510ca446418a811f0cda1ad464080cc90b707cc25384292226418c187885a894f114c13b821b00a601bc08b892e80e701cc2538cc488a710a4889908480e7026c253845310ca01ca499c3c1012e446408f8a1e92630a44292492fa232091a307c0530c1d24b623388a50b2924a602c824690531acc54b427d84320b0413e478b870a2c4403e41d38f16074c0e681d91e891e2e3c581cb03aa3bb23c5cad51db900060408829007e00021aac677024e1e2a12ac25506a9249e3ab824b064501ce039803904ba134c63b491581a6039c26249138a462b0a487c06f00a234d2482c435131e08cc11a89e68f83416c3e08ff2920718d4843407d807e03d403e48f9880623e2480c0610c1d23f604882b923011a8e36886c50d4523e659780431a9523d6059861d167123be26e85d48a9f17ac2a748dd8ce2244a46ad11311a90406080862291b717f48db48999fa6097c7f74027812a0aaa00dc01b004e01bc44c443f883210fa45fc1d705a6150a459ca311272049c54248a980c227aa44cc13102e121f687288a490e303bc84b486f93b20bb455d481781e202922e2c6690b890bd617a8235102d219633482ff10e1213e079836a8cbf298c49681f7146d168e32f86570cca19ac2d14843832a14423e7c1cb0f9d1c9608287248c7f072c31f43e383e20f8a1f5c49507d520f60488d1c906703dc62d47c380661f0a3fcc6670ff120c6247918684ff0cc413f42eba2860baa415c0ef120114be06c852e905300f468b48278936210a40fc4a724e50e160cd8384804b00c401244658d16119240ec1e7144d206632c86610026174425586b521be476c066480781fe34f20d6c21d0359201617f8a0c8ff719dc69247c3803e1f0a3fcc4d114511f8e07b883c804b007401247d18a122d821fac72b07ea121a07ec0fd17a91f3e0788d088f53097415b8c8a81430a54050479b83d23272168c2d117e9150e32e85428f0736c4394904a8f0300ac3b3c61d17f5081e3a08c13040d1d6e33887ea898f131c84847538bfe44123a7c56d22c231142e5474b86be0e423a3c61d16a91cc633d8fc08e4b128400b46e58bf643b217cd017052a395a11ccb1b0c422c72092c5170c32113c1e18488808f1284262400784be08440358299008e02343a58007233a1d1c372817d04720be40928c008ddf2a9409389408ceb0d6c28c818d1a7118ce33986751579))) (q (q (ReplayFast.packedGroup 6 0x5c214bc7a9087e186436882610d121a2c33d85d71a7e0ebc14b80e901ae212c4dc834d006e0e7c1ce8b8107360a2427a8a950e9e102c56d850b120627f21a6c2770f5210fc35e85d71a7e1a242b68cb70d160a5c06b884b088231dc2648619137209dc34587a9088206fc1d786190da613d45f0862f061e0d32317c68b09ea06fc3698171063a0d361a68a950f111106186831b0b36017c27a8170852f1ea42eb8d3f0d120a5c1cd844122c2096c31742978ada1a2465b90d504b60a5a3c4cadb1786283a21fc7a90bae46dc2b6858f00c21a241209115121d09863d4856d0d16175c49882610c36163c8898789133210fc2618b8b08811e262eb856d1a6208fc30d858f15fa24c433d8277122a12f4262847708e60f0c082803901aa1a243c486df0e8e0de452f811309ea28023c4c13d01aa31d419682d9022605aa130c5d70f5224c42b6892f1332130c06a8b8b020a040c3c48441082e103c2c9921504c205b2498c49d09421102497c5d7097a18648db856d15c60184120801b1716011a487c293196d240e5e18bf3158123c63598a8486e70cb41b9813f064123be20a801122c123ae09e832700221c54089817090131fec388c84710111bae3758711002a1c82462c6690cb62312471c523161d04060b8810102dd23161938325052628d242fc0610ada1a2433d82770bae34bc1e78c3d09ea0e6c8b080110e2a31dc42f800b061a05c2106c0d701ce0832126c24d12922ecc55f46378c6e05b2439c1270af9219628a86d6848b00dc011824490bb075c113484d81a6295a424c05b038d0fbe3448a3908761c541f78689065635842de43c788b20f1c0588b38905f14d40f585108b9f173c2e684a9183120561568929056117b62fb85ed13a120263488a5a83e307c407547a98bce1ea23dfc2fb06e226445db41f586e207d23d6c2ff17111ea62f989d0884f0cb4213479b8d5e2c5a3c4c6890b9a2c241f8862e8f0704f401c455b8a3e156a3b8c3610e8b02cc28f81c28e4b1b7486345038a3e140a33fc673211d1926728904708be40c2037c06f038918f62cd832689d70d8427544c78cce19ac47741d3928e131c4a1400b8016074a253c00b094d10a600584288c6f002c392462b80161e6a112c00b0449129600584a4853b002c14e460f801645022f2c00b1091005e00580168bb7002c50f45c18016303a299c00b0a6516fe00587888b4f002c40a45a380162aba0a1c00b0285166e00589f8895f002c257430180160c022bdc00b17ad158e005911888af002c22b455d80162aa2075c00b01d512ce00584b28073002c01c455b801602cc63488010f8e1e240e24537978618f462b45258c3a2cda281c36101661f1c0e2843d0a0513ae30e80b3056513a61ae839089b31abc56844d386b63102037c981038d006e12c85da801713a4037832f00de006c00544cf8ad61362251d03f1fde169c82b44278dba0d7c8c8406f80de21721fbc25f167d01be005806f065a13a21f5c9a50af5006e278801a86db0d6c4624339884e165218bc7df0ede192431540bf86c202cc30e82b480e302fc03f406f89de006e038806f02e6081400d43158c4218da178c26b1b290bbe60f8b90859f0b3c2d142938ae2086c2c8428b86c6147c369848a84f325c44c3427397823e4212ac4a3149e0ed4525424d9a3e29a211cc2071935085e0798e50840f081c2f383f6840f0e0c1fb85eb1359078e1498e28826f0f4c1e78619236d0046029821b0022022406a80d719a204dc1618a09040d077e3598770826f00440298089026e035c60541d38636129c6b14137826e077c02980110112040c08087b11cc241d47d4815f1d8224c45e0413783be014c00887b10436022406a8cd11272040c0808217026e05a47d88e6b1d9e06161208291178104de029801101121ec40818e5100a6004404480d519a201bc067821b1272234c08080ed02061a242d7818503be085c04681d31d263edc08484971916076c09b81e31f65074e04680110202014c044810301da1ec411c84971262074a11cc1cd19160424759421780ee05740af878283c70c5c25385e483bf014c008808901aa334449c81e302d2077c0818f1483c7077c02980110112040c79941df80ee0c4c0a98782830b149402980110112040c08087b10522061415f81d3a10e3edc738815f17823b520c2c2bf057a06140a981691e39061679e831d20c90046029821b049a004415b912d19a100560ed84e31a820faa008c24d00a6086c896824d058609cc00a8431042e057411c815707fe086c4f79051207a12640ed84e3002203e47d8401190e600440ef4137839a07647cc4107811a024c70b4015802a093410b815d0472014c10d81e313de415a039c255221500561268053043644b411c821702ba09cc099824d0586086c12e88bf01d2039406d8a3519c610c40ab807300a6041c09b855d0a6e13dc28381d31ed601a4047810d0f5a1c7c6099147030a09e424b80151f6109e680d833920b904de29a904c820f05740998b1302ae0ffc03783ad0072041c08881d3105e14d41459077026e41fa126c21702ba09cc099807304360c5451a84ce8473057c10bc273026601cc10d836d04ba28d406a821716f605a4267421784360db44f78ce300a6097412380e901ca036c51a8273026601cc469822f00ee01bc10b827f099e) (ReplayFast.packedGroup 6 0x177c12b82230006002c012837506b614741028121045a04e42e0812f015908b630d82fb0792158c2e083ef045904861ad82fb031204b409e84bb02410dd6012835b05f6102c1b6818d0b920ddc1ba90db004212cc33a812309de1a8c44783af10ee297212bc2570c361a2c59882230a3a1a2c12b8361040a186c213860b16e9095e00582570bbd109e097884884af002c345822308160bec28e818d0b9221ac6978592815b0d6c12b81c7031202b42e0440b877e0cea1afc67106ae23c43f543578d26202c3da840a8673132c2bd42f18dde28f2111c00b0445094619d863905e1088e128822285e31a344058c4b11ea20fc276422398961abc42384ed060e258a07ec0e92205000e001837101f9039e33386610b8902f66358bb719c6039a001c32d000602f411188da817b0bc4001832d0356088c0a780bd16260ce2178c00300160bc42fe85f085e3002c33882f1152a119434742f1865a06ac0058c6b19c61194190814b05e207b4625420b822624b2073c9750641000e33d80030ada039c1af820b0c360ab415a8139015a1a2469783cf073e0e6c5c082ef90aa33942ea420b81ce002c21381b98056177a073c0030ada19ec073861b06ba0ab415a813900b634bc1e781b9073e2e02073c00301ce03f600585de81cf1a2417d837118d62edc0df82ef1a6d000e196868b000613d40058788817b23142c84003817a000c40485968007109c36e80030c360cb407e4003800602f6369832d0e49000e005868b01ce2a1c697867b21ca0d5c14680bd0c162dd40018055065a082c51a801312f61fec516435785f60d5c2248bb712822c52073d0e50cf61a2c432851506ae182c5ba8591187a008c073420b84161f9207ec35d056a03f41c84307824e1ef4183868c9293190c19d49478bfa34fa483cfd304d636c247ac6710fd61abc56e48e9972205aa465c1eb01d5227e26b8a5c83733b440dc828e8b27182c2c948658dba2192421d1dd1271039e4358843031e039c22a4883937a17ac57548418a3e23d20bcc9071082227c44188cb02f223a24a1c00b06752506072828916ed24e636a86d30916122448a81030c1d0836106893e8cd72d0c24443ad8cd60eb2499c6b522c918c606a80d70c6122464488af291ff1b6435348658d6a21922dec0950136033c06e85bc8ff71fec47f4931893e1302497c03507a5244e24e84c4921f147c1e643898dea0e222cfc90f0b3e1684822490f9fd216747fa42f185e2097c1328d8485e30bc47e2490388e62d8a124c58b04911fee13287fa8ed303dc15d82f30ed21bec8de8c3a91df2b144898ac891d703d40fe48df85d60e22464d03d22c636ba1d6c6690759222e2fd9104843f0ee410f888a913735e446f8d7490e71ad428c873090bf31ec14e85da901b09ac06243378d1a202c40687df066d20fe1da84d88a07429409481230a0520663d88d8890131a2c30547fb9b5a36dc3088d9a8f871ec415a47a98b1620023c4c60b20a91db6216860c8e9f20042d180748ddb259c436823313b515ee33b86ec814303bc05044a5805e12922bac3470af5006e2ba801a89a7146426943f1806a1f0a1a3c56f07e1041e0478106859f0d1c16746158d5e185219bc673066d03160339156815302a4062436981ee0da238ac10d11350e2e021838a8827010420943358c320cd2235c45d08d5129601084a48dd703e4688462f81ee2bda164c2c90ed9133e34184ce898f197426345f199f20cea031c0af00c5177e54a833a8b7b13142414503875e140a2b2c6c50a6f1b2415644fd92d60ba44cb422d850608b221dc4cb10e510a627e890a88231acc3578992881714dc32184d687e30f0c57143ef99c60ab208dc11b06490f0602c805d038d0a5e2d381c684c315b48b0839b196d0936214850a83a7186c86b400b8be60934005822f03a5005e00b832a813f34fc14b8421236e1b443628d3f0aca18bc2b0400b8f52175c8db86190ada34c4344800b04c213bc14b81f3040a263c41f89b7137e25ec04f8920852f46dc36886c51a7e15942af840f0e9d09862f889ae801717cc005824d8bbe27520f6c6af13ad06e606a8bd482e7035407484c280171ea4005827703720f241e0859b075e15b4344867b0bae05cc20a88ef22c2164412c86bd094e176c1df84c9049905ce3d48261001606e41e482770782166c0f681730cf6175c34491610ada173440c85bd07e209dc93991db22aa129c1f741ed84ee1ea400581b907920f042cd83af04c226642b686890cf6175c12c825b0072129c09e82970e2a10ec2ed811303da0fc42648a0102e2169c18780fd077e454c2058d310f110a5e00581b908220a5a205c22f077e1fec5e18a52852f09643d4800b03720f241e08277007219ec2b686890b36129c2968599027a0ffc37585db09920ebc1df824d8be62f0c4df41d38ff6263a0dcc5d70f5215b42c98173845e2022005c68b09ea0a5c3d485d70ada34c411f861b0b1e2bf4344867b04ee074c1e1839b10be45841b080110e2a2d8c005830d069a05cc0dc82030dbe1cc20e9c68b09ea1ea42eb856d052e186c2c78d31047e08bc68d8afd04c21a2433d8277196e00e41e7859b0022129c4758715065a176c08986df214228040f9820d09ba102c12681d311922afa317c6e30e9d11061388db0852f0a5c68d843f845e1fea1a6c30d0636)) (q (ReplayFast.packedGroup 6 0x34417580cc80131afc35a86b700de117430d829100122154055823d0b160a7c5338ce5171a122c5c3843d21be1ca43a691770e1e14ac3288723092e0124617884e81571b0433286610cb2198c30d87d3078a1f0c05582b481a3118c09d40ab88ee04ea004c6c1071e1b0430d82b10b161ad4037845d052202ac06889c50e5242a4066870f0a561c343898721186200241cb83fd142a1c143d5861104f9034605580d1002204ea068c6650cb204ec0b1814b064d02ae03780ab0522034409d8b7b19d103464e28729019a14ac38686f10e2630c40e580f90e460024308849304321c12037c67b06c202cc037874501a21d9c1d985a914ca0394147911a81a3446c06886bb00de31a41b087450222025c059867b017e1a3c1e181250f8e1e3c1a58b271919034635d806f18d20d843a28111012e19ec32e865b10ea03442ba81390d2a0f141e185db0c15034688d806f18d20d843a28111012e02cc34783c3024a1f1c0688b27221503460378c6906c21d1408880970d1e0d1c34a80b3024a446c06881870dda1b7a037c0b30a3e0d8430d806f1002430404a83c301ba071405f868f0312062c594911a81bb186c03788010786147c04a812d01b901be102811d00de0d7c0378205023a04042e4411d8a3e2182080c06f02e207fc06880b30a3e0d8430d867b025a071408b8189023e062c08e82b50bd6210485380cd078a1614270866d04121a5c080417180de0814059851f06c208240b88157038a147c43080b30c3602fc46a91130d1e062c19a4209840a147c43080b306c2186c0ac81c5017e1a3c104818b031221041e2893f01d208ac88d417180de1194102851f10c202cc1b085c9025a07140c58117108205c41e284f488cb081428f886100de0d7e05f82098166147c1b0858b0d1e1d7c420406f840a0344059851f06c219ec01a8347078615bc09287c70272126c394806f09c2082436f406f8d6e01bc0ac81968413180449f87a9017d037634780be81a3080c05f836101a2162c40087290166147c30d80dd06662cdc36d88de81bb02cc05f80dd18d20d843a281110d1e049411f823d01a2162c3e38801093619ec30d820906be0d843a2911b0c56219a104c7c706c21d143e88c690222200424d860b2236082429384650c25082635b8b272219034606880dd8136033c06e820900ea1f1c1e284c481a3080c068430b8cee24d435c81f30eea31a418580be8ffb19dc35c44af895e01d23fdc46307991f9607a89fe8fa719ec2ca86bd0cd91efe2c583cc8f7b183411c42e78e12124404980f110460b9c0fc4783807a03bc3c14789872e117c3c1c3fd0ec6028a0f8c49f03e10c2633983088ebb13dc29647259fae0a6472b471d92f21c745358c6313c91c764e78a6b14411b6636c8bee8ddf1a1465f46ed85020a0c63781430e9d07d634386db065e07d487b45e78d0a179a36ec60721d90b06160899b05ca27d2351ca450f4a29fa347c23f047a00e2346c06d0126123c8c0426f8d8a09ba003c211000e097c1294449889221b451b823113e91a2e030805b0569119635b887b08c9025604a809b090d1a266d686439b6613ec6ab45698c8610042038d6e85531cac66e91170901016602c87fd0ad20aa4857467f8b6632a233ac0f311f917e620285f88907040c07d8482842b1c743c984e3092a0852335c2ed05ca27c2323c2ed1249190e7ce84051ad9007e00f892e8c7b035459e46398d0e23fa2fec06700da36aa2f9c499092e41022f8c6c719d50536256814c8bdf3fa424a8ff0843301ac10c45eb982e0ac22f3c5fb0d490b0617682e912e5086610c82c10c5903461a380d10b91177e30d82b48b932bf401c823f0ae9046e08d866c862b178418a427f8c0209fa2e2c05302a618f22d4c51f0c322b5a270c51f09c1164e4af859314d9165e1e183cb0b35164e0938aec8b2317ac48f40bd86e202f434487be8af7049c4de421f846a087a2b1cbc30c8e19fa11bca73046a08da2adc66b097908de539823712ed133e343867910ba0c8225dc6c50da60e42259c3b9148d07d617d8371143a07d218ac4b3062902ee02c80ba896f1cac1fa848887d7190432184d917fa17a41f544b38fa6133a232c2fb10bd11262bb86ec884f1a242cd8a39064a09643c14029850600a2205c55308cd0c8e533885506450f261dc83b715350f1e00e803107a62f6a013c099004d0efe02a83d286ef147c057887886eb36d47658e5486bf12dc6044357843a2f4219dc037116d09f63ae827c866f02c41e94297828a202a128c251001616a414b425184a2000c3cd429784a2000c57d4251852e002c345833704a22534357885a84a317bc128812713610cde53986af0d22292214bc711001617bc14b83bb13761abc4a142978ce20cdc31d8639211d095e20886f284a3237431c864511a109361b0855a845b343c14b418180460f1a054c51f015104860e58180813f179c2f98972804b025c04d850e800700942b6800302720ebc0058121004a15b4001813900161adc17d8c7709920ebc349880b0f6a135c276833a800700940018947075e088c344800b0d26202c04f802b06bd027e2fe8205013d000e001800b04a208b2090c357024108b6349880b0f6a252444f41b98b460932090c8f1067502b61df8942804b1a2c01280030016088c36f81b906c221cc20540258016) (q (ReplayFast.packedGroup 6 0x12407780f102ae3622024c1111fde045c781815f00920ebc0cc8539014236247f685571efa14f43a0873f0df6467441592450146441c7f9845d093a47da088c11107fe3fb41228fe702b6093c0cc822b08ba11a4718804904fa0a3e41580ef169508ae7f6822b02b5093e0ad8fed0142093c2348056849f093c13ec12d1b11093e0888e311fda056c24d824f02220ffc7f6815b09360284261845d115a0a444b4424f87fe38c441586f9233a02847df84c308ba20b20adc1171fda04440ad842d1fdd056e7818feb1fde09147f38fed0222057c20b8d891fd2123c0ad875511f1056e7f68111082e3fa403484e302b63fc20bfc49f00863fa413b8069014203d40e68bf7248a2e7437b859f021e1e8c1f182b71fca03ac1b381eb02fe3d320adcfed0222105c7f4848f048a3f9c0af8d8900863fcc04983ff049e1bdc3c9890b0b3e0f8c7f2815b0dd63df2127cd890eaa020a122cfed022210847f741119fde04440ad8f7c822309140508fef02be362407a81111fce010c5cc88e702923c0c0e68fed14f63fa4883807f15861bdc271810f0f1a3fc44f9845d0b8620d40f584f71e9a30dc418819d1fd611a471842459fda3fbc050815f1b1203d413e8f4d049e091437b878d216a12f426288271fe212747f58fe908ba2f22122c1111fce3fbc0af8d890086091403f424f82223f9c7f7815f1b12010c0cc824e84fb04447f38fef02be36240218199035e093e718824f01461c1c37d82451055093e050845d08be1fd431e860f1fd5091608880a1220e244c7f641119fde04447f4824f1fda118c7f5839908ee38c423a847308ba0524781815f1b1213d4122805f189a313c13e8ff109c62b0c2028ff30d361b5c098819903621e0c7a6427d9fda028485a424f897a3fb2104cd8908ee38c42318feb041210147f9848f0732093c50c83ec849f3624077803d08ba017c3ca919d014606640ce88531e99091600f824502223fa46268c4f1fde13d40af8d89049e044c2c085851fe6098c20289ae849f1a647f984050886004c7fa4245989a313c122411180be3134627893b0222229488b82458ada044c3428b9882233fbc02f893b033204447a686e302be05240ad8ff11b123c0c7be80f50e2a0914454911709ea1a1413042458dfa08f606f8fbe8223017c49d839b079e186404b81110b8224b402f893b07360f3c30c851f035e0fd2115c0a10936130a112c49f0985086614c8eca841335444154205923a3fa20abc1571ef906b60b28fee831710bc7f7417d8aae3fba0a5c6251fe904ee7f282cf1fc504b60af8fee824b18fc7a6411782923fba076c6fb105502860508fec81a706845a38c86814b054c78140a181da313462780ff020a040c7188f7d1b12023401e8067022e3fd405080df00fe21c47df83ff025a204c52a80a51fd2441c092858b035a46747f187fb05723fac247921a814b045c7fa81031b1203fc71880a110e2204c01e80ed00fe0ffc33f40a1822e3fd40818d89020a3df407f8e3101da035c06a86f70df21bec8ce80d3025a028474f813b014a24747f38407049e3fca052c3ff1b12019c01e808d1fd2441c2f7840500be1bac33a8ff31fca3f8c0528fbf105a05f422e8199033a439465a8f4c814b1efc2c5845d05420a44052413b9b123fbc01e854502763fa4883840500be3fcc2a0845d105a02947df8291052a162c1508fe282773fbc1ff86e31fce19fc2038ff2825b050c7f740d39fde04ec7f580d3025904ee07f8e31020a3df40818d89022e3fd40a180a11d3e35dc09d40d3820a3df408b8ff5028603b407f8e31020636240508e9f0dfa1d0c37b806701a6046415e82b91fca3f8c17081f9033206747a681111965028637c919d03420abc41180a11f7e0a441688fe2828707440e78ff107c63f9209dcfe90dfa1d0c08b8ff50206362403381051efa03fc71880ed0276123c2f78feb0a8a0f8c0638fe51e9a0df45a9413b8dee02343758fe507c63fc409cc21502923c0a08bc1031b1203fc718803d01da04e40a1910700fe050c7f4849702763fc415f81031b12019c07f8e31011a04147be80ed0dee045c3d181cb1e99050e7f7813b1fe204e47f382bf0206362403380ff1c6200f40828f7d01ae034c20b90d50b4a1cac1c984f71fd6124c22f8881088a3d340c181170e1621c41728ba4827704147be81d101fe38c40818d89093203b415f8fef02723f9c033883b0df62ea47f9842d0286441c09d82c70e563fac5d182912229050e4158d88822f1be48ce86f702723f9c15f81031b12019c07f8e31007a02340828f7d01da050c37587a31fca073478181170296117c7f58507070220740cc80a102e30d247f1414b814a028c14a8199196a3f8a0a1c0d301aa033c24b84931fd23fac85885070286436209ccfef123a3fa424b82bf0206362403380ff1c6200f404681051efa03b421081392436467409d80c5024b018401e88130b1604941228291014a11743df413b811a362401e8945018904e60828f7d03a204b67f88545109904961e885d308ba200c74f411d977a2eec36b40ab8bf602aa03ac22508ae01d2080c1c504ea2a2206ec29b060903460f785c28157186434386790d6a20944cc856d0796165c33684a705261fe2004c66110ea186c004858f078a02ac23b87b1027502ae36080ab0112035416c82b08157) (ReplayFast.packedGroup 6 0x3f942d982cb1fe9038e0248e9f012e3f9c025800d1fd6028c24883ff00fe1bdc3c98b2f1fd2029620b8fee80b301f402c409981420af415c82bf1fca3f8c7fa809909c901f60068feb012e3f9c0248e9f0146321c03e8d89014a38c43d880491d3e04240068feb09220ffc20d816f1fd101f686886fd18261d0406080491d3e025c7f3804b01460744050807700fe01f488383ff093a131429c82df03f9025e05181d100923a7c09a80971e06038c6438c1321a21d0437e810f018207e48898d8905be01f2087c0a3012e3c0c07180491d3e04240068feb0922024c2a340e389c6081204bc0e307fe04d40068feb014612440e88093189a444c6c4806701ea043c7a681e702223fcc7f7891d02863fa427b839912ea207404b87e50d1a14e4291917b07da1664305869b0f0212f204bc09701420adc07584a11fea0b2c16281711fc9050e48e8fe92226043c7a68143001a3fac07191131b1203d403383ff026a028c24881d101261f9490d8539221220c422e84bc8287079c04b80a1056e03ac25082bf1fe904462028204821f362407a80491d3e019c09a800d1fd6028c24881d1012613ec3c583850e5e043c373873d05be07e2071c1351fde050c7a6809701c6079c088815b82a63622088c00d1fd6028c24881d100923a7c0508067007e03d403f86f70dfa1e4c3c681190e860adc0fd80eb094212747fa8fe907320f7c48585230c4e112a071c0a300923a7c78180e31b1200fc07a807f0dee085410240e382863fbc21081f3001a3fac0888e3108ee038c56141439fde028c0068feb00923a7c08584fb0c7e0e146c4872d1826054c781837f040904d60248e9f033206844038e30825b117c3f940a39fde028c7f8412181e203d440c8e30814702847f6849f0146048426240a382b6028a090c5451fd9028e1ff800d1fd6028c7f4848f00da024c0248e9f01423f9c7f6849f085e10b46c48ff301ea2e7492282770b3e1bdc0a187a3056e03ac0f581ef1e9a3c0c0cd817e814702840518fec821b20bc29640a389521514928400d9fde3fb46bb81211c6200347be80491d3e06847f681351fce012c7f7810d08ba028c6c49107051d048609084691fd904867f6800d1efa04347f7400d9fde02840068e311fda126c234812080af13dc53b400d826a3fbc0b2800d07fe1cac883400d80923fbc09a8e9f001a3d340cf81651b123f9c025828f08ba04b2006c08d1fde012474f814f1e0604240068ff103b63fb42df82b702ee3fa42f784e3236203bc02b41779aee3fba0b7c37f09c61c9c3ce8b2e826b3fb47f7849b084204d20adc4211fd9055e2a684c2824b012474f81e103ce04947be41399aa201fa09ac463021a17647be412d81423fb47f7849b0243155c261411180923a7c78181cd014a044422e8803001e1c0c29c878d159620c43b08fe882233c0c05281cd00923a7c0f980e31fce117c0078fef0a7210bc06940e39e06012448e816f1fd2038c68640d3814229e44f98d12814b07340248e9f00d2068407880a1190e034c38f8c1321a214e48ce87411006117422f8fe7084a27cc1738ff08147117421e846308d2028c7f38e310e0e1c248ce808d01e2304c3a180a51e9a1d9408840a580923a7c08587cf024213fc8a280a4822304440f585070b49045e6438f0282233fa403680491d3e02847f885ef03a2017c90d8a71056e3c0c0f3860e821b126c050810d1b1210bc260410d8936012474f80a101ea043437e8743022206640d08e31016e008c22a41118936028426185390a8a07ec0e88ff0821b03d40248e9f007e126c050807f07fe1302051c0491d3e117423488031c61027623f83cc80bf138c02cc0a51fdd015e0b28d8880933fbc088809d00ae01640248fe700be0e6c49d8be10a36186425b40498222057c6c480571c6200f4077808d00ce14e47f685570a8a3df47f881d101463fac248839708be04347a6812d11d601243d381830df61c2c08b871680933fac024844509ee06440f4837d1fc904b6077803d08be074403387410e7e1cf437d919d1982045e43882db102d04360ce87888147027402c872a80af0284088804902be36246268c4f18da015c30e80a31f7e01047f685570a8a11a409a8f7d1fe23fac15180f503a212440498fe305722032051c1110142012402b8c6d0c3a313462782a7026a3fb204ecfed00b23fa4088804902be155c2a28f7d1fe202747f3814909e23c0c271820910f9027608885571efa15147f8815f1b1203d47f48403008601fc09c86f680b313bc08840499fda01647f380491c6206dc7be81af1e9a072c0dd8111033214e40508c4d189e04b46c4804301ea07ec3a086fb00fe0ffc8838fef093a130423d813480b3012471881b71efa06bc7a681cb033204447f6891d00b2444c6c440598a7203d40fd87410e861bec11e893d08ee3134627829f00b23f8c2f7883c80933fb404e8f4d0362045c7be812d1b1203bc0248fe70222066429c80a1189a313c7f784210a8a04d47f8847503a224741e681fb1fd215dc2c3858d0e8213047f9800b04c61f74250859f0bf1027608b8f7d025a362401e80ef00923f9c04e81110a3a066429c80a102ee1f3c0e187410e7e1b2437d8c13233a20ac05183ff08ba3fb408689310abd0436088854517c23fc40a4839b1e063fa4086837e822f04440be8fec8093))))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c7224029805206240cf812f033a022c037851f0186041c06a87b309d61794123818102f9041e0c4819f025e06741b086790f02030c083874f06ee043a083c08b08c6126c12680bf00ba27b43e88c24811701bc0458093011a02443e38e43020e0ebc1408187095e242446188fb17d6159c2f483d6833b067c049808d033a0cc4727419d825e0b8c22c83a9184904be0cf83610116023c04680910a3206740c684d3020e070c7088283050206bc1f885a7025e114486641af8a320d840c681c3089a169a0cec19d00de024c04888fb10ae24220d6c71b1129067e05981ad033e23ca0d6c1ad016614640d783610cf2023c04980911ed23d5c152881f12663dbc31a8f5d0d3a3db20d7c82707562b620d6c1ad031a02cc0cec19d119906b647980b3033f23340478093011a23b447284610f921e5a0cec9090126023423087af0fd21ddc04780910c2e0cfc451419b964e2ca4885419189e243da0c5c7db0dd105fe48681f511462254047809110a105f6059855b100105de91082b4807300e41808d3282e32eb45d786d682df086c494415b81aa48920abc235046228120a0c5890c0d017e0a0805f14b1050611a8140829711d425e414392c2049c57741418462284209dc26b1f9d04e64d782e50e9104d63ec8dae8257153c4d7412589e643da090c3470675046621f8002822f0cbc0cb41118462077a017c569005d0436256810c821f1b1415a41018caa0402085c39f07a5039e32d80e68203198c26340e78ca6039a012c025037103d62158c1481e309943b440ed80c20922071c4d91285034e5e18ae881833acc3508ece81732d9405bccd30806330a000c0ef193e0002017cfad1f4a100c6bc401d805e007485f8240816b366c1358fc6814b15bc2ca40a39fae09ac6db40a18b3e1f0204cc90513a2288c1188a6c80cb019413c81f70891025e284875080ff19ec0e9407d899a140a038c00b0d2501b628f836101660404275403580920b0401a88850971012622482ed05d20b0425c896d0d02012202fc9850466277a024ca7d046d00d600584b8806316444ae4023934228ec2a78ab0801f3a641358d28801b3fbc007800d082e3fb2007cfed0046003c7be80a124da3fba011c00d093a3fb2006c00f1efa00340a78fee801b00c47818fe9001a3fac0248e9f1b1200fc02f8023006a0f7a011c05f00923a7c6c480231e0604240068feb1fd20e64247800f1efa024c1ff8fed080a3fbc7f985291fea01b47f881db06fe1c7c39391090f3a111c1f6862701ee46c2036c00f0eb23df202fc06d1b12008c7818fe9001e3df42718ff11fde017c1ff87591fd9017e7f68fe9001e3df40068feb2152017c27b8477106238c407687a680db012474f8f03021200347f58fe9091e003c7be8fe7220e05bc7f881e51fde15242e18fec80bf003c7be854901420892011c0491d3e3c0c084800d1fd63fa4247800f1efa028422e8fed00463f9c018910702de3fc424f815680b3002c4e740358f321e74868870100e229c2018c00f035a3df2011cfed08ba003c7be8fef08422d9a007cfed014607440068feb00923a7c04b8fe7009600c47f7800f07fe10bc20b8d891fd203d403f86fb0d19003e7f78031012e3f9c05181d1001a3fac0248e9f006a008c71880f108be200c00787070e06148c6098119190e019c0ad8f0280473fbc0188097014607440068feb00923a7c0118fe902421a3402c8c1300bd008e04c80231fdd016601880491d3e025c7f3804b014607440068feb02421a348bd86fb00f900d604c80591fde00c40068feb012e3f9c1cb80491d3e012c051849103a200d471880231fd20484346806d22f61bec8848445076a01f603f83df00fa3622011c00d014231346278022806b0e5c22f88030ec61112011ca7b074a008c01a849d014a2c8423c82870d9206cc0ca8b550169029623d814118a901b6018800d1fd6028c24881d1012601b4090921a813301647f7800d1fd6025c7f383970146012474f8f4d09f60e1439687331826060c1fe845d08be0ed4718863f1b12054c1a080b91e06114c069914480b3012474f80971fce012c051800d1fd602647a6810b033613ec02c812a813303e404c8fef014a3c0c0a980b6801f117c00740b79fde154429c803100923a7c04b8fe7009600347f580a30922074429080931b12019c3f2918103321bec4ba807f0a16441c2688a7a814b3fbc04c85510aaa14e401880491d3e025c7f3804b001a3fac051849103a2024c0508c4d021233bc09691b1033238c42718fe914f600d401183a5032a02dc3a380b481333fbc018800d1fd6025c7f3839700923a7c02580a30922074404980a1097a131422e849d1fd201b4090918118261e441de805fa20e054c02f811680b320441c24031814201640188d89031601f46678fe880fb017c05140318182012474f80971fce012c051803107fe01fc37b80a51fd2085404c8f02806301dc04b8fe7189a313c0188407220e3fcc24e83fb0b6616dc7fa84dd05960b1409d4031812e01dc15b80491fce028c0f980a101c63fa424e8a7b006203ac03e816a81c7030415b800d1fd612445ce8599172a052a03ec00d1fd6079c3f8812480b303040248e9f012e3f9c025800d1fd601f478180591b12038c0878fe9220e04e2087c2b70142127453d83fb158600c42038b4f1fe6) (ReplayFast.packedGroup 6 0x30a40e7800b091e338444e839d08c62e5c89e80050239002e5b280f7018900060db800b00020d9401180150bae06841ff80b30cf6194c32786790bc6174420b86790cf6178c2cc864f0cae0cac01f8b5c8017008c09180150bae068405986cd0cf61b3c33c86cb0436234c121816f13122054166800b1106049c01883c1045a059c24e84388003008c091801503420ffc059867b0cf203c418788d3048605bc5a4803b05222e0c13880010016023a078c023002a0684059867b0cf203c409985e302aa0ffc2cc803e82670c445a440f18c9e195c19580230246005413b85d70342194c32780f10ba2173420b86368047005433d86790bc602cc0d080150046105c5ae80b303420ffc00a8023082e04cc0ac85990cf609c441986f7229a05841ab8c7882c33ce463041598b322cb45da8ba7008606c2099c67b0b8e348c31a8bbe8047175c33d86530c9e19e421c85d102c2059c187800b065a2c7c5d08bb106fa008a078c017002903762d08b1a802f19ec06e40158342005420c841719ed00560d083ff01661b3436786c30d9606e400a843902c2047400b815517d1005e2368167185100560d083ff0cf619e4216860501e204cc2cc867b0486301c05986cf0d9605640b68017043620541668457199a005467a4017826605b408286530c9e195c2ea84a1002d056633d85530486301c36686530c9e195c36786c30d96348c5e8846702b217540bb821d2236128407f84c318ca051e2ae832a81e319e433d80b30c0a166412182910aa6301c36686530c9e1b3c36186cb0376348c5e88467028e05642ea8bcb02ee087488d8bc5094203c407f84c318ca0df42ae8bd2837719e433d80b30c0a16640d083ff03762ed45cd8043062606c45d341bb8cf219ec05986050b32068421683ff17c600fe01f8313036231820dcc1a116ca10b45ae41a1804a35740d0867b093a0cec86a40b3816632140dbc0610cf61b3c365824306762eac1ea847702ed02ce117867b0cf2090c5a280b3193618342168c968363099415d84e704d102ce59182910cf619e41388ba913121be48ce800b139e26f41dd8355136a1f8448f80b316fd06be67b81691935066e3068cec816f01dc0cd80b6835b010c0208c38834302e40cdc19b07622d420cdc401080a2d3209cc67b0cf2081a095c6cd0d9e1b0c3658b6518522e5c64d880f02c2068408e410d8ba2178a018c67b0cf200c2071c00b19ed037633c85e28157057c0b287b111c100960718cc70272037407180250d0e04ac41288c10bf626bc198808d106a0984477801120b209c46d9402581c60cc407181390256037441288c10bf615b42f380610d8e19340558d2f249e439461e85dd11b2043401240dd81ba2b3a09ccacd09b226bc2a78a4481bb2b442b581ad0b3204ac07184d9148a19dc4d784430c2a1ae413a877505da2a641ae81f5055a08bc351402b8d6e0374015412b935e04ac0cd82ed146504ae36886d30d7a04ac566819b0d8a1cc409c412b89b204aa0cdc9af035a186c3198acd0da6038c19786870d8a13640d781b103362b1a0d8c0e321da175c0fa8a7f05ea29120d7c6d901c506b64d782e51405038e0718ad2834715ac0d140f381e60a6417940958a360f1c25a809483532b8426f81e2834b1afc48141a38d060ce20cfc1690b8906763d885de833718a417b418b9802192c2be411982321c4203fc51b001201fa014c67b041500660148018831300a418f418780520da2062c02901890606014913a82ff00a433e417d8052151a097c0290dc104560148716821f00a490d4107a062162c7e840c3a4ba27ec176897a817b18140928606815b12141db84b28127179c36288c08007024c0568b0d000609fc5624003938e030c58685f70d26202c3ef8003160a298411a90b71615000e4e380c3161a17dc530800312b20c1c572400381862c3405e8003138e01bc1728a1a817b271c0618b0d0bee1a4c405876f14c208bc3d28a8b020e0cb41b888670179030e5728af90186271c2fa810f0666222c530821f1609043e4e3810785da2aaa049c093160903761ad811481872be458383151615024e53089c70a9e190432289c7046a0372048c1d1034206a402282e908b5023e2bd898c811b1a1c45e408b893e232a036c12300d900a6014808b05da218a014c0290016023449187ee811b1abc01486710126024430b863b17d9022e01480710116202c3e287790e6a023c049808d112a1c6c451837111ae06945f3884506da23b2045c029115e1abc34888aa8053022c014817f011605f439b87b71112229c44688aa8117030c0454029805205fc047808d1072043c44440c3818600a40478093011a23b442288d717ce1f3439d812e818722540bf88b502fa030c47981a30e6e235c3db812721f62392061c0c311460d6448680290316041a0bec0291089030e01486b302fa20dc33b80c282fb023c04688d7035a1df439c812f834a2252087c1a5114d041e28a8559145500a6014890c8187285c38d402982fe331c01488b501170ba44434029812600a4046819f025e022c0618e68805300a4046819f0122022c723812f018500a6014812f0336022c097819f011e023470c80c391ca23cc29188ec811704bc2964029833e06741b0851f00521dc40e2808f011a05647094029833a19e43c0819f011a024401483491c82)) (q (ReplayFast.packedGroup 6 0x1b3c33d824302ba1b340e0817701f6154c60386570caa142c92180eb05ae01ca020c001006a0044327865316f2174201ac00b000205a401a801d000233dc01fc43119cd00d6003800b000219e42eb80351886009c136830f02c60cb401f89a0806b0074000841b19cd009e6308cf70ca6193c33c8ccd0ba20372011c0410001007600086cf0d96008c3e1801c80473564000401d8002002c0b48c43000e19ec33c871c800f002c0008163004612b43678007003a009c44b4007804600d4091800700160cb4000808702a205a4256864f0cae157419582d501d607ac69582f1007f32ac1be8c22800f19ec01285ed0016000433d86790cde05a45928cf70c121ec46ac85990b6a2e4c621800718c100d601f8035001500fe01f800a808305a401a40238002008c0208431085e038a020c041001500d65dc815d0001008e01a800b00460106673803f82d20002011c023000100d600580010d9a1b0c0b4855e8047040c023400b99220004005842f192d002e33d86790f79001633c867b0471000633c8041007e008c2cc800b000219ec36786cb006a090c40a820f000a03dc62e8253229a1bdc04283ff0706066a01fc03f0083002c000800504ca317201fc035243a000410e8bab00c200ec011800b16b21b2c366848b0b3219ec62e8cb9068a0ffc0d8403580022d64005800118ba008c33c800b007e012402085990cf6353c8a686f704d20e0c01a4049800230fa01fc03f16760994616403f84d60fda011c0010cf619e4011400b800219ec33c800b0047181400ac5e319d9002e0008b590016013401a80150002008c01f4035800219ec33c83ff0335008e02486790cf600d41bd82430b3233c46648c3f057e09ac02080230dee1bfc3c9876b121603cc66b889d171d00fe33c867b009a002c2cc800119da16d430683ff007e3322026c00b000216ec676401580022d640008cc90016000400a80498b6a33b200ac599000219ec329864f0cf2172c30683ff002a00fe07b8cf119720afc0c48c91061e0c4c65381d917bd005636786cb002a0ad444e8c3f19ae010421480228017175c2cc8001000a18d467885c71992101401284370016005603088d2801709c407b867b0d9e19e43658c3f00822f3466b889d171e0ad414c809f0e3900165ac800180162d74000800b1886001400a8cbd0af209c433d867900b1005600588f719b600fc0058b5d0002310c020840f199a00143f18599002900fe09c80048017001433d8679040e105c005803f05aa25ba01fc417000a175c00bc67b0ca6193c33c85cb0bc5005600b8004801700142eb867b0ca6193c33c810c800b002c1ff803f085a2d940008421002a311c01186f70f2609ac07b841719a60014024854507c614bc68182c918ce0b4c22b81f101fe04ac14c8b968093105c2168cd30842330c1ca83ff19fe12541f384e317d2055464d403f8016000433d867919ee310c20c80810c09008e1358082801719ec33c8023004a001400086cd0cf619e4365800b00ce1834623826b01ee00fc05b8cc3068a11ac0d383c701be166424e86f70df245348ce8d4f105a319c5cb82d30b8e03fc5788d0301d6338415f81c917c900fe135867b079a11dc22e8219172d002e33d86790c1a2d92002c00b000a2d942168d5c800b002c00285990ca6193c01f804907fe105c210842d0ba2334c5f88cc305aa0e5413580f716e61bdc37f87930ed60fa4485849519c233fc04d8457009a30a2024c03f0016357464d8cb1057a19ec36786c30cf2059c1c68c2900920df4148862e807f002c000867b0cf21db4623400b8002310c01f800b000a02061ff859919ee2d746668423008209ac07b8cbd01020e5437b8793229a0fa424b8cfb0b6a318410880ca807f19ec33c80238c1a33da005ccf70cf619e420c860c800b002c0118cb1007e33dc25a86cd0d96155c1548c2916ca00046238041000900fe00086c30016008c5b28c47008232c4367808b0aae0e34614837d011e00166698005007d023e552867b0a62105c6618025076a0f2454e408b804633da005c00b0002022c25e817307fe2e54011808e8117000433d86cf0cf21b2c04582b501fe11dc04a8025098a180c24e80b8812b002c00980010cf619e41ff8605011f2d946238cb119fe340c07b826b00820af40ee849902fd022e000867b0cf2181433d8099188d009e367865715ce009c3668655179e19ec33c86cb0115002e00086cd0cf6195c36786790d96195424f800b019e036406d8bcf004e2b9c299808b812a33f412881788017127c2908001001600540118cc316ca311c65880f704d60af404581050eb2153426183ff08ba020437b86f90df61e4c3c6919d105a2e5c4138ce119ee105c669868d0716242c41881d903aa1a0c280408b80462d940008c4704d603dc658800b002a19ec36786c30cf230a41c6803f01161bfc3b58387052200d2045c08107fe2a4a026ccb106fa0af432b86cf0a0a0e1c0798c7d05222e5c166875701fe022c1a7403f839e0af413580f719a602dc040817f0dfe125c247876b1a06338428284f918f9008e33d86790c0900560d68b4d009a2cea005c67b0cf214c400584230c05002e0008b65188e32c466980f704d60104002875908ae15341ff81730102117423b86f9172e4674416400596ca010413582bd0d9a19ec36786c30d96) (q (ReplayFast.packedGroup 6 0xe7c2b9801b0bf60c241d785d700561a6c01f803d03e61d64294802d01c617541ae8a95037e06a414282f701a500f617d8573066205ac18d8b410c3e251412b402d8bf60c240f98759041a038c05f86b105ee036a015c331198e0d340ba8b41094224fa00dc331032e331c34387190d8a1b1c00d8db50056410c0d881c7206e12f422e88b908ee00f40488fd5011a165c2c28013005a02843aa89d4805b00b437a80b6812339540488db4807b0cc400d8db50056410c0e381b1206e331c25e84771caa117401e808d1faa0246135829906e902360908bf8807b1a1c46c81cb22c100ae38c86c70d8a0cc46638031209d006e19881970056071c6d782770e321b1c3628331011a43b434381a5206240f45ec839b07f21cac255801b007a121c02d893b0b36433421381370ada00d408f80fd243a0d4c55a403d965623041e6402b8e321b1c3628cc7066243b448a85c3005600c46d59041007a128431a9044807b12f40d2902d08c640ec24884771c9a03bc01e8c8908ba24fc7c781d104e203140488ecb05ba136c5524031806212f2015ccc70e3212f422e8331122a170c36386c5011a06b40d78da91b6611dc2318d151b5a00ac0e98aff0166138c4188d43030605240a7870b1a52200c6b441d38b3a16846db800d05aa2e52059c8e315fd00ae25e84631b5a24540cb868703a6199c334856d01c602cc00f8643031a2e7c05f802a83a70f642e885cb0397096c4b741c7a09e06bc6d74173838e3aba0aac19f02da274208ec1f50233046c0ac867702aa1ffc3db8113825604cc08990fa81ef40940d890268153249c114828c814b0464093811c80eb445405240398a3e1874141828106a20d6c0b9834f0ee20e8c18180a900ea03dc0018171007105663f38158838b071482341c9a07206c482241c79a5206c475841138236049c089412f825e1c0a0e2d04d09f63d720e1c163046a046a012c40900490706206802483770f7401241b987c200920dbc3db004906c6201802480f301e4012407b80f600920d7c405004906b62008024834b101c01241a187ca00920cfc5f50049066e27b84d4832713dc0c9418d89ee442a001c50d00050626287800282ff144400141798a26000a0bbc44f000505ce0c6800282e31344001406984be353a00cc069003102de17f80b682db17a401241698daa11f44e482b282cf3e3c3508faa805f00bc01240db94d22a3413c81de800b001406d4163800a2c620b0c00516350576002882882b300144374155800a2a8a0a8c00513b1051e0028a2e828b001456f4139800a2a5a099c005160504ae0028af4823b0014541411b800a29d208cc005126d044e0028964821b001458e40a58c320f0c05240fb8022067a07bc773000503ce35b82fb006901c617282ed13ed001600280f30ce201c4405876f0fd619143578a2d1976211a002c0f7000a01bc11140f782320016038880b000a1e6c3ad40f383da250a078c8bb137503ae30e8487066e1202002c0eb00e2202c00281ed028903ae0388a730d5e0a5a071c50b000503761da802481b72a0c4f48a5081b345a400140cf8b5e16e401a40cba06a40bc27d8f5880db1e948f7822f00d902e6357818a800300040d240b78002046a059c001118d027e0008226813700043c740958002433a047c00110bd022e0008780810f00043a3408580021372016c0010059020e0008220810300041d9407380020cf2030c00110090166000811280a300045c0404d80022d52024c001074d011e0008a24808300041d0403f80021b5a01ac0010cd900c625b849d1a09009e28b80028047138c81e401d9192009200bc6db0e9500562f0802480174674087400787720092002c235062d000633d8679001618340058005000e000433d86530c9e19e4219841f0c0a17541898c968017001c00a800b000210bc67680070002107400b4015800a00040a9867b0cf2008a002c67b0cf2001400a801d0047081c67b401d9aba00560028001007e0014003800b99f618d467b4005800a001c000867b0cf2002c00e8bf1002a040c2a28b5a803b00042198d5c80170014000864f0cae1074549816902be002c16183268017001400380010c9e173c00887b1004d001600280070d86002c00086cd02d2058c0118cfb17c633d4611855f02120afc24c876102fa138c6664005800e007400580010cf619e4002842f083600c467b4005800a0076000800b020610c439480010d9a19ec36786cb0f62022415a8051004e05a40b1802318862e4c00e8c22804f1b2c36782b500021b3433d86c3192e30cc0b88b7f02ca304400ec1c71ab5002e000867b0cf20074673800b004e001c000867b0cf21074669803197e2178a00ec00707b200745f8803119f62f8c67a8cf709c6167457f4031800205a4648402780021b34361867909ea05942b0401d800219ec33c8ce7001710cc30640078002002c00e8169007e001c0d78000800f00040058035003a05a400880070bae00c420d80268063175c000800b006a19ec121815d02c6004400e80070ca6193c33c85e3110626242e884ab082a011c0208c690062049c011404780921b2c33d80350002090c3678053175605dc3668481008e0d02024c00100161b2c36780350cf6090c0298bab02ee054407d8c070022193c32b8146808f00d4000805300162eac10e86cb02c6) (ReplayFast.packedGroup 6 0xae7e8904b052200ac7288039006a36ba01cc26b007100ae3d88daf01be09ac37b8025229a01342cc8057005601a4006402b800a412c34d861d0b6a16ec00e847d0055015e0aa904e809b181c194904e805701340154039804a1174765403582a6057c0b28f1504e63aca017c63900090086002802f0bae1a840b3889b03623e3200bc9bf131e008409380168043270c49084cb004207b44e8857d17862ffc09183af136e00a400089a3131e19dc35c877f0ffe43bc41087cb0f7601b41b0830b00fa02fc126899506ca00e461340298002030a010c001124200844db806f018500860f6800509962f0c13f80dc802f02e44eb400980022ab417689ca80070004552800305da00140008aa5198e2ba40fb86770a7e03c43eb400380022a941768982800300141978001137e0014000800303ea005c0048921180a2652001c0050eea002400081f508221ff2000c005024a07d400090ed0d0e000c01a8021002e43dc0608c950292015c07385ab0051015e00281250042005c87b88e702be034a001c021002e00240a1800500ea064400b895b000a00d4092805700ea07d400090ed06ba005c36d8073192a08bc39881070006255407a80dd004e254203ac005024a43dc02b90ed0d320d7401a8021002e1b6c0fa8001192a01cc2c1838900c20dcc0c780ab18a501ce1ae80010c3600840ce813507de003202bc00900e6049c172805680e70b945074057802e24aa01ac021017a036a010c0050ea6008401a8091137d00d6002802111162742010c035023a005c45986b3004100d600280350ea604740008005220a222c00b8fd10816030201ac0050ea60474000822f006a0014882888b0ea6005c87b80c111ce057c2e98135003a16ec0064035800a002411a888b002e164a010c0051116005c004854f0b25000e00b89570011000600290f70006005c00480010822155c0f9867705ee2ba44e0843b1235000600290f7000600040b28197000a43dc0018557020a005c3ac84c5097a245424e849b0a4a11cc01381930079000600290f70006155c0828017006a222c3ac84c5097a0594074849d093618640008ab5017633443bd875501da122401e80268003001487b855702ca065c25e8619020a1314074814f1116251412e868701ce133c01082fd0b2a00040394035800a43dc0018557020a090c0b28035098a12740168074806b1b740024003800a064400284bd0006052c23988b908ee245400b868721da015c08b8525035602642c08597006a092c054811f031d02660d58017003e12c40c78787013102a600b80990b1616040d4802911c224aa04cc017003e12c44528b7111c206a44954057a226000e00284bd002e1b6c0018103098a03a41c8835d1085000e002800311161b6c274824300ae01d604c807e80af12ec2f880308007000c24e8c590be212ec0654003800a1a1c00285f101ca245425e80170db61a9430386190912156c24d863109d201d4054805701de165433380e71722170c00140ef800a005c36d84e912d22ad40b9818f047603ae4958aa105f1039648a84bd002e11e423d882701fe032c85a849d16fa02b601e818880ff3f3c7e681b11afd005e1018016804b0f341a29030802f005c00240158f62233a004c005024a002400a8a5301ba293200ac005066601fc0128191001212f4649888b002a413c64781070fd61e7c13581c080ff00140c8833300120f3405684bd20610096002807f13062614199888b004a262a056c009015a095203fc97f001303ac00480e514da1b940024009800a03bc529810d001201fc2928a69004e296c07a8a6e821b039453640f58a461a0c0d087d51a4103be4c782e513cd0396002812501c903ae092800481cb294c048c00707d60242070c1c118921e7a00ac015033e262a06dd0ed0009032e68584bc807b00f406540d387f20072066c0050d0a17ec2f382611141032655281f7122d02562d889d48093001434280490336025201ec689036200f2062c53501c502ce6d89033036240fa052c1a12079023607290f8800b046c0598119011a029400240b38cee1acc41087bb022602360598151018a077c0e1806f028a05640ae80c503be04ac33b88210f7608bc40d8133011a037487340c582b204e2002c00502ba062a059c159028e054408881388123001c0484025a1ce038401240a196fa0622012c1a1002a0092046c0c921ce058c1d7808c812305b42b1408d928e04340d1816080b7205410d856480a31cac0188480805701441e6861d078e1a14258801f01222724015805b011a175433483230555024634286a50b961b24345829c811b21541e6861d1392023429b8892811b21544e4802b00b60aaa028c3cd0e5624741cd80ea8057331c1e9839f079a187434384b10ae601441778169003e168c4e484eb032a05fc35888a501ea175c184802b0c3e1bca015c687168200ac187830d019a0102015c39f02fe18743ae802b08ee071201ed0411eb613ec81d402d805a444c00d402d879a11dc2318cc708e6052c00f83af0662175c46a80ed032e00b44a2825b04b20a240d4803d108e30d421a879a807b331c48a830910421eec01e88b102f6170c0c48129141d00f601e866a805b175c198868703da00b40fa84fd007b158c160402d815206a44bd402b998e0e7424386870662065c02082fb0736)))) (q (q (ReplayFast.packedGroup 6 0x7a014c009002601f4000801b00ae005425e882701a2147c057847b009a02b2001c00102d604f409f8009002601f400d80570072065c00c8003036a06cc01f809d005212f400e872b0b7616b4356887f031a038c046884d029a14ca014c01300fa0024000801b00ae000c0da8197007206cc01f809d02d633cc09e813f0afe022c23d8471084e063400e83f302e20312001c0010012004c03e801b00ae000c008c3cd18d2001e0028014800700f4009816b19e604f409f807d0036015c01c851f18d20d8c04582430da60634031848902ee109a000c0130002000c0228014800701f40094001802601f40048013002200540af80c70002000c3cd8007017a164c0c540078b263a3a000c0770ce605b40038ae909da0bdc0348ae905da0002003c00701c1004604980110199009e72581b11c99009622e80a700ee06c47258af108f211ec81780ad007e20c40d98b9e803f1d740134009802601f400f8025002a069c01484bd02b624545ca85c3001202548228db708ba004c03e802d036211dc81c402d9cae1c947654009802601f40ad8b95003612f4016845d0bfa175c0cb8019128a028c671825d013e17cc05a820f0ae213240048891058a16541d7846308ee135c0d487b90f6a1e843eb81c10a7614fc03d807903a218b41b586111c9d00a6012801300fa0152013c0511722063428f80e2804b007c009807d0032054c0b287b102be039c01486b705f609ec04c8327064a22fc6398ce3146a44d4019803703360aac0d480d9007a009c01283bf094a186401c803f068602ac06b8910804b040c2418025012e436a01ec01300fa010a014c01302a601f400c8029064a199402780c08053007c009807d014a032c01e84c5002601f43d8815301ce212c014826f0c0e034a01ec01300fa029406584bf002900a6009807d0b2a1864021401f802601f400c8029003e054c044801101ce014c19080f30149007e009807d003e337400a401f802601f400d814100b2160c2c58039032e006400e84bd122a056c2de85c319a2018403680710292007c17d8c71013200f434780bb00b500f60cb8019013605c45cf803c803f0164009807d0036162c0cb8583003a24540ad807102923344036801900c212f42de802900be28e417e859b04820eb40bb806f087a209c5cf800911c213fc00f891880e3006402980c101e6017a036c0190026053c05f402980b208fc014405b802601f40ad8b95003231c404c86ad0336009c01f855b0172084c47080ea80b3004c03e833b0032301c07d80558c0e006a029c8bf19a2150a028c1c502f1013649d8050808b056c25e81650f62057c889893906c5010e25e8014806303dc6d3402b9a8636cc6d5837d09c600aa017c0590261004e017801300da030c048804300aa1b14363801511aa00c4059801714aa240448340138026005c038804d00a6011452a81032095014e671805300223052029c90719a2013e06a80e9098a0052026c01700a6013c2209055009a016a027c01300a6338c00b807100220aac2b2804f019201ca029c017001a295444c826700a64154064ca812095011652a86231131004e00980db207e128c82b804520aa032402dc05b0d8a037202dc05b01bb006402140c9809a0684064405b8d92338c02d802881b7415c02290550032010c36286c901ba0fec1b780db009a0cec1f7802881bb127482540db87f60dbc026841f0676278c2d840458bae0112064c621160102fe193832105f602fa022c019008900b630c8606800300040644005805a001200dc01b00090196000806480e3000403840d78002191a069c8930009024e04980048197000407e40c780020832061c6ef000903062678004817f00043f640bd8002197a05cc00110d102a642c8004814b00045054099984a0012048c785000901f6279800480eb13c400240738d560012036c685000901a60008aa480bf00041bc40578bf6001202ac5ff000901363008004808b1aa400240438d4e001201cc69b0009000e0018952806b0cc4002402b80022a9a012c6d31819008e0028331002900663438004802b001400a84f32095005600a802b207900560028023001a005400c80d7091a12a4311904d1b5e006c45490310086061c82581db03a20092015c0150032035c3118daf045e0f640e381b1003a041c4e440198046005401580cd07f640f400c801d0b16071a00cd04b004600ac06683fb207a0034035815302be1ec40b28f151d66394410b8f91021201140e682bb006a00640db81bb02f900d682581531e2a05947c8815f1d661ec4728801500a6083c0c24019830206e400c402b8046003403580152096272419d824320624354148903d003a0e540a9815f0f6205940298f151d6639447c882470212012c411820f025d009678a814f1f21008e00a8023000a004400d85fb0b76272400e4023800a004400d8cd101d20fec303858b0039005600280010046005c00a80931fa209b412f826b004a413c0068daf00e20b0c0524025800a005c00a80931fa2097c135800d1b5e338c60a4023802e007e00082ed154d005600b8fd1005600541358dae802b0014000904b09e2054c0af87b102ca3c547598f910212019400a801f0a96009402f8035018e1cac011904c806b40c472890470c9204b40ab87f6803f0a2c1b18055003e12c436985a32181) (ReplayFast.packedGroup 4 0x1f403d8007091a0054004801300fa000400d81970636033c2dd85b5063a04f409f807b00ce015c01c8003097a034422e8005039200c40e782cb022a043c0c1919d1006009c012816f0275001e004801300fa000400d81970636033c2dd85b5063a04fc03380570072000c29a8015097a131422e80ff000a072401880270be6073c165800b1005001609e813f003211cc002804108c6021c0cd80a080070004009807d003600e40018015097a056c48a808b00bd000e009800700060524004807d0002006c02b8199032e006405481d70b76020c0088021003a00c403f89150b86104c0154011802601f4000801b0012015c01c8197079a02040028022800f0024009807d0002006c02b8039032e00640a781ff0402004405481d7162602dc2dd825b0132007c1e68081000d007e00e8759097a183c28f80e3031a02b2008c03d03fe004c03e8001003600e4045804f00bd000e009807d0002006c0cb8009003205ac09e80030632004400f84bd003a012404280d90195007e008800102d6000c18e8013063233cc09e813f001201f400d80570072065c634808b0486017c065806305ae040404740118002004c004807d0036015c0084003800205ac09e813f0012004c03e801b00ae00e400181bd00522f7448783cd08de042c0bf808b08ee)) (q (ReplayFast.packedGroup 3 0xe4001819700320014005800d0f5a01ac00a84bd122a170c4a2845d1b660cec12189c908ce03e415d81d114f60a446d48d291b56012c24a836b1a2a11e4023400b802a0004009807d003600242da8db70b7636ac24b85fd0b5e096402b8003097a24542e1845d1b6603e415f81d1021e46740058d7f02de090c1238d15052200ec1b5400b88ba004c03e801b0072065c00c8065105a345423b8827016211e401780ad010e23a2002c009002601f4000801b00ae000c0cb8019000e16bc2dd800511ce174c017805d04d601fa002c01300fa000400d800900ae001c2dd816b000a05cc4e4800e800f099400640058026) (q (ReplayFast.packedGroup 1 0x1d40094001802e004c03e80030002031c00a40018012004c03e80010036015c0028d69000e16ec01089c904d63dd2002c009002601f4000801b00ae) (ReplayFast.packedGroup 0 0x350002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33496 : (runProg 6 (evenMask 217) (s33496,get4 s33496 0) p33496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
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
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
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
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h40 h44 h46 h54 h56 h63 h64 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u88 := (R u24 Z1182 24)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s33496 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3835,(R Z7613 u40 40),(R u1 Z4 1)⟩,⟨(R u76 Z795 76),Z5256,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1821,(R Z6276 u40 40),Z1821,Z1821⟩,⟨Z2706,Z6900,Z2706,Z2706⟩⟩,⟨⟨Z164,(R Z4240 u117 117),(R Z7837 u44 44),Z164⟩,⟨Z1051,Z5534,Z1051,Z1051⟩,⟨Z1971,Z6492,Z1971,Z1971⟩,⟨(R u57 Z3021 57),(R Z7049 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4706 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1279 121),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2318 u46 46),Z6708,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3359,Z7212,Z3359,Z3359⟩⟩,⟨⟨Z621,(R (R Z5077 u84 84) u90 90),Z621,Z621⟩,⟨Z1635,(R Z6064 u28 28),Z1635,Z1635⟩,⟨Z2589,Z6799,Z2589,Z2589⟩,⟨Z3606,Z7416,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3876,(R (R Z7678 u40 40) u44 44),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),Z5301,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1855,(R Z6332 u40 40),Z1855,Z1855⟩,⟨(R u56 Z2826 56),(R Z6941 u40 40),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z268,(R (R Z4418 u63 63) u127 127),Z268,Z268⟩,⟨Z1109,(R (R Z5613 u106 106) u117 117),Z1109,Z1109⟩,⟨(R u71 Z2013 71),Z6572,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3117,Z7099,Z3117,Z3117⟩⟩,⟨⟨Z436,(R (R (R Z4920 u63 63) u84 84) u127 127),Z436,Z436⟩,⟨(R u91 Z1388 91),Z5906,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2401,Z6728,Z2401,Z2401⟩,⟨Z3425,(R Z7261 u44 44),Z3425,Z3425⟩⟩,⟨⟨Z663,(R Z5125 u84 84),Z663,Z663⟩,⟨(R u65 Z1695 65),Z6110,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2623,Z6823,Z2623,Z2623⟩,⟨Z3656,(R Z7464 u44 44),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4116,(R Z7751 u28 28),(R u1 Z38 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5353 u90 90) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1885,(R Z6384 u40 40),Z1885,Z1885⟩,⟨(R u57 Z2942 57),(R Z6972 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4510 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),(R Z5672 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2079 u120 120),Z6620,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3199 126),(R Z7153 u40 40),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4990 u63 63) u127 127),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1475,Z5980,Z1475,Z1475⟩,⟨Z2481,Z6751,Z2481,Z2481⟩,⟨Z3471,Z7293,Z3471,Z3471⟩⟩,⟨⟨Z701,(R (R Z5158 u84 84) u107 107),Z701,Z701⟩,⟨Z1741,Z6168,Z1741,Z1741⟩,⟨Z2655,(R Z6859 u44 44),Z2655,Z2655⟩,⟨Z3719,Z7494,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4172 u84 84),(R Z7782 u40 40),(R u65 Z71 65)⟩,⟨Z973,(R (R (R Z5396 u63 63) u90 90) u127 127),Z973,Z973⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z6434 u44 44),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2958 121),(R Z7017 u40 40),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4616 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 (R u24 Z1191 24) 56),(R (R Z5759 u106 106) u107 107),(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨Z2206,Z6666,Z2206,Z2206⟩,⟨Z3317,Z7179,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5050 u63 63) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u126 Z1546 126),Z6018,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2504,Z6778,Z2504,Z2504⟩,⟨Z3531,Z7370,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z736 71),(R Z5201 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1770,(R Z6216 u40 40),Z1770,Z1770⟩,⟨(R u56 Z2672 56),Z6883,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3778,(R Z7561 u44 44),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3858,(R Z7624 u40 40),(R u1 Z10 1)⟩,⟨Z800,Z5266,Z800,Z800⟩,⟨(R (R Z1839 u40 40) u44 44),Z6292,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R Z2716 u84 84),Z6911,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4263 u90 90),(R Z7849 u44 44),(R Z190 u84 84)⟩,⟨(R Z1072 u117 117),(R Z5562 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1975,(R Z6543 u28 28),Z1975,Z1975⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7061,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1312 u28 28),(R Z5833 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2339,Z6714,Z2339,Z2339⟩,⟨Z3376,(R Z7223 u44 44),Z3376,Z3376⟩⟩,⟨⟨Z631,(R (R Z5082 u84 84) u90 90),Z631,Z631⟩,⟨(R Z1654 u88 88),Z6074,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2599,(R Z6808 u28 28),Z2599,Z2599⟩,⟨Z3613,Z7427,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3881,(R (R Z7736 u28 28) u40 40),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),(R (R Z5306 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1859,Z6342,Z1859,Z1859⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6949 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z288,(R Z4434 u107 107),Z288,Z288⟩,⟨Z1121,(R Z5628 u117 117),Z1121,Z1121⟩,⟨(R u71 Z2021 71),(R Z6584 u40 40),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3121,Z7104,Z3121,Z3121⟩⟩,⟨⟨(R Z461 u12 12),(R Z4933 u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u91 Z1392 91),Z5954,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2426 u63 63),(R Z6738 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3441,Z7269,Z3441,Z3441⟩⟩,⟨⟨Z679,(R Z5132 u84 84),Z679,Z679⟩,⟨(R u65 Z1703 65),Z6120,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,(R Z6840 u28 28),Z2634,Z2634⟩,⟨Z3666,(R Z7469 u40 40),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4123 u84 84),(R Z7757 u28 28),(R u1 Z42 1)⟩,⟨(R Z915 u90 90),(R (R Z5364 u90 90) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1895,Z6400,Z1895,Z1895⟩,⟨(R u57 Z2946 57),Z6980,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4539 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R (R Z5692 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R Z6634 u40 40),Z2083,Z2083⟩,⟨(R u126 Z3203 126),(R Z7158 u40 40),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5001 u63 63) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1487,Z5994,Z1487,Z1487⟩,⟨Z2487,(R Z6759 u40 40),Z2487,Z2487⟩,⟨Z3498,Z7305,Z3498,Z3498⟩⟩,⟨⟨Z705,(R Z5172 u84 84),Z705,Z705⟩,⟨Z1754,Z6180,Z1754,Z1754⟩,⟨Z2659,Z6867,Z2659,Z2659⟩,⟨Z3738,(R Z7508 u44 44),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4184 u84 84),(R Z7803 u40 40),(R u7 (R u1 Z99 1) 7)⟩,⟨Z980,(R (R (R Z5402 u63 63) u90 90) u127 127),Z980,Z980⟩,⟨Z1954,Z6444,Z1954,Z1954⟩,⟨(R u121 Z2962 121),Z7024,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4644,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 (R u24 Z1197 24) 56),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨(R Z2210 u44 44),(R (R Z6676 u40 40) u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3321,Z7188,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z592 76),(R Z5061 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1574 u27 27),Z6029,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u57 Z2515 57),(R Z6783 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3547,(R Z7383 u40 40),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z745 71),Z5222,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1788,Z6226,Z1788,Z1788⟩,⟨(R u56 Z2678 56),Z6887,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3784,(R Z7590 u28 28),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3862,Z7630,(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R Z5279 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1846,(R Z6310 u28 28),Z1846,Z1846⟩,⟨Z2735,Z6920,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4299 u90 90) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R Z5577 u117 117),Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R (R Z6550 u28 28) u40 40),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7075,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4904 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1373 91),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2346,Z6718,Z2346,Z2346⟩,⟨Z3385,(R Z7250 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z647,(R Z5107 u84 84),Z647,Z647⟩,⟨(R Z1658 u88 88),(R Z6084 u40 40),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2608,Z6812,Z2608,Z2608⟩,⟨Z3635,(R (R Z7448 u28 28) u40 40),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3935 u106 106),(R (R Z7743 u28 28) u40 40),(R u65 Z30 65)⟩,⟨Z875,(R (R (R Z5339 u63 63) u90 90) u127 127),Z875,Z875⟩,⟨Z1863,Z6356,Z1863,Z1863⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6961 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z292,Z4462,Z292,Z292⟩,⟨(R Z1126 u88 88),Z5641,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2058,Z6594,Z2058,Z2058⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7130 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4968,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u91 (R u76 Z1430 76) 91),Z5962,(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6743 u40 40),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3447,(R Z7278 u40 40),Z3447,Z3447⟩⟩,⟨⟨Z684,(R (R Z5138 u84 84) u106 106),Z684,Z684⟩,⟨Z1714,Z6134,Z1714,Z1714⟩,⟨Z2644,(R (R Z6844 u28 28) u44 44),Z2644,Z2644⟩,⟨Z3675,(R (R Z7479 u40 40) u44 44),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4138 u84 84),(R (R Z7762 u28 28) u40 40),(R u65 Z63 65)⟩,⟨Z940,(R (R Z5380 u90 90) u106 106),Z940,Z940⟩,⟨Z1908,Z6416,Z1908,Z1908⟩,⟨(R u121 Z2950 121),(R (R Z6996 u28 28) u40 40),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4566 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z6644,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3207 126),(R Z7164 u40 40),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5011 u63 63) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1497,Z6002,Z1497,Z1497⟩,⟨Z2491,Z6764,Z2491,Z2491⟩,⟨Z3505,(R Z7327 u40 40),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1761,(R Z6196 u28 28),Z1761,Z1761⟩,⟨Z2663,Z6871,Z2663,Z2663⟩,⟨Z3756,(R (R Z7526 u28 28) u40 40),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4191 u90 90),(R Z7812 u44 44),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u24 Z989 24),(R (R Z5413 u90 90) u117 117),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1960,Z6464,Z1960,Z1960⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7030 u40 40),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4670 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u56 (R u24 Z1202 24) 56),(R (R Z5784 u106 106) u117 117),(R u56 (R u24 Z1202 24) 56),(R u56 (R u24 Z1202 24) 56)⟩,⟨(R u76 Z2287 76),(R Z6686 u40 40),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3326,Z7195,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z596 76),(R Z5066 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u91 Z1580 91),Z6040,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2542 121),Z6787,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3566,Z7398,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z751 71),(R Z5237 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1797,Z6244,Z1797,Z1797⟩,⟨(R u56 Z2683 56),Z6892,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3806,(R Z7594 u28 28),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R Z7663 u44 44),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),Z5290,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1850,Z6321,Z1850,Z1850⟩,⟨(R u126 Z2815 126),Z6929,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4392,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u24 Z1088 24),(R (R Z5597 u63 63) u127 127),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u7 Z1997 7),(R Z6560 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3105,(R Z7085 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4912 u84 84) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1379 91),(R (R Z5862 u63 63) u127 127),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u126 Z2384 126),Z6724,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3413,(R Z7254 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z652,(R Z5119 u84 84),Z652,Z652⟩,⟨(R u1 Z1672 1),Z6100,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z6817,Z2613,Z2613⟩,⟨Z3647,(R Z7456 u40 40),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4071,(R Z7747 u28 28),(R u65 Z34 65)⟩,⟨Z885,(R (R Z5348 u90 90) u117 117),Z885,Z885⟩,⟨Z1868,Z6370,Z1868,Z1868⟩,⟨(R u57 Z2938 57),(R Z6966 u40 40),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z296,(R Z4478 u107 107),Z296,Z296⟩,⟨(R u24 (R u7 Z1132 7) 24),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨Z2071,(R Z6610 u40 40),Z2071,Z2071⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R Z7147 u40 40),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z4978 u63 63) u127 127),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1461,Z5972,Z1461,Z1461⟩,⟨Z2454,Z6747,Z2454,Z2454⟩,⟨Z3456,(R Z7287 u44 44),Z3456,Z3456⟩⟩,⟨⟨Z691,(R (R Z5151 u84 84) u106 106),Z691,Z691⟩,⟨Z1726,(R Z6154 u44 44),Z1726,Z1726⟩,⟨Z2648,Z6850,Z2648,Z2648⟩,⟨Z3712,(R Z7483 u44 44),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4156 u84 84) u107 107),(R Z7766 u28 28),(R u65 Z67 65)⟩,⟨(R u91 Z958 91),(R (R Z5384 u90 90) u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1922 u117 117),Z6424,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2954 121),Z7002,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4590 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1177 u88 88),(R (R (R Z5724 u63 63) u107 107) u127 127),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6656 u40 40),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u126 Z3302 126),(R Z7168 u44 44),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5035 u63 63) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u126 Z1535 126),(R Z6010 u40 40),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2500,Z6771,Z2500,Z2500⟩,⟨Z3521,(R Z7354 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,Z6204,Z1765,Z1765⟩,⟨(R u56 Z2667 56),(R Z6877 u40 40),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3760,(R Z7541 u40 40),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z157,Z4230,(R Z7827 u44 44),Z157⟩,⟨Z1034,Z5513,Z1034,Z1034⟩,⟨Z1965,(R Z6478 u44 44),Z1965,Z1965⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7040,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R (R Z4690 u63 63) u127 127),(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,⟨(R u57 Z1245 57),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2306,(R Z6695 u44 44),Z2306,Z2306⟩,⟨Z3352,Z7200,Z3352,Z3352⟩⟩,⟨⟨Z609,(R Z5071 u84 84),Z609,Z609⟩,⟨(R Z1603 u127 127),Z6051,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2576,Z6791,Z2576,Z2576⟩,⟨Z3591,Z7404,Z3591,Z3591⟩⟩,⟨⟨(R Z779 u12 12),Z5245,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1815 u107 107),Z6264,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2690,(R Z6896 u40 40),Z2690,Z2690⟩,⟨Z3828,(R Z7607 u40 40),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,(R Z7614 u44 44),(R u1 Z5 1)⟩,⟨(R u76 Z796 76),(R (R Z5257 u63 63) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1822,(R Z6280 u44 44),Z1822,Z1822⟩,⟨(R Z2713 u120 120),Z6902,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R Z165 u12 12),Z4248,(R (R Z7843 u40 40) u44 44),(R Z165 u12 12)⟩,⟨Z1054,(R Z5549 u106 106),Z1054,Z1054⟩,⟨Z1972,(R Z6536 u28 28),Z1972,Z1972⟩,⟨(R u57 Z3032 57),Z7050,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4707 u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2320 u46 46),Z6710,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3372,(R Z7217 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z623,(R (R (R Z5078 u84 84) u90 90) u106 106),Z623,Z623⟩,⟨Z1638,Z6066,Z1638,Z1638⟩,⟨Z2590,Z6800,Z2590,Z2590⟩,⟨Z3609,(R Z7418 u40 40),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3877,(R Z7684 u44 44),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R (R Z5302 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1856,(R Z6334 u44 44),Z1856,Z1856⟩,⟨(R u56 Z2828 56),(R Z6942 u44 44),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z269,(R (R Z4419 u63 63) u127 127),Z269,Z269⟩,⟨Z1110,(R Z5615 u106 106),Z1110,Z1110⟩,⟨(R u71 Z2016 71),Z6576,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3118,Z7100,Z3118,Z3118⟩⟩,⟨⟨Z440,(R Z4921 u90 90),Z440,Z440⟩,⟨(R u91 Z1389 91),(R Z5915 u28 28),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2402,Z6731,Z2402,Z2402⟩,⟨Z3427,Z7263,Z3427,Z3427⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5126 u63 63) u84 84) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),Z6112,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2626,(R Z6824 u40 40),Z2626,Z2626⟩,⟨Z3661,Z7465,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4118 u63 63) u127 127),(R Z7752 u28 28),(R u1 Z39 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5357 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1888,(R Z6386 u44 44),Z1888,Z1888⟩,⟨(R u57 Z2943 57),Z6976,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4511 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2080 u120 120),Z6622,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3200 126),(R Z7154 u44 44),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4993 u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1476,Z5984,Z1476,Z1476⟩,⟨Z2482,(R Z6754 u28 28),Z2482,Z2482⟩,⟨Z3472,(R Z7297 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z702,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z702,Z702⟩,⟨Z1744,Z6172,Z1744,Z1744⟩,⟨Z2656,Z6860,Z2656,Z2656⟩,⟨Z3733,(R Z7496 u40 40),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4175 u84 84) u117 117),(R (R Z7787 u40 40) u44 44),Z87⟩,⟨Z974,(R Z5397 u90 90),Z974,Z974⟩,⟨Z1951,(R Z6436 u44 44),Z1951,Z1951⟩,⟨(R u121 Z2959 121),(R Z7018 u44 44),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u24 Z1193 24),(R (R (R (R Z5760 u63 63) u106 106) u107 107) u127 127),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2207,Z6668,Z2207,Z2207⟩,⟨Z3318,Z7180,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1547 u90 90),Z6020,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2505,Z6779,Z2505,Z2505⟩,⟨Z3534,(R Z7372 u40 40),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5204 u90 90) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1771,(R Z6218 u44 44),Z1771,Z1771⟩,⟨(R u56 Z2673 56),Z6884,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3780,(R Z7568 u28 28),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3859,(R Z7625 u40 40),(R u1 Z11 1)⟩,⟨(R u76 Z803 76),(R (R Z5268 u106 106) u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6296,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6912 u40 40),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z194,(R Z4266 u90 90),(R Z7850 u44 44),Z194⟩,⟨(R Z1073 u117 117),(R (R Z5565 u63 63) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1976,(R Z6544 u28 28),Z1976,Z1976⟩,⟨Z3071,(R Z7063 u40 40),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4730 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5834 u63 63) u117 117) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2342,Z6715,Z2342,Z2342⟩,⟨Z3380,Z7224,Z3380,Z3380⟩⟩,⟨⟨Z632,(R (R Z5083 u84 84) u90 90),Z632,Z632⟩,⟨Z1655,Z6076,Z1655,Z1655⟩,⟨Z2602,Z6809,Z2602,Z2602⟩,⟨Z3619,Z7432,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3903 u84 84),(R (R Z7737 u28 28) u44 44),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),(R Z5308 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1860,Z6348,Z1860,Z1860⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6954 u40 40),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z289,(R Z4435 u107 107),Z289,Z289⟩,⟨(R Z1123 u88 88),(R (R Z5631 u63 63) u127 127),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u71 Z2022 71),(R Z6586 u44 44),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3123,Z7105,Z3123,Z3123⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4936 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u91 Z1393 91),Z5956,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2427 u63 63),Z6740,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3443,(R Z7273 u40 40),Z3443,Z3443⟩⟩,⟨⟨Z680,(R Z5133 u84 84),Z680,Z680⟩,⟨(R u65 Z1704 65),Z6124,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2640,(R Z6841 u28 28),Z2640,Z2640⟩,⟨Z3668,(R Z7470 u44 44),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4124 u84 84),(R (R (R Z7759 u28 28) u40 40) u44 44),(R u1 Z44 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5367 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1897,Z6404,Z1897,Z1897⟩,⟨(R u57 Z2947 57),(R Z6993 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4548,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),Z5696,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),(R Z6636 u40 40),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3204 126),Z7160,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z577 76),(R Z5003 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1490,Z5996,Z1490,Z1490⟩,⟨Z2488,(R Z6760 u44 44),Z2488,Z2488⟩,⟨Z3500,Z7313,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1757,Z6182,Z1757,Z1757⟩,⟨Z2660,Z6868,Z2660,Z2660⟩,⟨Z3739,Z7510,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z7804 u44 44),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u24 Z982 24),(R Z5406 u90 90),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1955,Z6448,Z1955,Z1955⟩,⟨(R u121 Z2963 121),(R (R Z7027 u40 40) u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4646 u63 63) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u24 Z1199 24),(R Z5777 u106 106),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R Z2212 u44 44),(R Z6680 u40 40),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3322,Z7189,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5063 u84 84) u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1577 u63 63),Z6030,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u57 Z2518 57),Z6784,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,(R (R Z7388 u40 40) u44 44),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z746 71),Z5223,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1790,Z6232,Z1790,Z1790⟩,⟨(R u56 Z2679 56),Z6888,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3795,(R Z7591 u28 28),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3863,(R Z7645 u28 28),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1847,(R Z6312 u28 28),Z1847,Z1847⟩,⟨(R Z2740 u54 54),(R Z6922 u28 28),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4310 u63 63) u90 90) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u24 Z1077 24),(R (R Z5580 u63 63) u127 127),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u7 Z1993 7),(R (R Z6551 u28 28) u40 40),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7077 u40 40),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4905 u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1375 91),(R (R Z5852 u63 63) u127 127),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2347,Z6719,Z2347,Z2347⟩,⟨Z3386,(R Z7251 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z649,(R (R Z5111 u84 84) u117 117),Z649,Z649⟩,⟨Z1659,(R Z6086 u44 44),Z1659,Z1659⟩,⟨Z2610,(R Z6813 u40 40),Z2610,Z2610⟩,⟨Z3642,(R (R Z7449 u28 28) u44 44),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3939 u107 107),(R (R Z7744 u28 28) u44 44),(R u65 Z31 65)⟩,⟨Z877,(R Z5340 u90 90),Z877,Z877⟩,⟨Z1864,(R Z6362 u28 28),Z1864,Z1864⟩,⟨(R (R Z2877 u117 117) u127 127),Z6963,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z293,(R (R Z4466 u63 63) u127 127),Z293,Z293⟩,⟨Z1127,Z5645,Z1127,Z1127⟩,⟨Z2061,Z6596,Z2061,Z2061⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7132 u28 28) u40 40),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z493,Z4971,Z493,Z493⟩,⟨(R u76 Z1439 76),Z5964,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2451 u127 127),(R Z6744 u44 44),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3449,(R (R Z7283 u40 40) u44 44),Z3449,Z3449⟩⟩,⟨⟨Z686,(R Z5142 u84 84),Z686,Z686⟩,⟨Z1718,Z6136,Z1718,Z1718⟩,⟨Z2645,(R Z6845 u28 28),Z2645,Z2645⟩,⟨Z3707,(R Z7480 u40 40),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4147 u84 84),(R (R Z7763 u28 28) u44 44),(R u65 Z64 65)⟩,⟨(R Z941 u27 27),(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1919,Z6418,Z1919,Z1919⟩,⟨(R u121 Z2951 121),(R Z6998 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4584 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),(R (R Z5707 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z6646,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3208 126),(R Z7165 u40 40),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z581 76),(R Z5015 u106 106),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1498,Z6004,Z1498,Z1498⟩,⟨Z2495,Z6765,Z2495,Z2495⟩,⟨Z3512,(R Z7328 u44 44),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z716 7),(R Z5185 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1762 u106 106),Z6198,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2664,(R (R Z6874 u40 40) u44 44),Z2664,Z2664⟩,⟨Z3757,(R (R Z7527 u28 28) u44 44),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4198,(R Z7819 u44 44),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z994 u28 28),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1961,Z6468,Z1961,Z1961⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7031 u44 44),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R (R Z4671 u63 63) u127 127),(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,⟨(R u24 Z1203 24),(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u76 Z2288 76),(R Z6688 u40 40),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3333,(R Z7197 u40 40),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z597 76),(R Z5067 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u91 Z1585 91),Z6044,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2547 121),(R Z6788 u40 40),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,Z7399,Z3568,Z3568⟩⟩,⟨⟨Z758,Z5239,Z758,Z758⟩,⟨Z1803,Z6248,Z1803,Z1803⟩,⟨(R u56 Z2684 56),Z6893,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3823,(R Z7595 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R Z7668 u40 40),(R u65 Z19 65)⟩,⟨(R u65 Z840 65),(R (R Z5291 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1851,Z6323,Z1851,Z1851⟩,⟨(R u126 Z2816 126),Z6933,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4400,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5598 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R Z6562 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3114,(R Z7090 u40 40),Z3114,Z3114⟩⟩,⟨⟨(R u65 Z428 65),(R Z4914 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1381 91),(R (R Z5868 u63 63) u127 127),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u126 Z2388 126),Z6725,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3415,(R Z7255 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z653,(R Z5121 u84 84),Z653,Z653⟩,⟨(R u65 Z1689 65),Z6102,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2616,(R Z6819 u28 28),Z2616,Z2616⟩,⟨Z3649,Z7459,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z35,Z4078,(R Z7748 u28 28),Z35⟩,⟨Z887,(R Z5350 u90 90),Z887,Z887⟩,⟨Z1869,Z6374,Z1869,Z1869⟩,⟨(R u57 Z2939 57),(R Z6967 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z297,Z4490,Z297,Z297⟩,⟨(R u24 (R u7 Z1135 7) 24),(R (R Z5652 u63 63) u127 127),(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨Z2074,(R Z6612 u40 40),Z2074,Z2074⟩,⟨(R u126 Z3195 126),(R Z7148 u44 44),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z519 u27 27),Z4979,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1469 u30 30),Z5974,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z6748,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3458,(R Z7288 u44 44),Z3458,Z3458⟩⟩,⟨⟨Z695,(R (R (R Z5153 u84 84) u106 106) u117 117),Z695,Z695⟩,⟨Z1729,Z6162,Z1729,Z1729⟩,⟨Z2649,(R Z6851 u40 40),Z2649,Z2649⟩,⟨Z3713,(R Z7484 u44 44),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4158 u84 84),(R Z7768 u28 28),(R u65 Z68 65)⟩,⟨(R u91 Z961 91),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1923 u117 117),Z6428,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2955 121),Z7009,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4594 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u24 Z1183 24),(R (R Z5737 u63 63) u127 127),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6658 u44 44),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 Z3303 126),Z7170,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5041 u63 63) u127 127),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u126 Z1536 126),(R Z6012 u40 40),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2501,Z6773,Z2501,Z2501⟩,⟨Z3522,(R Z7355 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z723 7),(R Z5195 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1766,Z6208,Z1766,Z1766⟩,⟨Z2668,(R Z6878 u44 44),Z2668,Z2668⟩,⟨Z3762,(R Z7548 u44 44),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z160,Z4232,(R Z7828 u44 44),Z160⟩,⟨Z1044,(R Z5517 u117 117),Z1044,Z1044⟩,⟨Z1966,Z6484,Z1966,Z1966⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7045,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4691 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2310,(R Z6698 u44 44),Z2310,Z2310⟩,⟨Z3353,(R Z7205 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z615,(R (R (R Z5072 u63 63) u84 84) u127 127),Z615,Z615⟩,⟨Z1606,Z6052,Z1606,Z1606⟩,⟨(R Z2581 u54 54),Z6793,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3593,(R Z7406 u40 40),Z3593,Z3593⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5246 u63 63) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1816 u107 107),Z6266,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2694,(R Z6897 u44 44),Z2694,Z2694⟩,⟨Z3829,(R Z7608 u44 44),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3840,(R Z7618 u40 40),(R u1 Z6 1)⟩,⟨(R u76 Z797 76),Z5262,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1828,Z6284,Z1828,Z1828⟩,⟨(R (R Z2714 u84 84) u120 120),Z6904,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R Z166 u12 12),(R (R Z4250 u63 63) u127 127),(R (R Z7844 u40 40) u44 44),(R Z166 u12 12)⟩,⟨Z1060,(R (R (R Z5550 u63 63) u106 106) u127 127),Z1060,Z1060⟩,⟨Z1973,(R Z6538 u28 28),Z1973,Z1973⟩,⟨(R u121 Z3046 121),Z7051,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4708 u63 63) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5827 u63 63) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2330,Z6712,Z2330,Z2330⟩,⟨Z3373,Z7219,Z3373,Z3373⟩⟩,⟨⟨Z625,(R (R (R Z5079 u84 84) u90 90) u107 107),Z625,Z625⟩,⟨Z1642,Z6068,Z1642,Z1642⟩,⟨Z2596,(R Z6802 u44 44),Z2596,Z2596⟩,⟨Z3610,(R Z7419 u44 44),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3878,(R Z7733 u28 28),(R u65 Z24 65)⟩,⟨(R u65 Z851 65),(R Z5303 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1857,(R Z6336 u44 44),Z1857,Z1857⟩,⟨(R u56 Z2832 56),Z6943,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z270,(R (R Z4420 u63 63) u127 127),Z270,Z270⟩,⟨Z1112,(R (R (R Z5616 u63 63) u106 106) u127 127),Z1112,Z1112⟩,⟨(R u71 Z2018 71),Z6580,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3119,(R Z7102 u40 40),Z3119,Z3119⟩⟩,⟨⟨Z446,Z4924,Z446,Z446⟩,⟨(R u91 Z1390 91),(R Z5939 u44 44),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2423,Z6733,Z2423,Z2423⟩,⟨Z3428,(R Z7267 u40 40),Z3428,Z3428⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5127 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),Z6116,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2631,Z6826,Z2631,Z2631⟩,⟨Z3663,Z7466,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4119 u63 63) u127 127),(R Z7753 u28 28),(R u1 Z40 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5362 u63 63) u90 90) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1893,Z6392,Z1893,Z1893⟩,⟨(R u57 Z2944 57),(R Z6978 u44 44),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4514 u106 106),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1145 7),(R (R Z5686 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2081 u120 120),Z6628,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3201 126),Z7155,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z574 76),Z4994,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1481,(R Z5990 u28 28),Z1481,Z1481⟩,⟨Z2485,Z6756,Z2485,Z2485⟩,⟨Z3473,Z7298,Z3473,Z3473⟩⟩,⟨⟨Z703,(R (R Z5168 u84 84) u117 117),Z703,Z703⟩,⟨Z1750,Z6174,Z1750,Z1750⟩,⟨Z2657,(R Z6864 u40 40),Z2657,Z2657⟩,⟨Z3735,(R Z7497 u44 44),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4176 u84 84) u117 117),(R Z7793 u44 44),Z88⟩,⟨(R u24 Z976 24),(R (R Z5399 u90 90) u117 117),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1952,Z6440,Z1952,Z1952⟩,⟨(R u121 Z2960 121),Z7020,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 (R u24 Z1195 24) 56),(R (R (R Z5767 u63 63) u106 106) u127 127),(R u56 (R u24 Z1195 24) 56),(R u56 (R u24 Z1195 24) 56)⟩,⟨Z2208,Z6672,Z2208,Z2208⟩,⟨Z3319,Z7181,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5056 u63 63) u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1553,Z6022,Z1553,Z1553⟩,⟨Z2506,Z6780,Z2506,Z2506⟩,⟨Z3545,Z7377,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z740 71),(R Z5206 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1773,(R Z6220 u44 44),Z1773,Z1773⟩,⟨Z2676,Z6885,Z2676,Z2676⟩,⟨Z3782,(R Z7588 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3860,(R Z7627 u44 44),(R u1 Z12 1)⟩,⟨Z808,(R Z5275 u106 106),Z808,Z808⟩,⟨(R (R Z1844 u40 40) u44 44),Z6300,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6913 u44 44),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4271 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1074 u117 117),(R (R Z5571 u63 63) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1977,(R Z6548 u28 28),Z1977,Z1977⟩,⟨(R (R Z3092 u44 44) u64 64),Z7065,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4731 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1369 91),(R (R Z5837 u63 63) u127 127),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2344,Z6716,Z2344,Z2344⟩,⟨Z3382,(R Z7233 u40 40),Z3382,Z3382⟩⟩,⟨⟨Z635,(R (R Z5086 u84 84) u90 90),Z635,Z635⟩,⟨(R Z1656 u88 88),Z6080,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2605,Z6810,Z2605,Z2605⟩,⟨Z3620,(R Z7445 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3923,(R Z7741 u28 28),(R u65 Z28 65)⟩,⟨Z859,(R (R (R Z5309 u63 63) u117 117) u127 127),Z859,Z859⟩,⟨Z1861,Z6350,Z1861,Z1861⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6955 u44 44),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z290,Z4452,Z290,Z290⟩,⟨(R Z1124 u88 88),(R (R Z5637 u63 63) u127 127),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u71 Z2023 71),(R Z6588 u44 44),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3124,(R Z7113 u40 40),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z467 76),(R Z4946 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u91 (R u76 Z1426 76) 91),Z5958,(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6741,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3445,(R Z7274 u44 44),Z3445,Z3445⟩⟩,⟨⟨Z681,(R Z5136 u84 84),Z681,Z681⟩,⟨Z1706,(R Z6130 u28 28),Z1706,Z1706⟩,⟨Z2642,(R Z6842 u28 28),Z2642,Z2642⟩,⟨Z3670,Z7472,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4127 u84 84) u90 90),(R (R Z7760 u28 28) u40 40),(R u1 Z45 1)⟩,⟨Z917,(R (R (R Z5372 u63 63) u90 90) u127 127),Z917,Z917⟩,⟨Z1899,(R Z6410 u28 28),Z1899,Z1899⟩,⟨(R u57 Z2948 57),(R Z6994 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4551 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R (R Z5697 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),(R Z6638 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3205 126),Z7161,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z578 76),(R Z5008 u117 117),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1495,Z5998,Z1495,Z1495⟩,⟨Z2489,Z6761,Z2489,Z2489⟩,⟨Z3501,(R Z7322 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z710 7),(R Z5178 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1759 u106 106),Z6184,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2661,(R Z6869 u40 40),Z2661,Z2661⟩,⟨Z3741,(R Z7523 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4188 u63 63) u84 84) u127 127),(R (R Z7808 u40 40) u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u24 Z983 24),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1956,(R Z6456 u28 28),Z1956,Z1956⟩,⟨(R u121 Z2964 121),(R Z7028 u40 40),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z334,(R (R Z4647 u63 63) u127 127),Z334,Z334⟩,⟨(R u56 (R u24 Z1200 24) 56),(R (R (R Z5778 u63 63) u106 106) u127 127),(R u56 (R u24 Z1200 24) 56),(R u56 (R u24 Z1200 24) 56)⟩,⟨Z2285,(R Z6682 u40 40),Z2285,Z2285⟩,⟨Z3323,Z7193,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5064 u84 84) u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1578 u27 27) u63 63),Z6031,(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R u121 Z2535 121),Z6785,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,(R Z7390 u40 40),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z748 71),Z5227,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1791,Z6236,Z1791,Z1791⟩,⟨Z2680,Z6889,Z2680,Z2680⟩,⟨Z3801,(R (R Z7592 u28 28) u40 40),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3864,(R Z7650 u28 28),(R u1 Z16 1)⟩,⟨(R u1 Z819 1),Z5287,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1848,Z6316,Z1848,Z1848⟩,⟨(R Z2741 u54 54),Z6925,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u24 Z1079 24),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u7 Z1995 7),(R (R Z6552 u28 28) u40 40),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3102,Z7079,Z3102,Z3102⟩⟩,⟨⟨(R u65 Z422 65),(R Z4907 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1376 91),Z5855,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u126 Z2377 126),(R Z6721 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3388,(R (R Z7252 u28 28) u40 40),Z3388,Z3388⟩⟩,⟨⟨Z650,(R (R (R Z5114 u63 63) u84 84) u127 127),Z650,Z650⟩,⟨(R u1 Z1663 1),Z6092,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,(R Z6814 u44 44),Z2611,Z2611⟩,⟨Z3644,(R Z7450 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4056,(R Z7745 u28 28),(R u65 Z32 65)⟩,⟨Z879,(R (R Z5342 u90 90) u106 106),Z879,Z879⟩,⟨Z1866,(R Z6363 u28 28),Z1866,Z1866⟩,⟨(R u56 (R u24 Z2885 24) 56),Z6964,(R u56 (R u24 Z2885 24) 56),(R u56 (R u24 Z2885 24) 56)⟩⟩,⟨⟨Z294,(R (R Z4467 u63 63) u127 127),Z294,Z294⟩,⟨(R Z1128 u88 88),(R (R Z5646 u63 63) u127 127),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2067,Z6600,Z2067,Z2067⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7138,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4975 u117 117),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1447,Z5968,Z1447,Z1447⟩,⟨(R (R Z2452 u107 107) u127 127),Z6745,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3452,(R Z7284 u40 40),Z3452,Z3452⟩⟩,⟨⟨Z687,(R Z5146 u84 84),Z687,Z687⟩,⟨Z1723,Z6138,Z1723,Z1723⟩,⟨Z2646,(R Z6846 u28 28),Z2646,Z2646⟩,⟨Z3708,(R Z7481 u40 40),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4150 u84 84) u106 106),(R (R Z7764 u28 28) u44 44),(R u65 Z65 65)⟩,⟨(R Z942 u27 27),(R (R Z5382 u90 90) u107 107),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1920 u117 117),Z6420,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2952 121),(R Z6999 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4586 u63 63) u106 106) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),(R Z5715 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6652,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3209 126),(R Z7166 u40 40),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5020 u63 63) u106 106) u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1499,Z6006,Z1499,Z1499⟩,⟨Z2497,Z6767,Z2497,Z2497⟩,⟨Z3517,Z7336,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1763 u106 106),Z6200,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2665,(R Z6875 u40 40),Z2665,Z2665⟩,⟨Z3758,(R Z7529 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4214 u106 106),(R (R Z7823 u40 40) u44 44),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1023,Z1023⟩,⟨Z1962,Z6472,Z1962,Z1962⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7038,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4680 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5788 u63 63) u106 106) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6690 u44 44),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3335,(R Z7198 u44 44),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z598 76),(R Z5068 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u91 Z1590 91),Z6048,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2548 121),(R Z6789 u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3570,(R Z7401 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z773,Z5241,Z773,Z773⟩,⟨(R Z1813 u107 107),(R Z6256 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u56 Z2685 56),Z6894,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3826,(R Z7596 u28 28),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R Z7669 u44 44),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),Z5292,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1853,Z6324,Z1853,Z1853⟩,⟨(R u126 Z2818 126),(R Z6936 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z247,(R Z4408 u117 117),Z247,Z247⟩,⟨Z1107,Z5602,Z1107,Z1107⟩,⟨(R u71 Z2010 71),(R Z6564 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3115,Z7092,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z430 65),(R Z4915 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1384 91),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u126 Z2390 126),(R Z6726 u40 40),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3422,(R Z7256 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z654,(R Z5122 u84 84),Z654,Z654⟩,⟨(R u65 Z1692 65),Z6104,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2619,Z6820,Z2619,Z2619⟩,⟨Z3651,Z7461,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4082 u106 106),(R (R Z7749 u28 28) u40 40),(R u1 Z36 1)⟩,⟨Z897,(R (R (R Z5351 u63 63) u90 90) u127 127),Z897,Z897⟩,⟨Z1871,Z6380,Z1871,Z1871⟩,⟨(R u57 Z2940 57),Z6968,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z298,(R Z4498 u117 117),Z298,Z298⟩,⟨(R u24 (R u7 Z1137 7) 24),(R Z5666 u106 106),(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨(R Z2077 u120 120),(R Z6614 u44 44),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3197 126),Z7149,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z4983,(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R Z1470 u30 30),Z5976,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6749,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3469,(R Z7289 u44 44),Z3469,Z3469⟩⟩,⟨⟨Z699,(R (R Z5155 u84 84) u106 106),Z699,Z699⟩,⟨Z1734,Z6164,Z1734,Z1734⟩,⟨Z2651,Z6857,Z2651,Z2651⟩,⟨Z3715,(R Z7485 u44 44),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4162 u84 84),(R Z7777 u40 40),(R u65 Z69 65)⟩,⟨(R Z966 u84 84),(R (R Z5393 u90 90) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1924,(R Z6430 u40 40),Z1924,Z1924⟩,⟨(R u121 Z2956 121),(R Z7011 u40 40),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4600 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u24 Z1184 24),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2200,(R Z6660 u44 44),Z2200,Z2200⟩,⟨(R u126 Z3306 126),Z7173,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z586 76),Z5045,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u126 Z1541 126),(R Z6014 u44 44),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2502,(R Z6774 u40 40),Z2502,Z2502⟩,⟨Z3524,(R (R Z7357 u28 28) u40 40),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5198 u90 90) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1767,Z6212,Z1767,Z1767⟩,⟨Z2670,(R Z6879 u44 44),Z2670,Z2670⟩,⟨Z3763,(R (R Z7557 u40 40) u44 44),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4236,(R Z7829 u44 44),(R Z162 u12 12)⟩,⟨Z1046,(R (R Z5520 u63 63) u127 127),Z1046,Z1046⟩,⟨Z1968,Z6486,Z1968,Z1968⟩,⟨Z3018,Z7046,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4692 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5807 u107 107) u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2313,(R Z6700 u44 44),Z2313,Z2313⟩,⟨Z3355,(R Z7210 u40 40),Z3355,Z3355⟩⟩,⟨⟨Z618,(R (R Z5075 u84 84) u90 90),Z618,Z618⟩,⟨(R u24 Z1614 24),Z6056,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R Z2582 u54 54),Z6794,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3595,(R Z7413 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R Z783 u12 12),(R Z5248 u106 106),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1817 u107 107),Z6268,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2695,Z6898,Z2695,Z2695⟩,⟨Z3830,Z7609,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R (R Z7623 u40 40) u44 44),(R u1 Z7 1)⟩,⟨Z798,Z5263,Z798,Z798⟩,⟨Z1834,Z6288,Z1834,Z1834⟩,⟨(R (R Z2715 u84 84) u120 120),Z6909,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z4251 u63 63) u127 127),(R (R Z7845 u40 40) u44 44),(R u76 Z185 76)⟩,⟨Z1070,Z5559,Z1070,Z1070⟩,⟨Z1974,(R Z6542 u28 28),Z1974,Z1974⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7058 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z387,(R Z4716 u117 117),Z387,Z387⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5831 u63 63) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2336,Z6713,Z2336,Z2336⟩,⟨Z3375,(R Z7222 u40 40),Z3375,Z3375⟩⟩,⟨⟨Z628,(R (R Z5081 u84 84) u90 90),Z628,Z628⟩,⟨(R Z1653 u88 88),Z6072,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2598,Z6806,Z2598,Z2598⟩,⟨Z3611,Z7421,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3879,(R Z7734 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),Z5305,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1858,Z6340,Z1858,Z1858⟩,⟨Z2838,Z6946,Z2838,Z2838⟩⟩,⟨⟨Z271,(R Z4431 u106 106),Z271,Z271⟩,⟨Z1119,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1119,Z1119⟩,⟨(R u71 Z2019 71),(R Z6582 u40 40),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3120,(R Z7103 u44 44),Z3120,Z3120⟩⟩,⟨⟨Z459,Z4931,Z459,Z459⟩,⟨(R u91 Z1391 91),Z5942,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2425 u63 63),Z6735,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3430,(R Z7268 u44 44),Z3430,Z3430⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5128 u84 84) u106 106),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),Z6118,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,(R Z6839 u28 28),Z2632,Z2632⟩,⟨Z3665,Z7468,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4122 u84 84),(R (R Z7754 u28 28) u40 40),(R u1 Z41 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5363 u90 90) u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1894,Z6394,Z1894,Z1894⟩,⟨(R u57 Z2945 57),Z6979,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4530,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),(R Z5689 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2082 u120 120),Z6632,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3202 126),Z7156,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z575 76),Z4995,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1484,(R Z5992 u28 28),Z1484,Z1484⟩,⟨Z2486,Z6758,Z2486,Z2486⟩,⟨Z3489,Z7300,Z3489,Z3489⟩⟩,⟨⟨Z704,(R (R (R Z5171 u63 63) u84 84) u127 127),Z704,Z704⟩,⟨Z1751,Z6176,Z1751,Z1751⟩,⟨Z2658,(R Z6865 u44 44),Z2658,Z2658⟩,⟨Z3737,(R Z7502 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4182 u84 84),(R Z7799 u44 44),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u24 Z977 24),(R Z5401 u90 90),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1953,Z6442,Z1953,Z1953⟩,⟨(R u121 Z2961 121),(R Z7023 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4636 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u24 Z1196 24),(R Z5772 u106 106),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2209,(R (R Z6674 u40 40) u44 44),Z2209,Z2209⟩,⟨Z3320,(R Z7184 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z591 76),(R Z5060 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1555,Z6028,Z1555,Z1555⟩,⟨(R u57 Z2512 57),Z6781,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3546,(R Z7379 u44 44),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1787,Z6224,Z1787,Z1787⟩,⟨(R u56 Z2677 56),Z6886,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3783,(R Z7589 u28 28),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3861,(R Z7628 u44 44),(R u1 Z13 1)⟩,⟨Z811,(R (R (R Z5276 u63 63) u106 106) u127 127),Z811,Z811⟩,⟨Z1845,Z6304,Z1845,Z1845⟩,⟨Z2731,Z6914,Z2731,Z2731⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4291 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1075 u117 117),(R (R Z5576 u63 63) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1990 7),(R (R Z6549 u28 28) u40 40),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7072 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4732 u63 63) u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u91 Z1372 91),(R (R Z5846 u63 63) u127 127),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2345,Z6717,Z2345,Z2345⟩,⟨Z3384,(R Z7249 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z646,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z646,Z646⟩,⟨(R Z1657 u88 88),(R Z6082 u40 40),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2607,Z6811,Z2607,Z2607⟩,⟨Z3632,(R Z7446 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3931,(R Z7742 u28 28),(R u65 Z29 65)⟩,⟨Z864,(R (R Z5312 u63 63) u127 127),Z864,Z864⟩,⟨Z1862,Z6352,Z1862,Z1862⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6957,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z291,(R Z4455 u117 117),Z291,Z291⟩,⟨(R Z1125 u88 88),(R Z5639 u117 117),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2057,Z6592,Z2057,Z2057⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7129 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4948 u90 90) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u91 Z1427 91),Z5960,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2449 u107 107),Z6742,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3446,Z7275,Z3446,Z3446⟩⟩,⟨⟨Z683,(R (R (R Z5137 u63 63) u84 84) u127 127),Z683,Z683⟩,⟨Z1712,(R Z6132 u28 28),Z1712,Z1712⟩,⟨Z2643,(R (R Z6843 u28 28) u40 40),Z2643,Z2643⟩,⟨Z3671,(R Z7474 u40 40),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4136 u84 84),(R (R Z7761 u28 28) u40 40),(R u65 Z62 65)⟩,⟨(R Z938 u27 27),(R (R Z5376 u90 90) u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1902,(R Z6412 u28 28),Z1902,Z1902⟩,⟨(R u121 Z2949 121),(R Z6995 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4554 u106 106) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),(R (R Z5701 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),(R Z6640 u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3206 126),(R (R Z7163 u40 40) u44 44),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z579 76),Z5010,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1496,Z6000,Z1496,Z1496⟩,⟨Z2490,Z6762,Z2490,Z2490⟩,⟨Z3503,Z7325,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z713 7),(R Z5181 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1760 u106 106),Z6188,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2662,(R Z6870 u44 44),Z2662,Z2662⟩,⟨Z3754,(R Z7524 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4190 u90 90),(R Z7809 u40 40),(R u71 (R u65 Z115 65) 71)⟩,⟨Z986,(R (R (R Z5411 u63 63) u90 90) u127 127),Z986,Z986⟩,⟨Z1957,Z6460,Z1957,Z1957⟩,⟨Z2965,(R Z7029 u40 40),Z2965,Z2965⟩⟩,⟨⟨(R u7 Z335 7),Z4668,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u56 (R u24 Z1201 24) 56),(R (R (R Z5782 u63 63) u106 106) u127 127),(R u56 (R u24 Z1201 24) 56),(R u56 (R u24 Z1201 24) 56)⟩,⟨(R u76 Z2286 76),(R Z6684 u40 40),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3324,Z7194,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z595 76),(R Z5065 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1579 u27 27) u63 63),Z6032,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R u121 Z2541 121),Z6786,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3564,(R Z7391 u40 40),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z749 71),Z5235,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1794,Z6240,Z1794,Z1794⟩,⟨Z2681,(R Z6891 u28 28),Z2681,Z2681⟩,⟨Z3805,(R (R Z7593 u28 28) u44 44),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R Z7651 u28 28),(R u1 Z17 1)⟩,⟨(R u1 Z821 1),(R Z5288 u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1849,Z6320,Z1849,Z1849⟩,⟨(R Z2744 u54 54),Z6926,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4312 u63 63) u90 90) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R (R Z5586 u63 63) u127 127),Z1082,Z1082⟩,⟨(R u7 Z1996 7),(R (R Z6554 u28 28) u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3103,Z7082,Z3103,Z3103⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4911 u84 84) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1378 91),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u126 Z2382 126),Z6723,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3390,(R (R Z7253 u28 28) u44 44),Z3390,Z3390⟩⟩,⟨⟨Z651,(R (R Z5117 u84 84) u106 106),Z651,Z651⟩,⟨(R u1 Z1666 1),Z6094,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2612,Z6816,Z2612,Z2612⟩,⟨Z3645,Z7454,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4059 u90 90),(R Z7746 u28 28),(R u65 Z33 65)⟩,⟨Z882,(R Z5346 u90 90),Z882,Z882⟩,⟨Z1867,(R Z6364 u28 28),Z1867,Z1867⟩,⟨(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),Z6965,(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨Z295,Z4470,Z295,Z295⟩,⟨Z1129,(R Z5648 u117 117),Z1129,Z1129⟩,⟨Z2069,Z6602,Z2069,Z2069⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7145,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4977,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1459,Z5970,Z1459,Z1459⟩,⟨(R (R Z2453 u107 107) u127 127),Z6746,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3454,(R Z7285 u40 40),Z3454,Z3454⟩⟩,⟨⟨Z689,(R (R (R Z5147 u63 63) u84 84) u127 127),Z689,Z689⟩,⟨Z1724,(R Z6152 u40 40),Z1724,Z1724⟩,⟨Z2647,(R Z6847 u28 28),Z2647,Z2647⟩,⟨Z3710,(R Z7482 u40 40),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4154 u84 84) u107 107),(R (R Z7765 u28 28) u44 44),(R u65 Z66 65)⟩,⟨(R Z943 u27 27),(R (R Z5383 u90 90) u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1921 u117 117),Z6422,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2953 121),(R Z7000 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4587 u63 63) u106 106) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5716 u63 63) u106 106) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6654 u40 40),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 Z3210 126),(R Z7167 u44 44),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u76 Z583 76),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u126 Z1530 126),Z6008,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2498,(R Z6769 u28 28),Z2498,Z2498⟩,⟨Z3519,(R Z7338 u40 40),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1764 u106 106),Z6202,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2666,(R Z6876 u40 40),Z2666,Z2666⟩,⟨Z3759,(R Z7530 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z141,(R Z4218 u107 107),(R Z7824 u40 40),Z141⟩,⟨Z1032,Z5509,Z1032,Z1032⟩,⟨Z1963,(R Z6476 u40 40),Z1963,Z1963⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7039,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),Z4688,(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,⟨(R u57 Z1244 57),(R (R Z5792 u107 107) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2295,(R Z6694 u44 44),Z2295,Z2295⟩,⟨Z3351,Z7199,Z3351,Z3351⟩⟩,⟨⟨Z599,(R (R Z5069 u84 84) u117 117),Z599,Z599⟩,⟨(R u91 Z1591 91),Z6049,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2560,Z6790,Z2560,Z2560⟩,⟨Z3589,Z7402,Z3589,Z3589⟩⟩,⟨⟨Z774,Z5242,Z774,Z774⟩,⟨Z1814,Z6260,Z1814,Z1814⟩,⟨Z2686,Z6895,Z2686,Z2686⟩,⟨Z3827,(R Z7601 u44 44),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R Z7673 u40 40),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R (R Z5297 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1854,Z6328,Z1854,Z1854⟩,⟨Z2825,Z6939,Z2825,Z2825⟩⟩,⟨⟨Z267,Z4416,Z267,Z267⟩,⟨Z1108,(R Z5609 u106 106),Z1108,Z1108⟩,⟨(R u71 Z2012 71),(R Z6568 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3116,(R Z7097 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z431 65),(R Z4919 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1387 91),Z5883,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u126 Z2394 126),(R Z6727 u44 44),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3424,(R Z7260 u40 40),Z3424,Z3424⟩⟩,⟨⟨Z657,(R (R Z5123 u84 84) u117 117),Z657,Z657⟩,⟨(R u65 Z1694 65),Z6108,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2620,Z6822,Z2620,Z2620⟩,⟨Z3653,(R Z7463 u40 40),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4086 u107 107),(R (R Z7750 u28 28) u44 44),(R u1 Z37 1)⟩,⟨Z909,(R Z5352 u90 90),Z909,Z909⟩,⟨Z1879,(R Z6382 u40 40),Z1879,Z1879⟩,⟨(R u57 Z2941 57),Z6969,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4506,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u24 (R u7 Z1139 7) 24),(R (R (R Z5671 u63 63) u106 106) u127 127),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨Z2078,(R Z6616 u44 44),Z2078,Z2078⟩,⟨(R u126 Z3198 126),Z7152,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z4987 u117 117),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R Z1472 u30 30),Z5978,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z6750,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3470,Z7290,Z3470,Z3470⟩⟩,⟨⟨Z700,(R (R (R (R Z5156 u63 63) u84 84) u106 106) u127 127),Z700,Z700⟩,⟨Z1735,Z6166,Z1735,Z1735⟩,⟨Z2652,(R Z6858 u40 40),Z2652,Z2652⟩,⟨Z3716,(R Z7491 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4171 u84 84),(R Z7778 u44 44),(R u65 Z70 65)⟩,⟨(R u24 Z971 24),(R Z5395 u90 90),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1931,(R Z6432 u40 40),Z1931,Z1931⟩,⟨(R u121 Z2957 121),(R Z7012 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4614 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u24 Z1187 24),(R (R Z5752 u63 63) u127 127),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2202,Z6664,Z2202,Z2202⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7178 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5046 u63 63) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u126 Z1542 126),(R Z6016 u44 44),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2503,(R Z6775 u44 44),Z2503,Z2503⟩,⟨Z3530,(R Z7359 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5199 u90 90) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1768,(R Z6214 u40 40),Z1768,Z1768⟩,⟨(R u56 Z2671 56),Z6882,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3776,(R Z7559 u40 40),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4239 u117 117),(R Z7834 u40 40),(R Z163 u12 12)⟩,⟨Z1049,(R (R Z5531 u63 63) u127 127),Z1049,Z1049⟩,⟨Z1969,Z6488,Z1969,Z1969⟩,⟨(R u57 Z3020 57),(R Z7048 u40 40),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4704,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2316 u46 46),Z6702,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3357,(R Z7211 u44 44),Z3357,Z3357⟩⟩,⟨⟨Z620,(R (R Z5076 u84 84) u90 90),Z620,Z620⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6062 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2586 u54 54),(R Z6796 u28 28),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3596,Z7415,Z3596,Z3596⟩⟩,⟨⟨(R u76 Z785 76),Z5253,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1818,Z6272,Z1818,Z1818⟩,⟨Z2700,Z6899,Z2700,Z2700⟩,⟨Z3833,Z7610,Z3833,Z3833⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33496 ok33496)
