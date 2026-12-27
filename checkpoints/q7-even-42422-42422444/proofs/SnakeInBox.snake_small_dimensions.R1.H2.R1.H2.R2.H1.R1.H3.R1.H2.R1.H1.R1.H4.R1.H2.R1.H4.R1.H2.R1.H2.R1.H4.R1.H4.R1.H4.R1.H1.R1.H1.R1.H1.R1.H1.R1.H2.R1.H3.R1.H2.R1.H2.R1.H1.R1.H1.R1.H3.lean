import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s31625 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1867915) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 126457528238166) (lf 1335331) (lf 1335331)) (node (lf 47834058006599) (lf 127555697967112) (lf 47834058006599) (lf 47834058006599)) (node (lf 17249018081) (lf 828759099465662500) (lf 17249018081) (lf 17249018081))) (node (node (lf 221195) (lf 1008906378532012072) (lf 221195) (lf 221195)) (node (lf 97318390292621) (lf 138003608600588) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 999892585160196108) (lf 5302214727) (lf 5302214727)) (node (lf 3309867) (lf 855785096081817648) (lf 3309867) (lf 3309867))) (node (node (lf 1812111379) (lf 15033794656) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 1130496976098770982) (lf 1499191) (lf 1499191)) (node (lf 190221619183642) (lf 6051225692985136201750) (lf 190221619183642) (lf 190221619183642)) (node (lf 3506553) (lf 1044946176975650878) (lf 3506553) (lf 3506553))) (node (node (lf 85232590957989897410068490) (lf 12214550582) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864796144299262110) (lf 1130534362850115672) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 136355080077512) (lf 936839992293244954) (lf 136355080077512) (lf 136355080077512)) (lf 1138740))) (node (node (node (lf 1597575) (lf 10469408796) (lf 1597575) (lf 1597575)) (node (lf 10773132748219717271556) (lf 126459138850902) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 40136939708425) (lf 127557308579848) (lf 40136939708425) (lf 40136939708425)) (node (lf 3178761) (lf 999907979933827108) (lf 3178761) (lf 3178761))) (node (node (lf 112710479093893) (lf 123151745466408) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228259887) (lf 1130500273559961622) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573321) (lf 1044943974596919308) (lf 123709085573321) (lf 123709085573321)) (node (lf 3277119) (lf 999907980739133488) (lf 3277119) (lf 3277119))) (node (node (lf 10537312403) (lf 1035937872303685684) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 1130512369530224682) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 141302345490641) (lf 828753600967917590) (lf 141302345490641) (lf 141302345490641)) (node (lf 105562176487435) (lf 999917877686108228) (lf 105562176487435) (lf 105562176487435))) (node (node (lf 88521223397525) (lf 112162669019194) (lf 88521223397525) (lf 88521223397525)) (node (lf 141300197744801) (lf 6051207670890045292552) (lf 141300197744801) (lf 141300197744801)) (node (lf 2023651) (lf 999917874867535898) (lf 2023651) (lf 2023651)) (lf 102263910219834))) (node (node (node (lf 4630683653) (lf 125358017052700) (lf 4630683653) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 1130484879457419272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107668906181) (lf 7305577262904345001996) (lf 128107668906181) (lf 128107668906181)) (node (lf 3326223) (lf 882806693175001126) (lf 3326223) (lf 3326223))) (node (node (lf 1433745) (lf 100067101556790) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 1130507970409906202) (lf 16040452263) (lf 16040452263)) (node (lf 14564352149) (lf 7305604288900155785236) (lf 14564352149) (lf 14564352149)) (node (lf 3342663) (lf 122058542874686) (lf 3342663) (lf 3342663))) (node (node (lf 12416376981) (lf 15435874356) (lf 12416376981) (lf 12416376981)) (node (lf 102816351084699) (lf 138002266783818) (lf 102816351084699) (lf 102816351084699)) (node (lf 128108474425541) (lf 7305766419586253045782) (lf 128108474425541) (lf 128108474425541)) (node (lf 13691346984) (lf 127558248759384) (lf 13691346984) (lf 13691346984))) (node (node (lf 4228112411) (lf 109964048269376) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 1044919785072312328) (lf 5033746499) (lf 5033746499)) (node (lf 974935) (lf 999895885037305888) (lf 974935) (lf 974935)) (lf 112163608944712))) (node (node (node (lf 581639) (lf 13691617320) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 138004279656456) (lf 26940786647049) (lf 26940786647049)) (node (lf 113813212455107) (lf 936833394283855884) (lf 113813212455107) (lf 113813212455107)) (node (lf 3211553) (lf 7969885243834116915238) (lf 3211553) (lf 3211553))) (node (node (lf 2214731785) (lf 12886310976) (lf 2214731785) (lf 2214731785)) (node (lf 105564995944592) (lf 1130512368859136032) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526963769417) (lf 972878684514615316) (lf 66526963769417) (lf 66526963769417)) (node (lf 3375457) (lf 14899871928) (lf 3375457) (lf 3375457))) (node (node (lf 14564139169) (lf 1026926280371077174) (lf 14564139169) (lf 14564139169)) (node (lf 4362592311) (lf 138003609059396) (lf 4362592311) (lf 4362592311)) (node (lf 135805324288167) (lf 1044953870872805398) (lf 135805324288167) (lf 135805324288167)) (lf 11543429131)) (node (node (lf 10625612834976808796176) (lf 112163608510536) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13758931139) (lf 999890385868472328) (lf 13758931139) (lf 13758931139)) (node (lf 141303956185273) (lf 936856485370560544) (lf 141303956185273) (lf 141303956185273)) (lf 15301926998)))) (node (node (node (node (lf 286731) (lf 16644104312) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 1671258) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 936853185225015304) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 3162371) (lf 1044931881579446308) (lf 3162371) (lf 3162371))) (node (node (lf 1269899) (lf 112162668757032) (lf 1269899) (lf 1269899)) (node (lf 103915728511141) (lf 1130494775867523092) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448519) (lf 1044931879968833548) (lf 14027448519) (lf 14027448519)) (node (lf 3260721) (lf 972878686393663536) (lf 3260721) (lf 3260721))) (node (node (lf 12013707411) (lf 16644407416) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 1130511269750145062) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123160269275294) (lf 7969687076654419230742) (lf 123160269275294) (lf 123160269275294)) (node (lf 3416479) (lf 999917877283455038) (lf 3416479) (lf 3416479))) (node (node (lf 6862900449933387776138) (lf 126456051843126) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356162593) (lf 5460866824533992112136) (lf 35738356162593) (lf 35738356162593)) (node (lf 7449927759) (lf 855785094605422618) (lf 7449927759) (lf 7449927759)) (lf 864791193073483830))) (node (node (node (lf 1335443) (lf 819740900128636956) (lf 1335443) (lf 1335443)) (node (lf 94569074278532) (lf 125359358738522) (lf 94569074278532) (lf 94569074278532)) (node (lf 1477229061188648968) (lf 127558248103944) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 3293449) (lf 122059750670372) (lf 3293449) (lf 3293449))) (node (node (lf 7526974222789667537028) (lf 126450683035688) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 1130512368188047382) (lf 7449468971) (lf 7449468971)) (node (lf 123709085524113) (lf 122059750473740) (lf 123709085524113) (lf 123709085524113)) (node (lf 3408193) (lf 972891880533196848) (lf 3408193) (lf 3408193))) (node (node (lf 10537312389) (lf 1671220) (lf 10537312389) (lf 10537312389)) (node (lf 12953526455) (lf 138004279935018) (lf 12953526455) (lf 12953526455)) (node (lf 123709622460577) (lf 999890386807996438) (lf 123709622460577) (lf 123709622460577)) (node (lf 837755301926486044) (lf 122059750948934) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 88521223348365) (lf 125356808519738) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115288670369) (lf 7305586267904576503816) (lf 106115288670369) (lf 106115288670369)) (node (lf 2056403) (lf 999889287967440928) (lf 2056403) (lf 2056403)) (lf 12482723847))) (node (node (node (lf 11074084997) (lf 125354795286556) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 1130493675550572552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035209) (lf 999880490532110348) (lf 128107132035209) (lf 128107132035209)) (node (lf 3162391) (lf 972878685722574886) (lf 3162391) (lf 3162391))) (node (node (lf 1695883) (lf 864793394579767354) (lf 1695883) (lf 1695883)) (node (lf 35737416622121) (lf 138002669191194) (lf 35737416622121) (lf 35737416622121)) (node (lf 14497235092) (lf 6272613642368306118676) (lf 14497235092) (lf 14497235092)) (node (lf 3342667) (lf 114362364133444) (lf 3342667) (lf 3342667))) (node (node (lf 14563942551) (lf 918836590779252790) (lf 14563942551) (lf 14563942551)) (node (lf 9224218816401005428890) (lf 138004682702958) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 125909249589412) (lf 7305793441184017317910) (lf 125909249589412) (lf 125909249589412)) (lf 1105960)) (node (node (lf 12819112095) (lf 105559156768832) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 1044923083607244808) (lf 15235326147) (lf 15235326147)) (node (lf 16712130791) (lf 891813892027105312) (lf 16712130791) (lf 16712130791)) (lf 13422878792))) (node (node (node (lf 1630343) (lf 15302230056) (lf 1630343) (lf 1630343)) (node (lf 1342097980609806346) (lf 1130488178260787212) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 112163810721930) (lf 7010483400919983849484) (lf 112163810721930) (lf 112163810721930)) (node (lf 3195173) (lf 122059750686758) (lf 3195173) (lf 3195173))) (node (node (lf 10805715085) (lf 13691617370) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 138004279853088) (lf 3959873587) (lf 3959873587)) (node (lf 1549304248956297288) (lf 936857584076898324) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3514795) (lf 127557845844056) (lf 3514795) (lf 3514795))) (node (node (lf 972878685320429716) (lf 8486403093894271664182) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 4228341807) (lf 1130522267014070342) (lf 4228341807) (lf 4228341807)) (node (lf 9076870068535266394278) (lf 6272613645666841002010) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 15302230027)) (node (node (lf 10625756967207516209168) (lf 13691846728) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 125907840344261) (lf 7231916385199915925512) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153058410315186360) (lf 936859783905493024) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 136348502523990)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85767678656540) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 126459139686502) (lf 11476983971) (lf 11476983971)) (node (lf 127007486189767) (lf 936856483759947784) (lf 127007486189767) (lf 127007486189767)) (node (lf 3227907) (lf 972878685588357156) (lf 3227907) (lf 3227907))) (node (node (lf 9887580933094851559428) (lf 12482723880) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 846773498580123812) (lf 138002669142036) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14966972619) (lf 122058139861004) (lf 14966972619) (lf 14966972619)) (node (lf 3424565) (lf 7305766433879904206896) (lf 3424565) (lf 3424565))) (node (node (lf 14161207443) (lf 102260621656116) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 1130522264866586662) (lf 101717107859607) (lf 101717107859607)) (node (lf 14966964382) (lf 7305631311597431685142) (lf 14966964382) (lf 14966964382)) (node (lf 3441023) (lf 936857587298123844) (lf 3441023) (lf 3441023))) (node (node (lf 837756402512576650) (lf 864793388808405050) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691421881) (lf 5534689829625983565832) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407076245678) (lf 122058139975706) (lf 131407076245678) (lf 131407076245678)) (lf 1008906381149601846))) (node (node (node (lf 1089541) (lf 837755298638151708) (lf 1089541) (lf 1089541)) (node (lf 1026915284114751620) (lf 15435874394) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013063) (lf 5903624713299868942348) (lf 119311039013063) (lf 119311039013063)) (node (lf 3244301) (lf 828755801064947750) (lf 3244301) (lf 3244301))) (node (node (lf 385041) (lf 1867816) (lf 385041) (lf 385041)) (node (lf 11879702699) (lf 138004279771158) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322190992) (lf 5682272796012252938260) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3547567) (lf 999917876343930928) (lf 3547567) (lf 3547567))) (node (node (lf 10256777044239291965446) (lf 126450683002932) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 136352328261814) (lf 1130512369932877872) (lf 136352328261814) (lf 136352328261814)) (node (lf 1153045214564909216) (lf 7969786155846221561878) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1116978478823964700) (lf 127558248611910) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 846764701413228684) (lf 12482986042) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9445602264933595545776) (lf 6051225685288554807304) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1728691) (lf 7969741125347505913888) (lf 1728691) (lf 1728691)) (lf 1116994971498381370))) (node (node (node (lf 13221601413) (lf 123155772080156) (lf 13221601413) (lf 13221601413)) (node (lf 819750800901554310) (lf 138001058430984) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8560262138234951729288) (lf 5903633720499123699724) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 3293463) (lf 936853187238281254) (lf 3293463) (lf 3293463))) (node (node (lf 1433759) (lf 12483657786) (lf 1433759) (lf 1433759)) (node (lf 4362477585) (lf 1130534358689366042) (lf 4362477585) (lf 4362477585)) (node (lf 48934106488855) (lf 999887088138846228) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227993) (lf 114362498351174) (lf 3227993) (lf 3227993))) (node (node (lf 10805747849) (lf 1026922981836144694) (lf 10805747849) (lf 10805747849)) (node (lf 12685107357) (lf 138002669486142) (lf 12685107357) (lf 12685107357)) (node (lf 13208400242012121219110) (lf 936857584211116054) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 100067101294603)) (node (node (lf 14966579355) (lf 125357211205696) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 936838891573641224) (lf 14161633475) (lf 14161633475)) (node (lf 206716307161176) (lf 122058140024864) (lf 206716307161176) (lf 206716307161176)) (lf 123158993305611))) (node (node (node (lf 9740205138888510980100) (lf 13690634280) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102816082665643) (lf 1130496974353940492) (lf 102816082665643) (lf 102816082665643)) (node (lf 112713566560397) (lf 7969732107153134878732) (lf 112713566560397) (lf 112713566560397)) (node (lf 3227943) (lf 1044953871946547238) (lf 3227943) (lf 3227943))) (node (node (lf 11879456905) (lf 126455380754518) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 1130500274499485732) (lf 12550824099) (lf 12550824099)) (node (lf 16711885001) (lf 972891878654148628) (lf 16711885001) (lf 16711885001)) (node (lf 3457393) (lf 7305793463174249873470) (lf 3457393) (lf 3457393))) (node (node (lf 1269787) (lf 1008918478931623990) (lf 1269787) (lf 1269787)) (node (lf 106115691405487) (lf 138002669584458) (lf 106115691405487) (lf 106115691405487)) (node (lf 9076870067985174806694) (lf 936836693758312474) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 102263641554996)) (node (node (lf 15100813471) (lf 13422510152) (lf 15100813471) (lf 15100813471)) (node (lf 15369609413) (lf 999895883426693128) (lf 15369609413) (lf 15369609413)) (node (lf 2056379) (lf 1044953871543894048) (lf 2056379) (lf 2056379)) (lf 737291)))) (node (node (node (node (lf 1335429) (lf 125355869569052) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 15301558358) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177416278150) (lf 999907978054778888) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 3318163) (lf 936853187104063524) (lf 3318163) (lf 3318163))) (node (node (lf 95118293082253) (lf 13422362664) (lf 95118293082253) (lf 95118293082253)) (node (lf 846773498580074636) (lf 1130491477466808342) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040845519) (lf 1044939576550342668) (lf 16040845519) (lf 16040845519)) (node (lf 3359035) (lf 936856486444302384) (lf 3359035) (lf 3359035))) (node (node (lf 10182836931262867980292) (lf 109956934729780) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015642742935) (lf 1130500274902138922) (lf 105015642742935) (lf 105015642742935)) (node (lf 23623114784) (lf 936838892513165334) (lf 23623114784) (lf 23623114784)) (node (lf 9060024331) (lf 972891881875374148) (lf 9060024331) (lf 9060024331))) (node (node (lf 15944730714125) (lf 8486367067296275890234) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389089) (lf 936830095480487944) (lf 106115691389089) (lf 106115691389089)) (node (lf 974899) (lf 7969849208440028119066) (lf 974899) (lf 974899)) (lf 12214255627))) (node (node (node (lf 4630585349) (lf 918844285615931420) (lf 4630585349) (lf 4630585349)) (node (lf 30239321546787) (lf 15436906598) (lf 30239321546787) (lf 30239321546787)) (node (lf 128106595147913) (lf 6493920523659648335884) (lf 128106595147913) (lf 128106595147913)) (node (lf 3211535) (lf 936845490656772134) (lf 3211535) (lf 3211535))) (node (node (lf 81605370723245044590002182) (lf 837769597792239670) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 1130494776270176282) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 6125012668180596998164) (lf 6107619411) (lf 6107619411)) (node (lf 3211591) (lf 882809992917844030) (lf 3211591) (lf 3211591))) (node (node (lf 100615985488019) (lf 136347495645236) (lf 100615985488019) (lf 100615985488019)) (node (lf 1414164371814563866) (lf 138004279984176) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15369789635) (lf 114361558548502) (lf 15369789635) (lf 15369789635)) (node (lf 100064618266664) (lf 122060287901784) (lf 100064618266664) (lf 100064618266664))) (node (node (lf 2214846491) (lf 126456320278586) (lf 2214846491) (lf 2214846491)) (node (lf 9445602263833815416992) (lf 7010456377123196321800) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8121147495) (lf 828759099197227040) (lf 8121147495) (lf 8121147495)) (lf 12886007872))) (node (node (node (lf 1105927) (lf 11543150632) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 1130514566271811592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175256455500754599946) (lf 828747003226963980) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3293467) (lf 7305793449980110340134) (lf 3293467) (lf 3293467))) (node (node (lf 1187857) (lf 105564659728448) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 1130500274231050272) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1777753) (lf 999890386673778708) (lf 1777753) (lf 1777753)) (node (lf 3391835) (lf 114362766786634) (lf 3391835) (lf 3391835))) (node (node (lf 14563844233) (lf 918839889314185270) (lf 14563844233) (lf 14563844233)) (node (lf 864795044787617948) (lf 1130534361105285182) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 135805726957799) (lf 972891878788366358) (lf 135805726957799) (lf 135805726957799)) (lf 105564660097088)) (node (node (lf 8191210140627843104918) (lf 123158187999296) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 178125716103234) (lf 828753600028393480) (lf 178125716103234) (lf 178125716103234)) (node (lf 141303956299993) (lf 7969849211738563002400) (lf 141303956299993) (lf 141303956299993)) (lf 136353133158520))) (node (node (node (lf 13490069641) (lf 837769590141796392) (lf 13490069641) (lf 13490069641)) (node (lf 837764100167843978) (lf 1130511268005314572) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114362968260748) (lf 999890386136907788) (lf 114362968260748) (lf 114362968260748)) (node (lf 3162411) (lf 114361558712362) (lf 3162411) (lf 3162411))) (node (node (lf 14027202705) (lf 126455380754522) (lf 14027202705) (lf 14027202705)) (node (lf 169328347856932) (lf 1130514568150859812) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101272265) (lf 999917874464882708) (lf 15101272265) (lf 15101272265)) (node (lf 3408249) (lf 936857586895470654) (lf 3408249) (lf 3408249))) (node (node (lf 50031738707987) (lf 125356540084278) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911309487) (lf 16846143696) (lf 105015911309487) (lf 105015911309487)) (node (lf 136904835899593) (lf 7969732114849716273178) (lf 136904835899593) (lf 136904835899593)) (lf 9060401204)) (node (node (lf 123708011454621) (lf 126457259802696) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412634141899923931268) (lf 891813890416492552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17181917372) (lf 936839992964333604) (lf 17181917372) (lf 17181917372)) (lf 1035951068658057312))))) (node (node (node (node (node (lf 286725) (lf 136354743771256) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 1671254) (lf 2617548835) (lf 2617548835)) (node (lf 56630151028807) (lf 1071957875511640072) (lf 56630151028807) (lf 56630151028807)) (node (lf 17249018049) (lf 7305703376888051138596) (lf 17249018049) (lf 17249018049))) (node (node (lf 352267) (lf 125356539822120) (lf 352267) (lf 352267)) (node (lf 103915460059301) (lf 1130534357749841932) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731147) (lf 828759097855049740) (lf 7449731147) (lf 7449731147)) (node (lf 3326251) (lf 882806693846089776) (lf 3326251) (lf 3326251))) (node (node (lf 1812127763) (lf 126459139424358) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680279) (lf 1130500274633703462) (lf 34638307680279) (lf 34638307680279)) (node (lf 190221619118106) (lf 828747003898052630) (lf 190221619118106) (lf 190221619118106)) (node (lf 3539321) (lf 972891881472720958) (lf 3539321) (lf 3539321))) (node (node (lf 102815008792731) (lf 1026943872557383734) (lf 102815008792731) (lf 102815008792731)) (node (lf 864796144030826654) (lf 16846225630) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1957999) (lf 7969741122048971030554) (lf 1957999) (lf 1957999)) (lf 136348502523956))) (node (node (node (lf 1204363) (lf 6863008536317934354460) (lf 1204363) (lf 1204363)) (node (lf 1315073083908046852) (lf 1867862) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 48933166964745) (lf 1071971069651173384) (lf 48933166964745) (lf 48933166964745)) (node (lf 3211529) (lf 1044943976207532068) (lf 3211529) (lf 3211529))) (node (node (lf 112711552835717) (lf 15301525544) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449485359) (lf 138001058545686) (lf 7449485359) (lf 7449485359)) (node (lf 123709085556937) (lf 7969903243938975268876) (lf 123709085556937) (lf 123709085556937)) (node (lf 3309887) (lf 1044943977012838448) (lf 3309887) (lf 3309887))) (node (node (lf 10537312389) (lf 13422362676) (lf 10537312389) (lf 10537312389)) (node (lf 9076626847213796245654) (lf 1130514568553513002) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025113761) (lf 7305658333195195957270) (lf 123710025113761) (lf 123710025113761)) (node (lf 136348502523915) (lf 1044953873959813188) (lf 136348502523915) (lf 136348502523915))) (node (node (lf 88521223397517) (lf 125358017298490) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557171377) (lf 6124994647185017716744) (lf 106115557171377) (lf 106115557171377)) (node (lf 2023635) (lf 1044953871141240858) (lf 2023635) (lf 2023635)) (lf 102263641817146))) (node (node (node (lf 4630814725) (lf 1035940074951065628) (lf 4630814725) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 1130485978969063432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595131529) (lf 7453151215494289850380) (lf 128106595131529) (lf 128106595131529)) (node (lf 3195157) (lf 891813892429758502) (lf 3195157) (lf 3195157))) (node (node (lf 1695889) (lf 100067101589558) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 1130511268944838682) (lf 16040583343) (lf 16040583343)) (node (lf 14161584277) (lf 936833394820726804) (lf 14161584277) (lf 14161584277)) (node (lf 3408201) (lf 127556101013566) (lf 3408201) (lf 3408201))) (node (node (lf 14563860629) (lf 16643981364) (lf 14563860629) (lf 14563860629)) (node (lf 9224227824150620029098) (lf 16846028984) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 128108474179749) (lf 999903580947726358) (lf 128108474179749) (lf 128108474179749)) (node (lf 9060401192) (lf 1071984269159415896) (lf 9060401192) (lf 9060401192))) (node (node (lf 4228112407) (lf 112163071639616) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 6125039683181291503624) (lf 13356277955) (lf 13356277955)) (node (lf 974903) (lf 1044931881311010848) (lf 974903) (lf 974903)) (lf 109960223178824))) (node (node (node (lf 1122439) (lf 11543429160) (lf 1122439) (lf 1122439)) (node (lf 1333091880732508196) (lf 1130534357481406472) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 927853687049044106) (lf 999883789067042828) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3244321) (lf 999907980068044838) (lf 3244321) (lf 3244321))) (node (node (lf 3288473609) (lf 1116998272247857216) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 1130514567882424352) (lf 1466419) (lf 1466419)) (node (lf 12691900407449987498056) (lf 127555698065428) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3408225) (lf 15570960568) (lf 3408225) (lf 3408225))) (node (node (lf 14564139145) (lf 8486367065097252634678) (lf 14564139145) (lf 14564139145)) (node (lf 4362592303) (lf 1130534361507938372) (lf 4362592303) (lf 4362592303)) (node (lf 128108608413863) (lf 127558248218646) (lf 128108608413863) (lf 128108608413863)) (lf 11543863386)) (node (node (lf 10625756950164884652048) (lf 112163608543304) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907840311491) (lf 1044926382142177288) (lf 125907840311491) (lf 125907840311491)) (node (lf 141303956054201) (lf 7969876233336327274528) (lf 141303956054201) (lf 141303956054201)) (lf 126452897726550)))) (node (node (node (node (lf 286739) (lf 16643981323) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 136353133035610) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768226848774) (lf 7969849198544423469064) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 3187075) (lf 855785095276511268) (lf 3187075) (lf 3187075))) (node (node (lf 1400971) (lf 102260353220648) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 1130496974890811412) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 855785093665898508) (lf 14966989007) (lf 14966989007)) (node (lf 3309873) (lf 122058140155952) (lf 3309873) (lf 3309873))) (node (node (lf 14161191059) (lf 112162400288820) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 1130512369261789222) (lf 101717107957927) (lf 101717107957927)) (node (lf 15034212510) (lf 999883789738131478) (lf 15034212510) (lf 15034212510)) (node (lf 3359103) (lf 1044953873557159998) (lf 3359103) (lf 3359103))) (node (node (lf 711654513434574986) (lf 136351656640566) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 175926223028272) (lf 936825697433911304) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040902862) (lf 891813891624452122) (lf 16040902862) (lf 16040902862)) (lf 900819990092513334))) (node (node (node (lf 1597587) (lf 8486322014807327686684) (lf 1597587) (lf 1597587)) (node (lf 125355869642914) (lf 15033172058) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912455614661) (lf 1071984263790706696) (lf 114912455614661) (lf 114912455614661)) (node (lf 3326217) (lf 127557308809252) (lf 3326217) (lf 3326217))) (node (node (lf 7527046280383705464964) (lf 737320) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 1130514567211335702) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322191048) (lf 127557308612620) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3440961) (lf 122059750768688) (lf 3440961) (lf 3440961))) (node (node (lf 1237015) (lf 6040502324) (lf 1237015) (lf 1237015)) (node (lf 136902151184567) (lf 1130534359763107882) (lf 136902151184567) (lf 136902151184567)) (node (lf 141302345375905) (lf 7010555464011580047382) (lf 141302345375905) (lf 141302345375905)) (node (lf 900805696441352220) (lf 127557309087814) (lf 900805696441352220) (lf 900805696441352220))) (node (node (lf 103914386137229) (lf 12482953274) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197695665) (lf 936831194992132104) (lf 141300197695665) (lf 141300197695665)) (node (lf 2056371) (lf 828753601639006240) (lf 2056371) (lf 2056371)) (lf 12483354682))) (node (node (node (lf 13221568645) (lf 1035913683048022044) (lf 13221568645) (lf 13221568645)) (node (lf 100617059360931) (lf 1130494775062216712) (lf 100617059360931) (lf 100617059360931)) (node (lf 128107668906121) (lf 1044916486805815308) (lf 128107668906121) (lf 128107668906121)) (node (lf 3211543) (lf 122058140074022) (lf 3211543) (lf 3211543))) (node (node (lf 1302663) (lf 900822191598796858) (lf 1302663) (lf 1302663)) (node (lf 4362477615) (lf 1130522264061280282) (lf 4362477615) (lf 4362477615)) (node (lf 118761350267028) (lf 828750302298767380) (lf 118761350267028) (lf 118761350267028)) (node (lf 3359063) (lf 972885284000301124) (lf 3359063) (lf 3359063))) (node (node (lf 12416376969) (lf 837769592020877366) (lf 12416376969) (lf 12416376969)) (node (lf 9224227823600260169882) (lf 1130511271360757822) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 127558718357668) (lf 936856484699471894) (lf 127558718357668) (lf 127558718357668)) (lf 1138728)) (node (node (lf 14966595743) (lf 125357211172928) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 6493992579054663139336) (lf 13624729795) (lf 13624729795)) (node (lf 16712130743) (lf 909828290536620064) (lf 16712130743) (lf 16712130743)) (lf 1117002667811340360))) (node (node (node (lf 1122313) (lf 126455380754472) (lf 1122313) (lf 1122313)) (node (lf 1342104577880973322) (lf 1130491476795719692) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 113263322349706) (lf 7305631306099873546252) (lf 113263322349706) (lf 113263322349706)) (node (lf 3309861) (lf 127557308825638) (lf 3309861) (lf 3309861))) (node (node (lf 11879456909) (lf 126457528811622) (lf 11879456909) (lf 11879456909)) (node (lf 12550856883) (lf 1130534359092019232) (lf 12550856883) (lf 12550856883)) (node (lf 15101272265) (lf 999907978860085268) (lf 15101272265) (lf 15101272265)) (node (lf 3424615) (lf 15571075256) (lf 3424615) (lf 3424615))) (node (node (lf 972878684649324680) (lf 109963377180726) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4228341791) (lf 138003609075782) (lf 4228341791) (lf 4228341791)) (node (lf 8781695141208057757862) (lf 828750302701420570) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 1409163)) (node (node (lf 10805829789) (lf 125357748043848) (lf 10805829789) (lf 10805829789)) (node (lf 112713432342661) (lf 7305703361494888349704) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153058410315055288) (lf 972891879459455008) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 123151745499147)))) (node (node (node (node (lf 1106053) (lf 85767947091996) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 1867980) (lf 12013854883) (lf 12013854883)) (node (lf 927851487757353094) (lf 999906878543134728) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 3252619) (lf 122058140057636) (lf 3252619) (lf 3252619))) (node (node (lf 9887580933094851559428) (lf 105559156588584) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 792728653582860428) (lf 138003608666132) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 127555697999884) (lf 16040714443) (lf 16040714443)) (node (lf 3522869) (lf 7969849220534656024624) (lf 3522869) (lf 3522869))) (node (node (lf 14161240211) (lf 12482723892) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 138003608813606) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843297) (lf 7969714098252183502870) (lf 1843297) (lf 1843297)) (node (lf 3506559) (lf 7969885260326791331908) (lf 3506559) (lf 3506559))) (node (node (lf 1286173) (lf 864793389076840506) (lf 1286173) (lf 1286173)) (node (lf 106115691421873) (lf 5682263782215928414216) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407076245678) (lf 127555698114586) (lf 131407076245678) (lf 131407076245678)) (lf 125356540485686))) (node (node (node (lf 872488965) (lf 102265050841116) (lf 872488965) (lf 872488965)) (node (lf 125355869642884) (lf 16643981402) (lf 125355869642884) (lf 125355869642884)) (node (lf 128107132035271) (lf 6051198665889813790732) (lf 128107132035271) (lf 128107132035271)) (node (lf 3260685) (lf 936842192121839654) (lf 3260685) (lf 3260685))) (node (node (lf 647185) (lf 15435874344) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 1130534358420930582) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322158224) (lf 5903633724897170210836) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3178821) (lf 1044953872617635888) (lf 3178821) (lf 3178821))) (node (node (lf 84023517546408279781031942) (lf 704564) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1531963) (lf 1130514568956166192) (lf 1531963) (lf 1531963)) (node (lf 1153045214564843680) (lf 999895884366217238) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 11543830568) (lf 1071978770393317446) (lf 11543830568) (lf 11543830568))) (node (node (lf 846763051944411276) (lf 1116994970223067194) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9445602264933595545760) (lf 6125012661583527231496) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1126035161941164210) (lf 1044926383752790048) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 105562176667712))) (node (node (node (lf 11074183301) (lf 15302098972) (lf 11074183301) (lf 11074183301)) (node (lf 1035923583015338118) (lf 1130507969201946632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8560262142083443769480) (lf 7305586270103599759372) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 3195163) (lf 7969849215037097885734) (lf 3195163) (lf 3195163))) (node (node (lf 1695903) (lf 900825490133680192) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681310224) (lf 1130493677161185312) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 47834326425623) (lf 936838892378947604) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277145) (lf 972886383511928902) (lf 3277145) (lf 3277145))) (node (node (lf 12416458901) (lf 8486340043499488362550) (lf 12416458901) (lf 12416458901)) (node (lf 12953559213) (lf 1130522266477199422) (lf 12953559213) (lf 12953559213)) (node (lf 13208400242012120989734) (lf 7969885235038023893014) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 100067101990966)) (node (node (lf 12819095703) (lf 1035933474257322048) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 7969732104954111623176) (lf 15235375299) (lf 15235375299)) (node (lf 25233924214) (lf 127555698163744) (lf 25233924214) (lf 25233924214)) (lf 15302492295))) (node (node (node (lf 79791760605864921497911300) (lf 6040223784) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102815948431523) (lf 1130500272888872972) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724033677) (lf 828753600296828940) (lf 114912724033677) (lf 114912724033677)) (node (lf 3260711) (lf 127558248349734) (lf 3260711) (lf 3260711))) (node (node (lf 14026940553) (lf 1409110) (lf 14026940553) (lf 14026940553)) (node (lf 12550824083) (lf 138001058660388) (lf 12550824083) (lf 12550824083)) (node (lf 1777865) (lf 122059750539284) (lf 1777865) (lf 1777865)) (node (lf 3482023) (lf 936856487383826494) (lf 3482023) (lf 3482023))) (node (node (lf 50029725442067) (lf 125358017265718) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691405471) (lf 1130522267282505802) (lf 106115691405471) (lf 106115691405471)) (node (lf 136904835916005) (lf 6125057707475405668378) (lf 136904835916005) (lf 136904835916005)) (lf 102263909990452)) (node (node (lf 10805813393) (lf 123158724870216) (lf 10805813393) (lf 10805813393)) (node (lf 13758931077) (lf 1044931879700398088) (lf 13758931077) (lf 13758931077)) (node (lf 2105595) (lf 127558248300576) (lf 2105595) (lf 2105595)) (lf 1138778)))) (node (node (node (node (lf 1597573) (lf 11544002588) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 737366) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177349128326) (lf 1044943974328483848) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 3449251) (lf 999906880422182948) (lf 3449251) (lf 3449251))) (node (node (lf 112710479126669) (lf 123158993305640) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 1130493676490096662) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 936856484028383244) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3391803) (lf 7969876242132420296752) (lf 3391803) (lf 3391803))) (node (node (lf 1243008891726479364) (lf 109957203165236) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 135802505322647) (lf 138001058709546) (lf 135802505322647) (lf 135802505322647)) (node (lf 193520556769312) (lf 7969732112650693017622) (lf 193520556769312) (lf 193520556769312)) (node (lf 9060122635) (lf 122059750932548) (lf 9060122635) (lf 9060122635))) (node (node (lf 18143888187405) (lf 105565599039546) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197744825) (lf 7969660047360073564168) (lf 141300197744825) (lf 141300197744825)) (node (lf 811059) (lf 999903581216161818) (lf 811059) (lf 811059)) (lf 12214951990))) (node (node (node (lf 1409392645) (lf 900805693421453340) (lf 1409392645) (lf 1409392645)) (node (lf 30239724216359) (lf 16644866168) (lf 30239724216359) (lf 30239724216359)) (node (lf 119311039013061) (lf 828743704692031500) (lf 119311039013061) (lf 119311039013061)) (node (lf 3244303) (lf 7969786164642314584102) (lf 3244303) (lf 3244303))) (node (node (lf 1187979) (lf 864791195556511798) (lf 1187979) (lf 1187979)) (node (lf 12819226795) (lf 1130496975293464602) (lf 12819226795) (lf 12819226795)) (node (lf 1728707) (lf 6272586620770541846548) (lf 1728707) (lf 1728707)) (node (lf 3227975) (lf 891817192172601406) (lf 3227975) (lf 3227975))) (node (node (lf 819742003734659206) (lf 15033172020) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1414162721943142426) (lf 1130534360165761072) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15369789603) (lf 122058139942934) (lf 15369789603) (lf 15369789603)) (node (lf 102263909990440) (lf 127557846040664) (lf 102263909990440) (lf 102263909990440))) (node (node (lf 2214846487) (lf 136351925076026) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 7305604282303086018568) (lf 1597507) (lf 1597507)) (node (lf 8121147479) (lf 7305703374689027883040) (lf 8121147479) (lf 8121147479)) (lf 12885426187))) (node (node (node (lf 73735) (lf 100067101294632) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 138002669043720) (lf 26940786663461) (lf 26940786663461)) (node (lf 1486230763019452426) (lf 7010456379322219577356) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 3375389) (lf 936856485773213734) (lf 3375389) (lf 3375389))) (node (node (lf 1140957193) (lf 1008911881190768704) (lf 1140957193) (lf 1140957193)) (node (lf 105564995961004) (lf 138001058627616) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332287348809) (lf 936845489448812564) (lf 53332287348809) (lf 53332287348809)) (node (lf 3440987) (lf 122059348181066) (lf 3440987) (lf 3440987))) (node (node (lf 14564139157) (lf 864791189785149494) (lf 14564139157) (lf 14564139157)) (node (lf 1564735) (lf 1130512371275055172) (lf 1564735) (lf 1564735)) (node (lf 131407277777095) (lf 122059750555670) (lf 131407277777095) (lf 131407277777095)) (lf 105564659515403)) (node (node (lf 1318945) (lf 15302393920) (lf 1318945) (lf 1318945)) (node (lf 1459205866317692932) (lf 7305658325498614562824) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 141303956299961) (lf 999903581618815008) (lf 141303956299961) (lf 141303956299961)) (lf 9060434006))) (node (node (node (lf 900799099506311300) (lf 864791188308672552) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 837765199679471754) (lf 1130512367516958732) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 112713499443340) (lf 1044926382410612748) (lf 112713499443340) (lf 112713499443340)) (node (lf 3195179) (lf 122058140106794) (lf 3195179) (lf 3195179))) (node (node (lf 7674638256168252833928) (lf 1409114) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 169328347856916) (lf 138002669273124) (lf 169328347856916) (lf 169328347856916)) (node (lf 16711950553) (lf 1044953870738587668) (lf 16711950553) (lf 16711950553)) (node (lf 3424633) (lf 7969885257028256448574) (lf 3424633) (lf 3424633))) (node (node (lf 85231410240267290920763402) (lf 12214517814) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7084410014100092207262) (lf 138004682899566) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 136355080093924) (lf 6494001596149522546714) (lf 136355080093924) (lf 136355080093924)) (lf 9060433972)) (node (node (lf 15100813457) (lf 136352864600136) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 114361558433800) (lf 1630279) (lf 1630279)) (node (lf 25636552814) (lf 7969741127546529169444) (lf 25636552814) (lf 25636552814)) (lf 15033491552))))) (node (node (node (node (node (lf 548869) (lf 15435874315) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 15302492250) (lf 2885984291) (lf 2885984291)) (node (lf 56630687899719) (lf 7231979435594699227144) (lf 56630687899719) (lf 56630687899719)) (node (lf 17248821441) (lf 936845490522554404) (lf 17248821441) (lf 17248821441))) (node (node (lf 614411) (lf 12214255656) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 1130488178797658132) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 7305703363693911605260) (lf 7449731143) (lf 7449731143)) (node (lf 3178801) (lf 891813893100847152) (lf 3178801) (lf 3178801))) (node (node (lf 10134659219) (lf 1867948) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 138001058676774) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558295504352788506) (lf 7010456384819777716246) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3187075) (lf 122059750883390) (lf 3187075) (lf 3187075))) (node (node (lf 102814874558611) (lf 123157516910646) (lf 102814874558611) (lf 102814874558611)) (node (lf 860289795624386718) (lf 138004683014254) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 909415) (lf 7305703371390492999706) (lf 909415) (lf 909415)) (lf 136348770959412))) (node (node (node (lf 1335435) (lf 7084369465202851627036) (lf 1335435) (lf 1335435)) (node (lf 125905692565667) (lf 15435874390) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 999917873659576328) (lf 48933166948361) (lf 48933166948361)) (node (lf 3227913) (lf 999910178957115428) (lf 3227913) (lf 3227913))) (node (node (lf 112711552966797) (lf 126450683002920) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 1130507970141470742) (lf 3154468903) (lf 3154468903)) (node (lf 114912724066449) (lf 999910177346502668) (lf 114912724066449) (lf 114912724066449)) (node (lf 3350935) (lf 8781541988576371720240) (lf 3350935) (lf 3350935))) (node (node (lf 1286293) (lf 13690945588) (lf 1286293) (lf 1286293)) (node (lf 9076653869361651826838) (lf 138002669322282) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 141302345490593) (lf 936839992024809494) (lf 141302345490593) (lf 141302345490593)) (node (lf 94568470110236) (lf 999910181238816838) (lf 94568470110236) (lf 94568470110236))) (node (node (lf 86322065875085) (lf 13691732026) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557171361) (lf 6493929528659879837704) (lf 106115557171361) (lf 106115557171361)) (node (lf 2023603) (lf 7305649331493499338784) (lf 2023603) (lf 2023603)) (lf 1008908580441292858))) (node (node (node (lf 9463472261) (lf 13691486236) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 1130488177992351752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107668971721) (lf 936830095748923404) (lf 128107668971721) (lf 128107668971721)) (node (lf 3227925) (lf 909828290939273254) (lf 3227925) (lf 3227925))) (node (node (lf 1302667) (lf 125356540788790) (lf 1302667) (lf 1302667)) (node (lf 8781505959783715651750) (lf 1130512368456482842) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564237461) (lf 7969687075554907602964) (lf 14564237461) (lf 14564237461)) (node (lf 3457353) (lf 1071961177267748926) (lf 3457353) (lf 3457353))) (node (node (lf 10805764233) (lf 7084387493895012302902) (lf 10805764233) (lf 10805764233)) (node (lf 9224227824150620029082) (lf 16846143672) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 127558718603460) (lf 1044939577221431318) (lf 127558718603460) (lf 127558718603460)) (node (lf 123154362794024) (lf 130857454780526) (lf 123154362794024) (lf 123154362794024))) (node (node (lf 10805829787) (lf 125358017347648) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 936836692550352904) (lf 13624713411) (lf 13624713411)) (node (lf 7986798679) (lf 855785095008075808) (lf 7986798679) (lf 7986798679)) (lf 125357748445256))) (node (node (node (lf 1237127) (lf 11543461928) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 1130484879725854732) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 6272613637970259607564) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3277089) (lf 1044943976341749798) (lf 3277089) (lf 3277089))) (node (node (lf 3288604689) (lf 112163609215048) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 138002669240352) (lf 3691421747) (lf 3691421747)) (node (lf 1549291054346977352) (lf 936856484565254164) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3440993) (lf 130855843856494) (lf 3440993) (lf 3440993))) (node (node (lf 828750302433935496) (lf 105565330604086) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 34638576148527) (lf 1130514570432561222) (lf 34638576148527) (lf 34638576148527)) (node (lf 131407143297191) (lf 1071984264730230806) (lf 131407143297191) (lf 131407143297191)) (lf 123156845821963)) (node (node (lf 10625756967207516225564) (lf 1008918480139583560) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 15369543875) (lf 936842190108573704) (lf 15369543875) (lf 15369543875)) (node (lf 136904835801273) (lf 7969885240535582031904) (lf 136904835801273) (lf 136904835801273)) (lf 126453166162006)))) (node (node (node (node (lf 548883) (lf 16644137080) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 125359359623264) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 999903580008202248) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 3195139) (lf 891813892295540772) (lf 3195139) (lf 3195139))) (node (node (lf 1663115) (lf 102260621656104) (lf 1663115) (lf 1663115)) (node (lf 103915728511117) (lf 1130500273425743892) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040730831) (lf 114361558466572) (lf 16040730831) (lf 16040730831)) (node (lf 3375413) (lf 127555698294832) (lf 3375413) (lf 3375413))) (node (node (lf 10403111059) (lf 125356539822132) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091751) (lf 1130514568285077542) (lf 105015777091751) (lf 105015777091751)) (node (lf 123160269275294) (lf 828750302432985110) (lf 123160269275294) (lf 123160269275294)) (node (lf 3383707) (lf 127558248546366) (lf 3383707) (lf 3383707))) (node (node (lf 837756402579759242) (lf 7379562422871689527354) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 175926223028256) (lf 999876092217098248) (lf 175926223028256) (lf 175926223028256)) (node (lf 16040902830) (lf 114361558581274) (lf 16040902830) (lf 16040902830)) (lf 112162400952374))) (node (node (node (lf 1597603) (lf 100066027552796) (lf 1597603) (lf 1597603)) (node (lf 1026915284114751620) (lf 1867866) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595147973) (lf 5534689831825006821388) (lf 128106595147973) (lf 128106595147973)) (node (lf 3178765) (lf 1071971071530221604) (lf 3178765) (lf 3178765))) (node (node (lf 7527046286980775231620) (lf 125359358738472) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 138002669158422) (lf 7449468967) (lf 7449468967)) (node (lf 8265082710607389065360) (lf 999917873928011788) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3506497) (lf 127557308907568) (lf 3506497) (lf 3506497))) (node (node (lf 10256632915856606773254) (lf 123151745466420) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711622839) (lf 138001058758704) (lf 16711622839) (lf 16711622839)) (node (lf 1153045214564909264) (lf 7305703369191469744150) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 85770967367708) (lf 999917877820325958) (lf 85770967367708) (lf 85770967367708))) (node (node (lf 720662262378037388) (lf 125356808552506) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 141300197630113) (lf 999881589775319048) (lf 141300197630113) (lf 141300197630113)) (node (lf 1859795) (lf 7305658338692754096160) (lf 1859795) (lf 1859795)) (lf 12482723851))) (node (node (node (lf 10000375941) (lf 10469720092) (lf 10000375941) (lf 10000375941)) (node (lf 127005338427555) (lf 1130496974085505032) (lf 127005338427555) (lf 127005338427555)) (node (lf 8560262142083443769540) (lf 8781316788803793485836) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 3227927) (lf 127555698212902) (lf 3227927) (lf 3227927))) (node (node (lf 1433735) (lf 112162669690938) (lf 1433735) (lf 1433735)) (node (lf 4362477609) (lf 138003608715290) (lf 4362477609) (lf 4362477609)) (node (lf 14094467220) (lf 7010483405318030360596) (lf 14094467220) (lf 14094467220)) (node (lf 3490135) (lf 122058945527876) (lf 3490135) (lf 3490135))) (node (node (lf 14563860617) (lf 837769592289312822) (lf 14563860617) (lf 14563860617)) (node (lf 12953559227) (lf 1130512370872401982) (lf 12953559227) (lf 12953559227)) (node (lf 1892455) (lf 7969876227838769135638) (lf 1892455) (lf 1892455)) (lf 136348502523944)) (node (node (lf 10671579287) (lf 12885606464) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 828752500516749320) (lf 14161600707) (lf 14161600707)) (node (lf 16577781943) (lf 114361558630432) (lf 16577781943) (lf 16577781943)) (lf 13691314262))) (node (node (node (lf 40134926016521) (lf 1409064) (lf 40134926016521) (lf 40134926016521)) (node (lf 10994520702000933650442) (lf 1130493675819008012) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912724082885) (lf 936836692818788364) (lf 114912724082885) (lf 114912724082885)) (node (lf 3162407) (lf 1071971071664439334) (lf 3162407) (lf 3162407))) (node (node (lf 14026940557) (lf 1671340) (lf 14026940557) (lf 14026940557)) (node (lf 12282388643) (lf 1130494776941264932) (lf 12282388643) (lf 12282388643)) (node (lf 16711950553) (lf 936859783100186644) (lf 16711950553) (lf 16711950553)) (node (lf 3285391) (lf 130856783380590) (lf 3285391) (lf 3285391))) (node (node (lf 972878685320429704) (lf 112162400550966) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 96111964126363120197550110) (lf 138004280164422) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9076843046387410583718) (lf 7010483408616565243930) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 136350985707640)) (node (node (lf 106113677910173) (lf 13422477384) (lf 106113677910173) (lf 106113677910173)) (node (lf 15369576645) (lf 936845488643506184) (lf 15369576645) (lf 15369576645)) (node (lf 1121531562716496056) (lf 127557308776480) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 15301959770)))) (node (node (node (node (lf 1138821) (lf 125354794876956) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 15436709990) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 1044942874816839688) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 3285391) (lf 127555698196516) (lf 3285391) (lf 3285391))) (node (node (lf 1206973497100812292) (lf 125357210992680) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 846773498580123788) (lf 1130534358286712852) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14966972615) (lf 7969849200743446724620) (lf 14966972615) (lf 14966972615)) (node (lf 3359031) (lf 999903582692556848) (lf 3359031) (lf 3359031))) (node (node (lf 7748434236364146507923) (lf 12885426228) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 138004279902246) (lf 105015642841239) (lf 105015642841239)) (node (lf 23623114840) (lf 6125057705276382412822) (lf 23623114840) (lf 23623114840)) (node (lf 3539327) (lf 1044943978355015748) (lf 3539327) (lf 3539327))) (node (node (lf 18143888236565) (lf 8265006138411358617658) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691421857) (lf 5903624711100845686792) (lf 106115691421857) (lf 106115691421857)) (node (lf 909361) (lf 7231979445490303877146) (lf 909361) (lf 909361)) (lf 1035927978913873974))) (node (node (node (lf 1409359877) (lf 864776896402423836) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 15302656096) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 6124985642184786214924) (lf 114912455614601) (lf 114912455614601)) (node (lf 3293453) (lf 828759099599880230) (lf 3293453) (lf 3293453))) (node (node (lf 385055) (lf 109962706092084) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 1130491477735243802) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229187940496) (lf 936831195797438484) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3195205) (lf 8781623053369664536624) (lf 3195205) (lf 3195205))) (node (node (lf 12282159251) (lf 15301558324) (lf 12282159251) (lf 12282159251)) (node (lf 34638576050203) (lf 138002669371440) (lf 34638576050203) (lf 34638576050203)) (node (lf 1153045214162190496) (lf 8781442895090918227990) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 11543052299) (lf 1071984267951456326) (lf 11543052299) (lf 11543052299))) (node (node (lf 846764701413179532) (lf 123157785346106) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 9445602264933595480224) (lf 6493947543058389352456) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 2023543) (lf 7305676353091263610912) (lf 2023543) (lf 2023543)) (lf 1035933476472012864))) (node (node (node (lf 13221666949) (lf 126454307012636) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981061849222) (lf 1130511267736879112) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560262142083443753096) (lf 6125012663782550487052) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 3244315) (lf 999903582021468198) (lf 3244315) (lf 3244315))) (node (node (lf 1695919) (lf 112163072344128) (lf 1695919) (lf 1695919)) (node (lf 106114751783085) (lf 1130494776672829472) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104419557713788998) (lf 828753600833699860) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3342681) (lf 122059079745606) (lf 3342681) (lf 3342681))) (node (node (lf 14563942549) (lf 102266795671606) (lf 14563942549) (lf 14563942549)) (node (lf 12953559197) (lf 138003609010238) (lf 12953559197) (lf 12953559197)) (node (lf 131407277777123) (lf 999907978994302998) (lf 131407277777123) (lf 131407277777123)) (lf 102266124582923)) (node (node (lf 14966579351) (lf 12885639232) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 999889286356828168) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 206716307161176) (lf 7305766425083811184672) (lf 206716307161176) (lf 206716307161176)) (lf 1671179))) (node (node (node (lf 9740205152082650513412) (lf 15301247016) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 783720904639398026) (lf 138001058463756) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114362968260804) (lf 7453232280287582666764) (lf 114362968260804) (lf 114362968260804)) (node (lf 3309863) (lf 7305703380186586021930) (lf 3309863) (lf 3309863))) (node (node (lf 11879587985) (lf 123156845822042) (lf 11879587985) (lf 11879587985)) (node (lf 837769598262853778) (lf 1130507971080994852) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 2040025) (lf 127557308678164) (lf 2040025) (lf 2040025)) (node (lf 3252619) (lf 7969876249829001691198) (lf 3252619) (lf 3252619))) (node (node (lf 50031738724379) (lf 13691699254) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691372719) (lf 138003609108554) (lf 106115691372719) (lf 106115691372719)) (node (lf 128108608659657) (lf 7305649328194964455450) (lf 128108608659657) (lf 128108608659657)) (lf 105562176487476)) (node (node (lf 12953329821) (lf 15302459464) (lf 12953329821) (lf 12953329821)) (node (lf 125907840311429) (lf 855785093397463048) (lf 125907840311429) (lf 125907840311429)) (node (lf 2056381) (lf 828753601907441700) (lf 2056381) (lf 2056381)) (lf 136348770959450)))) (node (node (node (node (lf 1204359) (lf 85767678754844) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 125359358738518) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 972891877848842248) (lf 1646665) (lf 1646665)) (node (lf 3482023) (lf 936857585150640164) (lf 3482023) (lf 3482023))) (node (node (lf 112711552868493) (lf 15302492200) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 1130494776001740822) (lf 3288719403) (lf 3288719403)) (node (lf 114912858317001) (lf 936857583540027404) (lf 114912858317001) (lf 114912858317001)) (node (lf 3522875) (lf 936857585955946544) (lf 3522875) (lf 3522875))) (node (node (lf 10537312403) (lf 1008916274136809524) (lf 10537312403) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 1130507971483648042) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025179345) (lf 999889287296352278) (lf 123710025179345) (lf 123710025179345)) (node (lf 100064618266635) (lf 127557309071428) (lf 100064618266635) (lf 100064618266635))) (node (node (lf 1279039888305635340) (lf 1026930678686089274) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691323553) (lf 999880490263674888) (lf 106115691323553) (lf 106115691323553)) (node (lf 679987) (lf 936857584479551514) (lf 679987) (lf 679987)) (lf 1116992772475125814))) (node (node (node (lf 2483134469) (lf 1026930676672823324) (lf 2483134469) (lf 2483134469)) (node (lf 56628540153895) (lf 136354877866086) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107132035269) (lf 7010429357724455305228) (lf 128107132035269) (lf 128107132035269)) (node (lf 3260687) (lf 1044931881713664038) (lf 3260687) (lf 3260687))) (node (node (lf 1187975) (lf 900819992575541302) (lf 1187975) (lf 1187975)) (node (lf 16040452267) (lf 1130500273828397082) (lf 16040452267) (lf 16040452267)) (node (lf 1728659) (lf 828747003763834900) (lf 1728659) (lf 1728659)) (node (lf 3260743) (lf 114361961480254) (lf 3260743) (lf 3260743))) (node (node (lf 10805764245) (lf 126459138850868) (lf 10805764245) (lf 10805764245)) (node (lf 105016045559963) (lf 138001461477438) (lf 105016045559963) (lf 105016045559963)) (node (lf 15504007363) (lf 127555698081814) (lf 15504007363) (lf 15504007363)) (node (lf 109960223064104) (lf 1071975472529522776) (lf 109960223064104) (lf 109960223064104))) (node (node (lf 4228128799) (lf 1026930679088742464) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 936833394015420424) (lf 4765294659) (lf 4765294659)) (node (lf 8121147447) (lf 936845490254118944) (lf 8121147447) (lf 8121147447)) (lf 12886040640))) (node (node (node (lf 188423) (lf 102266124582952) (lf 188423) (lf 188423)) (node (lf 22542605918217) (lf 1130522262853320712) (lf 22542605918217) (lf 22542605918217)) (node (lf 1486237360290619402) (lf 7305604284502109274124) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 3490077) (lf 7969876236634862157862) (lf 3490077) (lf 3490077))) (node (node (lf 2214731789) (lf 125357211877440) (lf 2214731789) (lf 2214731789)) (node (lf 97318457409680) (lf 1130507970812559392) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526963769431) (lf 855785094202769428) (lf 66526963769431) (lf 66526963769431)) (node (lf 3539291) (lf 127556906319946) (lf 3539291) (lf 3539291))) (node (node (lf 12416458889) (lf 864791190053584950) (lf 12416458889) (lf 12416458889)) (node (lf 35738356244535) (lf 138002669535300) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407277777063) (lf 127557308694550) (lf 131407277777063) (lf 131407277777063)) (lf 13691617419)) (node (node (lf 35736342749213) (lf 126456722931776) (lf 35736342749213) (lf 35736342749213)) (node (lf 112713432342723) (lf 936839991085285384) (lf 112713432342723) (lf 112713432342723)) (node (lf 136905775456441) (lf 1044939577892519968) (lf 136905775456441) (lf 136905775456441)) (lf 123154362794070))) (node (node (node (lf 1138699) (lf 112162400288808) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 1130514566540247052) (lf 97318390292645) (lf 97318390292645)) (node (lf 114362968211596) (lf 828755799320117260) (lf 114362968211596) (lf 114362968211596)) (node (lf 3244331) (lf 127555698245674) (lf 3244331) (lf 3244331))) (node (node (lf 1204243) (lf 136350985551962) (lf 1204243) (lf 1204243)) (node (lf 1387137825643986964) (lf 138003608797220) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711885001) (lf 127558248202260) (lf 16711885001) (lf 16711885001)) (node (lf 3449251) (lf 999907981678657598) (lf 3449251) (lf 3449251))) (node (node (lf 85232590831888008332066826) (lf 125356540117046) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864796144299327662) (lf 138003609223256) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 128108541542600) (lf 828753601236353050) (lf 128108541542600) (lf 128108541542600)) (lf 126452897726516)) (node (node (lf 15101075617) (lf 123158993305686) (lf 15101075617) (lf 15101075617)) (node (lf 47833655337027) (lf 972878683709308936) (lf 47833655337027) (lf 47833655337027)) (node (lf 210014640652350) (lf 1044926384021225508) (lf 210014640652350) (lf 210014640652350)) (lf 1117015861950873696))))) (node (node (node (node (node (lf 155659) (lf 1117019160485757030) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 126457528238170) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 7305766411889671651336) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141303889002688) (lf 7969786163542802956324) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1155211) (lf 864793387331960872) (lf 1155211) (lf 1155211)) (node (lf 103915460059277) (lf 1130491477332590612) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448523) (lf 999895883695128588) (lf 14027448523) (lf 14027448523)) (node (lf 3244337) (lf 114361558761520) (lf 3244337) (lf 3244337))) (node (node (lf 10403094675) (lf 136354744074360) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 1130507971215212582) (lf 34638307581975) (lf 34638307581975)) (node (lf 15034212558) (lf 7305604289999667413014) (lf 15034212558) (lf 15034212558)) (node (lf 3219847) (lf 127557309022270) (lf 3219847) (lf 3219847))) (node (node (lf 102815008776339) (lf 15302311990) (lf 102815008776339) (lf 102815008776339)) (node (lf 1581121) (lf 138004683096174) (lf 1581121) (lf 1581121)) (node (lf 909391) (lf 7969786158045244817434) (lf 909391) (lf 909391)) (lf 837769595577647158))) (node (node (node (lf 1597579) (lf 819740899860201500) (lf 1597579) (lf 1597579)) (node (lf 125905692565637) (lf 16643981398) (lf 125905692565637) (lf 125905692565637)) (node (lf 1477229061188665412) (lf 1044953869933281288) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 3260681) (lf 972891879727890468) (lf 3260681) (lf 3260681))) (node (node (lf 6346382602072256233604) (lf 704552) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 1130511268676403222) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556881) (lf 972891878117277708) (lf 123709085556881) (lf 123709085556881)) (node (lf 3375425) (lf 936859784979234864) (lf 3375425) (lf 3375425))) (node (node (lf 1220741) (lf 123158993305652) (lf 1220741) (lf 1220741)) (node (lf 9076653868811560468630) (lf 138003608846378) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345441489) (lf 7969741119849947774998) (lf 141302345441489) (lf 141302345441489)) (node (lf 85770967089180) (lf 972891882009591878) (lf 85770967089180) (lf 85770967089180))) (node (node (lf 103914386186389) (lf 102260621885498) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557105825) (lf 828744803935240200) (lf 106115557105825) (lf 106115557105825)) (node (lf 2056419) (lf 936838893184253984) (lf 2056419) (lf 2056419)) (lf 125356808921146))) (node (node (node (lf 10000343173) (lf 85767947468828) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952419553286) (lf 1130491476527284232) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 119311039013001) (lf 7969660049559096819724) (lf 119311039013001) (lf 119311039013001)) (node (lf 3293461) (lf 114361558679590) (lf 3293461) (lf 3293461))) (node (node (lf 1433739) (lf 12215222326) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 1130514567479771162) (lf 1450033) (lf 1450033)) (node (lf 14497235140) (lf 999883789603913748) (lf 14497235140) (lf 14497235140)) (node (lf 3195211) (lf 891820490707484740) (lf 3195211) (lf 3195211))) (node (node (lf 12416458903) (lf 7379535399074901999670) (lf 12416458903) (lf 12416458903)) (node (lf 9224227824150619963546) (lf 16846225592) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 127558718603428) (lf 8781505945485701529622) (lf 127558718603428) (lf 127558718603428)) (lf 15301926952)) (node (node (lf 10805829783) (lf 13691781184) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 999887087333539848) (lf 14161584323) (lf 14161584323)) (node (lf 7986798647) (lf 882806692772347936) (lf 7986798647) (lf 7986798647)) (lf 1035937874518523976))) (node (node (node (lf 1368199) (lf 123156845821992) (lf 1368199) (lf 1368199)) (node (lf 10994520702000933650442) (lf 1130485979237498892) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 113263389532298) (lf 828750301761896460) (lf 113263389532298) (lf 113263389532298)) (node (lf 3178789) (lf 972891879862108198) (lf 3178789) (lf 3178789))) (node (node (lf 9731940489) (lf 13423181896) (lf 9731940489) (lf 9731940489)) (node (lf 3959857203) (lf 138003608764448) (lf 3959857203) (lf 3959857203)) (node (lf 1549304248486510664) (lf 999906879348441108) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3490145) (lf 122060287705176) (lf 3490145) (lf 3490145))) (node (node (lf 972865490509791368) (lf 1026930678417653814) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4228341815) (lf 138002669551686) (lf 4228341815) (lf 4228341815)) (node (lf 9076870068535266394310) (lf 6125039693076896153626) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 123156846174304)) (node (node (lf 10625756967207516225552) (lf 1035940077903855688) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13758963909) (lf 828759097586614280) (lf 13758963909) (lf 13758963909)) (node (lf 1153058410315186392) (lf 1044943975939096608) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 1138774)))) (node (node (node (node (lf 548899) (lf 94568469299228) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 15034056800) (lf 15235063971) (lf 15235063971)) (node (lf 113812943986883) (lf 1044939576281907208) (lf 113812943986883) (lf 113812943986883)) (node (lf 3219847) (lf 114361558663204) (lf 3219847) (lf 3219847))) (node (node (lf 1155085) (lf 125356808290344) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 1130507970007253012) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198023) (lf 972878683977744396) (lf 13893198023) (lf 13893198023)) (node (lf 3391797) (lf 1071957878195994672) (lf 3391797) (lf 3391797))) (node (node (lf 12013723795) (lf 12214255668) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 138002669289510) (lf 105015777091735) (lf 105015777091735)) (node (lf 123160269275294) (lf 7010483406417541988374) (lf 123160269275294) (lf 123160269275294)) (node (lf 3408255) (lf 1071984267414585406) (lf 3408255) (lf 3408255))) (node (node (lf 837755303000948874) (lf 918839889582620730) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 175926222913568) (lf 1044912088490803208) (lf 175926222913568) (lf 175926222913568)) (node (lf 16040706222) (lf 972878684917268506) (lf 16040706222) (lf 16040706222)) (lf 100064618528822))) (node (node (node (lf 7158066364012550996100) (lf 7084387479601361141788) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 136354743648346) (lf 125355399856260) (lf 125355399856260)) (node (lf 110514274869385) (lf 5682263784414951669772) (lf 110514274869385) (lf 110514274869385)) (node (lf 3195149) (lf 999917875538624548) (lf 3195149) (lf 3195149))) (node (node (lf 253969) (lf 126459138850856) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 138003608682518) (lf 7449600047) (lf 7449600047)) (node (lf 941365585509941392) (lf 1044953870201716748) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3522881) (lf 1071971072335527984) (lf 3522881) (lf 3522881))) (node (node (lf 10256777031044682629126) (lf 15301525556) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16711688377) (lf 1130507971886301232) (lf 16711688377) (lf 16711688377)) (node (lf 1013431976446263456) (lf 936845489583030294) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 10469212171) (lf 1044953874094030918) (lf 10469212171) (lf 10469212171))) (node (node (lf 846764701413228692) (lf 1035930175722438714) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 7121298999747529801888) (lf 1044917586049024008) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1859763) (lf 936839992695898144) (lf 1859763) (lf 1859763)) (lf 12483387450))) (node (node (node (lf 11074117765) (lf 1116978477548650524) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298467) (lf 1130500272620437512) (lf 127005875298467) (lf 127005875298467)) (node (lf 7969930299079227113608) (lf 5682272791614206427148) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 3277079) (lf 1071957877524906022) (lf 3277079) (lf 3277079))) (node (node (lf 1695879) (lf 102266124845114) (lf 1695879) (lf 1695879)) (node (lf 3288670225) (lf 138004279803930) (lf 3288670225) (lf 3288670225)) (node (lf 14497120404) (lf 936836693355659284) (lf 14497120404) (lf 14497120404)) (node (lf 3178841) (lf 127556503666756) (lf 3178841) (lf 3178841))) (node (node (lf 14564139159) (lf 8264979114614571089974) (lf 14564139159) (lf 14564139159)) (node (lf 12685107373) (lf 1130514569895690302) (lf 12685107373) (lf 12685107373)) (node (lf 61029808136231) (lf 999906879482658838) (lf 61029808136231) (lf 61029808136231)) (lf 11543863348)) (node (node (lf 12819095707) (lf 1116998268757917760) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 7305649318299359805448) (lf 15235342531) (lf 15235342531)) (node (lf 2039929) (lf 972878685319921696) (lf 2039929) (lf 2039929)) (lf 13691347034))) (node (node (node (lf 9740061023700435124228) (lf 136350985551912) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 96218878664867) (lf 1130494775330652172) (lf 96218878664867) (lf 96218878664867)) (node (lf 114912724082829) (lf 7969714092754625363980) (lf 114912724082829) (lf 114912724082829)) (node (lf 3211559) (lf 999917875672842278) (lf 3211559) (lf 3211559))) (node (node (lf 10805715081) (lf 11543461974) (lf 10805715081) (lf 10805715081)) (node (lf 12282388627) (lf 1130496975964553252) (lf 12282388627) (lf 12282388627)) (node (lf 1843417) (lf 999910177883373588) (lf 1843417) (lf 1843417)) (node (lf 3408241) (lf 130857454469230) (lf 3408241) (lf 3408241))) (node (node (lf 972878685320413320) (lf 112162400583734) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115691405495) (lf 1130534361642156102) (lf 106115691405495) (lf 106115691405495)) (node (lf 9076870068535266164902) (lf 7305631313796454940698) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 100064618266676)) (node (node (lf 12953329823) (lf 125357748076616) (lf 12953329823) (lf 12953329823)) (node (lf 13490495621) (lf 7969786148149640167432) (lf 13490495621) (lf 13490495621)) (node (lf 1153058409375531192) (lf 999917875270189088) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 126452897726554)))) (node (node (node (node (lf 1204357) (lf 10469310492) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 16644669560) (lf 12013887651) (lf 12013887651)) (node (lf 1035937878814244998) (lf 936857583271591944) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 3293443) (lf 1071957877390688292) (lf 3293443) (lf 3293443))) (node (node (lf 1206980094371930122) (lf 12885426216) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 846771849111306380) (lf 1130488178931875862) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040714439) (lf 999903580276637708) (lf 16040714439) (lf 16040714439)) (node (lf 3424567) (lf 7305793455477668479024) (lf 3424567) (lf 3424567))) (node (node (lf 1220629) (lf 112163608395828) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 1130534359494672422) (lf 100617327796375) (lf 100617327796375)) (node (lf 193520556769312) (lf 6493992586751244533782) (lf 193520556769312) (lf 193520556769312)) (node (lf 85771235328007) (lf 999910181104599108) (lf 85771235328007) (lf 85771235328007))) (node (node (lf 18143888236557) (lf 1026926280639512634) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389105) (lf 828743704423596040) (lf 106115691389105) (lf 106115691389105)) (node (lf 24696963120) (lf 7305766421785276301338) (lf 24696963120) (lf 24696963120)) (lf 12214255623))) (node (node (node (lf 2483101701) (lf 105563585773596) (lf 2483101701) (lf 2483101701)) (node (lf 25841275035683) (lf 136354475212896) (lf 25841275035683) (lf 25841275035683)) (node (lf 119310502125705) (lf 6272559594774731063308) (lf 119310502125705) (lf 119310502125705)) (node (lf 3162383) (lf 7305703377987562766374) (lf 3162383) (lf 3162383))) (node (node (lf 647215) (lf 1409076) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 1130493676758532122) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 999881590580625428) (lf 1728595) (lf 1728595)) (node (lf 3162439) (lf 127558248431664) (lf 3162439) (lf 3162439))) (node (node (lf 12282224791) (lf 737332) (lf 12282224791) (lf 12282224791)) (node (lf 1414164371814629402) (lf 138003608895536) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504023779) (lf 855785094336987158) (lf 15504023779) (lf 15504023779)) (node (lf 11543863336) (lf 999917878088761418) (lf 11543863336) (lf 11543863336))) (node (node (lf 1302559) (lf 15302344762) (lf 1302559) (lf 1302559)) (node (lf 9445602264933327044768) (lf 828747002958528520) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 991351) (lf 999892586502373408) (lf 991351) (lf 991351)) (lf 12885426183))) (node (node (node (lf 13221798021) (lf 136349911810076) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981531652230) (lf 1130512367248523272) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1663051) (lf 6272586616372495335436) (lf 1663051) (lf 1663051)) (node (lf 3277083) (lf 1044939578295173158) (lf 3277083) (lf 3277083))) (node (node (lf 7600842271574581133446) (lf 105564659695680) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751766673) (lf 1130496975696117792) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104419557713788950) (lf 936839991890591764) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3359067) (lf 127556637884486) (lf 3359067) (lf 3359067))) (node (node (lf 12416360585) (lf 7379562420672666271798) (lf 12416360585) (lf 12416360585)) (node (lf 12684992669) (lf 138004280098878) (lf 12684992669) (lf 12684992669)) (node (lf 128108608643271) (lf 1044943975268007958) (lf 128108608643271) (lf 128108608643271)) (lf 102266125246522)) (node (node (lf 14966841503) (lf 1116998268757950528) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 1044925282630533128) (lf 1613893) (lf 1613893)) (node (lf 25233924184) (lf 936853186835628064) (lf 25233924184) (lf 25233924184)) (lf 1671307))) (node (node (node (lf 9740205152083120300038) (lf 426024) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 837765199746654346) (lf 1130507969470382092) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 936861435992506508) (lf 7969741114352389636108) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3457321) (lf 855785095679164458) (lf 3457321) (lf 3457321))) (node (node (lf 14027071633) (lf 15302230106) (lf 14027071633) (lf 14027071633)) (node (lf 29140480991253) (lf 1130512369127571492) (lf 29140480991253) (lf 29140480991253)) (node (lf 136904298930377) (lf 1071971070456479764) (lf 136904298930377) (lf 136904298930377)) (node (lf 3375481) (lf 999906882167013438) (lf 3375481) (lf 3375481))) (node (node (lf 50031738740763) (lf 1008906378532274230) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691372703) (lf 1130534361910591562) (lf 106115691372703) (lf 106115691372703)) (node (lf 136904835915977) (lf 936838892781600794) (lf 136904835915977) (lf 136904835915977)) (lf 109960223064116)) (node (node (lf 15100813469) (lf 1117018065336205384) (lf 15100813469) (lf 15100813469)) (node (lf 15369543813) (lf 882806691161735176) (lf 15369543813) (lf 15369543813)) (node (lf 2105533) (lf 7305658340891777351716) (lf 2105533) (lf 2105533)) (lf 125359358738443)))) (node (node (node (node (lf 1335431) (lf 85767947190300) (lf 1335431) (lf 1335431)) (node (lf 29139809902627) (lf 15033172054) (lf 29139809902627) (lf 29139809902627)) (node (lf 48933166964805) (lf 122059750440968) (lf 48933166964805) (lf 48933166964805)) (node (lf 3383707) (lf 7969885242734605287460) (lf 3383707) (lf 3383707))) (node (node (lf 95118293049477) (lf 1671208) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 1130496975025029142) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573325) (lf 999907978323214348) (lf 123709085573325) (lf 123709085573325)) (node (lf 3244351) (lf 7969885249331675054128) (lf 3244351) (lf 3244351))) (node (node (lf 1220755) (lf 125357747929140) (lf 1220755) (lf 1220755)) (node (lf 9076653869361651925158) (lf 1130511270018580522) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025179297) (lf 6494001593950499291158) (lf 123710025179297) (lf 123710025179297)) (node (lf 102263641554955) (lf 1071971073677705284) (lf 102263641554955) (lf 102263641554955))) (node (node (lf 1279038238836817932) (lf 109963645616186) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 141300197744817) (lf 5682272789415183171592) (lf 141300197744817) (lf 141300197744817)) (node (lf 2056439) (lf 1044943975536443418) (lf 2056439) (lf 2056439)) (lf 102263641784378))) (node (node (node (lf 4630618117) (lf 109961632350236) (lf 4630618117) (lf 4630618117)) (node (lf 30239724199971) (lf 1130480481410842632) (lf 30239724199971) (lf 30239724199971)) (node (lf 114912455598217) (lf 7231790286609372577804) (lf 114912455598217) (lf 114912455598217)) (node (lf 3293455) (lf 855785095410728998) (lf 3293455) (lf 3293455))) (node (node (lf 1302673) (lf 112162401255478) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 138001058578458) (lf 12819226791) (lf 12819226791)) (node (lf 14564352197) (lf 7010456383720266088468) (lf 14564352197) (lf 14564352197)) (node (lf 3293511) (lf 972881985465417790) (lf 3293511) (lf 3293511))) (node (node (lf 10134659209) (lf 1867828) (lf 10134659209) (lf 10134659209)) (node (lf 105015911211163) (lf 138001998348358) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007331) (lf 1071957876451164182) (lf 15504007331) (lf 15504007331)) (node (lf 13691314216) (lf 15571075280) (lf 13691314216) (lf 13691314216))) (node (node (lf 2080595991) (lf 8486403099391829803072) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 7969687068957837836296) (lf 5033730115) (lf 5033730115)) (node (lf 974951) (lf 7969786161343779700768) (lf 974951) (lf 974951)) (lf 112163608911944))) (node (node (node (lf 319495) (lf 105564659515432) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 138003608567816) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175256455500754599946) (lf 7453178237092054122508) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3178785) (lf 936857585284857894) (lf 3178785) (lf 3178785))) (node (node (lf 3288473613) (lf 1035933478955040832) (lf 3288473613) (lf 3288473613)) (node (lf 105564995960976) (lf 1130511269347491872) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526426882121) (lf 114361558532116) (lf 66526426882121) (lf 66526426882121)) (node (lf 3318163) (lf 118761215950936) (lf 3318163) (lf 3318163))) (node (node (lf 14563942537) (lf 8265006136212335362102) (lf 14563942537) (lf 14563942537)) (node (lf 4362592315) (lf 1130522266879852612) (lf 4362592315) (lf 4362592315)) (node (lf 135805324288199) (lf 999917874599100438) (lf 135805324288199) (lf 135805324288199)) (lf 11543830614)) (node (node (lf 53330676293661) (lf 136352327729216) (lf 53330676293661) (lf 53330676293661)) (node (lf 13490495683) (lf 7969741112153366380552) (lf 13490495683) (lf 13490495683)) (node (lf 141303956185305) (lf 7305793446681575456800) (lf 141303956185305) (lf 141303956185305)) (lf 123151745466379))) (node (node (node (lf 106507) (lf 100061329932328) (lf 106507) (lf 106507)) (node (lf 103915728511147) (lf 138002669076492) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695823) (lf 7453250294686092181516) (lf 1695823) (lf 1695823)) (node (lf 3260715) (lf 936857585553293354) (lf 3260715) (lf 3260715))) (node (node (lf 1543675923) (lf 125359359361120) (lf 1543675923) (lf 1543675923)) (node (lf 169328347742228) (lf 1130534359360454692) (lf 169328347742228) (lf 169328347742228)) (node (lf 190221619183690) (lf 5903651740395191353366) (lf 190221619183690) (lf 190221619183690)) (node (lf 3473785) (lf 1044943977952362558) (lf 3473785) (lf 3473785))) (node (node (lf 85232590957989897477251082) (lf 1035927976699183158) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864796144299327646) (lf 138004280311896) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 136355080093896) (lf 7305658335394219212826) (lf 136355080093896) (lf 136355080093896)) (lf 1105972)) (node (node (lf 8265006124671624773776) (lf 15302492246) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 56629748359235) (lf 122058139828232) (lf 56629748359235) (lf 56629748359235)) (node (lf 25636552766) (lf 936842191987621924) (lf 25636552766) (lf 25636552766)) (lf 126459139121254))))))
set_option maxRecDepth 524288 in
private def p31625 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec7d3c4430896131a057c6f115fe2c5c101805f06fe17d42f88ff3015e02d40db901115d640e459d829105760e141c08301070e3e9a7f9c6f115fe2c5c101805f208e021c81f837f0be23fcc59d82b505022cac04182a5203640041c2838106020e5c12086710dea21bc31d80d708fe02e280dcb1706fe411c7f98b3b05022cac15286f10b4e16ac10d903915d62bfc1018087207e17c40708a6316f6011480e81d3039e2acc56881032052406c1be502980be0c0481446158c2a193c096501d80c60ad42f885ab0b52169c2cf83850702035c1cb848709123dac19183d5026a3e6a7f9c6f115fe2c5c1019047010e0dfc2fa85f1058e0a4415d827b005240ac5688081203a3fcc0728aeb205e2d2280ec5f10576411c043827b003e40fc23f900101ad3fce14f805f0be202e4804863b070e184c1be867106020902378d0010de13f961c3830106f92a56810866c8de3411c1bf828b16764134531901d0de2097c7f28b168de3411c3788aeb20a62b4480e8301209a298c02d837f05162cec1428b2b053a2a5430586490cda403458b831915663fcc828c1bf02592a5680e904706fe0a2c59d904d14c6038c02d86f115d60a14595829d0be216ac2cf86210d0a01bc82882d3006a0e1c54a838102a60afc1915053834640d280ec6f115d617c480e837ca0a3016c09e806f006a2a52826c6f115d605745a446f18de241327d3c2d31f4e0902827c7050cd941360ed904706fe0a2c2fa85f30be20e141c083290771412e15a85f12002406c1c050498e0e194a823c37f208a0ad42f8904720020e02823c37f203641162fa85f1052a0a6404582bb208140fe1bf85f50be202ec05f80c107020b5c81f829520870a64820c20b04f540fe0768b7aa07b124428846b78e0a1ada81dc7070c7140e60e485f1056a0e741c04ffd8bea17cc2f88ffca06f078405c90070cbd40d62f8903381120632802d005032e021c54150318bea17cc2f8837d070a0ad41dc486f8b56167c0328067064621ba817c5f103920e641c0502d809e021c2fa80e70452029c0148157035e40ae0e78feca05304b412090278c9e1bb43395025825a01bc811c64920431c14310501f8e0e190a1bfd02116920e5c59d900110da0dfc2f8822b15fe096c58b901f061a0e12810d0010be20e0480fc86d06fe0afc15a8b171676096c1158afea03b0e645a4501b872e2d22119c5f1011608ca80cc46f08cd3fce07e81031fe53e5e0468f96a02f186433a50158cea02e430c863ea01717c48054233857609da115c22b003208ca809c5f1061e0e641be5011836e17c40dc81bb15a22acc807c0892015403610382408de303542888b8486ff1bc4437837ea01704340c8500985a602e434290078e0a18da802c193032a065c54a8a83200701340534ff196de3eac5bb486f8be2032c066838486ff0dfc3788fff06b6400c15f82b5162e2cec7f88f5910dd3fc612f8a6316923fa403d81631fe1400e37885f1070a40060eb8b849fff17c47f1c0bf01820e127abc2bf11c70824128437f86fe1bc647185f30b3e1bc419685e88de3238c7f185e51691187630e86f091c73d5c43788e316760ad416e80f916f5238e16688e306522d227abcfe309b20d6c7ab4ffd818203c47fdc3b907013fa62d38049009615227abc5b70bfa3d5c2e84fe39fd23f8c4844ff980d20f0c20b4ff7803600b41144ff580963daa7f9cfed15a13fc62d48fef87da131a7f6c5f11fd702240c84fe986b63d627f3c4950a213d662db8f589fcb0c345a44fe38be6167c7f0c32d0bd50dfe2f8837d065e2d221bec37f01a20df27efc0d307013f762708fb08c3f0cdc34c861f0dee174a7decfbd0d313f6e10982150b653f662788fd78aee179a7eac09b08f93f4e2db85fe9fa31be47e7c7090d1d3f361f384c68c371bec30d86ab071513562e2840509a93f2e2e58603065617aa7e4c20d005d3f1e30f86a69f8b170c2ff4fc38d4e1a5638686949f8307cc09281ae8d231a441c6861b0d553efe3858fbd8e1a1a3236bc70d0dad3eee0fc85348d971c343654fb98dfa1a427dbc2b904e93ed61f884749f6713b430085e69f6317447d7c515096b1bec37e86e4895712ac06184b49f5b170c1b0830888c70f2c2314fab811a123c1e5846a9f5318042f74fa78cda1c1434243498be20d3c1a44fa58be20d227d1c0bf018614227d0c3530bf13e7e03484129f3b1bb432745578aae157c2d94f9b8192033c017420d841a083c2d94f9980d2123c2094f97892211aa7cac0690bce172420d4f938932035a7c8ccf9196e13446754f8f839614227c6c6030bdd3e2e2e485ec9f1302f406581fe9f0f018c224807a9f0b13dc2f74f838a46122c2594f8185be3dfe06881fe9efb16042be85c90bd617cc2d94f7b80c603c403d4f7980c6110c03d4f7781ea0ea416f4f75856e1642231c08d091e118a7b9c52b0bf13dc629085f89edf122c25980bf0a193db62f889aa9ec702341e28f628a171224034842b07861052283c50b01a6141a7b5c06301e610fc03d4f698396148c7b3c48b0a193d960318489086a10527b1c46d090e118a7b0c489086a104a7afc3570bf13d7615e82769eb716a42fc4f598ba617f47abc6f71eab1c343854f538c020cb47a8c4fb0bd53d3e089818a9e9b16f42ea4f4b897612f40174f49897213fa7a3c405084d) (ReplayFast.packedGroup 6 0x2d1e16390e71ff608cc582825b04be2bcc5288b4721d202fc0778ffca1d3418c5a150e78586163c872c48d21c712645bc50e182ee2b3286fc4990b1d437624680d6a1b70a7414f8b00a1b3429c1c250d78be2074c1878384a1ab039c84750d38586163a867c107205508ce1638233219e41d2868c2090451400e05f80c5200529a686890d314ca065453450d38336065c54250d1950e2ad40cc8a6a9fff17c47ff42338466433e16185f11ffe0b0c853c0d30b1d40b623f858e9fff0e141948380846708cc2f888fb10da234412d81770be223441ad88b71f7b0b9c7de460ba14e2a5c0dc8a98846702bc14f805f0466182c7ff886d04be40b40ae8153148629345208083040e03fc866c12d0c9e430e37690c18cfe09a2816c86d04be096c0578233205a433452690c3218143360b185a902ae1322865c12d020603fc542458980be18f433980b90b120922816c0d9215603945748ae520c62b4a7ffc0af10da17c4180837d07323ffc119825b04be08e481690cb149a2bbc59490631649432e14f805f0106161c864c269218f02e481d867a8cf31c1433c502d81be42ac0728a6b205a2b4a862c1d70a21430e2418485215d430602f80af0546183e04180b90c72183c33d90bf840e09a285ecb231f562c82309c05f054602e431d86130ce2161483c50bb8066024a85cc2070a9e092285bc6f50ce1404e0968a9e9493096c12f8a488c1717c40e9830f20260df41c2838701aa0aec305814b2155182e826905d0c162b5c8268abb029605045268a8b216e428c85ac66320431bd4312460ba09a182c0a58141148a42d454290212145182e0a58141216a182c310865f216e291c8518a86a16f07840f381950a26143454950b580be0a8c31b866d0172120c24290af04be162483c50af94b23eac52b50a380be097c8515075815e0a8c7fd85f120ce42d483a90af03a64134187901315720df456a83870372052c0a08a4b1512016c0ca9036a15f3fec83a90b5153a42bc0dd8ad516263da458750758be201f4040808315722c040e79074a16b039485a8ad4a15f3fec54e90af00ba02bc83382a30be202e431b863b0c16184c32f864d216e2b541cc837d060204b285bd0af00ba17c4096830106fa0e1c0f385130a0e2c4a833c483090a2c347d58b0a8267017405c9067026542d6071815d149542be07e8103215d3ef617c8fbd066d42ce3868698a163153c5b6503f81c6037c81f9019147d42be8158ab8a15b02347d5846714f611bc5b350ab81ca038c52350a99fa2174a853c1bb037e2ad2852c5851311428e01a806ea14317c42d5859f039240bc1918384a13f2c342a78b648c5f1c1c317509d96ce3f9c5bc509b809e029a84cc08300be081c83c82690cde425e383867aa0cb4194338509580be41e2849c1b9032e02e404990918c6e1c14316508f810e0114053508d8be226e2845c5f5028a422609f81aea0bf17d402280470365406624390188d7f120c2428b648c3319b433a860b0c32188435f905ea10f18ec05c5085817218dc31d860b0c26188435d905fa0be01ca841c0b9081218ec37a86baa1030a1413b507f80be0184585507d840209ea83dcae720262d1283cc207048540660439018a0ef17c40408083157a2c6483acfed057600a413d500b837206ec55e900b154141ce241848516663eac598504d8112402a808cfab16d53fee0578ffb20220afc2fa85f30be241341dc906d070141c60818614a09b02bc7fd9011208a0afc0e4904ca0df01bc000812ca0c701247c3504d80ce1dac83180f71685412e046901b890e035a808d04504660afc03385f1061a40bc1c28251018a034c0db81d7005a0804235901b166e0174593904b16e93fee15f8067202208248268ffb20db075c5a2506ba0ce02e230ac615017141a637a864ca0cf1934832c6f50c75185630a863c9ff70afc7fd808700ce418e06b8b4309162d12345c6190d1541860df8aaea0bf0014204505d8102020c55d503f81c6296a80ec04f0451404615f808706fe019c05785f50be617c42d585a90522404480e8381070a0e1c18683191ff60ee406b9053207e416c08a8b1b15462cb455f82a9037e020423f80870b52169c02e900901c62d0c5288045090e12240558f9b08e60f5282dc0870352400a823c7050c9140fe15f85f1070a0c348238045207d40760eb8afd03ae407459b505980ba00dc070905780de401e05c90070c41407605782bf010e0dfc808901d040a07240e981d7036e034c033904d010e2a8c5a1805d209640645a05055857e019c826c30d04a1407615f806704a20c3458d50118bea0afc043837f052202bc00c8029005a40ac8089047017e034c0db81d70392029c23581af164e080480e805d15fa413459b46578dda195a826c26120962d040ab8a58a0970aa4041848304d219ec30786390172039457350478bea0afc043837f052217cc2f88381070a0c347fd83b903ea029a81fcaf320532cb41308a50a03b0afc2f8901b070a0c3418c8aa2a037075c0e98aae9ff717d42f985f1017e03a47fd5011857e021c1bf85f50de30a44436437f8be24042057c5f50be20dfc82380870de202bc15f904b05224046108827a80870814041847308de2d8c5bb8043077e0042800c5f1072e3fce186837c815f1bc457f9047207e16a458b80af04ba298c5c38063008a)) (q (ReplayFast.packedGroup 6 0x17cc2838511094214d2453cac922162b240f285ab0b3e229c564823322422a12860c0f505bd2b268608ac8a19701a424490c38786104a860c5f1056a446c1c04ac984662a140f285ab0b3e2b247ab831f0282443284dc68115971b7c31a4ac981f22b2255bcab706ff03ac14582d8861f019c56585f309a22b345628507092a158c29a8433083108ce0f283010d32045c55f8329061e051c0ae8161152e2914565805d006a08cc560910d0386432c32487050c420dfc55e80f51eaf0acc16f437f81c62b3c0388423084a2b245628ac30ac6142a119c30d207208ca187cabf03ca2ad41bf81bd0c160c3c560437f9eae2af42fa8117035e2afc0f28329213629a43cb8ab7010e0c048608ac121e60c441598a9706fe01748658abb20ba193c1538205218543ce0f28abf06521a6455c910d04ba052c52250c19eae2af42fa8117035e2afc0f28329213629a43cb8ab701d60c04186830f056a2ae454b82d900be080c86582810c9e2aec82e86ed054a430284dc5f1104220dc41982e706be441a7abc1170b52132408b8ab501ca079455f832d06520c0434c814f02c62a5c3058a4500ba432c01a825f0c922ae4382830d0c42197c56080710712277c0f387998b6e3f723cbc08701d60a2c84d436b83fa14d21b4c86d0d550c0e10882b904f508ce55c825f15790796181823306ce17d43cc81db1eae07945428233220a443c2f9835b076616a4264814f02c62a5c1b48a4483cb0dac0e88fed01fa02242f8818d032608cc1818f570f3243cc1b38797220a06f409686490e0a197c0f291298a26141a1b5c23306063d5c3cc90f306ce41342fa9105221e17cc1ad81db076616a4549836906d6297a879c36703b602242fa85f1118e43cc0c681b5014a25d230bc68100221b7c30b50f3a09a43ca893c28b05b944961598250950f0fc42a4479b8de619da3ccc23306060d9c1199105221e17c43cd879903ea07bc0c68acd1ed22b223cccf5704664414887835b0bea17cc1d98ab5150e413454c83690f32291a891c017008a06d40c747998b520dae0b184c886d303fc2fa8233220a443c2f9835b07660c0c1b583690f321e5c7ab869900d604b419781670c9e243c4c584d90dda0b9c2db85d50cfe1be4384868f0d360be419d821f04d13d5e2f88f570112041c092818e9eaf08cc882910f022e2afc19783031eae243c4c5903185ce40c417d4f5786060d9c11948858bea17cc0a8815707650c0e1199105221e0d6c1818885152e3d5c890c5f50be6050409e83b29eaf22147ab511f89de132288bc2b721d122168268303110a041c7f690f383a22aba442c303209a17c44aa85c30b52132487984ed0a0e2aba181c5f112aa170c3d78233220a443c1ad8303110a0cbc879c9bb0be226c42d484c909b226ac596c5d509721be436c8500910b17d42f985f1157e22141d943038be208cc3d79105221e0d6c2fa85f3060626ec1978abf21e60eca181c2330be225541818b2d20631a4c358870320ed2cb608b85f105f6244a44bc2b311c51eae25a85168467225c1198ac10f5616a42648b3d165a141c5aa4b2d89f6445c19847ab820e444c7f64233912e17c43d587af0d3208cc7ab81cf070a0afc15a911f20622c14596825b15e5447e2f8889706fa445e2f8832f218e26ea7abc5a9099213bc88b42338bea433c55f911d157a3d5c55b825b04662ae414882bf06fd3d5e867911d157a3d5c55c825f02ae291288ec5f1072e0df2863d0771ffb3ff437b4897912e243c44b82e7066e1a74358871521fa25ea83bc5b70ba540c68188abf039240e481590530052005c8228228a06340c40e78abe95d32b6412f8ae9148e418c572500ba0ee402c58c9073149e09a407090c6a237075c566511383a22d52877c0890be206440c685f50052005c0838229051606d283ad075160543b638786d98e121b62551c5730a8d225e7e2870f0e121a6c877474ba0d219f234cc5f121da224434c889706be076c1c691130d511a6687686990e962b041cc8abe8e9743b43a585f1110b07140fa818c8d331a6409585f1112216ac2cf835b06ce2214453c329064121b637e86fa8d331a6443b46cd958241345524699a1da2a8c0a385f111220b9c34c8aa305f6045c17c821d21da17d42d48a97038a414c26486cd07520a6443646cd89b217c444888ab112e0d7c36688a6a23340e482246998d322a8a88bc50715991a662f8889105ce1a343868699066e0d7c44b90ef06522212876c5f1112217d42f990ed06b60d7c1b38897110a0ca41d94aa39546413455f46cd8b8212e426b85ff0d9a1ba438950ed8be2224445385c10bfe1c3c384869b21d9444e384869b2225445617382faa22717c48768890a21309ec58e5105870e17c48849104a21f17c488751118be223441af88e0a21f44244cd510d95722b042d5859f0be22a5c193830722122552885c397157d44261b3835f12c9441e19b8fc787163f1c34c510586c22552881c26d0cfa1bd43389101a0f243fe2a6858aa1fb17042ff50fb85ce0be287ccb4f09062d6287ac0890be243d287bc1cf070943d613c8277005203447f650f3838a041c0c850f1838a414a826c1cd2099069604485f1020e06940c750ef85d20d9c19b505b81d2416a876c33705ce21da875c2c321d312342c74ffd8e1a1c2c7e94b47968e21b230fc2e70c3d) (ReplayFast.packedGroup 6 0x6dc05f80d1227e091416f8abc848b06dc89f824501c2016c040869b0c92193c38286ed0c4218f4339821f14e62bc4019825d00dd44fe070825f053e409289ec54d0b2544ee0cb8090956f2cac5748afe848b03840db80bf01a2016c55b80810d36192432787050dda188431e8673048a097c12e82df15e306dc06980d115e2081c15280b9049241cc2a68593167519561c381db222217d40d8913b156e02042fa81db222206c402d81b7156e1a6c32487050c42193c3768673048a097412f864d0dea1954081819301a205ec8858af1166e09940eb8ffea2170344866837f15fa2bbc0eb910b15e9091607081b701a6034402d902500de0a7c15282ad000600dc5788245219a15342c98b2a956f038488881b701a22adc812829f054a2af48668aba956f4444068825f04ba2adc55e513b825616ac2cf8b1303ae0c9c8828b06a273020c03f808514e22c8c80c8b24a26f0a9c14e8b2ea26b034c068848109062dac5c285658aca164a899c2af1655238e06880cb11c52db62b2912b16d944c62108408a25f1534129512d870e0b7a895c0d301a215742c9506f84be2cda832c0d1018a17c4806824120fa2b5a812c05b20ca1b7c33a82410016000c812506580b618a4328906e848f4194123494d8be20d7c4a6512195c63eac570511b95ae2ba45695119817e034407080db15a6449c535511182e20632886cb2f060e2a8287bc5f1056a43da885c103037e020c19a830702f61a6c883d0690ca94106882899aa077004405c903b0c191a0636f868095e317c45788b1901164102877d0ef15a12ba61058ae8a1df0cd459550d184160a52360c6a50d81433e14d80eb219a2c041538b07072e0b7a866c0870be20a0413b509188fe419c58b9055856e163a829d0910171404e0278285041608a2805c63901713ffe58c8335165d3fce2f88ff29f8f022c1814f578326065c3cb8a7495d317c4045827d04f11d2e85a81e08e1b082482a470b80a64342384c33502f51bee81086308d37040c0964699866a099a347c4b90a010d8e07a83628bab17c42ea467780ce225a2eac1cf056a0e021b1d04d0b56167c81c8f57064d0bde2c78b3a843f034418741a58106099a0c6c23303ca1a64035821f0d360bdc8678363065241342d5859f20ee1be437f87090de61a3c33b85d5031a073c1938235059a098a0c6c233034a079434c806b0d360bdc8678363209a022402d85f50b56167c2f8818d1fda43bc08381b5050a026437d832706b63ffc7ac829b058641d412f8ae91632081c80546fb8d36069434c81e50466087c17b85f5011217c40c68fed020e06d414280fd00d6433c194836320ee1be4384868f0baa1bfc3798677209a0c0402d8235061a098c16486fb15322b5c56e808303860d7c096874b04d51bee83b86f70e1a1c2c1c48fd28bab17c44cd90fb12290bde82680890bea16ac2cf81c520a6446417b8320834b1a6c1198089034a07147f6905300523f1a0d2c21f0466413434d808903ca1a6403585f50b56167c1b190cf0b6e1bec193823506060a5c14881a5058e059c26c85d50dfe1bcc33b82628df717d40e78fff05760ad4148469b843e08cc0f2869900d61a6c37d90cf0652404c18681cf1ffe2bb415a825f15e140a604485f50be20acc16c80bf01d606347f6810703691bee119821f0d36022434c81e50be207140c68af303ea1bec809d11115e91bee81c830d15e2097c576469b8466079434d8229209a16ac2cf8029041240ac193469b811217d42f8801700a6013c0c78191038a06d217bc32706060a5407a83a91ead087e34d869904c208cc0f2806b0be241dc37d86fd0d560bdc10f90cf0652244c48a86e586be0e2a17bc233011208740e290531fda00a47e385f100d61a640f2904d0dca22dc46882f70652238234dc69904c20874119904d0112079403585f106c6076c0e28fed20a600a4372869b1f8e234448482f7065623827e3c5f50be20a6414b8acf856209ea34dc1e50be2250c489832b122a0e3c1af86a90d5e1c24358869b0e2a0cdc2cc85fe8dcb16ac2cf8321207240a21b1c23303ca01ac1b190cf065a250a1b1c1e5046601ac867832d06521a642f889df13760bde1af8fc6843f1a64130821d03ca08cc03590cf0652413404485f50b56167c2f89077043e1bec17382f70dfa266c46886ab07160d6c1938303220e0a5c0d28a8a843f1a640f2823300d6433c83b86fb0dfa1b9435586f70e1a1c2c37f86f30d8a1be4384869b0d1e16dc10f8261043a0ca402d904d01120c042d585a70b3e17c417d811702ce136456780e1219a0e2c1ad81bd06c60d7c88883270f5a26dc2a3854907ae11044cf9107221602e431d86f50c9a0c0c54f80ff20250c0e2f88302a21717ec2428426a20f17d488350cd89b217c43dd899b06760cdc1538269037a19ec38386610a2a079a567c233209a079418085f115320e3c07f87bb13360cec19b8acf054e4332883c26505220a5c0758f569f8f0b9c7de833704c23f1a867d04d0b56167c0b290cf064143ce2398b78959f070c7e98337150b1c3c4e6c7090d35229e02d80e10376078409690690cc50c3e05f82de846708cc542830f02a62afa187c233150a0c3c8798a44861f1a640f28233150a229c55a8abd04be2afc5678ab90652056c0a0830d152e2b041878389139943ce0ab8abe9593))) (q (q (ReplayFast.packedGroup 6 0x9140188aae859340541214245806244442d5859f0be2075c0ea8327154a2a5c54e824504be09745508a9b15d22a7c19a82c9047a2552164c03103aa2a74122825f154244ec8888a9703ae2a9412e8a9b15d22a7c19a863501020aac0e58a9901c206dc02d8ab30b4e167c2f8826d137219ec2b887071f5618e455584830171091601881d503ae2a942d5859f064e441401881d5153a18d48888a970102075c55282ab03962a6407085ab0b3e0c9c0db80d301a2016c16482430a9a19cc2c98aa11566153c5548fab1556120c05c86370c721c14383862d0cf6091434c8a9e8ce72a942fa85f3058e450a31ac0d1018a17c4100820704f62a7a164c03103aa075c55281cb0b56167c19385f50be6450c0ea803122222a5c0408a9d03ae2a9415586750dbe19c437a867d0c6a09144a68a9e848b44440ea8a970102072c54c80e101a243348a08a66806316ac2cf812b0062091455a8acb06b60c9c33f868920ca19cc183812b05912516241848522410b261ad91110be207645a28b3707520b2455f8944a0cb00c41228ab515960c1c09585ab0b3e0d6c193867f0d12016c071913b0ce641945c246738ce61a22832c081055617c48328b27066a21e2832c1b701a6034406285f104f600b4235900909062dd2344d1110d1119fe888868904ba097c18382ab036e034c068805b010219fc56c91192236081c19a836d0d3e1a8437a86ed0ce21624124913d15d519fe12f81cb0cfe2d141d48b3695970344095803121422b2a55ac031156a4194850c1cb03ae2b72832c0d1025600c455a8aca95e3105420e807295972d548508ae6956b0e1c1228031025644442d5859f06b60c1c19386890ce619fc55a4abf81020aac06880c500b617c419a8175164e09ec86682011502090406d803301222b2c33a4ab58be22a3e1af88788cff02fc068825f05be2cda339c081060e0aac0db805b03961a6c32786ed0ce619fc832825f04ba2b6488d894d840e1a624a5c6f50c9a1a6a344cacd03962ad2343c529086212ca324c36112950d961b0894c859317c44ae8367132509160188ad503962c4a018c2c9006209140eb8b12848b075c12286490cca1bb4344906f166e03841b24649848a075c83781b701c207840c98a8f048a075c88880bf018a016c56681970c921a1c37a8a8115fa189402780a900de00e48798b60951f0914070825d14ea189437a86870c93075c59b8365853e0b4a122c2450602075c88e8b44848b44440db913f06ca2af455f839704890d960db913f01c2016c04081030d36229c324864f0326065c38286ed048a188431e867314ea2bc41cb836494eb016c12e803700dd0d9653a879715e500c616480e1222206dc02d803106ca44fc5478ac1165e040c34d88a70c92064c0cb8705218629dc31080710f2e00dc57a4a8f86ca00c409585ab0b3e0c9c164818d036e0aac02d81030d36229c32686f50d3e0db40ba898086cb00c488882c901c206dc068805b15722c1c081869b2176229c3268a6f0326065437a8a890d3e400c8868b01054e0cd41b6403183b604ac88881d90b56167c19382c901c2016c0188ab9160e42ec537836503262a3c58385f50be6450e1da910ea277034c893c0d10b1d443602d90cd050a2c0c57682a104c200dc169806f21b740843434365a17629bc8888ab9059203840db80d1018a17c40f086550cca0d9419a86ed16021a2413d90cd04162c0c576826105a542ee8888ab901020b2407081b7032e078433286ed0c6642ea547c081036e034c06890cd0f2e2c0457682a7066a0814133858f0cf62c5c3839067201519560818081219e05ea018c1db222203840db80d301a2032c02d85f50be60c1c56091090102040c01881930362436c0f083b50cc6199486686f50dda2c7430886250c9a18f4152812f017219540388011083a10041dd84131699195605f80d1006e449c57a4031860e00c2164c5f1070e0b24180837d0caa0c1c86d8031a2122d4486191111582040c04081db0256076407080d3018a016c01880710c421c143048011077611ac2838b4f0a262a3a018c0bf018a00c4019803914ee442c5a54a8fa2222b0404080e1036e016c03886210c4a1c1437a86090cc600440f183bf151e2d2a884c0d1018a17c410082072211430e0ed812b2222076420e8b5121862d2c2128b530a3a141a861d1111582040c04081db0256076407081b701a602fc02d90c3025e1924382862d0cbe2a3c0f18513095a11cc85d8a76951f02fc0628195032e2a3c53b804d221711cc05450c381a6032c283851d16a613448618b4ca1b744442f8830106fa0c1c560810303b604ac0ec80e1036e034c065805b0326442c0f186630dea189432690db025e10742838b510a3a2d4c2688425169a430c5a5510b83b644442f8830106fa04ac89481d8a1b717d40ed91110362064c2f8830106fa0c1c560812b01c2016c0388077006e097c885910ca19f194c3838661212344a40f14655870e17c4164830106fa0d8458342c9870e038488881b700b619541228ab901021a6c324864f0e0a1bb431686210c7a424405c82c915da00dc037826116062c14867913b14dd0b2607080bf018a016c164806f006200cc5378797014e2c0c14290da8593444455c808101c20b24581879714de4506019913aa1232c4c0eb8b07071242445814245a222) (ReplayFast.packedGroup 6 0x2af489d82f7222200c47e3905d036e016c58e8b5915ba0aa40cb80b914ee18e43cb870715ea19ec34f467f957a44ec88880311f8e41740db805b154e02e431c87070ca619ec0c6867f038e072c5618a8b15de05ec3598b2695df00c47e3833520c92b0e82e8ac30302040c5574ac3866a2c9a545c18d02ea032c06881b7006244447e3905d05ee2af489d8aa700b602e40c6867f038e072c59386390e0e19ec1ad8a8b222200c47e3905d04ce081457e4a8b8b56167c44b8f77064119fe88880311f8e417455e81b700b644ec55380b90c761bd432686370e0a197c33f8ac315162b5a561c67f222200c47e3905d157a06dc02d913b154e02e431c87070cf6194c19a86a18d6605ea33fc6a1222200c47e3905d157a06dc02d913b154e02e431c87070cf6194c33f86bb866a0604359c00b04cd19fe33f80311f8e2c92350d11100623f1c82e8abd036e016c89d8aa7017218f437686a10c721c1c33d82f702ea1acc35d8003006e099c57746bb8cfe17cc35d853303aa144c0188fc72222417489d8aa7157a06dc02d80b90c721c1c33d817505ee18f437686a10d662a6c572911100623f1c82e8abd036e016c89d8aa7017218ec37a864d0c6e1c1432f869b03ce0c0488246bb8a0e1aea54dca9f14f22a6a549c05b025d29e610282668d7744ec55e911100623f1c82e81b700b62a9c05c817502e6064c31c87070cf618341ad80d3019603142d481d915ce06540cb8a93020a1aec0a18a79098e0f84235802f040200441e08267164529e605f80c501522a0235dc0311f8e44ec5538abd222241740db80d1019601540268a710d7629e2359c0311f8e2a9c0db80bf01a2032c104910a8cff44440188fc720ba2af40db805b22762a9c05c863b0dea193431b87050cbe19fc0c6910d1646419456b90bb0d662a2e8428b268d670f0431b87050d660bdc0188fc7032606543cb8a8b15de013401b90ef15862c7a886d13b031a44440188fc720ba2af40db805b154e02e431c87070cf60cd4133913b031a0cd488880311f8e417455e81b700b62a9c05c863d0dda1a8417b80bf01a2032c1008fc7154e442e1288301225a0db2879c0bf01a20b7235dc05b017218ec37a86bb0c721c1c33d8421077a10242a682530402099a877c0bf018a442a842d11100623f1c55d81b700b6421285dc0311f8e2b5c8888abb036e016c5388197164e42160ea8a9f0d3619541ae81e0954f0a9c899467f957a44ec88880311f8e41740db80d301a2032c062805b08ae119c235846d203219fc5958b1f055e2a9c05c467f877600b433f4aa78c761bd435d83bb005a016c210912f081119fe88880311f8e417455e81b700b60a9c05c863b0dea1aec06880cb154e072c897867e954f44440188fc720ba2af40db805b054e02e431b87050d662a9c56f8039158710841ed4aa7854e2af488880311f8e417402d8aa703aa2b345b0908515012a9e1538abd222200c47e3905d00b62b0c5538a67152e421601c9092958744440188fc720ba2af40db805b054e02e431d86f50c9a18dc382862101a2032c8428ac30072108403850858d360c041284abda2760fec0188fc7222206dc24286bf15a22cac0578b8516f640645ac81cb03aa2a0c19a8aeb1566065c32a48e3a1422d540e48ae68d1340045a242f780621a2417b8b2f1ff644ac59c42f78d12034c06888e320e60bda546c2a7066a003c13648e3a22200c47e3905d0d122c6415381b700b602e431d86f50c9a44443448abd00623f1c58c8335036e016c2fa908515b22cdc0ea8aa1020604b432a8301032606540cb8a8d14e6238c1489002a10b072c59b468981a603442c786889693016c8424945866a266a378c48312891a2634486f115d6072c5c246f180b6444401886891ff63f1c3398b490de119fe06980c500b62dd47d5846b16d60eec1e2867e969341741198b4915ae41960e58b26969306dc19a8b4904d619ec3838639017225164a2848503962ad280acfab16e92d26241894b817218e4383867b04d51bc68508b548d3f00c47e38b1d2222417410282688d1300c47e380d301a217d42c78ffb0ce61a241c482cd16b22cf45ab869f04121bc234fc03122222b047e3905d036e0344065805b04a609442b1830106222d34552848520e11a2601880d301a2163c7fd85f30bea076c1da8fc70ce644442f88689202a2b445958acb052208240188fc7222243bc56881b701a2032c02d825116920c04188836d1566252c34f5015a21e44440188fc720ba06dc02d8587017218f437686a10c6e1c1432f830106da08cc4ea817503c11a2688880311f8e41740db805b15822d642c380b92012098431d8af50d121bd44718aa50c9a0c0434d46bf8d7e2dbc2408b76a0232d540ea8aa495e318dc05c4acb87120cd4464468995ea2cf418888e28ce744dc1508b1c8063034c068858f0061091659c855b166100c601881d3048a18d631a82ad055e2c1a31acb1705562d62122c245170a18d401881d3048a44445898b55159a19cc59383350d122afe2418485156b40445ba46898ce62c9c1039111159a02040db805b017218e4383867b04d919fe8988b608ce744445668081036e034c06880cb018a016c2f8827b005a0804105846b15fa2dd412e803709060b2405c854d0a9e18dc5b587050c422bc231ac031038e09140708ae68063)) (q (ReplayFast.packedGroup 6 0x19ec5898aef129a2c9a577c179170a120c04081c100b60abc05c8aef0b2a2cda577c6370e0a18b404082b1219a2b7e3848a8082e705cc0084ad3a0ea2c12546c08d15192b0e075847c951b121c07c86a18d4211aa53cc585211a05d442a4a73815e2d62533c05b162e2dbc59d8b6304be00e421080729297023401885f101b2038c06d8b2704f6007c06b8487166a433453f470980660252378c0c305bd1896810867c82f305e4040805b16f21234312829b056e0b0415e8b3716262c9c103825f22051ace1cb8b448d0f038c06d8a728cff097c164417982ea05e434386b3058619fc5aa46b3955e00c42f8867f16aa0e141c08301070e229c573902f16891a8601080d68d0f19fc5aa82c321ae2d1233fc335164e0af4312d0e916f1185e2f8808b057a09ec016849308d5104e14d858e86ff123417bc2bd0b1d00c6018818c80873f1c593403180860bdc0e580311f8e2c9c0e48b55066a071c2d5859f0be22dac1bf8b7d1eda07bc0f8899b136a441426e8321065a26ea1bfc1cb16f2034c05f868682ff14a4259404385ee072c02180db01c607b45ba817f166d07b6540901916f105fe0188fc70086036c17b81cb164e07245aa8335038e2abc08180b12222417406883c1150205fc57e879703da0dfa17bc04301c603840188ad905ee400456d42f78086038406d8a6b15ca406457180311f8e2b5c2f88add05ee0cd41df8adf08e6269217bc04301c2036c53580311f8e2b5c0718ad90162444482e8add066a2b9c0ea8a99020605fc5698209051640720bfc05b006e081430b826c8087063433f911100623f1c82e81b701a6034402d804302fe071c0e481cb0e121acc05c86390e0e194c33d86c705ee3eac593894b0206060419a8b5485ef2aa45908b4d02060cd40c0417f808619fc88880311f8e41740db80d301a2016c2f8841303ae0754384913b05ee18947d586a102fe194c383863914f202e20bfc17d02fe040c19a8aa48d43034406980310cfe075c38491111f8e41740db805b14ce1bc405c42f7a276104c0eb80430cfe034c2f886a105ee238c7d58a798caa43e2471cae10d7e065c85642f783261a8406880d3006219fc20981d70e12075402182f722223f1c82e81b700b602e431b86390e0a1c1c31086530cf61b1c4718fab1296040c0c0833515ba2d3c861845f000a01c24a5caa515562a3422f48e3969a0cd453c46a1a276034406980310cfe104c0eb870903aa3f1c533894a882700c47e3841322760344069867f0e1202bc15482f720022c6a209c03105ee19fc359804322223f1c82e81b700b602e4350900111c63eac88880311f8e41740db805b017218e438386c70c6e1c1431080430826117c5a0441381a6032c02d83bb000a104c20e807091c719fc59f46a18c721c1c363905d164e117634f8b4d1f5611745a7469f8be2195619a89b0808719fc88880311f8e41740db80d301a2016c02181c903962d543848b270d6602e431c87070cf6099e19a826a808719fc01881b701a6034434f81d703aa010c38486a111c618947d5856521f20cd4553865504cd2a9e5598483155518960ea81d70cfe44440188fc720ba06dc57090cf0c49238e7e38b210aca299a384c709054e0aa45a6856516b11c267e38b1d1642159455346a180861a7c88880311f8e41740db805b017218e438386530cf61bc4350869f00861bc431b87050cbe075c0db833521222b72378c63b0dea193431b87050cbe075c0188fc7163a421456b462595522c845a681030e11010e471913b0086099e3788aea808700c47e3867f14ce02dc0b9817503260bdc888905d01a602fc065805b032e010c24190ad14fa2d943cb8af9006e0814133867d0dea1844312801100e20eec20e84128087065c05b817302ea17c48028a8305162dec4d2826b15fe010c33e8abd8dea1842533d0bd09062caa471c69f03ae00c47e388e314ce2a6e5538fe494cf1a7c0ea81750cfe0bdc88880311f8e41740db805b017218dc31c863b0e0a1c1c37a86210cbe19ec363864d129629e47d58a6721422b8c545ca8d08b5299e0ba819303aa075c17b911100623f1c82e81b700b6065c533869b0602141c28981e7222200c47e3905d00b609b48828003218601c2533ca670f2e2a6a53cc19315c2065c53d879714f22bda4a5d11100623f1c82e81b700b602e431d86f50c9a19fc06880cb16422a7c34d830104ae158c59448e38cfe00c406980d116da164a34fc67f222200c47e3905d036e016c2f88b270d661a7c0ec88e3015e0aa405c86370c761c1437a865f0c9a252c5578aef15cd252e88880311f8e417433f86b3036e016c593869f03b2238c05782a9017218e4383867b02ea09aa471c2f7006244440ec90010cfe034c0688565167d1a7e018867f0d3e1ace5b5913520291a7e0188fc7164e074c5aa82a7066a444482e81b700b6252a33fc18d0d3e19fc359469f8d3e238c33f8abd227644440188fc720ba06dc02d8ac301722a2c0eb8fe5963a0aa45ac4a8b80623f1c88881d9151602ba561c67f036e18dc382865f158642448504ac38c761bd432686370e0a197c47182f7006244440db805b0be207648008adb15862bbe0f08fe50d352b0e55788e38cfe04ac0e990108d3f19fc34f86b383b6238a34fc69f03ae1aca545c2a9164d1ace34f82f70d1200c234fc1930cfe) (ReplayFast.packedGroup 6 0x2b9a5adc2a5201919f633e8b5100622bbc5aa4abf94e62c1c4d7c5a70b3e0fec7f2467d806219f423f8511135d238e23f80310a1a02c40b885f50d7e2d9c046846720323d8c7b4851d094606c45ad88e316d2109441d49af935e2afc5c249af88fe415233ec9af0cfe02c42d3859f0916125424c867d14d63f9458749af962626bc82a80b10be2418432a8069006241965bc8b2701f24052830c0b10b4e167c2b88b6b03022e124d7d0250c6a26bc5b5903d89122de24d7c5a70b3e0fec2b88b130382020402d80b90c761bd433880d5019202c42f88b850a9e26bc19a8367164e41f41245025891a2de280ec7070d8d405604582b101ad40160468466a003016c05c86370e0a18840398003059129be580861314dd3f962b881818a9e28c2059ca770c262c72006c1c10162020400683c103020cd40f640b1816200c405985109edb2d447b48adc970305c42f881b90c162b7418c838496e703ac5b14b6d9ed240e45a8446b811a11aa5b2c86f01ad02ce0588a6b016602c424c8a73092a122c2d3859f16a22d9459a8ffb161e15c42a7825f11652d9601880d50be202cc058848b16a20e041cb8b4282e7161484640b3816200c40b980e1016642747b48ae19fce2b825b0c30712a929ae245849516cd02ce058817301c2036c535808701c62d7c5ae833501b200c40598b6116c7019c15980d6816702c424880b294d729fc7b48a6a96c30fec2d3859f0be241542b886b31ed22bac3448ad48d671acc5bd4b5f95b23da459a4b5d95063da456b861314d52a0e53f8613164922465958613150502ce0b980db01c602cc058805b091619f45b88b3514fe0f043098b25066a2a2c38386b91122161420448918be201b44484a8b8cf61b1c54546b387f6169c2cf85f10d662c3a5a4c08d092211ac1e283bb00621434233833504ca17d42f890551692406428e84a3052a232c5acc42308422d7a5a4c08100b62c3c59a8b5d040e097c01c842100e618843828609002204040818a91155a05045a14173816200c481e81729587023423583c50042119c1598a8d1586035a0b9c0b1006205cc23f85108acb0b042b24b418712266a588c03108fe143428981c100b60fec24086bf16222dc47b490e915c60adc1608b33161a097c1c48077216a079a122c05b0a9a0b2412f824482670704040813282e702c401881730a212c462118b730a3a2dc20b9c173054e02040e0805b017218e4383867b0d8e2a2c058848b16e12c2606180d505b92a2e0408a8a95ff0b042c74af9893241524a5c5110cfb122c24c8b7a82e702c40b98031207905ce058803104ce252c05881730cfa19fe01885108cfb3f1c333c48b164905ce33e82af038202c457e81730cfe02c40e080810cce2bde0188fe71615199e157805b017200c453d808b006217c413d820104163f9c31b87050cce2cc457b825f151300dc111467f855e02040e0805b017218ec37a86710c6e1c1431083fb0cfe2c3484f8b3304be090c001806e8cff020402d80b900620f0433f8b0314da29ee06a851094db022c31c87070c1a18dc38286210102016c2f8827b0402082c576803704c200440398101084610845448b11098a2c2233fc08b00b600c42f8854f0a220354245827b166a080433f41738116020402d80b9016200c42f882b115d2184c13d820102e63f9c31b87050c5a02043848a7a82e7020402d80b90c721c1c30686370e0a18b4536803715f22c3453783c102e52be602d854f04ba0b22536c6390e0e183431b87050c5a020402d8af914da0f04019817382e6024257ec031164a2bbe24585108cfb02c413380310cfa252e7f386be8cfb2cac0458303162e0d6c31a81c1010200c402d80b90c6e1c14310867d1676097c4a58fe716dd252e018894b08462e045bd8adf89162ade28e850c9297022c018805b0be201cc01980370a222a0c57f80d5210119f631b87050c422cac0458303162e29d455b4675860e4092336c2a105562c0a133c03102f107b6591837f16e105e624c85108267040c1838132816305e40588fab16d6099c0f6826d16aa18fc83081b920f518fe5c2867505521214040805b040e19b42a7906f059109b60f68081038209b20f6c0db03d909b65c282a91f562dac242805b017218dc382862d16f2406456f426782f22e140588fab16d612140468081164e0c0c58982ad0a9e09b431f8b550382099a136cb270162038c4a582b1166d099e0468303162609b47d58b6b04ce41bc5a4426d9f562dac2108b611ec62de2133c03105622a345bc40b182f2020413380e101c6036c5738b37150240e45aa8613164e0cd405882b31eee2d12058c0e3166e036c5408613164e2de40588b851626081c136867d0dea19c44a685850162016c2d3859f0be241e44dc806d0ad210cc4cf494d96262e142d3859f0be22dac359c5710d13153c4dc461385624332133c179170a2dd4241826716aa184c33acb130d123fea309c179170a18fc593808102e217c43368b3704be184c87088908cdb00c42f882b50d660e0231fc0810062016c2f8808b06060aec589827b070a0e04156820104160c041c38afd04ba090433a866d0dbe1c1431f868501720b4c0dc8b3720722b9a133c179170a120c040805b03820abc05c86390e0e19ec4a68fc704ce2c9a4a6c179170a120c04081c100b60abc05c86390e0e)))) (q (q (q (ReplayFast.packedGroup 6 0xc4181837f8a222d52181c41306fe0c0c133863f016200c42fa85f30be20cd422c8f69076a264c1c48ae088b317c40588267066a0c0c589825f1119104e1bf8267000a11fc0588171006217d4240841316aa2d3c2868f6d1ed2023480c8f6308ce147425181b114ee2d640cb883a88270014240863f01620cd42098b491621104e13285f50be22dd480c8295119d0dfe133803116a24274002847f15fe12045b88b4916f10c0e002847f15fe18fc597826700620c0c5b68b308607001431f848116662d2459b4267800a18fc058803104ce0d941bf8303090a120c5618ab4860717d42f98a7316562e1404583031ed22c5c1da8aeb04be0e24449437f800a2dec5bc84850906238c7d58b7086cb41cc59d4267800a00341338b26801b11fc17b40058c7e02c45c08005001a3fec56988aa84db3eac2b8400da1ce00165c0863f0162020402d81ed000a3f1c33980b90c721c1c363800d08ba07b4040805b170218fc0028fc70ce602e431c87070d8e18dc382862d016209b45a88b3f169e40643848a7684db091c006c0051f8e02c4592800d14d62c8459480670866158c20c400d801a00140188fc7048b1444593400d800a3f1c5928b1d001a07b4040805b170218fc33980b90c721c1c363848b04d900360f6808100b62e0431f80051f8e19cc05c86390e0e19ec32982c1001a09145a8848d0b2615745ab42458162020435d400d85823f1c592848d0b261574594400583da2e04058808100b6003431a80b90c7218ec38386f50d8e19c41228005048e2d445a68b071f56097c5a7907908be15341df850b1695091e058869e800b09140f6808100b6003431a80b90c6e1c143108b81016200145a88b4d20ea2c1c0348fab04be2d3c123850b169600e422c4247817218e438386c70a9a0dfc1644005848a001457b8b12800b09140f6808100b6003431a8b810162097c1b28413048e033406a854d0b0a2e0412f808100b602e431b87050c423fc45b7800508b301cc20e841886cb02c457e900c848f02e431b87050d0a091c180836505a5104e0458b810be2104a122c1ed0102016c0068635017218ec37a86711702091422c8335160e29cc12f854f20f1116605885f113610916058800d048a07b4040805b0c6a02e45c084591602193433f8b128c9b03542438a6d07822c3222cc00d03da18d42cf85a707f615c40588181016218fc12283fb0102016c05c86390e0e1b1c31b87050c42299c7b18b3f16ed104e5b4827a848b167c2d383fb0ae22c3c0c08b7a801b07b431f8081001a3f94122913708262a3458344138102016c05c86390e0e19ec32980b10d7509160f6800d1fca091417b8b1c848b07b40068fe517020a8417b90bd1602020402d80b90c721c1c3638fe50c7e02c42c5824506ff003c22c41ed838206e47b68af2801b00340f6863f226e2e04058808100b602e431c87070ca619ec1bf86bb160d0dfe31d86f50ce2123402d825f220107b65c080b10be22c3c3268b50801b2e04058808100b64004246837f08262c740e080b90fe618e42108707163e194c3638f63001a11640f65001970217c45878b2516a20aac04582bd04f607045b4c20116d126be7fd8b03135e2cea5c0c63f166a2cdc245867e8c9b097c3264ad384be2b4a5b6cfe7166d0016040805b017218e438386c70162001422c4b698102016c05c863b0dea19c4058825f201209041808364951b081c122858a8fe70204580825f21fe400233ec6c1080d193619a888c8c7f02c4018867d00ce3f1c159863f08fe2a342c78b6914e6120c3f9864c96d302c4018900d15873f9c4714a8d88fe0acc1fd84810c9a2a3482a86be8c9b2b0c5b8463f8cfa0acc018863f03822e0481c8b6d15e518fe33e82b31f8e019c05880810062016c2f8863f20c240e41c08385070e0c0418c8b690b1e02bc80e82a9017218ec37a864d0fe641ea80ec031164a2b5c54f80f90206035c4538087032e29c25b4c08100b6407483782a9017218ec37a864d20f612245b4507b80b61a6c55650618c7e19f41598fc700ce02c40188a6b20c21fcc5a84a6b94d6403483acb5109122d32837cfe516f612245b7501d964a12245904fe5891a125c5b3463f8cfa3f1c0188fe5203a4154288863ea03b3f9433e8fc70162020402d90e5015e18fc2458491164a2dc415480b9167e407431c4fe58cfa0acc7e380b1010200c402d90750b1e2a6c05c86390e0e1b1c7f2906ea0eb19f47e3808100b6439454d80b920ea2d442458b54a0eb18e438386c721ca19f47e380b1010209b42458491167e2dc2837cb51151a2cfc5a750619f8e02c40188511201b17c432a8b269fcb18e438386c70cfa3f1c018851104db02c40408b2704da2cfc5ba4b698d362aa259fc3c108bd18fe31f8b2695e707045aa467d806219f4579847f20aa0ad405784850906427454686bf1fce2dd2579c67d01622bcc2f882b500620e041cb886f16861fce07c87f301ad2bce33e903915e606e45b48ae589162b92579c67d0be20ad40188381072e2bcc59f848916853d5e01882b50be20e041cb903915b52bce7f2867d015e17c415a803107020e5c58280310cfa0ad42f8838506020e041cb83872072020402d82ad0a9e02e4123863704ba1c1456d8af30cbe3d5c0f04fe5806219f415a85f107020e5c2468b42848f091c05c4b698372) (ReplayFast.packedGroup 6 0x18ec51f41818be200c406880c502ee09ec016859f0baa010c06980cb0b4e16a422f86c70ad2105421b842f098d05de0188459039616ac2cf837f064e010c05f80cb02ee060421a84670b56167c19381770bea17c40d88653066a4414419899b110a29a2329cb0114e22a7c56b863b860e065c41644598b56167c1bf83270baa010c01880d1018a169c2f8845904f600b431d82450c7f1b1c2b48f648c77169c2cf845f0d8e15a431f4459964e0cd422c86548bab44ec018444782c614d428342678a0e01ec123c4f90a6906063388b24808700c4021859f160e034c82a8a73169a153c0028a530b4e15c42fa85f1030226e40ba8b5510aa2cf40e58157035d02ce09590108087167c01880d320aa169c2b885ab0166010c01880d320aa167c2d3857120fe020405f80d1019603142fa85ab0be20dfc19384470396194c123826515d2184c13d81b10402099c31d8b0b153a2b545378aed0782040c0cb803d01ba00442ea80908c7700141838a430c762ac2133c00504ce292c31d8b1484cf199c133863b2161199e2f8895312fe05d44154267800a295c51f8a470a9e065c41542478b3e169c2b88177048e18ec1338b148ca7167c2d38571000a298c31d8b86888f16ac2cf837f064e010c01880d320aa169c2b880bf0196091431d84590d3d0dfe01881d5048a052c5a240b3961a2ddc84f837f064e02cc555437f83aa2dd2021c03101a641542cf85ab00860c9c3334267860e19cc19a8a9e848f17c4133833512a905de0028a4d066a194a021c03103aa2de2018c03100863f9c56640438062010c5688ab9158216ac2d3859f0ae22b142a78177064e2a5c059c307131100c62f8803101160ac413d801f000a111c52980f101ae02cc1fd9074816700c4132844701662ba457a803d160e017c02190f9169e020431a85f101160ac413d8201169a0f041bf8aa5020606fc008860d0e0e18e405c80dd048d0dfe002837f14a5111e02185f10062022c158827b003e00642d5859f088e1a1422f80f106fe035c19386b70c7f2ab45bd863f21491b1e078801f00321aee21c807a8d6f03c4208807a8d0b03e424480d686ff00c404585f105620dfc13d4447808617c4018808b056209ec00f85ab0b3e05dc19384470d12199e2cf85a70ae22dec3338989161e153c5b344478be200c404582b104f6007c021868501e2035c24d85a9003201ec7b58447098d1a7e2cf85a70ae22c545c290b113111a1622f8689048905de2cf85f10062022c158827b0052007c2d586850d1205dc22f468981f21a1e24580d68d0b17c4018808b056209ec1bf82448c9b445c5bc463f860e2c3a2eacabd0c610dfe014801f0b56167c0bbc14b063e04ea058d053012900c62d3859f0be202c4018823303822bcc5838a731fce15c45a681810a9e05dc4dc403186fe2b0457c803086ff2be457940b18162010c11985d50c7e1a14326837e8d0b16ac2cf83270c9a1a1428884588c9b12543264685866a195231fc0430466167c00285a70be215c431f8a53160e2d34539806301e2153c0c089b902ea2d5459e885520be01ec0b1815d159118fe2ea8043046616ac2cf80b1064e18fc288848b0ce119fe4118361105d19ce2f8830715521a245594671866a1954333cb0f060e2ab232ac5f112a9194e00285f114962d8452145d5808616ac2cf80b1064e2c745808a9f060e099c7f38b2688cf011403d42678b4e167c590857104ce262222ccb13060e2aba122c00514bd02c61228459046617540a2824508b208cc32986551fce17540588b551fce0fec119905d0cce2ad419a8fe707f617c424187a915162b9c383863901720374540909d086a119a333cfe7170919562ea81450b3e169c2b885d50bea17c432a8b07169a29cc55f854f137205d484488548cab144431f46538b3e11642d382450baa19347f38571091617c43298b07169a29cc2a78181137205d484588548ca70cd4359909c8c9b40f45aa863f866a253231dc4490afa3fa403d45d5800a169c2cf85f11496294c531833514be3f9c2b8868914ad116622c8145222e117a22cc45920a9117e0028a5a848b117c1224467808a03c4032807a88bf199c59340b181620a9c1528b06816302c458e445988b2030c22ec2b705bd11662f984990bea0ecc002814b14bd104e06b8499166d0c0e2ea90f7072e0c8a0c6d1370ce62c62002c0050319099e595854f160102c61558b0080db1adc3104043a1ca4152018c1c3155e41345664005806202c400280d901c2038c02182670d0e2b6459a8087060626bc59888ab00da104c4f84303858612348178b6484cf010c00280e11ead010e002804301c2091e7b68b5483032c1c53985a70b3e15c40c08b4c8087091c00280e301c20c0c00280db01c22d74021800501b629bc0708b5d04ce224401880b108b211745b5806920c911762d3859f07f6153c2b887ef20c91166058800501c6036c13384590b4e167c244857103022daa22cc5f1166a2d4432a8a82882710cc59c426784ce123482a800501c60384181cb5f166d099e00280db01c6036405880310be22cd45a88a7f15060adc19a80870f46439406b4005816218fc0028267060602bc7fd836520ce097c455430384ce001423f90d284cf02c42f882670caa001418190f914e62d547d5848511c50c0e0028303058240b2181c00508fe)) (q (ReplayFast.packedGroup 6 0x2a840de80e5071202e431b87050cbe07840c98aaf03a240d21b1c0ff025906460c08067001a413404485ab0b3e17c430981c5032200a4892832107520d8a309c18105663f1c033800d209a17d42d5859f0be6184c1d983212052225c31cc29701d60b7a309c00d02e207940c082b30c2603c4233461383020acc22f85d581f2119e19482de888f02240e88688886f17c4567440d800a29421bfc047011217d42f891228303003482685ab0b3e0c9c0c042c580ba017c54e418182e207920b9c1d114bd0036119800d167a00341628172801b06040b985ab0b3e0dfc006815d028a0c84329400d82e60dfc00685d486ff05cc1b2c655048900360b9800d0b56167c0c08365028a05741908653001a05cc1bf836581ea0acc1b282de86ff05cc0ae81fd0a0e2d121b2c005075229420c0c00d02e600147e38a4d02ba2c6a0b9c00d1f8e019c00285f5081a05cc529818101e60d9403d80470092011482f829114d2206a1b2c00514a611245ab418196a205ce2f985f5081a0ed40068fc70be205cc5998ae3086e2c8a0b9c5f30bea10341da800d00ce0d94223818101e6119c19a863906fe003420685f30bea0ed41b284470302119c19a863902e6021c1b283350c7203cc7e380670bea169c7b5807b089215145c18613052202ac25185068c27082411741739f8e0cd407980670b4e167c03d84490ace05cc2fa82950be22cec5658aea88cf03cc2f985f5076a3f1c0c6806716322cac56b83890c7610d42338ad70bea06c43098a708c773f1c58c8ad707122c9c0728483038241745908061017218dc382865f0c76141a133c48316f50606006840d0be617d41da83651f8e2c9419a86390302099c326c0bf01861442133cfc70be617d41da818100ce099a0c0cb25066a2cdc57383890301111e00682c121d2111a31cc5f1008e011482f8a691065111e00690e315fd0d967e3800506ca293a206c00d000a19c42068a530c721034006800514a6111c326440d8ce20034002840d14b218e4326840d000a2964223800c881b19c4326800d081a111c31cc0f105663f1c2fa85f305be0b741d986390cda0a5a223c0f1056617d42f982df088e0eca206cfc70566019c00285f114c6293424183350f5e2a2c38386b908be1a240ea8a43081a295c0028fc7149a0cd40b9856314c1103624183c10be21ea400285850812103420e84d11ede147452e46718c9a003415990de8c9b0034159864d048a03c433882de8ce7120c5c2467181e20acc7e385f50be60ecc31c8b790cda0a5c16e466d81e20acc03385a70b3e011403d8329089210d42b382568acb125c2b2463980ce0ca444b400d801a08ca018c08b1eb900360068031167a0b16002815d14a500c6006803101022b740dc82c521f22d5c5978add01ca2c1c02f829f017218e4383867b000a294c0318b5101e61124338807b163a00543364671853e42fa336c0f300c617d42f8844920c601ec00c8045053209e2162c2c516a9164e15e85928ccf018c024807a858b12648938510801b00341628f69168600341628f690c7d19567b4845e8ca717c419a90408c7f057422f4413892a15c2162c4130019010e0ae8244801b010c2f985f500620ed400681d50b56167c1939105221d0036018800d166d06062f8899a808717cc2fa8031076a19b40e0808100862c345998ae3071203940c08b75058a144423f863e858b2b8c2fa8a7d0362184a0c0cb3315c60e242f985f5076a17c44a28b22808700c402182c5001a06043298ae50a21194e33686530a22122c587465381ca0e240e080811296120c288863f80be022c2f880d5091609dc142900904b62bea31dc51303cd0036018800d0c7609145738b1301ce01145c285f30bea0ed41c480630c7e0dfc5bc463f8b4e167c2b88b6b0a9e277231dc5f30bea0ed40d88ae707122a04309c197106d0b1659b851109162cd20c0ca7b02ef022c2fa85f1208609da021c5f30bea00c41da800d058a010c0bb836500c6060404380e701ae122c24a8b25066a184a0c0c17715de00c400685f30bea0ed40d8818102ee144419a84950c271acc5b34365800a17c45268437148d010e33685f116062c647ff836516761ea44cd836115162cdc383866f1fce42e4598400d801a010c15e90a6801b17d4018804301160af42f8827704f6082c14c800d01d2007c06b84990827184c122400d8062010c15e90a70bea022c15e85f104ee09ec1058299003e19b40e08081000a0034209849901ae039c31d8a4e882719b40e08081082618ec073902501ad18ee0028a4b148e42ac524805f07124022209c005149e039c2094043a276010a1bfc43500f5010e021837f08b23da4309c15d168917562fa85f302ba0ec222ccf69048910de19a8b4086ff010c246851102ed060658c8a7115ae065c1c4883682f318f405c41778be617d401883b50be22c9c19a8b3716822b9a059d089211d010e0bc8b78806308cc01880d1018a00142d3859f0be2010c0bb8a530baa02cc58e827b005a1b1c2b48f6516a102ce0bb85d521f218d40188b07221200145298043036e02fc06580b3030242841bf843508ce017c0408a7701ba43221bfc17716a106060028a5303b2057459e41778baa010c01880d1018a17d42d585a70b3e17c41bf832708b2072c0bb861304f606c401681810c7e00145258a43148e) (ReplayFast.packedGroup 6 0xf1423e4a9580a608ba549ca95037e2a4a54acd9b038607046854a4f81ee293a549c1c11a852a36204806d00e52a2e0e580f70d0d2a0e0cd809286db0a841c4836c9503037c53fc03f016129ee01c8421081201b40384a7994ee3a7c2128e9694ef10842118e9a94e7030c060858e94df03c4536c04b1ef129ae0e1830702591ede15282070f6d112e024844b00f529a606a84ae8dfb111437e4a6781f20b721e7c3cf079a16ca1d6c54d082d0e9e1d683a70bf1298e244841494c30c041c14a5f840629d454a824094bb03e416f4a5b80ca074c06b4a59874617e252bc6fb012529567e1838a94a703e42574a518552421a527c52303fd29361c182eb1f49292e15a82de86e70dcc06b4689856a075c3444a4783ae28fa522c1050275290e317866087bb00cc0cb83dc948312541334a3f85863e4a4f8c3c313bb12547cf49b981e63e1a4d7c03300dd266e0cc811a931312247cf497f85f225567e786a907150c960748324929b030405f8380851f0a3c2fc494b8bca15342bf4945873617e2471c55b0b21233e1e18f9e915700b41fc41199f7a046244bc51d09652246161859087930f24843488583ae1422437c3c304cd20ee0c9811a905f0ebc20dc035083520ae24482669047106c03847078e0e18c240dc54304551fce076847301551fbe20d806e8f6f024c84d82688c8b18c41e4c64502350f1e1e483c70b651ea603790230e951c2616183828e0f408403747058da6145237ec5e50afd0c967b984b2863b0c742d28324816301fc05842c980be0b2230fc5bd0c3d162615685888deb0374849461980c21862379c1bb20b11a66041869882670aac09946ed81ea3e021b1c1bb06c51aee03486ba8dd706ec54946e9837644fa373c07f0e111b7e152909880e7016c039406f80b601ba03ac05b00e901c602d807080ef016c03b417b810205ea120c05f0481025603f809484d3020c134417d810205f2204c0610811116e042845a880f0184203440b80c2102a124c05f0491090e02f8242825f0174097413180ba04c2096c05d0259024e03f8092812f01fc04b426b810609aa36ac6fd0dd51a5e37e869680231bd400846d18dea1b42322c6f50c891ac63828af08c131c1430446af8d621aba34ec6b10d391a4e35886928da71ba4373465d8dd21972362c6f30d891a9635286d48cd71b7c33546b58dda1b4a332c6ed0cc91836383860c8cd31c1c35a46118e0e19a2008c6110021183630680108c13182400843dd81c2016c1ee47a380be2d6a3a5c10300ba4142366c06722491b262e48fd88d8f022c7db46bf80ae3de235cc0691ec11ade07b8f82815b021c05640ab810e02aa128c06704a11196046846488d30234234425980ce096212ac06704a9094e033825284af019c12b427b811609ea13ac08b04e909de045827684f3022c13c43458be20d1220ac069082904ee032813a8153021c05440a7810e029a03dc06300f50d2e2f8834a868f17c41a343438be20d0a359c0891e9d062e044818a831302240c4418f8112063a20bc069082d106603484188167115c05946a3800a42ba34fc3cb1f311a6e0248f7a8d0b03cc831467d800a298a33dc00514b919c60028a588cdb001452b4655800a2952329c005149d193e0028a4c8c8700145254641800a291a31ec005148518ee0028a408c6f001451f4613800a291223fc00514a510de0028a608837188c383864302350f763a5806e876f11cc25743af81c6428a1bfc6051f410d9606085908607070402f83070d35099e034841a83cb072c288419181ee12ba0b9c6df0d4502e61db85f7075d02ce00685ab0b3e02cc82683028167003415a80b3223a00342f8906d070902ce00690390b56167c05c886f0646074c0b980f10166022c21b801900f605345648b44816705cc006859f0b5602e419181d32072169c0598b451fce2be42b880af046617d40d8813f14d229e442640b381e200342cf85ab064621bc81c85f5016600340e982b501e2021c06b8045207217d42d585a70b520a2c09f807b043606bc09a802f0152103c1ee83d483031a943644173881a02e600685f1056a0e5c1878380801b003405c81710b56167c826832103c9024603f80df007a024205cc0b902ba0d9205cc00d000a06040b98a5302ae058c5a99113001a05c43668add03222cbc0728b4f010a0014529837f037601747e3818d00ce02242fa9035036a039c5a8807b1ed610d420e826716962d3405c83bf09a219f432041738302019c006800502e629640ab816308fe07445ba447f800a29641bf85f5206a06d4073807b15922dd20b9c19103023f1c0c6800d02e6055c0b1861308fe03440e8913515ce070c59b80e50712017404280890be218dc0c78193206d18de02e808500ce00a407e8251060204b432786ed0c7a02e40728b3688ff00340c885f51f8e06340b9837f00ce022481a81b501ce01ec133863715922b9a133c06708fe035c1608267086a1afa31bc00d206a064c0c88fc7031a05cc30981c300ba021431b80e5071240da31bc067001a0dfc2fa9035036a039c03d819115922cda309c08503223f1c0c685f30bea0ed4006904d15322a841c487b70c2612045538565155105ce8268005149e42ac5218a4703860e240b98005209a290c02e8085206a064c0f086650dda18f405c847f0a22297a309d04d1532))) (q (q (ReplayFast.packedGroup 6 0xe0c7844c6984be318652e8eb098b713d4182897f00ca316c6ad8c6118ae01944bf8d6300ca01a46aa842300ce34a40668013003e15e421e8a5d045e353c6998d1d00720ef40718a7518cb188c33483da98c30cbc6284c5b98a20cbc0338069060a13447318f2909ea25fc62880cd01960cb462d8739060e0e0c77e4c5b80ce01a473180cd04be2ece52e8ea092ff01a40328063184a2eb42688c18860b314406680cb18b60c14197832d07062ecc3c7430598a20cbc0328c51019a032c3d98305065a0e0c3c783611a850c163d98c5118b60cb43a1878f0ef2097c12e8307060a25fa62dc0cd0196019c197832d0f660e0c3c783611ca9314627a8c4f18a1315e0328069019e02f42598f391ab63ca421184d10f853146032806900ce3b9c7708ed51a76392c2688c510b92172c62ac7e30f1e08f43a14c519dce01a476a80651a76134406685eb0c061ecc52e8743059a3a2a627c0cf0196143a5d9c06500c62eb41838c0c95cf39cc798854f1e891b8657386e0970f17c45534b858b0a17ea5c1c3611f8a2e061c58b7b8d5e1c525bcc25b17e52ba61ab8ae896ef10143a14b75819a02f416f4b7180ce018c5ec8e3504c237d25b6c25f04ba38025b5c78b047a1f1a5b4c06900ce2d9e29b856c96cb097c7424b618026007c1174b5f819e02f4259436d837a0db230cc61904852d762d685b104352d6e13d827505d62d661a7834496af006c0108027005a3d2c2654b55892e105258bc56316611a066e1825f1b650d9606183648cb33f6c1284657866a195c0bd800100162c5a32bc6590cae1a0431986990006024a5a7c3510bf12d36041808117ca0cfc5de4b17853a2c5a5a5c3d30b652d261528248968b044409d4b3783260ccc0ba903317792bae073807a859f021410386df04d2425c167900a834f069c56c4aa1869a2baa415c06500c607f40b347a18be22a823cec451105611523cdc5cb0afa179a3c3c4f11f991e160e48b0e8e7714dc39d477386ae029414a476786c20e323b1cbd91c82108472145e98c0617a217ec11705f91d76301875789ea17aa3a9c087011207d40d6474f87da114226bc6cb09ad1cee2ba854487bb06e41ee4737804a0942392c4a30a690e966658cbd032e30ea131c3851696098c39d875305d2031c00a80250112094439b83ab0f3a1c943ae8391074a08a43a78757022e055c17d868d0ec642cc0ba8337169e2d346bd826117651d763ae87a10ecd1d7606480bb011a021c289875d08f611e41f384b28edb1a4c38185d087570eac52c473b8e760eac7d04757968a2cdc19a8b488e770d4c398c08701160a52394c4eb098d098e3ab877316960cbc39887870f0a1ca41a985bd018e021c04580250112094439d85d30dfe1e6c5aa821d052a0b1c1cb83a904c62cdc5a483070eda06540cc8c5096ab0d4c3d2c08701160a5a3b9c32f0e621e1c3ab8353070a1dcc3d287a18c0a17e23b9c1170f421be47e787730f630b9417d47858f621e143d2821d16aa045c3b982e505fa1a4c38187a096ab0d4c043808903652d4e0438089024a06ca3d8c355010e02243d847a19e9a13743d04b49810e02245a48b3696a31be47e790fa968b022c5a28b51032e06646644b51968a021c0458c37032a31921c2c0c7018a02341c2800c8f6307e40d8476d996230b40cb8cb28e631ec43b6879d0e6205d43fa479d86aa021c04481f503611e161aa80870116022414983a903611db63ce876d06ce1e125a7cd73060e34025a6c307173e09746804b4996920c1c6588cff0336313a3c2c353010e022c3c28fbd043a0a5a5a5c0c5004604ea2aac5550b652d2604380891ace32e40cd8c54968b021c045808918ae35a40cd8cba96870a5406380bb05bd2ce600a8025045d2cde043808916722cdc666819918d12ce659c8d6c968312cc23c4b3f9b3237640cb8c94967b00cc03886fb8df61b9a59dc19b032a318259cccbf0336316a59bc195032e30f259ac2b90422094a599d0230259086602880aa842f085c10c85b2966308241294b2f95820d5c0544b2b8a1e2ca605f84b0964f03e4258460980be080c3044b2581d60a040554b21839e0cfc0c44b1f8b7e17f258ec49708312c6e15882dc963343b428046a58d4a18aa58bc0932136069258ac6570c66024a589c2b506f52c4606d8033149e064c0494b0f81160aec06b4b0d857e0942411c42510452c2e07f8103185d2c1e3068622960703fc0cc81bf02f6441c09746258c4a0692580c20703492bfe02b8543045d2bf602b802e95f717342d94af9853a08141344af781aa030c129801900f52bd60e6810d02752bc60dd906b02610b8607580aa85b70b8406082da95db3ee43554aeb86de0bac1a14ae9814a06d2573cf550bf52b9627d8fa8958707f45614ae38da61c4a570c4fb0a612b7630185f895b3041c0c44ad787ce133a56ac4c715a716b42a24acf85760e0a566c4990b212b2e07684b095930cbc2f54ac38a6a14c41dc868907652b0607680aa957f0d7c19c4abd87da133a55ac35b06892ace371851495630aec1c04aaf8a7614e40174aad8b421522555c5bb0ba20da61b4838c955304942644aa7869e17e2552c3ed095d2a861a685f886770b9c19d419d810201fc0ef819c8013421c0048242953f021424186b0953b005c1144a4383c2290c0494a9980a202a254bd00508d6) (ReplayFast.packedGroup 6 0x19c73080cd0196189c33281e7070e297474f86e907120c041c18efa84432f8403280690746354c3fe85270ebe14842918de5037603840338e610e7e033400f83d71a16109c70f86c3006e09741018a751f9e188c31386110cca079c1c38a5d1d3e1ba43d8822087471ff42938be10ebe1484291806500c605b43af84250ffa149c5f085210a46100c002806900ca0e8c6f38d571e2a03840dd84670bf21c1c53c8bd51dfd29e603280691aae019c73283070f191c1e03280691aae019c7328bd51dfe0aac33a825d197e388a233c06500d2355c0338e6506021ba475180cd017a119a1d1c75f084a1ff42938be10a42148c2018005019a01a41d18ddf0e0e1d6653c8a5914b91c1e03480651a92019c72c80050dd20c041838ef10e0e0e442fc4707800a0334065837b0bf20d3c3ac43a3817a107406784af0ffa149c5f0875f0a42148c201801f1a1611cc1d186fb07e21d1a373c7070dcd1bee163825f16d50e8e00285f9019601a403380650df61e841c883a3034e3a4471b8d2d1b7632147018d85060e0384019825d0f511bee034806716ea38dc6dd8c851c06038437d8a748a43100c0348cb31da9100e06680690c0a100c6738ceb0a422eca675c06916ea3a72673c605019a108c630852116ea3aa2630cc611e71100e20e80cf017a019c0328059003e038c6738421084633ac12f8cef1e423ce46af8f411a1614ac2578e2f1bde11cc01b81bb080632b2677c605019a032c03285250a4237ac6ac86e906020c1c1c18f0299d739bc2908e6699cf01a40338ce71cc614845c84ce7853e097c67380e319d6070c33a4ceb8c02431c3a64ce780d201946aa85211aa133660a9853499a3018c5fd4c159836107c60a4403853e080c20141ab817a004c0d54403816202542018631216e090a663c3a314b932fe00f83f1152932de0dd81e68eb31d641668732982742a43d8475f8a4e1ff45f0863b083a033c06680bd00d2018c00f8c2517fe30644bf841f183e30a46098d0b196617dc3028a5d095e11cc14c875e9967054c2984c6b819a02f416e4c57819e019c031802108d6313e059867097c313bc3fe476d8eda44525cacec90a3a3b323fec5270ffa2e5420e80cf017a018c6a787fd02b6149a5cac4c517291ff620e80cf01961ff42878c568ffb033c06580630ffa143c6124b95883a033c05e806902b632fa3fec73f060a2e543fe4b9d8df23f3c3d84b9b860e3be25cac4df0fb92e4603480671cbd149e034852719d2018c034852719d601943a2851d112f148c0b34745883a2d7a293c41d019e02f45c884230a4e33ec67a889719f9149e5c8873f083a149c5af842119ca1d145b08cd28e8b019c66b825d0e89149e20e8b910842108c293863b819e032c288452780c618ec033806500b233e46798cd9196e339c294852719a22e5c5ca8be1198d2e5e06780bd095d2e5608181bb01c211b42398cef189212040cb8c6a9723018c5ce806517222e5c39f8c4f172a05845cd84d11732148c3ee4c4f80c601940ed816709de018c6278b9c8e7f107406780bd00c6144c39f8cb309662e62659c513060a32cc39f841d019e02f40318d291a9f12cc5fd4d2982b61cfc03180cf017a10742598c1c9a0314dc2a34b7996f22f8a666c5810afe14dc2a44ccb8806090a37ac0810de91cfe39f8ccd02b6332a666cd010846333468ecfaf0bad3456155867498b7090c1808c5a999b34042118421199a1cfc20e8305019e02f4033801f0966399c78c8d0b1c4e09743a64d0b8a862a52680c3051966107406780bd00d2342a666c73f199633346804d0b89663c9a680c305196601a40ad8f2e999b1cfc6658421084633340ad8f22999b108c39f841d019e02f426284b31e751cfe20e80cf017a1cfc2598cf48adf3f3c17f456b8ade16842b5473f883a033c05e80690e7e12cc674473f883a10845af8ce50e7e0c142c0473f80ce335c1f8854319a6097439f4ccb883a033c05e8ccb0966337a665cccd083a033c05e8ccb060a32ca67fcee908463b5a666c41d00d213145af8cbc999712cc76f4cc99d9e108476b4cbf896632f67688cbb88423b225b8cb6d16e106ae0d580a696c3150c5b04c6b80fe00cc04986310c5a408483486b100de08ec09645e9833617a262ecc5d1ade06646354c5d8336065462e4cb98b6e17ea578c30705562bc2659c4e109b61fa2658c0a508f931561f8858097e30d7c7e94be1819600740c58b4f1fd52f5606680cb07220e0a546c6f91f9e0be2322c06700c62f845ea825b17e117a63228092801f003c0018a8c8657172c19585e898a30b341c74bcb89a2345253dc3bd14f52dae034806700c62f6c3ffcdf704c238da3dac06700c62f746fc82611c711e4e26d87428f231ed43c885730f251e463c884db18a91ed63da87938026007c11780cd017a01a403282df0f26097412f8e031a2e38142688c5118a91ed62b9857916d51e4e05e80cd05be018c009801f045e1e4c5e58bd118a21e2411e82cd0f691e2616687888f27018c12d8bed18a21e4c11e87fe992b096c12e8bee98d30ef41ed4c65877a319262dc0cb00d201946ac8f27060e153c78187091e791fe61ad83268f231e4411e87f898a3033c05e8c50860b313c1824c518aee12ca182cc51065e13d462d80671cde01946af8f39060a25fc62880cd01960cb46348739060e)) (q (ReplayFast.packedGroup 6 0x84312842100c6103420e80cf019a02f4033811b1c820ebc11b8e828237069c01a802100de018c206841d02360b645b08b7085b3033c06680bd046f109c52e411b883a033c05e811b1dba11b4257411b8c4a00840d380671c9a0ebc7468a751c2a019469e80ff00d233fc01a806f083a016404284810782046c32587331ba60d8c0dd8b6b0476421a08dc0651a7a019c72680cd017a01643068be1047208dc73e861504fa06ec0e182d91ba60e747614021834e00d420e80cf017a01a4311862f0042332467f8ee3197e14a42568473012a324a010c621208e188c0d3806700ca1bec65f88a7080634e472380ff14d63af4010811b0a3e3b8208dc1a700ca34e407f901f0c5e00d4065801d129620ec646811b1336064c33a494b819600742388c8d0126064c0cc86759f1236341d086748043069c31280651a7203fc0338e470c46407c3108035083a016401080131db202141e0860917c2383c73c854307f2046c0c98c6f08f1229e65f841d019e02f40bf8063034e045c417c06502d51bee312842108463b2c5ca862508421d1476446758f420622312c6fb00d219d4312841d0e663b4237dc1a700ca19d4031811702d519d63128bb3034e1074034882f114e19d474e8ea300d2018c3368325190a036c0338e370df6188c53a8b611c051bee06d80350c5e025233ac94b083a229c31281a7176600d403480630cda298407f86fb0cea0c945c8825f053e0ebc3108623209e407c5b08e1d0406090c2a6883b07e215f241dc0bd002620ec054467580d2018c336841d019e02f400986751e5612b45978f728df7298407f80cb00d2019c37d8f2b194239941d786210c46411c3178a6b1dfe0e645888f308df7038c4178035083a01a437d8b91075e188c317809519391bee5cd8b610df52e6e071803500de188c31780950d6e01a464f4a6181c600d403480630cda107403380651a46097c6a8806f0c4618bc192809518a50c9606780bd00260c942398b2e9297058431248a78c4a2ecc0d3806912960584453494b822e107439984ce914f3c9c2128f10905f0ea45ba46759e5611cc19e462580d218946e4867519b236ea33ac1a700d201943128d1101fe019c6d68bb3019600741d7829f0c4219e48238a6b1baa19d40c9882f18ba2c840c48db506662c02417c1a7176618940348dc90cea064c0328d1101fe045c0338dad075e18848238a6b1baa18a4345904f053e097c071841d017a004c05382d3070e379c03380691b5a018c032882f1b4a0a146da816712964252417c0cd0196298452f467580d2019468880ff00ce20bc6d6462598ee189433a8bb3034e01a403380651cbe354474e841b075d19d63128c771766069c034806700ca3b4472f8d5101fe2dd41c383971736229a20dc0ff0835189663b8bb3034e038406580bd00d2019c032801d0026064c0cd81951cbe354464e8d9d0376029c0c483330cea1e5c1408e1d1cfe29d410182a50c4919d600e80cb03120ccc03280691aa2019c72f8e9d19a20ebc12f86750c423be433c8b21160239fa66cc06900c619b43614cd180d2007414f82ab054a3a445908e74999713bc29a4cbf834e045c659c06500c6059263bc41d019e02f463b84b296d741a407f83630472004237dc6fb00d22dac651c25d1c0531de0d3811700ca018c277816698e3033405e83ab05b12f560cd8bd498df02f40098285014d2f8604182070c192f5606e80929767018c034863b1831266e01d899a972f018c032816696bf168c2644a79807617a606e85e894ef15143fec5ad09991d7e0318bc48eb3018c610473f860e1ba2399c52916bd1c1e29b85448dcf14a46e346c387562dd2293c4ef0e8914862dd85d088cf174c7e882fa884f12cc1bf82dc880701a46688ed108463b7a1d1c0630356308219ecf15084a3cba110c42108463c8a0d5c4231e75069e06685270ffa2f843af84030442108c0d381ab1dbe3ddc29a41ab8846100c002806500c617e4290816d019a331a0d3c75f0442108c29387fd17c2100c1d185270ffa2f843af8221084e108c210806700ca14840d38de31d96353472e8a7701c206ec374825f053e19d41808bd51de9069e29387fd17c21d7c1108423084e1484034806700ca069c67f8df11ce2358475980e103761ba412f829f0cea0c045ea8f0a834f149c3fe8be10ebe088421184270a42019c032801f0356344c6988d271a16097c14f8d1b0e66019421180671a4e080c07080cb00b20d3c0d38d09010206e453a8621209e332c35841ab8a4e1ff45f0875f0442108c2908067003e06ac71d8dbf1a160384703803704ba080c53a86230c22088a0d5c5270ffa2f843af82210846148439f8067003e038c2338db11a1606ec6fd803704c201bc313866503c6079c1c383891ca61b0c1a7833d0356360c0cb8c768d8703340658067034e0dec6c183010f51148629181531dcd119e3af822108462f8429386c308da11cc2908467010a328a361c41d172d148614f825f0846007c236846718de328c68584810de631c2233c25f01c600cc3734427880600142fc43a399b23b7a110c5270ffa2f843af840300d2088466c8ed084432f8403483a31e5e1d7c5f0806907461ff429385210a46379407080671cc23b4c20180050e7e03341108f130072109c037825f0eb1109e03280691aa6148c6f281bb01c2) (q (ReplayFast.packedGroup 6 0x18661538698874f084c1d340b783a202da30bc1d10315183601d8bd48c130adc7bb45e9865e1d722efc3611f89166e0768b2e8b1b072c527458b81e21aea2a8c6011f0911c60408085158e3eac562808315763f1c55c861715a2169c2cf84708a5717c40c7802b2066034c23581cf001914a60e8811a8a4f0114575452583a21aca1c2c5f10709003e2a7800e8a1b126415e80d688e3153c2b88804884f045c17f441b841209421ffc2eb063d0ff626385a30bd50f261598256875f00a400b822e874f0c2c12a43a3841209521cec5b106450db6522816e801f003c30c4363840e2d2216cc0f901ea14ba141c58513f108fe07882de835730840d58f2a8477018c0738a3e8473080c1558240845b074456c42238b660f1c0f0c53f005d069e2ad8b548313084436341738a86015c11685810506177c2fc411b82263faa07fc7ff04be328a05bc4910a1901662c580d50b1900862c285fd0e221a5c36a83090b361542008c051014d002601080090c4a069c032806700b2108c6938d61084235345b08d1b04061074031863d1ab20b64698829f04be0ebc008862080b301940318bab0e8a2eb40328063022e225a010c4ef0012107406780bd0966019406780cb0a1a356a008d04f16ee090a004c625034e008411f800902e613bc1ce841d02c213bc00880cf0196018c08d85091719004607f806700c600ec00885e91785004620e80cf017a018c02c801109662f12008c03b00fe03fc0dd80dd17aa18c43179069031204bc05b83fd002105ce11f852702e50626325823b201505ce312800900c6088c5f6823f0042069c1d38b8b079208e414f81610ebe03940dd80ff0196018c00e836314d60c1c328906902e6198c1b681e10666064c0ca818917790d8e03187590bca05843af81bb01fe107402c8c0907460ca41cd85810afe14dc1ff81e106c6018c60480810e462d3438e871b0c3e1c7a1ffc06308be02f40098193014e0a3c2a443a3837603fc02c872106c60e8c0f343c980c6002431280cf019a0f24242858f18450f260318009044618945f6823f0042069c0b0875f071208e414f80e5037603fc0318059182230241de804107fe402c5f08be50792018c00e8193032a2c845de43ff859a1c621e4c0ff07910e9e31280090472018c1118bed053e08fc01081610ebe03940dd81a701fe016403f819b06c6078c1d1c513073b018c06780cb0a1e307a1b1c6630cbe41a4358823b880204ba111c009047e00840b081a7083a018c111875f0eb206ec2f28c6b16ea33341c3828b171600ec0cd80dd148508e6033806317b9088e62b80cd07562972004c0090a4e08fa05ac07f010a31d2004c625034e08fc010816109de088c05a800900ce033c06585091cd100260708421000a0164004823906c608ec3618e9886c7001453a83a2847701640048035000a03fc3108623208e407c375883b07fa11c43618ea71c0a0214304423980b2002400282391d5a0a2c63840098376038407f83af04be0a7c3109021208e413c37584050802002211cc1bb01c2108400280ff00b22d843618e99075e097c14f862120421c64843904708021baa05ac421016a08e464d8b61195508e62108067047239ac5b08e5a8473066c03f80e1006a01641ce806f0472192c3178092847306ec070803501fe0d8c375823b04720ff4200903a816b02d406780cb0a1e32a205ac0e1006a001407f819b016a1fbc36187b4816b038401a800501fe016405a839d075e0e8e3618e04873b066c20d40b580fe02d2111c421006a03fc03380591bc236bc6f6822318da01fc06d8b611b4e02d610180b514ea0ff4583422384462d846d3422380ce36bc01a800500b20974101822308e21b0c6f48dbd010a0f0458383ae816b080c12e807f01b629d43109047209e182409783ff016a090a11fc1a70c4a045c033823f084610841ce83a70746399c78c882b16ea3aa407183af04be0a7c310904f16c2389c52f820318b50e9e0d3811700ca018c0b383a7073a148c11f86250842108c79043a7834e045c1ce882b0a46107411f80ff1ec6046c31281a7006a108c06680671e8239bc6568f3718c201fc1e083af0c4218245b08e2e873b107406780bd0966189411f8423019e032c2848f38847f18940338063047e13441ce83a317ba0e9c3ee84e100421f743f4832f065a1e443c943a78c4a08fc1ce81a709a2045c06580bd00ca018c00e80130fb6059c0fb84c90e5a062c59b8bbd0f3e2c0c5c580a7069e3d6c2928c1e873b069c11f862509a2045c0338065073a076c3a2852b0a4620ac3d983a70fd213242d185b108060e341ad832706c21e3a201c6ab076f21b483b43a789a2045c06687430992133c2d185e714ba2d84322439d822e2e5a11fc1a7022e0194031816700c6307420e80cf017a08fc2594325871e146c36986ac847f018c2918c248043018c01088a717f504b61ad90c6802300ec03f80ff03762f5406e86310c5a41a400886b1047e04b208dc0cf017a0eda010c02101c2038c06d86250842018c206841d02363a1c7418c83064a36e208dc02101c2036c31284210846107406780bd023612bc259839d08e61b9c765439d98ce14a4647411b804203846e68063081a046a111c83b0c8e19ac111411b819a02f41d382de804301a40338021023632f47238ee314ea2d84707411b834e) (ReplayFast.packedGroup 6 0x151a78ac1c51fd5126e283849a9e2738fc12e8bf49dbb00bc0c28cee8ff31fe430d4ed9824a07dc2778531035a14a42644ecf83922b3a75bc07b02cd39e61738e789d670fc423e4e9987ca12ec2664e918112022c7d24e7f8bee06d2730c08d1cc139f60eb834491730d841af88b89cf30d7c19b4e758ca62d1c0064e63839e3faa54ec029153939861e2802e9cbb11a429c83c50a91396615d827a9cab00b40148feb2056034c711c46b0019387e27784ce9c2b16b42a446918d220be26e4cbfd1d12097c7244bcd857e094a374cdf1184e3acc6b086e91ce105261af838c822b061408a8149035d2a3e2e68e010b65221e1af894690f7221c547887a96db37245e68b6d1be9044608885b29c030bb47004da580ce03346d247f380a21fca6f4c1d502d937266f48dc89c030bbc0174df7891612b26f9cc291ac637cc75b86e91ce5221e1b08367110d2a161608252859f0ab4167433986be17fc54283389bd3098412d8bd89bcb30047468de384be393226ac4b909a9377e7a5802f024213226ecc1b5036607ac7f54dd5814a11e26e6c5b1063d19261af86489b9338d45b68be69b870bd41e34dbf83aa0c7234bc6970e210426084810b0b6536ee2b985c90ad91fbe0f987ee9b7307241c04db5865a0c7a6d9c2e705ca253a5a8cb5120ed36c611e8fac9b5b0b345c14da786be1a626d2c06501960e0418e4cb98ade1bba1dbc3b719712a5e27784c686e70dc41b9446188f22a5c2308f969b3b0f9c2518fcd099e12ec23e847503523e5c2974d9b8b46131a6c6c4bb1b070f8426346a1818202fc1c1449389261a826bdc2b5070535ce1b0838a9adf172430084f71fad2c662e084b9163217ea6b4c60109ee1c926b3c60109f62b22123c4a3048d356e253849f01ad35562de85d29aa716b425d8c9a83c314f40f04ab58df21bdc36c8f55156a140238fc5b70e3d135e26b86f698a70f5c2674b2d89ba2cb21ffc2eb18a60ffa6a8c5c109722c642ff46a1811a1a820d1c1a312091b8637085169a9f177c7df8b4a9a9b04946a4c4f509912bb657682fa9a630f9c6514d2d89260f44235483b893a20ea694c3cf04cd2cb62dd8b2c9a4f121c8024d2389fa0cbc7c64865859a219268dc0510365344e19685ec9a230c341a14d0b82a617aa567cfa5159e0d1246dc8db059a219a67fc0591d1d33f60d781b301d202aa57dc53715f50fd600d80a107ea2aea010c5c3004133ee17285bd06112d06043808d017603245a04cbd85e60d0a0d1ccbd0345252e0928fc1043206ca48cc4dd1231112e4a5868e8737048426641a398d623b45a78607169e0d4409281f5099e13340da81af0b5a16c404d8a870a8a112c0d18af502ca404c1cd834283470ca40d14cef868a0d1c04582f299d70224045834685e70bc4179802e99cf07cc0da80e702cd336629d821a95772aec23d4cd188f6333607684b2999316ec2de8976997f252c7a44cbd87e223b2656c05d20e132ae2b985ec9953180c3644ca3824a13cc2674b91824a2e4264fc4d9099d32762d184bf0bcd1c765c085fc83472d54550836f03461c7415880b8993715b42b48c85892e3e7a546c2e5151931ae27a8c6a990713f47c548558eba215263bc3c508d131d602680a698e308745464c6f9e363ca42108c1e8e671ccc2eb4c6b824a133a50dd0fd1435318626e84e113d931761b090fc98b704942664c578b9a14fc2d94c5383120d0a5eac5ad0b462f525f0cfa5068a0aec13a49eb89c227aa5eac24f0ae12f0e02a83f8977b137c50e437985d60de41a14bb389e613225cecf551f892e6e0ef8766972f015c02984cc956b3f4c0b88ab4972b17c417585cb0b651c7638e82748c37186c2e9438f858e0e3a5c8c1f503692e1612885708e3b14ec38e4b7783be2cda526c18b149a0d1a5bac553047a21da5b8c5cd06452cae5958f4c969f17c45a7438f83b60e3a2dcc5b90ba52dae02780ac96c307f42984b4b85ca0be21e8c3d116952d561a682eb06de0d125a6c0090f152d2602780a8966f0d843af4b2f81da02a2546ca8d20ed29360c58a4c96570b945464b1f87a2044c7cd846a962311b424384c7160f12ec2354b03890e12ca575c5c90ae12b86061846a95bb445417d82e512a12b460ef8dee907b05d441e4ac78e661742562cfd10bad2aee235848708f92ae60698382956700ac2354a7586a62b72535c1df0a35287e27084df143d298600487ca94bf33342a54a4f856209ea521c029005609ec06a846a8fbb034406987dc947f0aec4cdc1cf0701252e36c8ab2914f03cc03d433b82e20cea44bc35b061120ee25280d68fff18042fc47ef83d6035a1e9c3d308d51f7613d802d08d50ede1db87108fb70fa439d47b586421e4e0e6810d03151e461b0890e8eef03dc259475f8d221ec23a2c5730a6e1d12383c5730e0d1d762df8b848eb313647e547458b92159a3a1c1ef065e0eca399c56f0df11cae00d822e8e470db40b6472185ae0a6238fcffd0ba11c7610585488e3715c42b485771f3d1c66066802e8df7128c27b852c8dd7015c23e46e787d611f2363cb9d1e990da61b48f4c8d870fd435dc2270a911a662c28b1e8ceb00243bb466b85620b7a32fc0090e55195e10882b904f5191e15086568c8b075409d433d89162caa11dc0870475025601e80948443088419e462583ee2b82282c4b90a09)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cdc06b477184be31ea330c037116907a601b8070812f194c8228b468003037400083870a2607a4330862f01ba025a385c02707f1198e245864d095d142e081812e8803083454a41e78066024a07ec355036100066c786050f420002047c107031500063028b81011e2b1c0c981970002076c2628531045a03f41c883a1176e065c3b884231b1505e686d82d281fb18140c98ac7032e13a42fc4001811e2e0456381db0c0a00041d980b9069a363c2628531032608b424584c501f210740cb81db219605b40ea836d16de362c2008c55095d015e24384ae800318140ed8f6b011e10745c0819b032e064c563851d00021324865852519822e4c2118cc4800318140ed8ac70326065c2748a59076a0d3411681930c0a076c5c0808f083a2b1c0cb84e9091629641da805506a6147400483870a262e7c02b83e5000205e40f38a9d0a8e03f429b850a83cf05041a98bc10a76151c3858f9f1776341c6c28d970e7e35fa0bcc513070e2b1c0c98197011e2e0428e860509d229640ed83b506a62e7c02b800102822e04047841d032e037456383870a2605e433181e7196e06f468241798a860f9481089891195000606e83fb0802150c0a0877502f206ec00081e70cc61984810862f177e108c5da809517612efe5df8d87116a35e207ec0fd020a05e25e0c34d005e0ca4131405780aa002420e80dd070e0fe4016802700560f0c02b832f02821dd40dd81e70cc64084465858108012e7e5c0808f083a2b1c0cb848b0a3a0f841f8832f0b0210047cf8d9e8803368c2118bc082f3037403f877500ba06ec0f386630cca4084834812f119613442008d991b0e0a840bc48cb977635d46c28033116b09840374775973e34242118d0689d314ac30944e594b605b21bac4d109c908c621590ca811f2e0430281db1b1e1314298848b032e064c06e8ac7070e144c3d0822d0c2617e404784a9085608c46e184e9196e198c81086d11f1213942688bba8463064c116819701ba050411886271f1908c60ea83870cca079c0de8a451b1207541ba823114b513a61c3819701ba2e7c7c486270cca079c0de84e91a05023e06e81db1b1e2e041c38513011e3e24313866503ce06dc30284c515de14c23b8c1930ee113a61c881411a09023e047860501ba2b1c0cb81db1b1e131429881930f4208b4309837f0bf2066c1c38513177e13a40de81e70cc61b4427285bb119622d4854911489d32ee41c88bb6811f1814563819703b6363c262853103261e8411686130bf2144c0c9822d032e023c0ed838709d21dd40a08dc289d303740ed838709d21b4435a86630c4e32dc0f381bd1b9e05047c6cbb71f1300cc0384dcf82da0e446824dc381ba2efc684803303763e340f34d8f958e076c6704d5f817e034c2574ce18c0a13bc0b7853102ce13241948c8f83aa2d125c0c1db0c0a332a568c01715a10ba6174833684630324288405780ae00bc1f2823095a300ac1fc4acb805a00ac6e14ac783b618142778aa39fea14d24bfce43060e3aea411c6010a6920263cb828104351ece29b8aa28573084415c8250891f123c1e582668d331a641668b808f3f0adc3788f748ef70b0412b4775991e373c3b8c19b032e33841168d8e8463015c118476f83de0ddc05c476d865207d405c474b80ae3982396c46f15951c9e2a78ed68e3f09c40d14687838a022407b901a89af3f6c12a44d3874e099c694802d0626095225ac0f300c6075c343440789020f0420343a1885627c21cac10d0c2d0c1601a882282f70e841ca85f8803b0074096c00909e61f2200ec12d0b6e1fec00e806500c6059c0ed85d3096a1462096c01d060a298426783e70fb100767c387fb060a00743bc87e9025a1e3c2db8117182504b60338065025a05ec1ad832705d61e7c1af83290f6505ee7e987130da60494194872d0f66077c28c412d80ce0194096831c803b033c065850f003a0c14404401d8e4e25fc2e087fb022e032c034806700ca007426e8f2d1cde357c26984d702f6064c0c58da10e96194480b871f158e097411c417b8b821fec26e80671cde01946af80691e5a134c26b8727022e032c00e8125031636840df81030e96192c824876d02f51c9e2e083050ff6019c3c1877b09ba12e473784d70ede1dc409287268ee31dec3fd80cb003a064c0c58da102ea1dc45aa8f8915a21dd27d6cb7b02913e5e762854f1d753e1e7cb8f870ff616d47d84f9980121f0a7cbcf870ff613742d184d909c21f343e1468f82ea1a3a5d9c12517651f367e687cc89af1c7c18384d70a413e4e1838d3a9f1b42d40384f87860a00243e585a309e63f343ec4f85800204ba7c1c06700ca16bc2d083229f032f642a78bf89ef70ba41ae83089e6301a403380650b9a3cc42d783269b7714dc03480671b753de63fe85489ee716142cb473b87da1cea3a1c6030e853d4e052847a8477075c11d409581be0252312c6010c4939562f88e5496df172c7a940af96de02bc7d5800c82e710f40b94af180be2bc230ac05d0c292b0e3028ac29edb145457185fe9ed713bc2984b6189de2d82576caed02913d9614c829705aa09ea7b0c27d072e0d1a390c0990e413d76043808d08f53d5e1108c26826b04d41914f4f81ce02aa7a4c53907ca1512323c0df0c8d1c6606387189e8b0d540fc81b49e6f075c1c04f318b9a15b2791c53b044a) (ReplayFast.packedGroup 6 0x8e65ac8189069508de2198988842b0bb45ea8c5684270adc86e421181c201c209cc2a904d1001e6228c4b02722e240038c3514ca084c61c829f0421084e22480d3017e034411b4211989208440ea8c2c8423074461781d7187a001c61a83070606409c61e8007186a04e45c486851866080c22480d10472092412d854d187630e46638a5d0e8615fa09cc1391f1a30f209cc139072e30b209cc007186a04e41818faf185d04e60038c35060e06dc06980d10ca23e7480b813904ba097c6198c391876299c7bb827d186230dc0708083040e0d8c2c4854d1eea313209cc007186a0c1c0db80d11a2a08e43d180e3186630dc61c827d14cd01be0718660800f001c0378b8912c60ea2037c139000e071c61880e1039a30bc0e98c3d042a034403786210cf23efc4b180068273001c06880cb018a299401b8039186630fc104825304a2173418b813915f9001e10a8c2d0422313410980070de6102a098c56304a5001e6168215036e03445c4840b01c2001c623831302623e74313807700de108c01b8c4b18822c5c61942119ef60844109c953061908461088c2d03b6001c0b342118412084461b8213042a02fc61881c5039230bc1a58c3d18760cd422e829310b9102e61881cb1891001e0038fbd1899001e5c48c43000e00dc7db8c32800f085437980e1036e102c03780071665102e02d8215036e038437987a920ae30bc15781cf18790c4e5c4821501a2311c2688c49188207440e58565185e30c46258c4d01c22c5c37987a9006e30ca186c3a9132a29940b4830b06260c341e78f6118950c364ca8169188e30b462084d118920ea4185830d042a03440e8840b04222d6a205c1d1185e30f461b834b066a222a1d4c21501a209444cb8c41072e30b461d8163188e13444ca8c3110fe1bcc7d8439783aa312210ac397185a156410a439787520e5c10a43a981a2094400c80bf042a01ec56c913b188203441288019017e085403d841d04ae15340db8c4d090a30ec0b18c4709a2102c35e8f9d025e3ebc5854397872e312c2ae8563189a310418089951862034462284b5187a18540728c3b0baa30e21cbc0bf01a2094c00c8ec2842b03445c482151662095c6198261160e30e4616839714ba311210acc4b1712016c0db80d10a9a15742b18561189a31042428215185a074c0e681c7187a30bc61882af0102038453d900b187e425c1d48fbf84a20ae41008619186d0ea606580c514ca093c583831702722bf461942159892075c0e58214872f2e2461d826118720ea41cb8215842a30c27bdc0d11ef6094a7ded12b1895310e2428483188231146218e3d88621a7a0bfc44502fd1bce18082b9186e0aa404180d104a20824619801904ae02fc7618b890de6312c2428563188108566258b8901c230f40db80d100b629947de83010836094415c8257186608541098c370a9a158c2b0855d0b66310462684851c7a29ec8108c3f03d2108c25f8c469f7b312c5c480e1187a034c5328c3b2256313430a8c410ac6134a30ac1b7055e121462481d1185e2c2c04086149f6f312c5c480e101a2082458b8b31188215342ae8c4d090a29ec57f8c3e9f6344ec6264faf83a231227c6c1d718913d3e0e9813a896b0afc7a784b518910b3e24182ce9ef715746254111863204ec08781109ec310e42b18af708293d3e00a80bb1d87312c03d8449188939f60de82a10d6138f604182a7210d2ade2468ab68d730f3c35c4b0784ba30ec1888c3495fb0f1c57e4997932e006456c807a932f030c4cb8ad98872312a4cbc02d1f3d26560ae8c3a92c70c4461d496189222c1a4a9c163187515660a58c3a8aab15642aa41a7885a069a04cc357013206d24a8c4c915522b623bacf19084230721d2c77507492326464896106ce265a464c36106be254245dc96306c20d7c4a948b9917222ec1b388c892bf257c1b389949c130d3c7044e2d837613440984b3d81b62cf2704c349039e0d0a644c1f10a611dc66448771171d1a063408bc8929f0d7c1b0894e910f0d844434dfd81e2373e025807a84c70d4c04483291ec2098a6e6c087011203f26e1c3f11eb936f62758abc94b329642ef4d99810e022c2fb829695db0b9c5764d978116022417583489b1f0324063858f0e89078e0cb81e29b170324062850e9b130b7c1494d8789e22b5a6c2c02d00560bd23fec3f10ffa2a1a6bfc78707ce12ec55d4d79824a2ba235dc3f70d7535d614b80eb015134f629d8225150d34261f880a51576049474c440796c615a2036c06d080d015e23780ed00ad090e14f82429a0f11cc54c4d0381da039c2294cc58b9a0c9a660ce4d1a7a0c1c7614cb7857e1962562c117222a13645624c7b84e60d22633cbd108463872455c019115531561f8854497af0fc42634bc183a239f25bccbc116f22f5a5e0cbc104be09747044bc19bfa098471e405d80b601725d4c0e301ca2f1202ec05d00c22ea25dfce1d090a38b25ddc0e11b792ede0168025003e00641a88cbc976b082454a41798cc209840bc4bb18b763ec25cfc0451e9d2e4e71183c5001922d602a84c68eeb2e4c3ba88b48cdf19bc31780949727066c45a49998b4637324b1c99906ce258a007c485001d11761d4845c97030af413d4b478b8e08f47bd4ac78912106252ccb7b0ecd232e29680f70a6122d6633819518b11dd60cc8d6a8e6f)) (q (ReplayFast.packedGroup 6 0xe0c3dc80cf017a36ec16f859106c20024007473985a22d322a8c5c90bd50b462a88577019a033c2c880bd05be0b443ca87390b0a1e2474742d18f7215442bb80cd01960e0c0678591017a0b7c20e8361001d0b2e69a8ea509a23ad2007c06900ce018c7408ec51d762fd471f82cd05960b4400745518aa203340658383187d25fe4bf8d40987f002461f878a8aa3154400e4c418a9e385a61fc06700ca33025efc26117bd30f609281669877015468d482f80c620ba53bc3f114ed2b562bc83ed09e22b52382c5cb0e0930e6077815f1b9e133a084c1090986142a61bc53b0412151a61acc350332065c6674c35800e06546364647832e191a619cffb0019070e0dd81c31bad30c603f808518bd30be0408cac985b0d3c1a14bbb9e9613325d8c4d11d412e7677e84d11e112e262d684ca96f70184242908296eb2af42654b7381aa03442844b67839207fa5b0c049045d2d6e52e80d5165d2d1e29a81cb0a592d16027822e8a1b022c2864b33817e034c25947279dde1c9c7264b2f81f212ca116c529045a1322559c1d109222acc7f64b298b4a16bc2b44b1b814a2aea58bc85d0ae129562778bd68b3b2f5c2d68a868a0313cc56b42ab82ea0aaa1aec35d14aa2d1a19bc9cd0db20cdc2ce8500962b16f42334b0b8786131a385c0150e152c1e2ba8d00960317dc29a81db14b12bde04382928807100c1c649af828e14c2412c5cf066119fe33f835f06ce2092174c0db135d01ce20e807285570d7417440df81be02c2153c2ab054e38c20a4c19502912b260878f4e95870d9c7e24abd823e049c01741e38372078a328c2ef0ca12ade14f8b00948b075c55b494383fa3382390c3550e4125062758d9c8c8f0704323452b89e614aa49dc60516c124ce0438b729253038c5dd492381b63e22396c4870e591dbe194876e8df7180437d41cd839a403a48ac59f0b4e01642b684971f56434c006487781da341a0b9c20b02e520861a88edc8f230d4c7b2471b8b921c6a3c0c4ef15850b3e02f82ce8eeb1a7c86584788dab03a454c450b80a63f220f1c0dd03c50e7e0df850a83df07bc05c439387260e7c2fc439d8b460e7228dc51b0eea108c20f8c108a373c9c7888425182d146627686010a590afe15f8256864b13cc55e4233926624a4119893b064a250c26e85bb0ba21c04369851b10420c944a185d10e021b4c11985191275146e119893b064a250c26e86d514d62452192c3251251146628d81db1af222da192c93f064a0fc4635432590421b5448a82331276077c28c8877059a0c92382c4f51fc1146649982331276136c491823312761b5448a87810e261b4c28c81df10421c1465146d58daa25044a146d592661b5449187911a452506119893b126624de26e8bb08a431eac29049138b921d145b38d010582106a487c2330a0d1e462bc893e8f031d7487e89410f221dfe1968ad88e0b0fb449f46d58c061b54389875d128213d456446d5846624ec26d87048aa7077c52c452b824e0fbc26544f7849e086a119c233128613dc5b7890e89ef21dc27b82331286359c6d6891489ef08cc4a185b50b961724487893312821d742c287110daa13dc491840516e913de11989430b9225043ae87110daa161402c852b1266172c48785b509ee21dc11e8553127e15e46b284d11e8516562e0835f0dca2dec2ff452b8466250c2ca81d50a4b13b45b784b9968a2914264446187be131a223c4ef155108ce863835b0972244c1af89150c0a08cc0fc840b06aa07e42ca877f116e24a416a80a508c2111c0d84233846614aa25cc595076e16144a090c706b641dc2f88781122a1e4417584b9127e22dc57d852516b112e61758351097224da3c0c5f10a551d9e29b8a86897312e44994595925216543008943116e24fc2db8605122a17cc3bf87811a7a21dc16685d30dfe1c0c30e86af0b2e35cc3728585121e244c4a082eb0a6e2bec3618f4a8b2b24cc583890f16c224543c88595128613ec29881db0ece2e743534595960e2d8448a8791121e2bdc7ac87030b2a1abc6b94b07960e2d8448a4b078b822dbc4a18af70dee3d5438186af116e2c1c1af8b8712252c1e2fe859507152bde2e0892915ee14b4251892309be174257bc4d90ba12b262e48ac886d30d74174819506d114ae1bf88b6846720842f8852b0466244c0ba893695b315dc641432b8ae60caa55ac5351fea059a53dc5851479299e24684b294cb020c8644997857e0d0a4cacb9f02c9258e26e852092b70d7c87e4953836a06b41a8811a90ff15743bd43bf89060efa42ec3cf1f3d1e8630287a0860b040418247a981a62ca23d1c053009e06ca3a1c0bb018a07fa379c04d165d1af602680a88cc319244ad417d807e03740cb8b1502f919465aa8aa106de043459a83268c2b0d5c0d745d588fa11e41e2846a8b13128c23e4565869a0eca2acc5a30b620c821cbc067072d12e625c8ab48a3f39c41838d608877132421d84cc896b11d423d845d81da029a22dc5af0b420c7a186c0e50619102e1aa83b4877f0efc22d40eb81d60a0458d43a9866217940b342498a3e09221cbc20915f90d8e01b826100e6188433c8af8862f0ae433b829686273f6c129430d8546421a181c4390ac62bdc20c417f81ee12340bf41a78786069a109c0f9042509262488f8e800f001c1248c4509163122124c5111891) (ReplayFast.packedGroup 6 0xf863f084c9098e0f843be47e1897611043be83f3099d14f629f85ad0a7a1df426447d989762c2a3e9c291168a0a523e6c8b509911f2e244885c8f93075c06b47b5820e063a2c6c2eb06de1ed45aa4565824a1632177c36f0ac904d617781348bbf3d542ef47c786ce3f140ba83370e1d06c61ab80a503611f1630f89f68f8713bc3e1461f8f8e26744b3891f06ce1f1430f47c78f8e26741aa8967123e0d9c30f903102e2045c0fa81ae8f8f1efc86340cf819e02941fc440b8c0a07e420547c5907a27ba3dfc8870f7e255a3e1c1f7036a06bc29381cd02cd1efe443836713191ee614a820d168909e610b82788f4f1e4c1934795888213223c7c0c114d11e366af85328f1303047bf43f9899212f46ec40cf8992133c25e84bb07f21e2402880ce8f173fac07e438f96961ec410e8117071d1e2661d83f8871f2ba41c7852085970d5c16546398c720a423c2cd8510b9111e2d685b1162d042630a87f280273b64223812509de07dc26785350a62014423985290025002600481088f0700245dd450d801214323c0c00916e9142e004850a8efb002455e41e1801207823bcc00920951d7e0048afc8e9700243a542138012084a3a7c009151d1d360048aae8e93002465e473780121cda343c0090d0d1d1e00488208e7b00243f74739801239821b9c00906e51aa60048dde8d1300246ad467580123802335c00910750bce00482f28c3b002467742238012088a30dc0090f0916e600490148b6b0024587459b80121e022ccc009151515d60048a468a2f002434440d78012035a017c009005d11060048f4a8717077c62842f9801202945748cb11ea61a1c0d942dd81a202fc16e876e8597029414b412d8afe151a067cf15036902f60048087005e3d2c6c14069805209cc78a401d81ea19aa007c0f916c50026004800f065e002405e801c80cb045c23340638c0a07f41d9400980ca29840328f9900ca16ec00e800f00c601a44a18329022e002433a8c130f1503367178c2504ba39ba032c0650039032e7868df31ce60c1c6b14021847a0082032c0cb00ca003c30281fd048e1e32032c0650652003a065c4f9001e18140fe882b048e045c49d87d91aaa1be47e787b1121d019627c8064817b13ec032406989de0196007806500c607f40b6406784ba347a00fcfb309da2d7a009c1af0b3606b2007c0cb0e8e007c009800f00d2032c1178517065a033405e806700c60b7c2bd8b7881971d2409680cb0a2e16d43dc82cd0ba61bfc30e80cf1ee61f8a067c12d019616d43dc85d30e061abc37c8fcf05963e1c27c85a10a2e019403180cf0efa31440ed8167022e0bfc10e83ed0a9104b6165800f00d2032c7c384f90a2e0cb43a688070fd2033e28b87b9019a02f416682df019d032e16580690f72019c0328749059a032c7e786a907160d6c19385b1025a3fba065c74901960be428b800f00d20cb440387b900ce0194171832706b61a6217cc2cb001e01a419680cb0f060bec08b832481971d2416585750a2e01a43dc806700ca018c2cc877d059a032c2dc86f90e061abc628838b03b60d6c19385af1f9e0bec17c81170882059a17cc2f9043a15222dcc5d30b761f8a2ccc7b90e920b342dc87030d5e0b2c034806700ca0e2c1ad83270b6213cc7f745758e720b2a28bc2cb00d2173428b857516d1145e00780690a2e0cb43dc88030e8e0b3430d85bb0fc1145e033806900ca0d6c66282cb1e6215d417587b906be1e9a165c0090f91032e033806505c616643fc40698196002428b87cb0e7a1e2c06680bd00ce018c03482cb05be2de2165c0090f1619d4172873d0f72004c00f821d045e2d2c6dd868d0f8e1a546d8406980121f0c00785e500121cf43dc80cd017a01a4033806505be0b343e28dbb05961f1a32fcb9d1a85032e065865f0e7301a403184f30e9d197e065800f0af20cc2065c7d30196003c1988d69003918ee1728b14819718ec0078153019602f40ff816115ae36f43e9463b80ca018c279812502ce07dc00e458d89e6254c554452186ae029414c42cb847a347c71b84d11c75033e06780cd00d201942c285910595145e412800f8a2e003c06580bd00ca018c279882f02da04940ff4517801e019c03284f90a2e14841ce87cc8a43145c3bc806300ca003c27c816d105e076c08b87b9166e1e3a28bc06300ca003c27c816d03ee18ec29085171dcd14860328d3a8a2f01a42688ed50b1a3b42007c7b90a2e003c53087390ff632cc004806500c605b409284d90cbe1f0c0ef85208e73019403184ef02d9145e0ed800f14c2002428b878b0ebe20bc26c84ef1e9a1eac3fd45178a2e0f5c0338065073a2a5c06580bd0f11145e00487c50f72003c28b873903b60194033831d06b60e7453080090f861e5441784d915551e56004815517ae1efa39cc06500c632cc0b684ef098a04943fd8dc703be197a28bc5170e711d7e08b800f14c216f460986748a2f00240078a610f1616f426c85d10e021b4c3af81db09de145c3fd475f801e2984004878b0b7a13642e886f91f9e32cc08b87b10ce91ce6004878b0f720194031873906b605ac0b68675022e076c3af473980121f0c3dc836100ca1ce469b84d11d7d1e2662d81fe801f019c032800f073a3e0c5ca8da485a33104706400f801e0b4400487c48e7301a4033806512fd003e39c80cd0196))) (q (q (ReplayFast.packedGroup 6 0xbcc11a81210a8215fc2d985570aaa158424d83730e8d04866cc82f30a8e3c8c3a686a902420452295c5a7001a15242a3835b14da33ec2068a49223a194a214c42907da0aac47683530a9216b429c853b0a562d043c0c4f30f0110a6214866313c110a64ba88e505560d4c2e78a5f07ee2c2415c86631216227c4f485d70df23f3c5a586ff0d8a173c52f83d7095610a4002826104ba391c1d58e389217242c49385bd1fba245a493c663124d23963318a0f117e23942de8fdc923b38445fe82611d11198e33183ed1c2a1ca2331c2ab0fde198c49d4919923a138448c4b718c921efc20288ba925b149c5378292923b24b426f891c96d305bc0b581c7027520f66e780ef02d1092e59a824b0c711e9e3d38b588f231e4441e827a96c717e40da81f70c0d2ac612784f716e2266409b8ab096bf2cd46884b4d9e26382a5a4c1f11912075455a4b2f965e16ca5a1c08b010e02ec0638d889683022c5844b3795ae2d042204b2f84361102594c82f14b92a8e0ae8aa2962f03fc5ed825b17d51e8e3d18cfc85c3013c1704afd822e0e3a247c48f08991e366dc8f370f1a0e024afcafd08e9253e4a7895e839f3e940e7808e84eb034413a81ce86870d0c1c181cf8686073c7d2425981aa0962581c4c90b46354a4c7c1c7097125666f48722929325241b38361131d25264a4835f12b12ae607d8776944b2c0c23d40ab9bb202ac05f8fea9323035455c4661a1fa2892324c66106ce19244c84b099aea0a42569c6010bd529ee133844e933b29ec776455f801a2e4c2af408d810e023405d80c913392b065848b2e94d734e475e83071c8d27ae0dc81bb0c26413431e49e581f2122c257465985661962110c2211ead261679d8f1d084a30821eecc271be232bc1ee8da28dd31224259451f9e16147c37447ab8f563b7a2a8c6030aa125ee00d841692cb1b3458683b490a7214c64a8bd304be381a429ce3b17be37ea1e7cac7079e08da1d9c4f90765157e23e9004879f157c1e7482d85864362110c22118291dc624585308d031a0400087708f7b3b4465d8bfa8f572fec2118ed088ef023423b439b9b860fc41cd438f871e1ff210cc21915821e0e326852e871f370c1f88e991576013c3c18d3d014e030c076846b1f690aae3d587bd0b9e0e3c1558974829339e40a491148f570aac4c287c5105a25943d584dd12f51eae0ef87ab0bad1f1615589750f7a342446347bd8556261a2b0cf23044a09cc2b0821a8e03370c3fe8a87023e049c3a641f383e63de21c7c4ef13c90aae155838f046616f42e982e508ce045c37c8fcf169608743fe88ec871f0aac48243698116021c5a142ab855608cc1b482e50b7a2c2c26c8467157a2caa1b4c38f0556276c2de85d30dee1a5437c89cd04660b942338117151a08742e7850110a61c04277911f099e0fcc3de87c5144626dc26f83688f7b16c41a78e9104691c062de85d30e021b4c37b8f55146a27ac53542ab8f7a16f44e385d30df23f3c11987b1022e2a3410e82e5071e1bdc34a89cd09de447c2678a1307ee21143eb823514120aac4d247bd942616f44e385d30df23f3c11987b1022e2a3410e838f0f7a16f42e987010da6211450789e114d51ef627983ed171215221c7c5bd0f7a174c37c87031f9e1abc569838f04652b4e3de85bd0ba61bdc7aa8c5d14051ef63de89c7024a276c4fec7fd07e234f40f9c2270f0502660f9809893cb1674585889707e20cc47fb8ad3099d27864f084e109be27f24f0c9e109ba279258ac5cf0afd2c3e2938a6f05312b4e5698aba959304941a78e9115921df24f5cc5d13d62872585cdc31a7a1f845eb4afd891e113a574c34f15912b4e801905b21aa1c8a564c2f104e63e94704808e912f225c545c5f706a30d44009489783ee04942778325035e133c57a83f719ce3ada11ac4410b622a2c1398235112e30b2372c2cd0dc92af610e81170ff92abe290801d0595293e14b8a4f05312aae2bd8ee8825304a4090874c952f097c7404a8f99621ce46ea4a8b888209cc5ae4a69882e0f361e684c6928b13bc4a241878046061a0f3c0db03cd1fbe30287ee87c714e41f14a67810230c218ac3151591298602d90568223074c08849138ae6244a523c0e51cf9254608d895082f3038c0bc474999d61d224fbc5a3088d028e00d80a300aa2aea4f9c4c30b6527be3598ace933b12cc23b40fd83f23d1408380fc931b049430a497f88822eca4abc5f70521251609286051f763fd44a142e185160b8227cc16d128a3d3a1b5c4f90c0a0daa123c60503fa091a4a2c16f020a05b248fc5b10b4a1964594461d8882118627984c909e611843be460f855a183a0c3c34f0056005c3a4861d04e2061c06b439b8b5a0e6c3a6411586ae04522d7c5af052103a60748294921f045c88f48b590ee13340ad84c687c70f8c2a2483b966a20ea453c04f00a606d2415c3e5105520862208820910f0354133483d81822a6241dc25305660a42417c0c101aa12c21c8c391128920ae29b83f708d120965398a6690431df488f45af96920a52191c5af0645201e1f88ad317ad0c8e2d08323064230dc5e640fb8186034c0ff40ad815a03ea401c35517210c4e2ac83128ff705a40b687f9808e229a3f7c4ef06d51fa663089f2833306646d047e380a206d204bcc4f012d11a6220874e87d711a41f580a31575) (ReplayFast.packedGroup 6 0x13b42f5858f13ee0cb439b4743802a00943a18b5318d613d42fb86c9166e1c2a3e2c0ef14d9052635786930d3a05223e1c227044a00ba1a5c2f3069519be7518c1b04be3992120c20304b619bc14f82408487080c337825b04850ac614b8299056208fa3e0ce931ca6097c60547918bee0b6c10f85b9052d09de0d1827684db34b41364221930a298c110478d978214423c5c37d00191e163c28f9e836b049454581f703691e060928e1e8eeb13ac56b477191562bfa3b7c55b16391d4e54380308e4313d46a685a30bd903fe7588bb11a65019e03380ff0e42096c58b84d117451c865e784d1174103fe07f826104be2f2a033c72109a2345c0338ba4861f2c4c15a830e8e9f1344324453f90c60b3446b421b805a14fc10d82f70e351bc606a86f08e9b17c41be800d08ae11fc5b886a28e8f0ae41e482928e573b3c5ac427584ea062c5f044cb8882132a390cb171c051bae2e58ad28dcf121476a46cb891a16422a5c3f10a951aee85482fe89830164283899c89331304261844e8827126420942a580be0a92354c2cd10d11a5629d85610e51007600e8b0883f309cc0fc42a5840e0a945324663852e007600e82988ca330d46b88c351676330a326c4c707ca1df229dc53b044a15222b0c5ad0d761102074c0e90b5d083610685608c2b13bc410844107ca131a2aac12507c70fc470f408f8d66023c88f431f863e14ec62a431f87c61df453b42df8e0200c2161c51515c61d7213cd0d512bd04561b781150b9a163209bc6011ea1026638284f50b9617b42be853d0bee17cc2f48d49099e16c425e84bb0aaa04dc30a8019049e22ac18f82c3070209e4526809905be1dca30ac4bd0b6211043af805100960a6414b801d02dd16fe2df85c111490c7651284aa8627172c189831c8ba31a7c3ba847a8ac3085c58444a58186129453d4555907a05aa247c273176d0c8e24784748133049404c42c381aa0b0c191453581162bda050c0a10dd514ae05086e689ef43cc05c44d581e63f5225fc59f0bf11286016872a893710f422284c688d308ac16c445b9dfe153c72b444789e61f84230440b8df21c0c7e789cd0d5e05221fbc3ef099d0fae11e893c85f30d5c17c41f98a7e07e21c9c5f30a0e14d42518d27001a128486240cf80360faa05ec357019d013602680bc837f06fc617415182a230e21b1c5c11ed905f60dc817c864f038c1b142ef85ca0b9c43c42d98062284a16ac32905dd08d65e0850e82cb3fd4090c157099d00c62e781210062059447685370a922c1c5a182350a8e0b541ab8b0f05b212ac303845f1ebd0b6609287c285ab0484018816511da14dc35d854907ca2d0c583823505b20b54018812102ca23b45a182350a6e1aec2a483e51cba2c1c2a385cd09560c9c2fa882b0e9e07e412784bf04fe0dcc6e78853113d0c9e5a185cd161e2c2432b83931532117c19343938cae2d0c2e68a4f053209bc16f8c4f064f030c53984470e9d0b665a186750b9a13bc41081f9049e09bc16c839302ee0a643a789f30bee2ac45a4878d064e26bc4f8864d0a1a2f521c9c6d5153221dc3c142d985be193416c42358a6e15241f286bb0be209e411a43778f7a1f021b9c0c314e6111a125c24b10750b5e09187e2839b1dc429a416582ca00c447682d507da073216aca0309be27a20b2c16507da00c447681cd8a922d0c2d6853b0a721e020b2c5d70dee1b2c0b241af943e1fa20b2c9e9142a282426a8a02826b143c4428dbe825b03547ef412981fe2c5c5e740fd8b5a04a4266403180620fb427980fc822b2a845aa8b35025903f670a84c6806304d401881210b9e03f416b811514be373c194812503ea26340e6816481fb04d407e812103460d54194812503ea06bc0da81cd132908d60fc882a826b00c409081350a6e23b416b85491532373c1a98297011614dc2a485cd0d760f9413c86750cae3974627837281fb03f40184135806204842e788ed06a60b5c16a8a5f0afe2a641fb85471e460a5c2d0827b011619443a6412d8f260c7207ec93b13ca1fba018c121025a17341c9835500620a4408a865706521dbc09281f5026a3fac30a40318b9e297c090812d072603f40d18355024a07d43a981b5173e14dc63b8e75105600c40fc40fd86aa102c1b7837701fa2e7c11a4393824204b429b88ed06a60a4414c85490e622a6402883e504f2195c2e680c314e60c8e7cf857084f317c41398468846b18142fc8e5d1ce907e617684f6806317340c48277006209e406a8446825b04842e7812d06aa07e41488115065215fc32b85471e46396422d41f9846a04b42e7812103f2068c2bf8a5f06460d540e6894a83f30d54302857f03f104b609085cf11da0d4c148812d072510a649d8aef0fdd07e62a385a70bf105e61508178825b07e42d0812c872715fc52f8f230f210c8e191854683f32a84139834d06de0bac41d87a681fb07e407e878a86e70e4c1d5831e846b0ca4090c12112e904561aa85f11ebe366411a83e507ee0454139829107261d22090c121113d045617986a9088200bc2628114824316f421482330f8a198c09088ed0e4239742e986f70d2a14ac7af8d99046a0fb44f041218cc610a43e2823305ca16f42e785d10dee3d5434a88ed0e4239742958f5f1b3208d40908ac3134908d62a481291ef104867af8d990e420fb41f283f70956)) (q (ReplayFast.packedGroup 6 0x2cf45ec41e78c2e35f20eec623021b18bc3064093837a38fc5228e4a812302440f68e488123392c06c80f301da31cc07b8dab012239045ec8033084a0844311862f021a35f40cb8092821b188c317862101f238d415180f317b2016c0768c7300fe03dc6d580d9021a1ac40dd8d21072a064c0f3410d817e030405d84850906390c72284630d123e8a048c0f91c6a0a8c0798bd900b603b4639803300fe03dc6d580d9160a08c4721848503da392421182110c42188c3148a470d6218bc3458e3f037206ec6be8d21021a37d404881dd16da0b4a086c0f301ee05bc08680f301ee02fc05d836d062a0c6c3af83c7041e00220f6ce4b0a3a3e8a0e5c4c5038f183466a41778b8e0d842c2871c826306cc132833a81bf179474f40d78b9636d2057c5690ada125c17b409783aa3d9a021c5c90bcd00fe2d386c3007e151c2a283e9008611cc293845e808717d4021807b1bfa03040bb82948087035c00680970e1a103201fc5f11a12010c32b80af044a09f42a182851cb22e0423d847d0c6a115c7d586850d4641fc32a84e90ca618dc33e8485007e07b406f40af8be2010c32b85f50b4e15241f48b0f015e0a6462780d788da117a057c47308bd010e2d385f500860a5c2a4829108e629bc22f40438bea169c2cf8d090a863d7402180af052a11ec23e91171f56121c07c86850cfa19b406b800f09d2193c15a86430ae211fc2a78335211902be05781c70d0a1162057cd09038e1e5c80c8685001a13a432786530c8219c487581b901ca19f47fd8483054a190a021c54301a6010c0158e2308d6075c23a86850489010e2a18f5d044a34243e182750f2e010c0e381b701a602fc06885a70b52406434283d5001a19c432786530c820fec09881d714b643ac33980e5015e0b143078642838f16a422f8fa70a4d010e0e481cb038e003480c82bd03e2167c2d5804306420aac02b87db0af2130215ec1c90bea18fc1d8427581a2150c2fa8d09052a11ec23e911708ae1a1433e86370d461954274864f00c2121401f82a90dea19047bb840c843717c43ee8fec840f34f42b08a5483cb445455e90fa838b05d419b41c18cd614ac54741998cd637520bfcf0302fe30220c8ce671d52097c60e406780ce214a0c7c48b0f9102ae055818e831b020c528417f88463be2059c58d0eda03ac4014057803606442068199003606442f8802b005a06340598059122a20b45c0913b14e6156c23f800d0c9e3fb4249866d0e72184c15b865508be194c20f80570cf618dc0bf86470c8102ce0c68199003606442d3859f005600b40e28c4f016607020e2c01b03220634321867d055a017c0cc85f1005a194c0e2800d0ce20df472c83990906193c32090ab040e27ac53241c58b4e167c00d802b005a115c0e0cfab0e721a8c2b8845f0caa107c21b86fd0cf5063600d8191005600b47e386cd161a0944329818d08fe003406882c1207e115c39c8fed0cfa1a8c22f86550c2601842428057038229fc31b4199803606442fa85f30be20eec015802d086e06647e3825510fe1b3458682510ac6193c54d854d0cfa194c619847f01a219b4041903f0f7e3fb422f8b7b12ca184c7b48af2833310342fa85f30be200ac0168643033220b45c0913b14e611fc006864f1fda124c3df8613056e0ed419a8147128e0c1c31e41998c8610342d3859f0be200ac016867d050615342b883fb07961a8c0068c4f06fa396473183991e9e194c327860b059d06462f8852700f6030c0798fe30abd05462e48caa822317242be40e98b860c2434b8fc4817b14dc2b985c91936106c06a82c11f3e1d1204ccfad12b5023e10e82d880d31a84525401d89ea01a404787e10e6e02643648d870bee133c1fc83ef0dda1874482801d041603a204cc08f097a01a478a84f50fc21cdc2d885a90b46044405e80fb10ba02640f2814701f61ddc28387891b723c143df867f129e192426d8f910332329a04cc32d0131044604780690fc204441be82db0a0e23240c88e9482231f84047832d038901a604784f50fc21cdc25e85b10b5a16a42d18069065a1c1456c85f702a202640b5822b0221071616d850703223a2a088c3ff0346044407d821b04e901a604784f50e6e12ec25e85b10b5a01a415e834f0e5607140c5839701aa0d0c13983e10fc2284a1cbc73d0e361c7c4cb42bd80d2023c25d85b10b5a068c07d87890e3606241a185f70d921ddc2ea808f0fc212ac16d85071d56064635488dc80d31cdc3f0808f09ea064415e84bb0b621b242fb84cf07de110489d870913de2b3c3a4806903450af60ed896714b226f20c8c08f032210742d885a90b4634b44128478832310740f2815d0976321404784f50fc2153425581ab0a361574304877103220af426d89fe857b1f840478a0c83cb13d425e815116d106460c88ea9194e090c733419198ce389a047c7370fc2387c04785a3097a2dbc2d885ad0b52079420986f1072e0ae41498904811f168c27a81f703e2023c5b78d6f097616c42d6851904620af41f0819101aa12345c242bd9ade22ac344849f049a1c6c10d8583057a08741158349130e17f47e78b4b127d17f638785c3119217f23f0c73709ea1d0e25d85a30b5a2b542b98c9b097a16c42d484cf072e1eca39bc5b10b52168c064873715aa21746c747378192031c06280bb0b52168c3a18d6f0c02) (ReplayFast.packedGroup 6 0x8ee6e189fc846f370c18f416582c6059210cc4431259084e1858b5e83e714ec0f942118c02079a0dac90503ee1e040da84ef1516155416b821883db25143c041e795ca13ec5b788230a62256422489b90ff6005c32241e389563b820eec3530a922c3c1d941cb9a1227d20e3c7b30ae63d2405e403f8be600fa0dec1df013106de01f8fa0834f0cb467f41799c2e3a3c76281791805066e1f384a309d611f463a905b0f05063e378821f01f229742dc8378831b1bc4529418199be1794678417d97ce17945f941738a0e3b9a0b7cacb1785010e2b9804280db3c046a28c0f19323bfc0368f0a82d3009400a87310451055679284831e65053617587a6827b41dc37c8fcf05fe22da09ccca108462e3a098ca9717e904be7518e651aae379c77f873f183504ae12e82d08233206447f81df11b904361a68fe281fb31541f88dc301f904161a6827106e20d1a081c38f07e213bc0938d8d1616039655d80a715c212d2058c357014a04c416540979806097c74740959f02300a049c57b0f3902462c288b28113030415b8406807b0cfc72c400b9c96391c0058f691b5500d62918df68017024c7228e4b001612047218e4701120e84720400b9c8e025c72780951c92002c0d38bd9006a3fd47204035812e393c04a8e490016107420f8e430ede3932005c0971c9e002c71f81bd012a392472580931c8a021401e8cd5012202c45ec803501c20844081862305420a9c3178e350a1a04140e88c731afa0a047238195060a1fcc72040b1812e393c0058e3f012a392c0ed803d0122039408c80b1054e04342864119812a392c72380611c8600f41d0843516ae2622072ce4b012a076c01e80dd01ca391c6398e35010e084c086c1d502d102c60058e3f037a024c7228085201618bc08280b118e5041601e81c68207016c0814097812e31cc723803d19aa03740448e41001638fc15781bd1c96024c72280850742390c030810d2015025e0448e411c9602445828105083a391c24587f310ee11cc04b4105801638fc15781bd01263914042803d19aa02c45ec805b006a0384081d007042102c60448e411c9602445828e4709161fcc43b8473087e025e1ab8f710959022604a803d18a5010602d842501c2401c085400b812a076c01e816f007a335472580910016393c11d857518e6022453c81011af9002e01e8cd5001639040208e4b03ae0244723848b0b6a38c40ed82a9012e145c04480871afa06b41d28c730e2e1bd204bc0931c8a38c47208e351c9a1a146fa8af90d0606041df400b9c8e025c72380951c92002c211814c8017038401e8cd5006a392c72382110c4618bc0058a8318e5002e311901f0c4219e481080e1007a335401a805b03ae024424585b51c620d6c04388770aea063c28b81931c9e0a6c71a8139031a09ac57c800b0372046204ace4b0122391c24580950966147472340959c8e11147264093820a391c71e812b18e604bc6d5803d19aa066c72381031c82010408280b101262f643b18094825704ac72380b1020904be08282491c95040e7238103020904ae2378e46820b00f47238f63099d040e23680b08127115c236846f0206390463986310c6641a43328093020a35f2049c03d19aa136408081e302fa32fc1cf8092820b392c0e88ade8163121c04880b10961040e01e8cd508de183463940b5837202040308485061900f601e80b5020a390c0958d21020604f429781d51fcd040e0828e43091204bc7cf81051c86040c05a83cc825f041472184331c9904ae09581051c86040c05a8b05025e05545ec84c70b4616c435c8e4682ab02d4035816c825f00f472585231c8d042e01c8210820b040c72080b51c92049401e8513083e131c08581051a4213441ba86cf208e0e7c0f38e4a820b040c05a8e411c92107c09e8dab027e2f6401c80e118ca01c2081ce470206390c05a8e491fea2f642118e471fea2f64092887718e6040c72189230c4e199435a80b51c92049401e851306ea3484082813d1c96185c6be81e31b55040e1188e46816b391c01e80b18a3a392a04bcff517b1025649180db14ad00f6723803d0122392c24584b0807b055401e8e431b1a08dc726403d82aa3634724803d1c82107c1de81cb1c96127428481b703a207546be8d2102061344097864b0cd20f6201ec09708da39142408473016a31cc0b9806102aa392469084d11c9a36ac69081bb01ba024408f812502da1afc5378df51c6a00f404a86310c5a02c48348a47053a0e7c71f82451c6101b621184d100da248a0b9cf691c9505560aa81731b55072e4c48e43083e27b42688d21012f025c7254173812205642628bd91c8203840b981cb0dd21d8a0e5c0e102e600e403886230cd231a41ed8e43077626220b9c039083a10c40388c651c8505361188e42812302447234093829a3482048c0d9160a03e407680f701e638d46398dab17b201fc019805b0122393c0ee806f00e20ba46fa8093034e378c6e481ed1c861d8c0e581730c5e38c47b1829d1c8a120480541ed8122393c07c8e3501e62f640768c7303ba0ba46f1803301b201c420e876e83bb024472780f317b203dc6d580ed18e6030c06081ed034e39240ee8cd504ca238c7264265898a1d8a122cb211af9069e21284231c8239340d38e428127024c7258e49084a108c72083a11c8507b60768c7301e6)))) (q (q (q (ReplayFast.packedGroup 6 0x1fc3b2819d0cba1ab41c5407f901618040298b6f09f61d4439a82cd00a6202c0bb880500861da2029c0530102021404187eb00fe196c36b85050fbd01fe0298083007a020403f819f022e1fdc11d87d08107020c03ec081010a01f2041c6dd0d3a202c30082d30102020c3dd8abf170e1eb201ec03d0e5d014e01e872f01020214029819d0cb61b5c03ec5030fe1014e16987ba807b202c169803d00a6068c029808101061d6c3aa83390b821d82029c27b00a6141c03f80851949014e029807f04f6020c2838c8080a7014c10d850704f6020403f8c6280a709ec3ea8053030602fc069846b078a35fc15e405384f61f541ab8053036206cc040807f02a63162029c7d504f6014c19f877305ba35ea029c48f030a09ec3ea81831a12014c060871f05961d2c11780cf0579014e0c2827b0faa0d5c5a7805319622a3c050805504c9014e03e8185038217c40c18b4f08da121c343877909aa0be415a85210ee6014c1a08b1b07a62c7c1e88b950bb61764391418380fa021403f808308f231fc5338271030606647b78ca485bb01fc041832d18f909ee05287d4807b0b741ab803d0ffd086e3ee8a431fd500f6042807f010617c4238803d14e2086c53e403d88e239542f880a5227200f413d800d01aa401216ec601010a01fc04182dd08e243d45388b2321e24064559853285bb1ffc30083508437290c10d42d78be20dfa169c2cf10150b46278810c859f13d408642c58aba2a120dcc1b91b210b0e2a78242838b071411942c18be21e2a15ec0a5063a32c215ac0f906390a463dc8290855f434414c42a785fe08ca150c02f05e631ea142cb97045d04ae09580948507123c0d142479476285c68489088097133c0258794842b08245a241ef983e39a412f8eaa83bb31e45c6825f190d05fe0bf89dc835710b44ee419384ae0354269417f892a29042bb8f9482f70d9c010417983563fe44c2410d865e091c30185eb0b4617bc7e5810d054205e42bc896b17ae064c142896c82f30a0c08686030bd616842d285a30bde3f2c7be83e712e5043612385850506154430185ef1f960e1c0f78543021a05ec11e802100160d6c43f83c902f1043653787c5042a29b408680b882f7180c2f781ef0506150c15085eb0b3e077453a86030bde15e444c855105063fe412385eb0b3e168c153817b11320ec41a682af02fe0d9c4da828511150abe5eb84aa854f2b043d541dd8c0617bc2bc85eb0b423f2c27c872303ba13da0f7c2470c0615447e581ef1161008e0118ad0854307f410842838c060ff20f7c23d001607bc1a9890484b3105c20c802d04b1091e12386030bde1544141857912050a0e30185ef0aa215f430182470bd6168c2a88bd711d5091e30185eb0b3e3e8210aca6f0f8a0ee20f7c2bf07920ec20d7c1af042a10a426c81af042a07bc26f828306520a84123893b0fde122c0eb82a506fe0abc153424784d60b64123861e855f02fc115824515490a9e0d7821503da136449d87ef0916075c152837f050605944a1812708ba045c26384bb15760b6409ec21d02790a962d48b93098d0a860d787a104290a0e14181af042a0d4c2cd80c508510a0e10a81af05060b742144283835e08540f6893b0fde07f426c895921aa3fd426384cf0b5a12ec0938abb13720b642a2822a83df06bc10a8429035e136410a82a5069a0d4c3f781ef02ca250c08b82a1050507be49d81d721e607ba152c215035e0a9419487e70b350a960d7821512761fbc24581fd0c0a13642fc8aef0726075c02b8e22842b06bc26c821514460a86501824596161554072421589be0aac0d784d90b9e08544fa89e91616239a10ac21514261f5c12288ec842b25047e683e70b62040c10a40e59b1a0e3c1f8812701c906be26c81af022e0a9426e82a1043a09ac51a42a589b2288c5018b0b11e50a862dd86bb046506be15081af141d0a8627084dd13da0c9451141af89b22b5c0d74297897a12ec3e1826a850327d42708280822b0ca408a4283935240c44974215898e12f42d485a3099e128c23a85891f5634b4026844d042a15ea140cbbd13e9071688a89b4837b0b3447040e985ca353c1b08b8304b603a20c9c5e90b462f5c4b8417582ea064c49b8a3a82eb064c51681750d1e1f1c6a886d9130e0d7c37189db0eb214520c9c19315aa06f40c987db126e28f43ae870f0db21a3c5194193837a071426d85150dc63f3c0c9823315fa44520f2c117047507160de81c506be0d9c49b85c103ca1c3c2fd89c112d627ec195828283cb06f47e781e50db21a3c48d41c586c643f438781c51f9e136c380821d21f6246a0dec297037a0a0214bc2a5052e0a841538ca914210a9e0de89c4852f27d426d85150dc61b643478a0485030a940c982a7138e0a5c199832b05010a9e56a82a5854a1a3c36d886d12c6285a152c93714150a863ae870f0e221b64436868f12c6282c3ae870f0db21a3c56a8a04852f0a941508296854b210c1428838854305d43478b190db2161437182a113cd0a0642282810f8e25d2140c96f13422b0c388871310da1b4c14082a512c62b5450542a593c60a8626d8514852f281c4f1828589b60b0a140c841140a25cc3e389a282232b940888136804700a401183e084eb1acc264426b8b3a00c2132c6631cfd09261d18746848b0fb434a410b884a042a01ac0f70069) (ReplayFast.packedGroup 6 0x4e421180011791009e0eb821d004e387c08b81af00f9009e155817703ae08742e781690a7216dc2e986f91f9e07cc2a2857f00ae14e42a284bb004e00b42558199099a060c0ad87bd0aae010411941f382d23fdc0eb4169895605dc0f281d7033223b41128169040e3e7c06481f2840f141c637416986a6047c3be8f9b02d23e7c131837683cb075c0bb822711d902ae0bb81d70156079415582f7095607d40928dcd03e6150c0fbc5071e7d02ae155835503ca075c0bb889703ea04940d188a70f462a7405541e582ee075c10e81990aaa342416584e11201075e0bb80310ece2c542a541cb9736203a0bbc177055506de4c1893712f105de0bb8233033206dc30281fd199624ec57781d7022e072c31d84df12f1075e27786051692387a0e5c6c7118906de14081771a3a23fa0bbc17702f724dc5114177946a18141a982331eb6261c487863a802735342d884f50c022a2c0fb80130c4a07343c64149a0ee1bdc7aa8bf0819f28b447d80cf1a122822089c5df0d19033e0bd88f7022605ec0a484fb16de18040eb8043019e230c46c817711f105260a488fc82f70524089817b0c0228ca0bdcb870292044c0eb81b713ae264c5b784fb12ba2744021889302f6274a0dbc149036e26cc0a481cb147a24e416e884e839705243fa8113145e14dc50586c31a7a18520dbca2d022613ec02181b710e622a444682dd102506de08984fb00862dbc16681b7039625ba0dbc11309f62c2a0a4c233022616dc0a4884905be08740f285d30df21bfc7e786c505fe045c6de8e1f108e013c0cc83d709be3d1c4254149822605240db82451b86081a122c1b705b2089408987cf09de060a0dbc8e9022613bc1224149920a06dc3f6811309de28141f082ed20ee1c0c0eb89d1042605244d6421387c200a400c8d8d159209cc1508e0904e9079640f82e9036f075c0db897c829b09ac56287fc822728ac0a681d70226264c41a8175139105365158113029a207c4888175125505360898a2b03ca20c4423814d0b2907960ef821303ca0be44d941e586be102c57682e7080623f40f28a0a85cf41dc517421383be26c404c82e706be0b74348821d14321ecc3808a06822728ac426811303ae154c4ea41139302044c426414d859a204a089c11303ae2752089c1131455014e0fc805282270bf451688fb060a0d6c51982eb185a09cc5ac87931b2e0d3c2f885cb029a0c8410987b315f61c1c089875e860b077c1c686a71eaa286a17ec1d70b9e181c2f88aa711ea24dc47741d783ae0b3c51983b70b0a28c40278a2c85f324dc4d342e59d9a2ffc2108ed483af0b3c51982e503ae0be411d8117046618ec4c042f985b208744928a8d12dd0bde113822506fe0e1430a42e980ca20a209ecdbd09d6045c09e826a85cb230c0eb80650465075e4be88f706a624d431d8117143224dc51486051eb6447a0e5c9a106ba281a0cdc19b0ee906de18082aa834f075c1c141998332069c4fc4199836e06644fa8573038f13d404041b793ea06640e38199059e069c49081a712d226fc0748898834f27a40cc89f50396069c30181b68397226417281cb034e15340cc8233107e270416e899f05d6226434c835b185a2cd406b41cb834e072c4f442e592d600841b089c0834f0b9444c81990b0a0e1c2a682cd0d320b6c1b081a711790b9646982cf03310b766d381490e29066647389f513f641dc37c8fcf13d208ec08b8199054d03f62bf80fc85770aec11942d3809e15fa165c2331656231a164c65f056a116c78742b5940224c415a86930e06288447887e51a7a15845eb84d90bae13d451e42b591e2288411d811705fe066610e870080cb0b942de8a8d043a00c403287fc814f06bc79d409b8332146a027c09b0be214dc2e682eb0b66013c6cb81f90ac1013e476873b013617c429b85cd05d616cc3a983f1097617c42e68abb009e08a41278373014e06d60da81a283f308940fc427b807e0dfa04dc2330a6e41dc37c8fcf0ea6087404d82b505fe045c1c790770df23f3c13d42b5846641dc37c8fcf0a6e1d4c10e90fb0f5e14dc3a98225043a08cc83b86f91f9e158415a803f20ee1be47e782ba8137026c68485370ea60af611990770df23f3c10e82bba1f6269215ac5370b9a20ac02085b281370ad46e1873b046641dc37c8fcf0a6e1d4c10e82b507e23fdc54e804107ea00bc213824f07e217347fb8abb013614dc62a84cd0b5209b47da83cf17aa12341f184b2856b08cc83b86f91f9e14dc3a9827b843a43ec46640418b620b8c17e84cc807b00f40204271807a291a132c03d14c1086e01e8af083a300f435841c1807a0b220d9cec90a86383a0cfc3f30881067638c8252825b04b4006419982b61ef20c1c5610c9a13220bec57b05a215f20afc991110904060fa898c81bf037c75140cf90ca2362058c17d17dd028601883f507361d4a023cb1108c900d6068813a802b00540798ee2802b3bac2938dcf00f6005c0238015193e3ba40af8e7f035a2d3c0e88fea802b01ec00b80150c2e364a00ac527192601ec00c8015008e338c77180351ba6040453c403582be0f8401a408b855e2d82042c2bb0116186c272408394462cb451a40818b96344a03fc117016101f63998232807b00f403e85d30b6e00f203ec6f90db201f2029c56115f500f616980530eb6014c39a803d00a6)) (q (ReplayFast.packedGroup 6 0x1fc16f821d01462bf4153400180fe000401e8031043a08cc0d7805680cb00f44764053807e020c03f81a315420dbc684876d04fa00c201fc083007e276449b805c807f173c119809d0106181c83b87030d5e01fc03280cb020200fc029885108162a9c4da405381060aac83b87030d5e0194628807f013a032c37b8f5503be04e40298854820321141c58a0e8197342450789371405028e018821d0575027647682ab013a01fa047c2210331020e04188ed00fe023c04e82aa811f07f404190770df23f3c03f80a3011e2342051c08300fe181416a813d0001020e04182d700fe020c13d82bd0061024e83b86f91f9e0aea041c07f01060aac049809d1349024e83b86f91f9e01fc047c1010465020e03f80830062089c15580530172365c30a4083807a0274000407f920a020c277807f0106028c0bb81af1426173c2c0880116fe0dfc4ed83e102920bb410989b6810705ec51a407f8126032c0f6807f16aa05c404180ce80ff241411989b720ee1be44e68fcf16a201fc04740cb82ee028e01e8a12812724141198a13055641dc37c89cd1f9e01fc4db80a301260ebc0c28aaf0361028e2e78a130be202941ab8b6281270d5c08b80a305fe0874065852104e6063c5474065812622c403283b701221cec029800080cb019449b88628127024c0cc879900c9024e0a68093111e41dc37c8fcf21f6087401e82d88127053404990770df23f3c16f821d05fe045c080838f1111024e0498031043a053483b86f91f9e43ec44440938b9e00f4049414d80ca144c438803d12323472032c0651162053404ec03d0b9e02720a6c87105b2087445890770df23f3c17f811711361d0488f84ef052e2182080d0fb043a05340184065829e055442c810105de056401e806482b331c40eb414f8556053c0ac817702c700f444e415984f60bdc16c415585561e840a74101820205da032c87100ca21f20a7c233115a01944404139902e20cc3728836821b2ce45a14101807a11a207ecd51144d03960b8810081970d3c1bc863881730d3c175822504e63364550824a80a7365c17585f100a502ae28d844f033101764e589c300ba0fc463584f5013501764e189cb139e0174000809d85a608da049c001009e03f203fd0fb222a087403f405d807a270a026c0fd007b00f402684f10f0e168c6c386011a1635a201ec04d07ce31ac01e404186fa0b2457388ba807b0134278810d0f0e12ec2d88d8715aa01041f38127007a2b6402e8ac91afe12d4396809280bb141c1be88c91d8100f60268d8709e21e1c25d85b10b5a168c1f38157007a179c3ce85f700ba073c5648189015d01761f3804d09e21e1c2d1803d1eba111c6c3815708aa114424484bb0f3a05040a9810d0a0e16b4020837d0f6a0764335824d0112032a01ec04d1b0e055c0a0815309e204342838787097616a402083e7083a15dc2f084a51eba257c2fc84470866017404e8b8706fa1ed454981d90cd60a6c13780e5007a2cf41d1828f0512077443d8c96807b2d7443f83c9162202ac7128e2f1c3636a47108481007902ae05c80aa81cb0df46128c0d175a1d3c60c40b981c207a401b86210c4607443348155090231a478b40ab9b8236dc1938bc6813b01346c38c751afd01362808117009a02ac020809d046602e46d98cc908cd02e6119804107ce34c42808127017212d422b80ab09e6131c25b8117019e039427f86db1f722b72072c09d046602e40208065126e230204ec09d0172241a04ecd31013902e61f38f5d088e14ec2808117009a010451d81af036e1b1c119404d9a620f9c27587750946013405c853b033502e605584a300820dac1be833111923af2055cd3107ce3d7404e8501088e2ba4482409d89e6026a020c4f307ce328c04d8041120901366c6811f0efa013423b409389e636341f38ca304f22aea020c4f307ce328c04d84c71b1a1404049804108ea257c2358157027e035406985590a020f9c27983231b1a131c2d88ac902fa0e02020c09300820f9c2798d8d157602747ae83e119461404263809b024e045c24e84a304ce28ec27982d10e0a071c2fb89b90156085412540ab865a141c2d885ad1012035c1ad808516ba08740058059127e22c417f868d1eaa198404a80a784be3a2a049c04107ce13cc651809b0efe28ea020c4f307ce3d741f08d8d0a02131c2d88ac91946026c2d685a90b46045c2e79077035e1be47e78041049e09b423a84a3038a24dc11991151355010628084f30082055c55540419b1a0f9c04940018082075c000869b009205dc155822900f60d4c39880f30156055c0b184cb0a86029a055c049088200542a1818302b21332020c1d7000201240bb802d044a01ec06180f308d63ed44764001800202ac0bb804101372c2c072404182ee0004055838f004e13bc020807d8ba212246664041833205dc00083f101560e3c0ad802709de2ccc7b382e4804f0fc40cc8fb50d3e026a000c1af008202ac0bb81d7004e150c00082ab086e12ac0f28f3b02c2053c1d583911bda35747568f0700fa308439f8e6a80fb30dc15c8251045203041a985ae80af2cac4ba404182ee075c0138543000212ac7714001855613bc0bb81d7004e150c1f281e5015606641c382f70c0a07f449d87ef0f42250c5b581cd045a1dac257861501f23f8c10480b90d0205047cf83dd025e) (ReplayFast.packedGroup 6 0xdc0e180710c422a7c75389611d5501ee0c9849909ad01de6fc83c91c0901d603a8077000215dc2bc806f07d6243203bc07504ba006c65c80010b2e15dc2bc804c80eb00042bb8579003601d443a856f0dde165c2c288ae80eb01dc308862300e901de1018a888037000456a803d0036097c44e401b8002038c0038ad500362a545da8201041638cc14e807b00ee188433c826880f7000456a803f176a13c425082c7000a01ac73585dd0bc2100424c817f03dd006e00080e3000e017c1308e2b1bf215dc59a8dff053a01ec01683df003501ee0008577007e1774278800502961f3426384d71fb601ec216830106220b140838d19177e06fc6bb414b800200fc002806b09320cb40c940db800200fc0a085770bba13c400284c709ae10b46fc8e671cbe349401b84d1026d01ee7ed819c80df0004196803e80bf000456a816280370004002806b007e09847158df90bca17742bb8253074e02ac06a8d28800f33d4000801b09e2133c2648cf1007e10b4674832d000e134465a8c8f19e5001e000818f1522006c01e84f10992168c2d685b1099e0fbc2bb805f000e00fc196807b19b6110c5cc85e119e2028435a86270a7e01bc1478cd280f7021c59283c905c22cba02fc001003613c426784431732036c019842d19d21324678803f00e2189c35a80a109a233cc65a832d191d006e000803f19ea17840c0801b00be33a40598b990f8a29b405f80c319961424679405f803627c4679401b800200fc67a818119ca0274674809f17320c0c66b81dd19b60a7c293800700be006c0ae807b0296333c0608cb5037607a41e58ced03da33dc2ad81e483db120c54041e9800233d40c08ce5013e2e6403d80c3013a3e7c674401b8002077466d8cf50302339404f8b990a4e001c04e8ce90606335c00d804919a60eb412141dd8002063c6728cf50302027c5cc809d19d2162c00d86f11f3d06ce56a800082bf063c0af405d831e01720b4c03f04ba055c610413780e21a94050403f9dc6000401f857915b201640268ee480eb00dc03a403f800213d4000818f036617240a885eb0bee0774293803f056200040c781b302a2172409b8edf05b623fc0b48e86807f00fc11541dd800206cc7c58edf17f6027c0598ec91da2022477041b39dbe06cc0f481dd17f507a60c781b303da002c0f98e0f03d20c0420c841701a62644015813b14d507ce0d984190186199a0f6c0010606020412c41e98a4e32340f480f104823a1a0f4c1b312f601ea0f2c4970b2106ce76f8ed101662fec2938edf01662fec04e8ec9191a373c0c78ee31d9229bc74383650afa3b940d985430586002c59a8219037a02420eec09f1ff23b220ccc00109da007c7d488070331076601681ce83af085c2858292839f0bcc1398c2c838f13d400041c589da00020dbcc6b000106c67fc8a68827304e423041af9e6a06bc7a14111800213b42be8111003e3cd47a18157035f02cc61541ab826e00020cdc00109ea387c0ccc153028501ce01c8072831f0b3c000418999a212aa0c2c25704aa0344014813a80430ad44bb8021114105f65d38bf9012a05ee26882b482f305e40bd8c07013e3bea0bdc09d0172302a0bccef5180a02cc778417797ea3afc059809f1d763fe475c417585b6197c29f8e9481f703ec7c7417197ea382c1308e8082d3024c29f4159902a2254456888316ee21d20aac00115aa12aa0a7c15700ad05367948f390166307a0a4c0010bce172402b4143800218044118d5f01f904f6157804a827313cc25d84410efa0fda096cbfd1d9602e4769411980ae150c05541158976131a006c2cf0be617243ab85f10b5215dc2f284c70992055c006869f025a233a006c5a70b92117c7b1800d1fe643ac2b841058fa608244ab407d80fa12aa081c8dd118a046452c41018f4a083401740fd8a62073428840e588e606b2067c4b902cd032e88f84ef03e2032c6478166819707c47b54075883a01d2038c41d00e101de20e80768147107405140a1883a0282063c41d081102e621081988167108c0cc409f884a066204ec41f0331026620281988127136c0cc408381a2020a045c1f90171011e243804681130f0c0d54083818e022203fc5ab123d018e78584d11a89015e0bc819880a71e74047400180a6015c00081030115015e02b8063013a024c029809f03be020c04c807f0be20d3c30385f88003000451d40a38002138a050c00109cd027e0008856813b00044ef4093800228da041c001144d01fe00089ba80c7000402b806300fe28da031c00100a6018a03fc001011609ec51d406390ae018c03f89ba80c70004067805700c607b451b80830332289c26d80e50895020e02b806303ea263403181850002015c031880d1006027c4bf8001019e015c03181ed101a0064016828305420d6c0b880fc80c700042f8805701160dfc51b808302e2041403185c3060228ec11d87010136106c26c814302b6141c0058f931ed9020e00080cf010628dc0458a3b013613642258a268117000450b40838be20dfc02b40638002262c000836f1542015c1a9832900c613042e680b280ff05d4513405780022422029c001048d013e19f8a3e809b161451c403f8a4e1a6c0454031859a237a000c07f0002013c03f80310142087401f85cf009a024a01fc03100a60002018c001007e045483b86f91f9e))) (q (q (ReplayFast.packedGroup 6 0xa401680c3017e03040c08e23004e04ec0b6816703da34f42fc812503e9035e05f8027019f07a407e407f8afa01be037824f003200b4012867501ae01bc127802d01860094014801903c2087406190d280df030c0168f9f00fe009c05f806f0986033a037c07f00de052c114817904a608a401280290032078405f802d14e6086415c834b176e1aca0a4c09d013e2faa075cbe91d2e02cc74d407f804a00a400c81e1037e030c060802d0452388c7ed858f043901be0df8025005200640f080c3018200b47cf858f0acd009e01680c31f3e07ec07b80ef01863e3c0a64009854e05da003c4c30039000e01f800702a6000c002c1e91995000e003806f00aa00dc01f800502ae056c004814903ca000c02d845f004e052c261802300be23fc0868b8704460bd40ce82791fb63944604825d1c31009e002803f000e055c0ad807f00de015401b8009029207940a0805b08be15f4013854107ca27cc28380890fae0bca044c19d04f2197c010407f80de00147fc406f807e001c0ad8169000500de01b8005007e001c0ab815b00120524001807f007e0794003800502ae117c261805f00de2f4471480b313e23872037c00709860014049805d007e0794001815300b6055c04480eb016609840378e9d0ac60962075c45f178a2fb412d838917ba32dc6044089800e130c002809300ba049401f81e50006054c0a0805b02ae117c163865900de2eac5e28bdd03be209c40e87b1060e2552037c0b304ba397c0448e68806f00fc002800702ae056c004814903ca000c02d845f183a00dc78c84c300be389c130825d1d521964733405f8a86100201bc005007e001c0ab815b0012052400183d700fd000e01f8005000e055c0ad8153001205240f28233024a016c22f805f0086000c2a089f305c60bec7dc803680bf001c092803f00b6054c0ad824302b100de12186ab0e22017c5c3886710b6072c01b405f8b7e0a9c2ff4003800a00fc0038157001205040a9814900de00fc0ab80ab0afa15342ad856300be30446f08f1f1a96396c0dd80e1055a161c0e0800304c9017e01f815700be06445e28bdd184606ec1568587040207045d480dd17da2e2c07586df17c908061008203152a2f420c8c09f007237ac7338f3d03760384156858704c901be01f815700de02aa0b4c005007e001c0ab8009029201fe01f81e502ae02ac22f84c7036216c42b1885d0a0e0aa40c88f1b013e307a037c0430361017e5d5809f1ab100260028007007e006c0f681dd007e016c0ab845f024e047c0a78c211e7602cc04f8f2b1e3a0f0c4678c850986032406a807f0445001602f8005000e01bc16780088143125411e400981422eac1688009178902860a0803e801306945ee80a1001208f424a8c1e80132f7422f81b3007e041c0ff81690bee00245e8423d84ce21bc08a40a1983a305c22984d1020e028415a86cf047a411c71642d182a600fa167c00700f7055c01f406f807e001c0ab8007000a00fc22f8c2103ca041c037807a831f063c5b341a7831e069a0bac18f02e903ee0c780fa859b063c46d4159831e0562081c18f020500360c7863880030034000410d831e0432018c18f0061004e00980008083063c02042cb831e2dc2058c0b1000102060408000858b063c29f404f831e013a06fc0df000105fe0bf80008087010c00041bd831e06f2160c18f05810b0e0c78ab88423084400041e783ce00020c6c18f03190af60c783a88577063c6bd42b18e860002155c18f0f210076000818f0039035e06b8000817b02f400042a9831e1bc2153c18f10f5087e0c7821e82a30544000429f831e1d3214ec18f16b50a6e3908000852f1bac000428386260002140c18f11a909fe0c7836884fb063c594427b831e264213cc18f129d09d60c7864884e7063c1a1426f831e252200fc01f000109b60c7867e84d7244c00042698a320002131c5250001094e0c788c884a3063c45d424d831e22e211fc18f047d092e0c788dc848f063c3cf42459f660002121c823000109060c7894c8457063c4cd4229831e1a82113cd4d0001089664e80008443063c567421d8e36000210ccaeb0001084e3ff8000841f1bec0004209831e4302103c79b00010816312800083ff1b2400041fd9f5200020fccf8b000107d60c7835883e717bc00041ef8bce00020f6c5e1000107a6300800083cb177400041dd8bb600020e1c5cb000106fe2e48000834b13c4000419d831e0df20c9c18f03fd06060c7837a82c7063c1c1414b8ae60002083c577000104060c782da81b715e400040778bca000203ac5ed000101ae2f58000806f063c42f401b8bc60002004c001152a128459c820f02b611542fc85db001100160c78001003600dc002806b000e00fc27e845508a601541e180750bee176c16d803d15aa049408f84c30802040203ac001031e1bc47ca4069831e01a200dc03700363ab202dc32d000100de000801b000e00fc03a832d000215dc2bc803f0bc21774002814102a6016c6d780e1006e100406d4037831e38e416d8005006e0a242fc4037831e38e416d80e10de2087c0028077006e01c43108679029638cc0838205061e0ccc0d28f75055239b20a5c27f0bf1041e72885b11c6630b410286190236360202dc0010aee15e401f85dd000a016c1e48bb510fe135c15f82571c0a34bc4948eaf0536) (ReplayFast.packedGroup 6 0x2740228009006a087c09d802b04ce005c014803b0e46082412380710092003c144822f00e6036c03c403580e20124022803b0012003c04e808516da01bc6f2826701b601841d780350b21021602c80b680c3002c098806104a101c6024804515ea00241a78ceb068a0bc409c4049808a2bd401d827b04520c540ce80850691011601d804504f608a40ce834f00d202b40b685b502d601240c781a9052901260f48b86808b011404e8058808b02740228049047901be6f28b6d01b61282024c0450076002406480c301a612242078049010e1c8c0b581a1023a048c150829b001210b46588070809312542448268808b00ec007800b013a01140378ee7009205f2037c00f013a002403d803b00de141a043c1930e4501be1a7840d04250126053806e808b003c04e800900f6002c01d821f055201242dc8c2d0b4a01ac0f481730a1e05f4037807504ba036c709828b008901be0488eec8093087c07a8722808b0aa410f85b9185a16c42d282f100d60a14155403b801202740078049043e0aa412380f1057616e4022803b00de01ec61685a505e201ac03a82ab01b62d82037c04900120aa404e886f087201ba03dc00b00f6094406c872680f734dc7cb8ebb02f63afa01dc045009203c4154821f0b720aec007800b027e2bd40a2813b035a0e940c3826d1cee371466e8c8b01ba00ec3db40798e4e09447604045801200f4004804901e20114154823f051a01cc03c8b27007d01e6102820f015101ce5b981e9097e06aa024c0090092112401f4049809200240f985f70532039c022803d053602a2024c009007a01240f985f70e62002403c8073041604e2039c1f30bee0a6c2d7406f9b3601d2024c0490012036c221822f00de17dc15780e7007a06dc0544071833a09bc75e406f8012110c6cd806a80130274004801503d207f42be806f03cd002604e8071007e02c42be81e900d6168c0048bd70319002604e803f158e01ec058840d03d201c42be8f5f10ee150c0078b6d05320d3c0ce800880e307f4058400f801e01c415c80c700e606fc0a8806b042a255a039c00f00e2031c15c808704aa0afc1d180890ef6061400c895703b207cc05b80d700e6023c0458ebe81b3036c12940d7816e3a147068ebb04c22fe4045c25301b6149a039c0b700e6035c0b8808b0a4d035e2c2825080e73b140398d3e816f024405b4071801e01c4063c21f055224ca038c0c7038601ac2fb8075052e01c408240c7838601d414b80d6801f031c0e1829700d601d42fb800f01af2cd40838014801f09fc14a821f0552003c01f40c7857209240df815100d617dc18b8104816f0a9c76240ad8392074c0b6407b80f604b204dc2a9013502760df81f9020e01ac0f48014812f0274059803f1d063fd45f34095827e133a039c4d104e901c606d801480c3002c04b80950a9e2d92019c27d067a027c01986e707820054046833d105e3a2c3658eed00c2002c0278eeb01c611245ff40619dda3a2c05681bd0121013e2a78eeb018e112421e86c117fe3b34315825f00e500ce04f8061002a023406b803f067a20bc3d48edb01be1de439686e70546036407980f719222ffc05b803300e2188433c81d104e206ec0dc8ec11a76013c1158163063239ec1998ab70015037e02c8eec816f05cc56d8dd11b962dcc24880b7110a143c6b58dc503aa0a0c686825709a204cc00540d79d160cf401f40ad966a095c59881c312ae01aa04fc03f067a3b52046c10703f1005604f80ad01ae023401f8015137200641f040d79b9e033e05d802507c102c601f8173158e12ac03d83f10afa3b5c0598c00815b02b403e803e815b05cc01f8b331ece3b540598bfe813f12ac01f409b81e21a6c29382aa811f37241d1891c8117036c026408984aa095c0168886810307a4298407f96e62b3203dc07b17f2027c763407b813a02cc5fb406f81de07a40fe806b0f8a199c556406d98123be40598f02808f3c0c77c809d1de5009e1538ebc804b009c08b802501e6000a013c025008e009c07980e7099202fc4a986b30ca23acc4224047818600b401280f3008e22ac073846b08f1011e01280f300f6133a01bc0eb029202240584025806e00b401280190102073c0da8019004a011c0408037005a073c0368027017e033c04d807e808f01bc2be80468103011c037857d006e08a40458037018602fc28880810346026c02d81e2810307a4465407f895602b2036c06f008e00dc01280190afa0404045822903b1011e03f8f23020201bc06180c10b2200b420a802701b202fc040805701da12ac0f488cb00ae12ac12281c3034e098c0d78257008e147c097806d016612145e48baf17c6134410d4081900e01fe037802d011e00dc01388ab00ae01fc07c80ed01ae17dc1578081005a006401282f3017e0304014822104e609dc0c540d780de00b404788ab00ae02fc061802700fe143c01280f9003200dc17984150052081c5a782290276062c11c8c291e8202cc097403780de00dc06180c10b22015c07c8241005a105405f8029010204ec12b80d70a1e0b2415382cb0cdd00de01380bf019e00dc037857d07e2030c0168415015611ac0c440898172037a01bc037018612ac05f850900b63b8203fc4a7048500de05f80c3005a01bc20a80270052035c03f813b0a1e059c0448117006d01fe03f80d70956)) (q (ReplayFast.packedGroup 6 0x141c6068f09003b02cc77e400d833a00240e2800d0102005400e802d005613246478ab4805707140ce8009039a0a94018843d09860154565805f002600fc08f81c5001200ac0018701021a03f4410821f03ad00b60e2801f004f3bfc01d8062803b07140ce800d0102005400484cf002e06cc3928a12802f1fe40bc4015838a0024118811502fd00360e280010a46263c00a865e80170674004800d0002002c0e2852d014207ec01a8017009202aa00cc1b1006a01b2006c005001706742838f048013000c004800d0016003e0248007099d002e00485f704fe04e40168019036600a4005800f007a00cc0f4800d003a009c034821f164e073c25c850f08a608fc15b856b0081009e00e80090bee09fc09c800f007a00cc0f4800d055e340c25881f6803b00242fb827f027200b400c803d0052003406180d304f60aa40e782af12a22634054400f8012003400e823d0192000c09c800f0092009a00ec5f7003a09fc001401d800600242088001007a06cc0148033003a003409c800f0a7a002c00c8569009a163c06080d1015212e461e404d804e0064004803d005217dc2f9801d001a0abc10f84b90aca059c261820c804f002401e85f7006607a400681b7099e115413e86f3055d002601485f700660074006800304fe0024028853d009a002c3ec8c9a8013009c2fb800304fe00cc00680570012026c293813c809b17dc014800304fe00cc00e800d00a214f4005856c804f17dc014800304fe00cc0f4800d008a0a74255807d100e01346c6802700160abc2598473091a15ac0294051806606cc6808f490179013e0e3804301d2228a026c1c707c1012601e83ed142500260a78008808f0af4004404582ca002201fc8b5001100ee0a08008806f055c004403582ba0022019c1ed001100c60f28008803b0774004401b80ee0022006c01b0011001e0a98008800300240a980090062041c0a58001000e22ac3858077099200343ca4007801200c403b8153099d0006004805b001200c40008077000e041c0a581ed02a6000c01384c9099e2e1c2fc810d003a067c147828716ba158c0ce8253002d001e0048031020e07b40008003000e3d7c1614007801200c408386b702a6081470f8877000d00c60048161037e07bc00185f704fe00c47918182806300a40df81ef0006002c004803102a6133c2648b03003a00f436a4031800606fc0f785f704fe00c415482090a7a020a018c00902a6000c0df81ef0bee09fc01880a509920ac45094031837e07bc2fb800304fe00a414a82b90a7a02ba014c05b001100463c2814c801b014400e4007803a447a001c0090202071c001800d03da01940148007098e06dc267815302ae049c055803708ba0b340cd853112c211ea003c0110006003440d80070e02283a008c00d000e206c3808065002200ae0e3814280230034003881b0e020a040048065038e051c0f8800d000e07b402d802904d62a8c14f85f910361c0445f8b0106c2148c3c7816302e9001e0048065001a07b400181c700b615f4462824b11fe004c551811304661ec408b911f019603f40fd8011000d00a60068065038e06c40a58904801b0194006400f8012071c2178120801b071c0068245033206fc0d88059009a0442006c00302020b3447f823702aa3ab2001c065001e144c0e384ab0006045c26484bb001a02ec05f80c3004a14247cf804b0299003600481c70a2612ac0018117099e003402d8dcf005212e40c981668053003428984ab0006045c0e384c90976034c7cf802902ce03ec0a640298956000c08b84c90976034c7cf81d50299003e013803d038e0034289800f099e045c63a831d0005009e01e81c7019d003e00483f1001a144c02d8102801b144c0d18009001a144c0e38507024a06dc02d824d033a003c0a38f05046205d2007cf05021206b2006c0090a26071c5548507024a06dc02d8af5001a09340ce811b03d6059c7fa8f04801b144c0d14009838e0022005c5f70572041415986770019002601f800b001207a40fe806b087a168c39440098016002401f8433013a003c01e882f00661b2c776400f807e002c2248b731b163d9c2cc8de88013002c04e803f03e601d42fb85a50386003c1fd80091dd6122c0af8f6700fe08d40ea807a801300240b9800f09a201d40e1809d04ae06145b98d3a801f002c007809d007e0056244823c8013009c00482c51d19002e0058014804f0024080400b80160024080809d004e00a40158099006221aa015c009058900a604b8e88804f00fc04e8ac71da9002e01f8523042100260048027011a01640058029091200fa014c009052e00a42838eec80530024013803d00120a5c019803e801700240138297007e002c01e8b26801f00f404f400b8012003c0058027038601d401a803f086610f4014802b1daa3bb45ff8ecd1d160ef437380e3009d00a60048027011a091c01440358012009c0e18075001e00d41ce8fa6806b002401381c300ea110c04a402b80120a5c0078134805300240e18075004e036c046806b0bee17cc00788910b2626641484027852e005200bc06d1b9e011a004c00f001200ec0228af50092005c06982a90276043c5ac8029054e3b04245802680532db46f280db075d005e02480450076003c04e8071006a087c123813b0056099c00b80b700162d340958250802f) (q (ReplayFast.packedGroup 5 0xa4006800b00020014289819d038e00d400384cf009206c4016400d801600040ed800504ea09442e28585038e001c26786e10092024a005c0052252002c0d98005033a094c0d285131e0a3c246ed800d181a0384786843d099e3bdc01d8039004e04da006c1a50012112421f8d9b03dd002e0e38009001607bc0df81b1000a144c0ce85071e1a09d416580931e5d002e0028513033a00342838f05001601140b38b330971002e00580050a2600340ce85071e0a00247b182c10bf200c456584c3001e0fc411381f5004621dc02a803100be0a741498535042e00ba007c15502dd0036002800b0a26141c006800f1b9e02ec012804a801f001413a80930a26141c0058def001a33e45be803102ce2bd425c8da1017e034c0ca801104da0394256400d800a09d40498b7d006200ec01b84c3184a017c15380cd1c5e135c32c82610ac603fa005c031000a144c0ce84c7099e16a42d880370a0e002c13a8093184a3c8405c8f390f963cb2005cf050f9605e2002c009001609e40e280050086094a002c00b04f2003400280150012071400780210056131c07e8127018a1104009819d039a0a9410981f50a7615f200ac00b04f20034002800f038a020400a800903de168c0df82cb1bce004c01f826d045a32840cb8d9e801f002c0d98252801b002c13c81c5001e002c13c800d000e007a006c007001609e40068001038a06c416584cf006a004c00182a70afa21dc124823b0a860634094400d8002002c13c81c50362263c13a80090a5a2d1c006851101aa082401a82a70afa095c08c8066801b00040e28057006e007a005c19d001a005c0058001038a06c400d8001038a006200dc6b71e1200d400e8c0c802f00340ce801b001607140408021002a005c3fc802b181e3c2c0598efe80430714040801f099e13246478ff5008d006e002800b801601744bb82330012013c010400d801606cc006801b000a287200dc1a5001d003600481ff033a002c00680210952069421e84cf0076126c2248433007a001c7b58013000603f429486bd0492034410f86cb0066028c00d86d11a0a343c6a08d2b016a351a019cb3f0f82204200dc0a30d9e1ad48238627073e2ee404085291ada042c6ca400d834a00240f785a30876131c01d8007087e3c2c6a28c0f1bba028c07081bb0d9e04dc8238f8480170674004800b001a006c0d280270076133c264843d0449009e01e81a5004e10cc19e865e804f069400481ef0b46131c21580328037002c0ce801b038e00240f785a3037e13240d880268067018c77f401b833a006c0188033098e133c2d485b10f96005a019c00d0462006c0ce8045005b) (ReplayFast.packedGroup 0 0x10be2002455380028003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31625 : (runProg 6 (evenMask 217) (s31625,get4 s31625 0) p31625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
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
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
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
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h47 h52 h54 h56 h63 h64 h76 h84 h90 h106 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s31625 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4680 u50 50) u53 53) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R (R Z5720 u38 38) u107 107),Z811,Z811⟩,⟨Z1770,(R (R Z6846 u28 28) u52 52),Z1770,Z1770⟩,⟨(R u126 Z3302 126),(R Z7512 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5095 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R Z6092 u47 47),Z1105,Z1105⟩,⟨(R u7 Z1990 7),(R Z6979 u47 47),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3524,(R Z7688 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,Z6404,Z1341,Z1341⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z7174,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3863,(R Z7785 u52 52),Z3863,Z3863⟩⟩,⟨⟨Z625,(R (R (R Z5484 u53 53) u109 109) u117 117),Z625,Z625⟩,⟨(R Z1603 u127 127),Z6700,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7327 u40 40),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R (R (R Z4300 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4948 u53 53) u90 90) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z885 u22 22),(R (R Z5802 u50 50) u107 107),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1822,(R (R Z6876 u40 40) u52 52),Z1822,Z1822⟩,⟨Z3351,(R Z7549 u47 47),Z3351,Z3351⟩⟩,⟨⟨Z291,(R (R Z5158 u84 84) u107 107),Z291,Z291⟩,⟨(R u7 Z1137 7),Z6192,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2061,(R Z7020 u52 52),Z2061,Z2061⟩,⟨Z3610,(R Z7715 u47 47),Z3610,Z3610⟩⟩,⟨⟨(R u106 Z473 106),(R Z5358 u90 90),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1390,Z6468,Z1390,Z1390⟩,⟨Z2488,(R Z7217 u28 28),Z2488,Z2488⟩,⟨Z3923,(R Z7812 u47 47),Z3923,Z3923⟩⟩,⟨⟨Z679,(R (R Z5534 u38 38) u109 109),Z679,Z679⟩,⟨Z1642,Z6750,Z1642,Z1642⟩,⟨(R u121 Z2955 121),(R Z7392 u47 47),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4388 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5006 u38 38) u50 50),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z938,Z5960,Z938,Z938⟩,⟨Z1858,Z6894,Z1858,Z1858⟩,⟨Z3390,(R Z7589 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5213 u22 22) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),Z6260,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u106 Z2166 106),Z7061,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3651,(R (R Z7738 u28 28) u47 47),Z3651,Z3651⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5408 u53 53) u90 90) u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1490,(R Z6548 u28 28),Z1490,Z1490⟩,⟨Z2589,Z7258,Z2589,Z2589⟩,⟨(R (R Z4148 u38 38) u84 84),(R (R Z7849 u47 47) u52 52),(R (R Z4148 u38 38) u84 84),(R (R Z4148 u38 38) u84 84)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5594 u53 53) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),(R Z6777 u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7441 u47 47),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4472 u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5062 u22 22) u38 38) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,(R Z6024 u52 52),Z982,Z982⟩,⟨Z1898,(R Z6927 u40 40),Z1898,Z1898⟩,⟨Z3470,Z7614,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6324,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2259,(R Z7133 u28 28),Z2259,Z2259⟩,⟨Z3758,(R (R (R Z7760 u28 28) u40 40) u47 47),Z3758,Z3758⟩⟩,⟨⟨(R u76 Z591 76),(R Z5437 u50 50),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u63 Z1560 63),(R Z6620 u47 47),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2648,(R Z7288 u52 52),Z2648,Z2648⟩,(R (R Z4219 u22 22) u107 107)⟩,⟨⟨(R Z779 u12 12),(R (R Z5654 u38 38) u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u106 Z1743 106),(R Z6815 u47 47),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z3115,(R Z7463 u40 40),Z3115,Z3115⟩,(R (R Z4598 u50 50) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4714 u53 53) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R (R (R (R Z5728 u38 38) u53 53) u109 109) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,(R Z6851 u40 40),Z1788,Z1788⟩,⟨Z3317,(R Z7520 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5104 u38 38) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1113,Z6120,Z1113,Z1113⟩,⟨(R u71 Z2010 71),(R Z6990 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3548,(R Z7693 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),Z6420,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2449 u107 107) u109 109),Z7184,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3875,(R Z7791 u47 47),Z3875,Z3875⟩⟩,⟨⟨Z646,(R (R Z5499 u53 53) u117 117),Z646,Z646⟩,⟨Z1614,Z6713,Z1614,Z1614⟩,⟨(R u63 Z2842 63),(R Z7353 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4958 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5817 u50 50) u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1844 u40 40) u52 52),(R (R Z6881 u47 47) u52 52),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z3357,(R (R Z7558 u40 40) u47 47),Z3357,Z3357⟩⟩,⟨⟨Z295,(R (R Z5167 u84 84) u109 109),Z295,Z295⟩,⟨(R u7 Z1145 7),Z6208,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2074,(R (R Z7028 u40 40) u47 47),Z2074,Z2074⟩,⟨Z3615,(R Z7723 u40 40),Z3615,Z3615⟩⟩,⟨⟨(R u106 Z484 106),(R (R (R (R Z5369 u38 38) u53 53) u90 90) u117 117),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u76 Z1426 76),(R Z6488 u52 52),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2498,(R Z7224 u47 47),Z2498,Z2498⟩,⟨Z4068,(R (R Z7824 u40 40) u47 47),Z4068,Z4068⟩⟩,⟨⟨Z689,(R (R Z5553 u50 50) u107 107),Z689,Z689⟩,⟨Z1649,Z6757,Z1649,Z1649⟩,⟨(R u121 Z2959 121),(R Z7408 u47 47),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4405 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5030 u50 50) u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z943,Z5976,Z943,Z943⟩,⟨Z1863,(R Z6898 u47 47),Z1863,Z1863⟩,⟨Z3422,(R Z7593 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z326 71),(R Z5222 u22 22),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1187,(R Z6276 u40 40),Z1187,Z1187⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z7070,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3670,(R (R Z7743 u28 28) u40 40),Z3670,Z3670⟩⟩,⟨⟨(R u76 Z579 76),(R Z5420 u38 38),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1498,(R Z6568 u28 28),Z1498,Z1498⟩,⟨(R (R Z2611 u118 118) u122 122),Z7265,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R (R (R Z4174 u53 53) u84 84) u117 117)⟩,⟨⟨(R u71 Z739 71),(R (R Z5617 u107 107) u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),(R Z6791 u52 52),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z3046 121),(R Z7446 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4498 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5067 u22 22) u50 50) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1046 u22 22) u53 53),Z6040,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6937,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z3489,(R (R Z7624 u40 40) u47 47),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5260 u22 22) u38 38) u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),(R Z6344 u52 52),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z7153 u40 40),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3763,(R (R Z7764 u28 28) u52 52),Z3763,Z3763⟩⟩,⟨⟨(R u76 Z595 76),Z5449,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u63 Z1568 63),Z6640,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2661,Z7295,Z2661,Z2661⟩,(R (R Z4231 u22 22) u50 50)⟩,⟨⟨(R Z784 u12 12),(R (R (R Z5659 u38 38) u53 53) u117 117),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1750,Z6831,Z1750,Z1750⟩,⟨(R Z3119 u122 122),(R Z7474 u40 40),(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R Z4614 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4912 u84 84) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R (R Z5738 u38 38) u50 50),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1797,(R Z6858 u40 40),Z1797,Z1797⟩,⟨Z3321,(R Z7527 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z268 u22 22),(R (R (R Z5111 u53 53) u84 84) u117 117),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1124 u118 118),(R Z6152 u40 40),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2018 71),(R (R Z6998 u28 28) u47 47),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3566,Z7698,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5332 u90 90) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1375,Z6436,Z1375,Z1375⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z7195,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3883,(R Z7798 u40 40),Z3883,Z3883⟩⟩,⟨⟨(R Z651 u109 109),(R Z5512 u107 107),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1633,Z6731,Z1633,Z1633⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z7359 u28 28) u47 47),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4342⟩⟩,⟨⟨⟨Z35,(R Z4971 u109 109),Z35,Z35⟩,⟨(R Z915 u90 90),(R (R (R Z5828 u53 53) u109 109) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1849,Z6886,Z1849,Z1849⟩,⟨Z3375,(R Z7568 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R (R Z5179 u50 50) u53 53) u84 84) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),(R Z6228 u52 52),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2080 u120 120),Z7037,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3620,(R Z7727 u47 47),Z3620,Z3620⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5385 u90 90) u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6508,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2503 u110 110),Z7244,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z4116,(R (R Z7830 u47 47) u52 52),Z4116,Z4116⟩⟩,⟨⟨(R Z702 u110 110),(R (R (R Z5562 u53 53) u109 109) u117 117),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1654,Z6765,Z1654,Z1654⟩,⟨(R u121 Z2963 121),Z7419,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4416⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5038 u53 53) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z964 u84 84),(R Z5992 u28 28),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1868,Z6902,Z1868,Z1868⟩,⟨Z3428,(R Z7600 u40 40),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5231 u22 22) u53 53) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 Z1202 56),Z6292,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2198,(R Z7079 u47 47),Z2198,Z2198⟩,⟨Z3727,(R (R Z7749 u28 28) u40 40),Z3727,Z3727⟩⟩,⟨⟨(R u76 Z583 76),(R Z5425 u50 50),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u126 Z1536 126),(R Z6584 u40 40),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2635 u52 52),(R Z7273 u40 40),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4195 u22 22)⟩,⟨⟨(R u71 Z746 71),(R (R Z5626 u50 50) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R Z6801 u40 40),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7450 u28 28) u47 47),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4527 u38 38)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z5077 u38 38) u84 84) u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1051,Z6056,Z1051,Z1051⟩,⟨Z1957,Z6955,Z1957,Z1957⟩,⟨Z3501,(R Z7628 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5280 u22 22) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),Z6360,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2282 106),(R Z7163 u40 40),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3829,Z7769,Z3829,Z3829⟩⟩,⟨⟨Z599,(R Z5457 u38 38),Z599,Z599⟩,⟨Z1581,(R Z6656 u40 40),Z1581,Z1581⟩,⟨Z2665,(R Z7302 u40 40),Z2665,Z2665⟩,(R Z4258 u90 90)⟩,⟨⟨(R u76 Z791 76),(R (R (R Z5683 u53 53) u109 109) u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u106 Z1755 106),(R Z6836 u47 47),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7484 u52 52),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R (R Z4635 u53 53) u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4931 u22 22) u50 50),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5790 u50 50) u107 107) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1816 u107 107),(R Z6866 u47 47),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z3326,(R Z7534 u40 40),Z3326,Z3326⟩⟩,⟨⟨Z287,(R (R (R Z5134 u53 53) u84 84) u117 117),Z287,Z287⟩,⟨(R Z1128 u118 118),Z6176,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2023 71),(R Z7007 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3589,(R Z7707 u40 40),Z3589,Z3589⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5354 u90 90) u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1384,Z6452,Z1384,Z1384⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),(R Z7210 u40 40),(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64)⟩,⟨(R Z3903 u84 84),(R Z7808 u40 40),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩,⟨⟨Z657,Z5516,Z657,Z657⟩,⟨Z1638,(R Z6743 u40 40),Z1638,Z1638⟩,⟨(R u57 Z2941 57),Z7366,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4355 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4991 u38 38),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z919,(R (R (R Z5853 u50 50) u53 53) u117 117),Z919,Z919⟩,⟨Z1854,Z6890,Z1854,Z1854⟩,⟨Z3384,(R Z7583 u40 40),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z317 7),(R Z5208 u22 22),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),Z6244,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),Z7055,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3644,(R Z7733 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z531,(R (R Z5395 u90 90) u109 109),Z531,Z531⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6528 u52 52),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),(R (R Z7252 u28 28) u40 40),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R Z4130 u84 84),(R (R Z7843 u40 40) u47 47),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5577 u53 53) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1658,Z6770,Z1658,Z1658⟩,⟨(R u57 Z3020 57),(R Z7434 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4454 u53 53) u117 117)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5057 u22 22) u84 84) u90 90),Z88,Z88⟩,⟨Z969,Z6008,Z969,Z969⟩,⟨(R Z1893 u38 38),(R Z6922 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3447,Z7605,Z3447,Z3447⟩⟩,⟨⟨Z334,(R (R Z5239 u22 22) u109 109),Z334,Z334⟩,⟨(R Z1229 u84 84),Z6308,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2242,(R Z7104 u47 47),Z2242,Z2242⟩,⟨Z3735,(R (R Z7754 u28 28) u40 40),Z3735,Z3735⟩⟩,⟨⟨(R u76 Z587 76),(R Z5432 u38 38),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1547 u90 90),Z6600,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2644,(R Z7283 u40 40),Z2644,Z2644⟩,(R Z4202 u22 22)⟩,⟨⟨Z754,(R (R Z5634 u53 53) u117 117),Z754,Z754⟩,⟨(R (R (R Z1733 u38 38) u42 42) u50 50),(R Z6808 u28 28),(R (R (R Z1733 u38 38) u42 42) u50 50),(R (R (R Z1733 u38 38) u42 42) u50 50)⟩,⟨Z3103,Z7457,Z3103,Z3103⟩,(R Z4546 u38 38)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5088 u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1074 u117 117),Z6072,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6968 u47 47),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z3517,(R (R Z7647 u28 28) u40 40),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5287 u22 22) u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6380,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2286 76),(R Z7167 u47 47),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3859,(R Z7777 u40 40),Z3859,Z3859⟩⟩,⟨⟨Z618,(R (R Z5475 u50 50) u107 107),Z618,Z618⟩,⟨Z1590,(R (R Z6680 u40 40) u47 47),Z1590,Z1590⟩,⟨Z2706,Z7316,Z2706,Z2706⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨Z800,(R (R Z5698 u53 53) u117 117),Z800,Z800⟩,⟨Z1761,(R Z6841 u28 28),Z1761,Z1761⟩,⟨(R u126 (R (R (R Z3210 u110 110) u118 118) u122 122) 126),(R Z7496 u40 40),(R u126 (R (R (R Z3210 u110 110) u118 118) u122 122) 126),(R u126 (R (R (R Z3210 u110 110) u118 118) u122 122) 126)⟩,Z4654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4686 u50 50),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R (R (R (R Z5721 u38 38) u53 53) u107 107) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1771,(R Z6847 u28 28),Z1771,Z1771⟩,⟨(R u126 Z3303 126),Z7515,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5096 u50 50) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1107,Z6100,Z1107,Z1107⟩,⟨(R u7 Z1993 7),(R Z6982 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3525,(R Z7689 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5298 u22 22) u50 50),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1353,Z6408,Z1353,Z1353⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z7178 u28 28),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3864,(R Z7787 u40 40),Z3864,Z3864⟩⟩,⟨⟨Z628,(R Z5488 u50 50),Z628,Z628⟩,⟨(R Z1604 u127 127),(R (R Z6704 u47 47) u52 52),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2825,Z7328,Z2825,Z2825⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4952,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z887 u22 22) u50 50),(R (R (R (R Z5803 u50 50) u53 53) u107 107) u117 117),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨Z1827,(R Z6877 u40 40),Z1827,Z1827⟩,⟨Z3352,(R Z7550 u52 52),Z3352,Z3352⟩⟩,⟨⟨Z292,(R (R (R Z5159 u50 50) u84 84) u107 107),Z292,Z292⟩,⟨(R u7 Z1139 7),(R Z6196 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2067,Z7023,Z2067,Z2067⟩,⟨Z3611,(R Z7716 u52 52),Z3611,Z3611⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5359 u53 53) u90 90) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1391,Z6472,Z1391,Z1391⟩,⟨Z2489,Z7220,Z2489,Z2489⟩,⟨Z3967,(R Z7813 u52 52),Z3967,Z3967⟩⟩,⟨⟨Z680,(R (R Z5536 u38 38) u50 50),Z680,Z680⟩,⟨Z1643,Z6751,Z1643,Z1643⟩,⟨(R u121 Z2956 121),(R Z7393 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4390 u109 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5007 u38 38),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z940,Z5964,Z940,Z940⟩,⟨Z1860,Z6895,Z1860,Z1860⟩,⟨Z3413,(R Z7590 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5214 u22 22) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),Z6264,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u106 Z2171 106),(R Z7063 u40 40),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3653,(R (R Z7739 u28 28) u52 52),Z3653,Z3653⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5413 u53 53) u90 90) u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1495,(R (R Z6552 u28 28) u40 40),Z1495,Z1495⟩,⟨Z2602,(R Z7262 u47 47),Z2602,Z2602⟩,⟨(R (R Z4154 u84 84) u107 107),(R Z7851 u52 52),(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5599 u38 38) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),Z6780,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7442 u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5064 u22 22) u84 84) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),Z6028,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1919 u109 109),(R Z6929 u47 47),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z3471,(R Z7615 u47 47),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z340 7),(R Z5245 u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,Z6328,Z1235,Z1235⟩,⟨(R Z2263 u42 42),(R (R Z7135 u28 28) u52 52),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3759,(R (R (R Z7761 u28 28) u40 40) u52 52),Z3759,Z3759⟩⟩,⟨⟨(R u76 Z592 76),Z5438,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u63 Z1562 63),Z6628,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2649,(R (R Z7290 u47 47) u52 52),Z2649,Z2649⟩,(R (R Z4224 u22 22) u109 109)⟩,⟨⟨(R Z780 u12 12),(R (R Z5655 u38 38) u109 109),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1744,(R Z6816 u52 52),Z1744,Z1744⟩,⟨Z3116,Z7464,Z3116,Z3116⟩,(R Z4602 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4715 u53 53) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R (R Z5730 u38 38) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1790,Z6852,Z1790,Z1790⟩,⟨Z3318,(R Z7522 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5106 u84 84) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,Z6124,Z1114,Z1114⟩,⟨(R u71 Z2012 71),(R Z6992 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3550,(R (R Z7694 u28 28) u47 47),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5316 u38 38) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1369,Z6424,Z1369,Z1369⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z7185 u47 47),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3880,(R Z7792 u52 52),Z3880,Z3880⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5504 u53 53) u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6726 u40 40),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7355 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4961,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5819 u53 53) u109 109) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1845,(R Z6883 u52 52),Z1845,Z1845⟩,⟨Z3359,(R (R Z7559 u40 40) u52 52),Z3359,Z3359⟩⟩,⟨⟨Z296,(R (R (R (R Z5168 u53 53) u84 84) u109 109) u117 117),Z296,Z296⟩,⟨(R u7 Z1146 7),Z6212,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2077 u120 120),(R (R Z7029 u40 40) u52 52),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3616,(R (R Z7724 u40 40) u47 47),Z3616,Z3616⟩⟩,⟨⟨Z493,(R (R (R Z5382 u90 90) u107 107) u109 109),Z493,Z493⟩,⟨Z1427,Z6492,Z1427,Z1427⟩,⟨Z2500,Z7239,Z2500,Z2500⟩,⟨Z4074,(R (R Z7825 u40 40) u52 52),Z4074,Z4074⟩⟩,⟨⟨Z695,(R (R (R Z5555 u53 53) u107 107) u117 117),Z695,Z695⟩,⟨Z1650,(R Z6759 u40 40),Z1650,Z1650⟩,⟨(R u121 Z2960 121),(R Z7413 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4406 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5031 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z954,Z5980,Z954,Z954⟩,⟨Z1864,(R Z6899 u52 52),Z1864,Z1864⟩,⟨Z3424,(R (R Z7594 u28 28) u47 47),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z327 71),(R Z5223 u22 22),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u56 Z1191 56),Z6280,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z7072 u28 28),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3716,(R Z7744 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u76 Z580 76),(R Z5422 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1499,Z6572,Z1499,Z1499⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7267 u40 40),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,(R (R (R Z4176 u53 53) u84 84) u117 117)⟩,⟨⟨(R u71 Z740 71),(R (R Z5619 u50 50) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),Z6795,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z3048 121),(R Z7447 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4506⟩⟩,⟨⟨⟨Z141,(R (R Z5068 u22 22) u84 84),Z141,Z141⟩,⟨(R (R Z1047 u22 22) u53 53),Z6044,(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6939,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3495,(R (R Z7625 u40 40) u52 52),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5263 u22 22) u38 38),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1274 121),Z6348,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 Z2279 106),(R Z7155 u47 47),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3787,(R (R (R Z7766 u28 28) u47 47) u52 52),Z3787,Z3787⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5450 u53 53) u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u63 Z1569 63),(R Z6644 u47 47),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2662,(R Z7297 u28 28),Z2662,Z2662⟩,(R (R (R Z4240 u22 22) u53 53) u117 117)⟩,⟨⟨(R u76 Z785 76),(R (R Z5674 u50 50) u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1751,Z6832,Z1751,Z1751⟩,⟨(R Z3120 u122 122),(R Z7479 u40 40),(R Z3120 u122 122),(R Z3120 u122 122)⟩,(R Z4623 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4913 u84 84) u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1813 u107 107),(R Z6860 u47 47),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z3322,(R (R Z7528 u28 28) u47 47),Z3322,Z3322⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z5119 u84 84) u109 109),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1125 u118 118),(R Z6160 u47 47),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2019 71),(R (R Z6999 u28 28) u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3570,Z7701,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5336 u53 53) u90 90) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1376,(R Z6440 u47 47),Z1376,Z1376⟩,⟨Z2454,Z7198,Z2454,Z2454⟩,⟨Z3885,Z7799,Z3885,Z3885⟩⟩,⟨⟨Z652,(R Z5513 u109 109),Z652,Z652⟩,⟨Z1634,Z6732,Z1634,Z1634⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7360 u28 28) u52 52),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4346 u50 50)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4975 u53 53) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5833 u53 53) u109 109) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1850,Z6887,Z1850,Z1850⟩,⟨Z3376,(R Z7573 u40 40),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5183 u53 53) u84 84) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),Z6232,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2081 u120 120),Z7038,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3632,(R Z7728 u52 52),Z3632,Z3632⟩⟩,⟨⟨Z519,(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),Z519,Z519⟩,⟨Z1447,Z6512,Z1447,Z1447⟩,⟨(R Z2504 u110 110),(R Z7245 u47 47),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R (R Z4122 u22 22) u84 84),(R Z7831 u47 47),(R (R Z4122 u22 22) u84 84),(R (R Z4122 u22 22) u84 84)⟩⟩,⟨⟨(R Z703 u110 110),(R Z5564 u109 109),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1655,Z6766,Z1655,Z1655⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7421 u52 52),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5043 u50 50) u53 53) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z966 u84 84),Z5996,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1869,Z6910,Z1869,Z1869⟩,⟨Z3443,Z7601,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z331 71),(R Z5235 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1203 u22 22),Z6296,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2204,(R Z7090 u40 40),Z2204,Z2204⟩,⟨Z3729,(R Z7750 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R u76 Z584 76),Z5426,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u126 Z1541 126),Z6588,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2638 u52 52),Z7274,(R Z2638 u52 52),(R Z2638 u52 52)⟩,(R Z4196 u22 22)⟩,⟨⟨(R u71 Z748 71),(R Z5627 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),Z6802,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7451 u28 28) u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4530 u38 38) u50 50)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5080 u84 84) u90 90) u109 109),Z164,Z164⟩,⟨Z1054,Z6060,Z1054,Z1054⟩,⟨Z1963,(R Z6961 u28 28),Z1963,Z1963⟩,⟨Z3503,(R (R Z7630 u47 47) u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R (R Z5281 u22 22) u53 53) u107 107) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),(R Z6364 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 (R u76 Z2283 76) 106),(R (R Z7164 u40 40) u47 47),(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3830,(R Z7771 u40 40),Z3830,Z3830⟩⟩,⟨⟨Z606,(R (R Z5458 u38 38) u50 50),Z606,Z606⟩,⟨Z1582,Z6660,Z1582,Z1582⟩,⟨Z2694,Z7307,Z2694,Z2694⟩,(R Z4260 u90 90)⟩,⟨⟨(R u76 Z795 76),(R (R Z5689 u53 53) u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u106 Z1756 106),(R Z6837 u52 52),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u126 Z3195 126),(R (R Z7486 u47 47) u52 52),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R (R Z4636 u53 53) u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4933 u22 22) u53 53) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,(R (R (R (R Z5792 u53 53) u107 107) u109 109) u117 117),Z859,Z859⟩,⟨(R Z1817 u107 107),(R Z6867 u52 52),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z3333,(R Z7543 u47 47),Z3333,Z3333⟩⟩,⟨⟨Z288,(R (R Z5141 u38 38) u84 84),Z288,Z288⟩,⟨Z1129,Z6180,Z1129,Z1129⟩,⟨Z2024,(R Z7011 u40 40),Z2024,Z2024⟩,⟨Z3591,Z7708,Z3591,Z3591⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z5355 u90 90) u109 109),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1386,(R Z6456 u28 28),Z1386,Z1386⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7211,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨(R Z3911 u90 90),(R (R Z7809 u40 40) u47 47),(R Z3911 u90 90),(R Z3911 u90 90)⟩⟩,⟨⟨Z663,(R (R Z5517 u53 53) u117 117),Z663,Z663⟩,⟨Z1639,Z6744,Z1639,Z1639⟩,⟨(R u57 Z2946 57),(R Z7367 u47 47),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4356 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4994 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z922,(R (R (R Z5858 u50 50) u53 53) u117 117),Z922,Z922⟩,⟨Z1855,(R Z6891 u28 28),Z1855,Z1855⟩,⟨Z3385,Z7584,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z318 71),(R Z5209 u22 22),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),Z6248,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7056,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3645,(R Z7734 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5399 u53 53) u90 90) u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6532,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),(R (R Z7254 u28 28) u47 47),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z4136 u84 84),(R (R Z7844 u40 40) u52 52),(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5582 u53 53) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,Z6772,Z1659,Z1659⟩,⟨(R u57 Z3021 57),Z7437,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4455 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5058 u22 22) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z971,(R Z6012 u40 40),Z971,Z971⟩,⟨(R (R Z1894 u38 38) u53 53),Z6923,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨Z3451,(R Z7607 u40 40),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z335 7),(R Z5240 u22 22),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6312 u28 28),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2247,(R Z7123 u40 40),Z2247,Z2247⟩,⟨Z3737,(R (R Z7756 u28 28) u47 47),Z3737,Z3737⟩⟩,⟨⟨(R u76 Z588 76),(R Z5434 u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1553,Z6604,Z1553,Z1553⟩,⟨Z2645,(R (R Z7284 u40 40) u47 47),Z2645,Z2645⟩,(R Z4203 u22 22)⟩,⟨⟨Z758,(R (R (R Z5639 u50 50) u53 53) u117 117),Z758,Z758⟩,⟨(R (R Z1734 u38 38) u42 42),Z6811,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z3104,(R Z7458 u47 47),Z3104,Z3104⟩,(R (R Z4590 u107 107) u109 109)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5089 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1075 u117 117),Z6076,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6969 u52 52),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3519,(R (R Z7649 u28 28) u47 47),Z3519,Z3519⟩⟩,⟨⟨Z386,(R (R (R (R Z5288 u22 22) u53 53) u109 109) u117 117),Z386,Z386⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z6384 u40 40),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2287 76),(R Z7168 u52 52),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3860,Z7778,Z3860,Z3860⟩⟩,⟨⟨Z620,(R (R (R Z5477 u53 53) u107 107) u117 117),Z620,Z620⟩,⟨Z1600,(R Z6688 u40 40),Z1600,Z1600⟩,⟨(R (R Z2714 u84 84) u120 120),Z7321,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R (R Z4282 u90 90) u109 109)⟩,⟨⟨(R u76 Z802 76),(R (R Z5703 u53 53) u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1765,(R (R Z6843 u28 28) u40 40),Z1765,Z1765⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z7497,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,(R (R Z4658 u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4695 u53 53) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R (R (R Z5726 u38 38) u50 50) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1773,Z6848,Z1773,Z1773⟩,⟨(R u126 Z3306 126),(R Z7517 u40 40),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5098 u53 53) u84 84) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,Z6108,Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z6985,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3545,(R Z7690 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1355,(R Z6412 u28 28),Z1355,Z1355⟩,⟨(R (R Z2321 u47 47) u61 61),Z7179,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3866,(R (R Z7788 u40 40) u47 47),Z3866,Z3866⟩⟩,⟨⟨Z631,(R (R Z5490 u53 53) u117 117),Z631,Z631⟩,⟨(R Z1605 u127 127),(R Z6708 u47 47),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7346,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4953,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z897,(R (R (R Z5807 u53 53) u107 107) u117 117),Z897,Z897⟩,⟨Z1833,(R Z6878 u47 47),Z1833,Z1833⟩,⟨Z3353,(R Z7554 u47 47),Z3353,Z3353⟩⟩,⟨⟨Z293,(R (R Z5160 u84 84) u107 107),Z293,Z293⟩,⟨(R u7 Z1141 7),Z6200,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2069,(R Z7024 u47 47),Z2069,Z2069⟩,⟨Z3613,Z7717,Z3613,Z3613⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R (R (R Z5365 u38 38) u90 90) u109 109),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1392,(R Z6476 u40 40),Z1392,Z1392⟩,⟨Z2490,(R Z7222 u40 40),Z2490,Z2490⟩,⟨(R Z4056 u22 22),(R Z7820 u47 47),(R Z4056 u22 22),(R Z4056 u22 22)⟩⟩,⟨⟨Z683,(R (R (R Z5538 u38 38) u53 53) u117 117),Z683,Z683⟩,⟨Z1644,Z6753,Z1644,Z1644⟩,⟨(R u121 Z2957 121),Z7404,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4396⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5008 u38 38) u53 53) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z941,Z5968,Z941,Z941⟩,⟨Z1861,(R Z6896 u40 40),Z1861,Z1861⟩,⟨Z3415,(R Z7591 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5216 u22 22) u50 50),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1177,Z6268,Z1177,Z1177⟩,⟨(R u106 Z2177 106),Z7064,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3656,(R Z7740 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u76 Z577 76),Z5418,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1496,(R (R Z6560 u28 28) u47 47),Z1496,Z1496⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7263 u52 52),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨(R Z4162 u84 84),(R (R Z7852 u47 47) u52 52),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5602 u38 38) u50 50),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),(R Z6788 u40 40),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z3032 57),(R Z7444 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4490 u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5065 u22 22) u84 84) u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,Z6032,Z1023,Z1023⟩,⟨(R Z1920 u117 117),Z6934,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3472,(R Z7616 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5247 u22 22) u38 38),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1239 57),(R Z6332 u40 40),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z7147 u40 40),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3760,(R (R Z7762 u28 28) u40 40),Z3760,Z3760⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5439 u53 53) u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1564,Z6632,Z1564,Z1564⟩,⟨Z2658,(R Z7292 u52 52),Z2658,Z2658⟩,(R Z4227 u22 22)⟩,⟨⟨(R Z781 u12 12),(R Z5656 u38 38),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u106 Z1746 106),(R Z6824 u40 40),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z3117,Z7470,Z3117,Z3117⟩,(R Z4604 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4716 u53 53) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R (R Z5732 u38 38) u50 50),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,(R Z6853 u47 47),Z1791,Z1791⟩,⟨Z3319,(R Z7524 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5107 u84 84) u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1116,Z6128,Z1116,Z1116⟩,⟨(R u71 Z2013 71),(R (R Z6996 u28 28) u40 40),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3563,(R (R Z7695 u28 28) u52 52),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5321 u50 50) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1372,Z6428,Z1372,Z1372⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z7192 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3881,(R (R Z7794 u47 47) u52 52),Z3881,Z3881⟩⟩,⟨⟨(R Z649 u109 109),Z5509,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6728 u47 47),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z7357 u28 28) u40 40),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4326 u38 38)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4962 u53 53) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z913 u84 84),(R (R (R (R Z5824 u50 50) u53 53) u109 109) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1847,Z6884,Z1847,Z1847⟩,⟨Z3372,(R Z7560 u40 40),Z3372,Z3372⟩⟩,⟨⟨Z298,(R (R Z5172 u50 50) u84 84),Z298,Z298⟩,⟨(R u7 Z1148 7),(R Z6216 u40 40),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2078,(R Z7031 u47 47),Z2078,Z2078⟩,⟨Z3618,(R (R Z7725 u40 40) u52 52),Z3618,Z3618⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5383 u90 90) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u76 Z1430 76),(R Z6496 u28 28),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2501 u110 110),Z7241,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨(R Z4086 u107 107),(R Z7827 u47 47),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z5560 u50 50) u109 109),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1652,(R Z6761 u47 47),Z1652,Z1652⟩,⟨(R u121 Z2961 121),Z7416,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4407 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5032 u53 53) u109 109) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z956,Z5984,Z956,Z956⟩,⟨Z1865,Z6900,Z1865,Z1865⟩,⟨Z3425,(R (R Z7595 u28 28) u52 52),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5224 u22 22) u38 38),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 Z1200 56),(R Z6284 u47 47),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z7073,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3722,(R (R Z7745 u28 28) u47 47),Z3722,Z3722⟩⟩,⟨⟨(R u76 Z581 76),(R Z5423 u109 109),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u126 Z1530 126),Z6576,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2613,Z7268,Z2613,Z2613⟩,(R Z4182 u84 84)⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5621 u53 53) u107 107) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),(R Z6796 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z3059 121),(R (R Z7448 u28 28) u40 40),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4518 u38 38) u107 107)⟩⟩,⟨⟨⟨Z160,(R (R (R (R Z5069 u22 22) u53 53) u84 84) u117 117),Z160,Z160⟩,⟨(R Z1049 u53 53),Z6048,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1951,(R Z6941 u40 40),Z1951,Z1951⟩,⟨Z3498,(R Z7626 u40 40),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1276 121),Z6352,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 Z2280 106),(R Z7158 u40 40),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3823,(R (R Z7767 u28 28) u47 47),Z3823,Z3823⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z5455 u38 38) u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1574,(R Z6648 u52 52),Z1574,Z1574⟩,⟨Z2663,Z7298,Z2663,Z2663⟩,(R Z4248 u22 22)⟩,⟨⟨Z787,(R (R (R Z5676 u53 53) u107 107) u117 117),Z787,Z787⟩,⟨(R u106 Z1752 106),(R Z6834 u40 40),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z3121 u122 122),(R (R Z7481 u40 40) u52 52),(R Z3121 u122 122),(R Z3121 u122 122)⟩,(R (R Z4628 u50 50) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4915 u50 50) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5743 u38 38) u53 53) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,(R Z6861 u52 52),Z1814,Z1814⟩,⟨Z3324,(R (R Z7529 u28 28) u52 52),Z3324,Z3324⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5121 u50 50) u84 84),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1126 u118 118),Z6168,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2021 71),Z7005,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3572,(R Z7702 u47 47),Z3572,Z3572⟩⟩,⟨⟨Z436,(R (R (R Z5348 u53 53) u90 90) u117 117),Z436,Z436⟩,⟨Z1379,(R Z6444 u52 52),Z1379,Z1379⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),Z7202,(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64)⟩,⟨Z3886,(R Z7801 u52 52),Z3886,Z3886⟩⟩,⟨⟨Z653,Z5514,Z653,Z653⟩,⟨Z1635,Z6733,Z1635,Z1635⟩,⟨(R u56 (R u54 Z2882 54) 56),Z7362,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,Z4350⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4983 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R (R (R Z5839 u50 50) u53 53) u117 117),Z917,Z917⟩,⟨Z1851,Z6888,Z1851,Z1851⟩,⟨Z3378,(R Z7578 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z5196 u22 22) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),Z6236,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2082 u120 120),(R Z7048 u40 40),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3633,Z7729,Z3633,Z3633⟩⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5391 u50 50) u90 90) u109 109),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1461,(R Z6516 u40 40),Z1461,Z1461⟩,⟨(R Z2506 u110 110),Z7247,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨(R (R Z4123 u22 22) u84 84),(R Z7832 u52 52),(R (R Z4123 u22 22) u84 84),(R (R Z4123 u22 22) u84 84)⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z5568 u53 53) u117 117),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1656,Z6768,Z1656,Z1656⟩,⟨Z3018,Z7427,Z3018,Z3018⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5047 u53 53) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z967 u84 84),Z6000,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1870,Z6919,Z1870,Z1870⟩,⟨Z3445,(R Z7602 u47 47),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5236 u22 22) u38 38),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1210,Z6300,Z1210,Z1210⟩,⟨(R Z2210 u47 47),(R Z7097 u28 28),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3732,(R (R Z7751 u28 28) u47 47),Z3732,Z3732⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5427 u53 53) u117 117),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u126 Z1542 126),(R Z6592 u47 47),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2640,(R Z7275 u47 47),Z2640,Z2640⟩,(R Z4199 u22 22)⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5628 u53 53) u109 109) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,(R Z6803 u47 47),Z1706,Z1706⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7454,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R (R Z4539 u38 38) u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z5082 u50 50) u84 84) u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1072 u117 117),(R Z6064 u28 28),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6965,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z3505,Z7636,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5285 u22 22) u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1282 u90 90),Z6368,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 (R u76 Z2284 76) 106),(R (R Z7165 u40 40) u52 52),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3854,Z7772,Z3854,Z3854⟩⟩,⟨⟨Z609,(R (R (R Z5460 u38 38) u53 53) u117 117),Z609,Z609⟩,⟨Z1584,(R Z6664 u47 47),Z1584,Z1584⟩,⟨Z2695,Z7313,Z2695,Z2695⟩,(R Z4262 u90 90)⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5694 u50 50) u53 53) u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1757,(R Z6839 u28 28),Z1757,Z1757⟩,⟨(R u126 Z3199 126),(R Z7491 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4644 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4943 u90 90) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R (R Z5796 u50 50) u107 107),Z864,Z864⟩,⟨Z1818,(R Z6874 u40 40),Z1818,Z1818⟩,⟨Z3335,(R Z7547 u40 40),Z3335,Z3335⟩⟩,⟨⟨Z289,(R (R (R Z5142 u38 38) u50 50) u84 84),Z289,Z289⟩,⟨(R u7 Z1132 7),Z6184,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2057,(R Z7017 u40 40),Z2057,Z2057⟩,⟨Z3596,(R Z7713 u40 40),Z3596,Z3596⟩⟩,⟨⟨(R u76 Z467 76),(R Z5356 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1388,Z6460,Z1388,Z1388⟩,⟨Z2485,(R Z7212 u47 47),Z2485,Z2485⟩,⟨Z3915,(R (R Z7810 u40 40) u52 52),Z3915,Z3915⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5526 u50 50),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1640,(R Z6745 u47 47),Z1640,Z1640⟩,⟨(R u57 Z2947 57),(R Z7378 u40 40),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4364⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4996 u50 50),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,(R (R Z5864 u53 53) u117 117),Z926,Z926⟩,⟨Z1856,Z6892,Z1856,Z1856⟩,⟨Z3386,(R Z7586 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z319 71),(R Z5210 u22 22),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),Z6252,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7058 u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3647,(R (R Z7736 u28 28) u40 40),Z3647,Z3647⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5403 u50 50) u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1476,(R Z6536 u28 28),Z1476,Z1476⟩,⟨(R u121 Z2547 121),(R (R Z7255 u28 28) u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z4142 u84 84),(R Z7845 u40 40),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩,⟨⟨(R u7 Z713 7),(R Z5592 u50 50),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),(R Z6774 u40 40),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z3022 57),(R Z7439 u40 40),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4456 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5059 u22 22) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,Z6016,Z973,Z973⟩,⟨(R (R Z1895 u38 38) u53 53),Z6925,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨Z3456,Z7608,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5241 u22 22) u50 50),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6316,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2248,(R Z7128 u28 28),Z2248,Z2248⟩,⟨Z3741,(R (R Z7757 u28 28) u52 52),Z3741,Z3741⟩⟩,⟨⟨(R u76 Z589 76),(R Z5435 u109 109),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1554,(R Z6612 u40 40),Z1554,Z1554⟩,⟨Z2646,(R (R Z7285 u40 40) u52 52),Z2646,Z2646⟩,(R (R Z4212 u22 22) u38 38)⟩,⟨⟨Z761,(R (R Z5643 u53 53) u117 117),Z761,Z761⟩,⟨Z1739,(R Z6813 u40 40),Z1739,Z1739⟩,⟨Z3106,(R Z7459 u52 52),Z3106,Z3106⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨Z194,(R (R Z5091 u38 38) u84 84),Z194,Z194⟩,⟨Z1103,Z6080,Z1103,Z1103⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6972 u28 28),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3521,(R (R Z7650 u28 28) u52 52),Z3521,Z3521⟩⟩,⟨⟨Z387,(R (R Z5290 u22 22) u109 109),Z387,Z387⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z6392 u47 47),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u76 Z2288 76),(R (R Z7170 u47 47) u52 52),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3861,(R Z7779 u47 47),Z3861,Z3861⟩⟩,⟨⟨Z621,(R (R Z5482 u50 50) u109 109),Z621,Z621⟩,⟨(R Z1601 u127 127),(R Z6692 u47 47),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7322 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z4294 u90 90)⟩,⟨⟨(R u76 Z803 76),(R (R Z5718 u38 38) u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1767,(R Z6844 u28 28),Z1767,Z1767⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7499 u52 52),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,Z4666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4702,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R (R Z5727 u38 38) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,Z6849,Z1787,Z1787⟩,⟨(R (R Z3315 u120 120) u127 127),Z7518,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5102 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1110,Z6112,Z1110,Z1110⟩,⟨(R u71 Z2007 71),(R Z6989 u47 47),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3547,(R (R Z7692 u28 28) u40 40),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5301 u22 22) u50 50),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,Z6416,Z1358,Z1358⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z7181,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3868,(R (R Z7789 u40 40) u52 52),Z3868,Z3868⟩⟩,⟨⟨Z637,(R (R (R Z5495 u50 50) u53 53) u117 117),Z637,Z637⟩,⟨Z1606,(R Z6712 u52 52),Z1606,Z1606⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7349,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,Z4316⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4957 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z909,(R (R (R Z5812 u53 53) u107 107) u117 117),Z909,Z909⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z6879 u52 52),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z3355,(R Z7557 u40 40),Z3355,Z3355⟩⟩,⟨⟨Z294,(R (R (R (R Z5161 u53 53) u84 84) u107 107) u117 117),Z294,Z294⟩,⟨(R u7 Z1143 7),Z6204,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2071,(R Z7027 u40 40),Z2071,Z2071⟩,⟨Z3614,(R Z7718 u40 40),Z3614,Z3614⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R (R Z5366 u38 38) u90 90),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1393,(R Z6484 u47 47),Z1393,Z1393⟩,⟨Z2497,Z7223,Z2497,Z2497⟩,⟨(R Z4058 u90 90),(R Z7823 u40 40),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩,⟨⟨Z684,(R (R Z5551 u107 107) u109 109),Z684,Z684⟩,⟨Z1646,(R Z6754 u28 28),Z1646,Z1646⟩,⟨(R u121 Z2958 121),(R Z7406 u40 40),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4398 u50 50)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5021 u107 107) u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z942,Z5972,Z942,Z942⟩,⟨Z1862,Z6897,Z1862,Z1862⟩,⟨Z3418,(R (R Z7592 u28 28) u40 40),Z3418,Z3418⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5218 u22 22) u53 53) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,Z6272,Z1182,Z1182⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z7065 u47 47),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3663,(R Z7741 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u76 Z578 76),Z5419,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1497,(R (R Z6564 u28 28) u52 52),Z1497,Z1497⟩,⟨(R (R Z2608 u118 118) u122 122),Z7264,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,(R (R Z4166 u50 50) u84 84)⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5604 u38 38) u53 53) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),(R Z6790 u47 47),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z3033 57),(R Z7445 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4494⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5066 u22 22) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1044 u22 22),Z6036,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z6936 u28 28),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z3488,(R Z7623 u40 40),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5254 u22 22) u53 53) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),(R Z6340 u47 47),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z7149 u47 47),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3762,(R (R Z7763 u28 28) u47 47),Z3762,Z3762⟩⟩,⟨⟨(R u76 Z594 76),(R Z5448 u50 50),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u63 Z1566 63),(R Z6636 u40 40),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2660,Z7294,Z2660,Z2660⟩,(R Z4228 u22 22)⟩,⟨⟨(R Z783 u12 12),(R Z5658 u38 38),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u106 Z1749 106),(R Z6829 u28 28),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z3118 u122 122),(R Z7472 u52 52),(R Z3118 u122 122),(R Z3118 u122 122)⟩,(R (R (R Z4608 u53 53) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4904 u22 22) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5734 u38 38) u53 53) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1792,(R Z6854 u52 52),Z1792,Z1792⟩,⟨Z3320,(R (R Z7526 u28 28) u40 40),Z3320,Z3320⟩⟩,⟨⟨Z247,(R (R Z5109 u50 50) u84 84),Z247,Z247⟩,⟨Z1119,Z6136,Z1119,Z1119⟩,⟨(R u71 Z2016 71),(R Z6997 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3564,(R Z7696 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5323 u53 53) u90 90) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1373,(R Z6432 u40 40),Z1373,Z1373⟩,⟨(R (R Z2452 u107 107) u127 127),Z7193,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3882,(R Z7796 u52 52),Z3882,Z3882⟩⟩,⟨⟨(R Z650 u109 109),(R Z5510 u38 38),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6729 u52 52),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7358 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4966,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5826 u50 50) u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1848,Z6885,Z1848,Z1848⟩,⟨Z3373,(R Z7561 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z5178 u50 50) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R Z6224 u47 47),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2079 u120 120),(R Z7032 u52 52),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3619,(R Z7726 u40 40),Z3619,Z3619⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5384 u50 50) u90 90) u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u76 Z1439 76),Z6500,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2502 u110 110),(R Z7243 u40 40),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨(R (R Z4107 u53 53) u117 117),(R Z7828 u52 52),(R (R Z4107 u53 53) u117 117),(R (R Z4107 u53 53) u117 117)⟩⟩,⟨⟨(R Z701 u110 110),(R Z5561 u109 109),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1653,(R Z6762 u52 52),Z1653,Z1653⟩,⟨(R u121 Z2962 121),(R Z7418 u40 40),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4408 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5034 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z958,Z5988,Z958,Z958⟩,⟨Z1866,Z6901,Z1866,Z1866⟩,⟨Z3427,(R Z7596 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5227 u22 22) u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u56 Z1201 56),(R Z6288 u52 52),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z7077 u40 40),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3725,(R (R Z7746 u28 28) u52 52),Z3725,Z3725⟩⟩,⟨⟨(R u76 Z582 76),Z5424,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u126 Z1535 126),Z6580,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2632,(R Z7269 u47 47),Z2632,Z2632⟩,(R (R Z4192 u22 22) u90 90)⟩,⟨⟨(R u71 Z745 71),(R Z5623 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),Z6799,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z3071,(R Z7449 u28 28),Z3071,Z3071⟩,(R (R Z4524 u38 38) u109 109)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5071 u22 22) u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1050,Z6052,Z1050,Z1050⟩,⟨Z1954,Z6942,Z1954,Z1954⟩,⟨Z3500,(R Z7627 u47 47),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5277 u22 22) u107 107) u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1277 121),Z6356,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 (R u76 Z2281 76) 106),(R Z7160 u47 47),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3827,(R (R Z7768 u28 28) u52 52),Z3827,Z3827⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5456 u38 38) u109 109),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1580,Z6652,Z1580,Z1580⟩,⟨Z2664,Z7300,Z2664,Z2664⟩,(R Z4254 u90 90)⟩,⟨⟨(R u76 Z790 76),(R (R Z5681 u50 50) u109 109),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u106 Z1753 106),Z6835,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z3123 u122 122),(R Z7483 u47 47),(R Z3123 u122 122),(R Z3123 u122 122)⟩,(R Z4630 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4917 u53 53) u84 84) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5748 u38 38) u53 53) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1815 u107 107),(R Z6864 u40 40),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z3325,(R Z7530 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R (R Z5123 u53 53) u84 84) u117 117),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1127 u118 118),Z6172,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2022 71),(R Z7006 u47 47),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3575,Z7705,Z3575,Z3575⟩⟩,⟨⟨Z440,(R (R Z5352 u38 38) u90 90),Z440,Z440⟩,⟨Z1381,Z6448,Z1381,Z1381⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z7204,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3898,(R Z7805 u47 47),Z3898,Z3898⟩⟩,⟨⟨Z654,(R Z5515 u50 50),Z654,Z654⟩,⟨Z1637,(R Z6738 u28 28),Z1637,Z1637⟩,⟨(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),Z7363,(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64)⟩,(R (R Z4353 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4987 u53 53) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z918,(R (R Z5848 u53 53) u117 117),Z918,Z918⟩,⟨Z1853,Z6889,Z1853,Z1853⟩,⟨Z3382,Z7581,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),Z6240,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,(R Z7050 u47 47),Z2083,Z2083⟩,⟨Z3642,(R (R Z7730 u47 47) u52 52),Z3642,Z3642⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R (R Z5393 u53 53) u90 90) u109 109) u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6524 u47 47),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),(R Z7248 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R (R Z4124 u22 22) u84 84),(R Z7837 u47 47),(R (R Z4124 u22 22) u84 84),(R (R Z4124 u22 22) u84 84)⟩⟩,⟨⟨Z705,(R (R (R Z5573 u50 50) u53 53) u117 117),Z705,Z705⟩,⟨Z1657,(R Z6769 u28 28),Z1657,Z1657⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7431 u47 47),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R (R Z4453 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5052 u53 53) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z968 u84 84),Z6004,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1871,Z6920,Z1871,Z1871⟩,⟨Z3446,(R Z7603 u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z5238 u22 22) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1222,Z6304,Z1222,Z1222⟩,⟨(R Z2212 u47 47),(R Z7102 u40 40),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3733,(R (R Z7752 u28 28) u52 52),Z3733,Z3733⟩⟩,⟨⟨(R u76 Z586 76),Z5431,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u126 Z1546 126),(R Z6596 u52 52),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2642,(R Z7276 u52 52),Z2642,Z2642⟩,(R Z4200 u22 22)⟩,⟨⟨(R u71 Z751 71),(R Z5630 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,(R Z6804 u52 52),Z1712,Z1712⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7456 u40 40),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R (R (R Z4540 u38 38) u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R (R Z5084 u53 53) u84 84) u90 90) u117 117),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1073 u117 117),Z6068,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1972 u110 110),Z6967,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3512,(R Z7643 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5286 u22 22) u50 50) u109 109),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1296,Z6376,Z1296,Z1296⟩,⟨Z2285,(R Z7166 u40 40),Z2285,Z2285⟩,⟨Z3858,(R Z7773 u47 47),Z3858,Z3858⟩⟩,⟨⟨Z615,(R Z5474 u107 107),Z615,Z615⟩,⟨Z1585,Z6672,Z1585,Z1585⟩,⟨Z2700,(R Z7315 u40 40),Z2700,Z2700⟩,(R Z4266 u90 90)⟩,⟨⟨(R u76 Z797 76),(R Z5696 u50 50),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u106 Z1758 106),(R Z6840 u28 28),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u126 Z3203 126),Z7494,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4651 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4944 u90 90) u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z866,(R (R (R Z5798 u53 53) u107 107) u117 117),Z866,Z866⟩,⟨Z1820,(R (R Z6875 u40 40) u47 47),Z1820,Z1820⟩,⟨Z3341,Z7548,Z3341,Z3341⟩⟩,⟨⟨Z290,(R (R (R (R Z5144 u38 38) u53 53) u84 84) u117 117),Z290,Z290⟩,⟨(R u7 Z1135 7),Z6188,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2058,(R Z7019 u47 47),Z2058,Z2058⟩,⟨Z3609,Z7714,Z3609,Z3609⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R (R Z5357 u50 50) u90 90),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1389,Z6464,Z1389,Z1389⟩,⟨Z2487,Z7216,Z2487,Z2487⟩,⟨Z3919,(R Z7811 u40 40),Z3919,Z3919⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5528 u53 53) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1641,Z6748,Z1641,Z1641⟩,⟨(R u121 Z2954 121),(R Z7381 u52 52),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4386 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4998 u53 53) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z928,Z5956,Z928,Z928⟩,⟨Z1857,Z6893,Z1857,Z1857⟩,⟨Z3388,(R Z7588 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5211 u22 22) u38 38),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),(R Z6256 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u106 Z2164 106),Z7059,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3649,(R Z7737 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1487,(R Z6544 u28 28),Z1487,Z1487⟩,⟨(R u121 Z2548 121),(R Z7256 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R (R Z4146 u38 38) u84 84),(R (R (R Z7846 u40 40) u47 47) u52 52),(R (R Z4146 u38 38) u84 84),(R (R Z4146 u38 38) u84 84)⟩⟩,⟨⟨(R u7 Z716 7),Z5593,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),Z6775,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7440,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4470 u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5060 u22 22) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,(R Z6020 u47 47),Z976,Z976⟩,⟨(R Z1897 u53 53),Z6926,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3469,(R Z7613 u40 40),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z337 7),(R Z5242 u22 22),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6320,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2250,(R (R Z7132 u28 28) u40 40),Z2250,Z2250⟩,⟨Z3756,(R (R Z7759 u28 28) u40 40),Z3756,Z3756⟩⟩,⟨⟨(R u76 Z590 76),Z5436,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u63 Z1557 63),Z6616,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2647,(R Z7287 u47 47),Z2647,Z2647⟩,(R (R Z4218 u22 22) u107 107)⟩,⟨⟨Z774,(R (R Z5648 u53 53) u117 117),Z774,Z774⟩,⟨(R u106 Z1740 106),Z6814,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z3114,Z7461,Z3114,Z3114⟩,(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5093 u84 84) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1104,(R Z6084 u40 40),Z1104,Z1104⟩,⟨Z1977,Z6976,Z1977,Z1977⟩,⟨Z3522,(R Z7668 u40 40),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5292 u22 22) u50 50),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6400,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z7173,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3862,(R Z7780 u52 52),Z3862,Z3862⟩⟩,⟨⟨Z623,(R Z5483 u109 109),Z623,Z623⟩,⟨(R Z1602 u127 127),(R Z6696 u52 52),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7325,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R (R (R Z4298 u53 53) u90 90) u117 117)⟩,⟨⟨Z808,(R (R (R Z5719 u38 38) u50 50) u107 107),Z808,Z808⟩,⟨Z1768,(R (R Z6845 u28 28) u47 47),Z1768,Z1768⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7507 u40 40),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,(R Z4674 u50 50)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31625 ok31625)
