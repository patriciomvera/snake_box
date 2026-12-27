import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s38120 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457383) (lf 91268592222216) (lf 90117)) (node (lf 11476983971) (lf 8486322014807327686684) (lf 8191327237512327004198) (lf 11476983971)) (node (lf 56630151028807) (lf 1035927976967716918) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030076604459) (lf 1130493676355878932) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 106507) (lf 85771235967004) (lf 7010510422517748121612) (lf 106507)) (node (lf 11068532859376786292772) (lf 864785690750517292) (lf 122058944790596) (lf 11068532859376786292772)) (node (lf 15101141137) (lf 954868679890862144) (lf 15101141137) (lf 15101141137)) (node (lf 8121147447) (lf 1130534358689366042) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 100062672109575) (lf 7969885233938512265236) (lf 10403094675)) (node (lf 12282388643) (lf 9150593961442522431532) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769417) (lf 125358956118106) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195149) (lf 1130512369530224682) (lf 3195149) (lf 3195149))) (node (node (lf 981871590655615114) (lf 16644137080) (lf 972878684917268506) (lf 981871590655615114)) (node (lf 4228341815) (lf 1026943867054456884) (lf 4228341815) (lf 4228341815)) (node (lf 1008928926708908190) (lf 138001460928574) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359035) (lf 16846094424) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597573) (lf 3252619) (lf 104462731952136) (lf 1597573)) (node (lf 125905692565637) (lf 8043645193033766928412) (lf 108863060230186) (lf 125905692565637)) (node (lf 40136939708425) (lf 981894675969933370) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076833871) (lf 1130534358286712852) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 6346382602072256233604) (lf 1026915279751708679) (lf 7305766414088694906892) (lf 6346382602072256233604)) (node (lf 8707709976289488486564) (lf 819749697295401004) (lf 130856782774366) (lf 8707709976289488486564)) (node (lf 14698569923) (lf 9150593972437638709312) (lf 14698569923) (lf 14698569923)) (node (lf 136905775325369) (lf 134703730999328) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14295408787) (lf 119856096297018) (lf 6125057705276382412822) (lf 14295408787)) (node (lf 11437512780695877238806) (lf 475188) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52233044189259) (lf 1035944469373567060) (lf 52233044189259) (lf 52233044189259)) (node (lf 3277079) (lf 1130534360165761072) (lf 3277079) (lf 3277079))) (node (node (lf 103914386186389) (lf 136348502523990) (lf 999890383049900064) (lf 103914386186389)) (node (lf 175926222913568) (lf 1116992771199549494) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859683) (lf 1103473177297993736) (lf 1859683) (lf 1859683)) (node (lf 3342661) (lf 5682263782215928414216) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409392645) (lf 3539325) (lf 828743704692031500) (lf 1409392645)) (node (lf 1035923583015338118) (lf 125354795368476) (lf 909834889216999492) (lf 1035923583015338118)) (node (lf 58829979639883) (lf 1117009263874179130) (lf 58829979639883) (lf 58829979639883)) (node (lf 974899) (lf 1130511268676403222) (lf 974899) (lf 974899))) (node (node (lf 1433745) (lf 116553870114827) (lf 130851279847436) (lf 1433745)) (node (lf 11879702699) (lf 8486367059599694495788) (lf 11879702699) (lf 11879702699)) (node (lf 117112149942421) (lf 8412670170690432434248) (lf 117112149942421) (lf 117112149942421)) (node (lf 1941693) (lf 1130507971080994852) (lf 1941693) (lf 1941693))) (node (node (lf 819742003734659206) (lf 1008911878707740736) (lf 8191210135125922136086) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 13422362676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 1026940568519524438) (lf 122610245001371) (lf 122610245001371)) (node (lf 3359011) (lf 1130511271360757822) (lf 3359011) (lf 3359011))) (node (node (lf 2080595991) (lf 1117019160485757030) (lf 91270471270436) (lf 2080595991)) (node (lf 5570650179) (lf 9150485880549023481910) (lf 5570650179) (lf 5570650179)) (node (lf 13134604257418382426148) (lf 1130522262853320712) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3424597) (lf 6051225685288554807304) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1105927) (lf 819740903416971292) (lf 7305604284502109274124) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 8265123215508996046876) (lf 8191246185913173721150) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 136347495776314) (lf 7449731143) (lf 7449731143)) (node (lf 2056371) (lf 1103473178505953306) (lf 2056371) (lf 2056371))) (node (node (lf 2214731785) (lf 900819990092513334) (lf 882786895388737556) (lf 2214731785)) (node (lf 106114751783085) (lf 136350985551916) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641470487) (lf 9150620998433449492552) (lf 52232641470487) (lf 52232641470487)) (node (lf 3252619) (lf 134702523793446) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 14228185172) (lf 972862187813208090) (lf 1269787)) (node (lf 1414164371814629402) (lf 981901273039798324) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853205) (lf 8486529214475047567450) (lf 14832853205) (lf 14832853205)) (node (lf 3457325) (lf 1130514570432561222) (lf 3457325) (lf 3457325))) (node (node (lf 10625612834976808796176) (lf 10469408796) (lf 122056797306916) (lf 10625612834976808796176)) (node (lf 11953868501719538221060) (lf 981884780365398070) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13208400238163494748198) (lf 1130500272888872972) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3178845) (lf 9127067656) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 548871) (lf 3441003) (lf 93467615510536) (lf 548871)) (node (lf 15235113123) (lf 900805692213379100) (lf 7305703380186586021930) (lf 15235113123)) (node (lf 98530627489893313900199942) (lf 12885426234) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13355938164705535279146) (lf 1103478675661520916) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1155211) (lf 94567328546860) (lf 91268860657676) (lf 1155211)) (node (lf 97318390292645) (lf 1008900880973856812) (lf 8781560015069509140550) (lf 97318390292645)) (node (lf 1728595) (lf 8486457142587358347328) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 137999849668640) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 105557411708939) (lf 122055723565076) (lf 12013723795)) (node (lf 1387172460461703188) (lf 1116987273641803820) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123709622493385) (lf 125359358771296) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162383) (lf 1130525563669954602) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236565) (lf 1026937269984591883) (lf 7969849208440028119066) (lf 18143888236565)) (node (lf 106115691372719) (lf 1117018059967332404) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690051161) (lf 1103458883646619656) (lf 53332690051161) (lf 53332690051161)) (node (lf 3506491) (lf 16846143582) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204363) (lf 3449251) (lf 107761266884616) (lf 1204363)) (node (lf 1026915284114751620) (lf 9150449837458353291292) (lf 972878686393663536) (lf 1026915284114751620)) (node (lf 13490512069) (lf 1117002666804314170) (lf 13490512069) (lf 13490512069)) (node (lf 7449927727) (lf 137998775877654) (lf 7449927727) (lf 7449927727))) (node (node (lf 774704907278172292) (lf 94567328989228) (lf 107761535320076) (lf 774704907278172292)) (node (lf 8707709976289488437388) (lf 11543199788) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933972369429) (lf 9150620994035402981440) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905573990584) (lf 134705073340448) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 14295408773) (lf 7114014727) (lf 7305658333195195957270) (lf 14295408773)) (node (lf 101717107957911) (lf 125351036928052) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398212635) (lf 8412697198885266473044) (lf 51133398212635) (lf 51133398212635)) (node (lf 3244315) (lf 134703329247300) (lf 3244315) (lf 3244315))) (node (node (lf 121506572181645) (lf 1035947770123173978) (lf 111063023042592) (lf 121506572181645)) (node (lf 106115557171377) (lf 864791189785149494) (lf 106115557171377) (lf 106115557171377)) (node (lf 7181492323) (lf 1130500272620437512) (lf 7181492323) (lf 7181492323)) (node (lf 3260743) (lf 7969660047360073564168) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630814725) (lf 3441023) (lf 81373255860236) (lf 4630814725)) (node (lf 2617548809) (lf 954848888681562140) (lf 909835988728627270) (lf 2617548809)) (node (lf 12175328519692063694858) (lf 136347495612474) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 13651122103079349665842) (lf 1103500666028621846) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1695883) (lf 119855827861556) (lf 6125012668180596998164) (lf 1695883)) (node (lf 11745452199) (lf 7822320301741961707564) (lf 11745452199) (lf 11745452199)) (node (lf 121510330671253) (lf 981894675970048072) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986733119) (lf 1130512369127571492) (lf 7986733119) (lf 7986733119))) (node (node (lf 12416376969) (lf 105560230330375) (lf 108861718052886) (lf 12416376969)) (node (lf 9076653869361651826838) (lf 1035937872303685684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 1026943867054456918) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309863) (lf 1103500668712976446) (lf 3309863) (lf 3309863))) (node (node (lf 6375596055) (lf 6715389547731715719196) (lf 7305703376888051138596) (lf 6375596055)) (node (lf 14161584323) (lf 123157516910646) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 1103512759717183496) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359063) (lf 7010456377123196321800) (lf 3359063) (lf 3359063)))) (node (node (node (lf 581639) (lf 10470088732) (lf 8781343810401557757964) (lf 581639)) (node (lf 95668988559498) (lf 9150566931048665137180) (lf 111063425695806) (lf 95668988559498)) (node (lf 1827023) (lf 8265042170506912530496) (lf 1827023) (lf 1827023)) (node (lf 9224480056518695862450) (lf 1130500273828397082) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456909) (lf 954863182198259723) (lf 90169885884436) (lf 11879456909)) (node (lf 12953460909) (lf 8412670155297269645356) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215151126) (lf 123159530176596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3318163) (lf 1130512369261789222) (lf 3318163) (lf 3318163))) (node (node (lf 50031738740763) (lf 14630469643) (lf 828753601236353050) (lf 50031738740763)) (node (lf 12953559197) (lf 1117009263874179124) (lf 12953559197) (lf 12953559197)) (node (lf 14832803997) (lf 1117012562409242714) (lf 14832803997) (lf 14832803997)) (node (lf 3309873) (lf 13288513606) (lf 3309873) (lf 3309873))) (node (node (lf 10625756967207516225552) (lf 1008892084880834588) (lf 7969786164642314584102) (lf 10625756967207516225552)) (node (lf 125908377215173) (lf 100062672371766) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720846502) (lf 1103489670241091596) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440993) (lf 7010501413119470108680) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 286739) (lf 3285391) (lf 7453277314084833198088) (lf 286739)) (node (lf 55528894275619) (lf 981870486714007580) (lf 909828291207708714) (lf 55528894275619)) (node (lf 127007083520195) (lf 1008911876090232890) (lf 127007083520195) (lf 127007083520195)) (node (lf 7315742821) (lf 1130507970007253012) (lf 7315742821) (lf 7315742821))) (node (node (lf 1155085) (lf 900814492534374444) (lf 7453250294686092181516) (lf 1155085)) (node (lf 130303739125901) (lf 819749694074175532) (lf 122059079008326) (lf 130303739125901)) (node (lf 5704933395) (lf 1116998268757917760) (lf 5704933395) (lf 5704933395)) (node (lf 16712130743) (lf 16443179040) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 475147) (lf 7010456384819777716246) (lf 7748434236364146507923)) (node (lf 34638307680295) (lf 954863182198259764) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368585) (lf 126459138850916) (lf 14564368585) (lf 14564368585)) (node (lf 3293455) (lf 138001058758704) (lf 3293455) (lf 3293455))) (node (node (lf 18143888187405) (lf 119855827861590) (lf 8191327230915257237530) (lf 18143888187405)) (node (lf 105565935550622) (lf 12214288438) (lf 105565935550622) (lf 105565935550622)) (node (lf 1585320401457348696) (lf 1103464381204840456) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3350935) (lf 5460866824533992112136) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3187075) (lf 8191327221019652587528) (lf 1597587)) (node (lf 6912532515) (lf 8043681221830785957916) (lf 8191327243009885143088) (lf 6912532515)) (node (lf 13490512009) (lf 15033172026) (lf 13490512009) (lf 13490512009)) (node (lf 131407076245678) (lf 1130494776001740822) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 253963) (lf 9328607284) (lf 108861046964236) (lf 253963)) (node (lf 4228259887) (lf 1026915279751823404) (lf 4228259887) (lf 4228259887)) (node (lf 51133264076821) (lf 119860189937736) (lf 51133264076821) (lf 51133264076821)) (node (lf 208914994790492) (lf 134706147213344) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 47832447049751) (lf 136348502523962) (lf 7231916392896497319958) (lf 47832447049751)) (node (lf 101717107859607) (lf 12885426228) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287955625001034) (lf 8486511196778003169364) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3440925) (lf 138002266783818) (lf 3440925) (lf 3440925))) (node (node (lf 990895282651873420) (lf 1117012563415990362) (lf 13153894432) (lf 990895282651873420)) (node (lf 106115624272048) (lf 8486367065097252634678) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007363) (lf 1130507969201946632) (lf 15504007363) (lf 15504007363)) (node (lf 3162443) (lf 6051207670890045292552) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221568645) (lf 85770966892555) (lf 7453160222693544607756) (lf 13221568645)) (node (lf 162730271342600) (lf 8486457122796149047324) (lf 972888582535184458) (lf 162730271342600)) (node (lf 119860593516682) (lf 119853881704506) (lf 119860593516682) (lf 119860593516682)) (node (lf 2007251) (lf 16442900502) (lf 2007251) (lf 2007251))) (node (node (lf 1433759) (lf 126452897726516) (lf 7231817312605183361044) (lf 1433759)) (node (lf 16040452263) (lf 9150485875051465343020) (lf 16040452263) (lf 16040452263)) (node (lf 9003002017000365523092) (lf 1117002666804428872) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 210014640521278) (lf 1103503965503078436) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14563844233) (lf 954873081225707592) (lf 122055857782806) (lf 14563844233)) (node (lf 16711622839) (lf 704564) (lf 16711622839) (lf 16711622839)) (node (lf 6510321755) (lf 1035953265466703958) (lf 6510321755) (lf 6510321755)) (node (lf 3162411) (lf 16845881406) (lf 3162411) (lf 3162411))) (node (node (lf 14966579355) (lf 8412490002516081475612) (lf 891813892295540772) (lf 14966579355)) (node (lf 15235342531) (lf 136351656640566) (lf 15235342531) (lf 15235342531)) (node (lf 9003074083391570215076) (lf 1130488178260787212) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178841) (lf 738665108095631368) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1630343) (lf 954848891969896476) (lf 101164465258508) (lf 1630343)) (node (lf 24741897609229) (lf 9150593952646429409308) (lf 122058542137406) (lf 24741897609229)) (node (lf 16040714443) (lf 116561118134336) (lf 16040714443) (lf 16040714443)) (node (lf 958517) (lf 1130507970409906202) (lf 958517) (lf 958517))) (node (node (lf 1450129) (lf 100064886964278) (lf 972878684514615316) (lf 1450129)) (node (lf 1466419) (lf 1008900880974135340) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 136353669906516) (lf 48934106603593) (lf 48934106603593)) (node (lf 3547567) (lf 16443031590) (lf 3547567) (lf 3547567))) (node (node (lf 85232590957989897477251082) (lf 15301927012) (lf 93468823470106) (lf 85232590957989897477251082)) (node (lf 35738356244535) (lf 126450683002932) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338139) (lf 137997837049864) (lf 6510338139) (lf 6510338139)) (node (lf 3473717) (lf 1103500669518282826) (lf 3473717) (lf 3473717))) (node (node (lf 2885984291) (lf 819740897981153308) (lf 12349390886) (lf 2885984291)) (node (lf 1026937276696404162) (lf 8486484158687564480566) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9076870067985174806694) (lf 1130525561656688652) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375461) (lf 90169080578056) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 999900281473581064) (lf 1106053)) (node (lf 29140078338053) (lf 7379562406379015110684) (lf 7453340383171314171946) (lf 29140078338053)) (node (lf 1035941177416278150) (lf 1116998268757737530) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1941677) (lf 1103500665894404116) (lf 1941677) (lf 1941677))) (node (node (lf 9887652990688889487364) (lf 94567060389932) (lf 7969786150348663422988) (lf 9887652990688889487364)) (node (lf 103915728511117) (lf 7822239236948668891180) (lf 122059347443786) (lf 103915728511117)) (node (lf 102157552558725185994768402) (lf 9150566950839874437184) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1693419988264583256) (lf 134703328296992) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 46732801187861) (lf 116557561364538) (lf 84672461881366) (lf 46732801187861)) (node (lf 65425170161687) (lf 100062672109620) (lf 65425170161687) (lf 65425170161687)) (node (lf 16711950553) (lf 16643981418) (lf 16711950553) (lf 16711950553)) (node (lf 3277077) (lf 1130522265537675312) (lf 3277077) (lf 3277077))) (node (node (lf 10478164982626875817996) (lf 126450683002891) (lf 909817289648668704) (lf 10478164982626875817996)) (node (lf 1581121) (lf 1008906378532044854) (lf 1581121) (lf 1581121)) (node (lf 15101321437) (lf 134699301470216) (lf 15101321437) (lf 15101321437)) (node (lf 3473729) (lf 7231754255613330292744) (lf 3473729) (lf 3473729)))) (node (node (node (lf 872488965) (lf 3416479) (lf 130851011411976) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 116558702215196) (lf 972881985465417790) (lf 88859811120685952352403462)) (node (lf 119310502109321) (lf 16643981370) (lf 119310502109321) (lf 119310502109321)) (node (lf 974965) (lf 138001058545686) (lf 974965) (lf 974965))) (node (node (lf 81605370723245044590002182) (lf 1105972) (lf 8781559983183671934988) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 105564659515436) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400632852) (lf 13422641224) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007277) (lf 1130496975964553252) (lf 2007277) (lf 2007277))) (node (node (lf 84023517546408279781031942) (lf 12886040640) (lf 999900282413105174) (lf 84023517546408279781031942)) (node (lf 105015642841239) (lf 1026926274868150324) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610379350227) (lf 9150611997831264501844) (lf 122610379350227) (lf 122610379350227)) (node (lf 3211553) (lf 2007224) (lf 3211553) (lf 3211553))) (node (node (lf 2214846491) (lf 1117015861950873696) (lf 14496235552) (lf 2214846491)) (node (lf 5033730115) (lf 900819986804178998) (lf 5033730115) (lf 5033730115)) (node (lf 59930162520101) (lf 1130512367248523272) (lf 59930162520101) (lf 59930162520101)) (node (lf 3293515) (lf 7305586267904576503816) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11074183301) (lf 774704900767711243) (lf 6272586616372495335436) (lf 11074183301)) (node (lf 58827831877675) (lf 1008892084881113116) (lf 14899675230) (lf 58827831877675)) (node (lf 5302214727) (lf 1117015860944044090) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 134700509429786) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 136347495333899) (lf 747678904554356756) (lf 1187857)) (node (lf 4362477613) (lf 123156845821996) (lf 4362477613) (lf 4362477613)) (node (lf 52232775721031) (lf 1008916274808094792) (lf 52232775721031) (lf 52232775721031)) (node (lf 3187075) (lf 1103512761596231716) (lf 3187075) (lf 3187075))) (node (node (lf 118757323341960) (lf 1035937874518523976) (lf 101165404782618) (lf 118757323341960)) (node (lf 34638576115739) (lf 15435874356) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510321693) (lf 8412724223781565628506) (lf 6510321693) (lf 6510321693)) (node (lf 3309867) (lf 1103500669115629636) (lf 3309867) (lf 3309867))) (node (node (lf 999903581552459926) (lf 819740897712701468) (lf 107763145932836) (lf 999903581552459926)) (node (lf 1613893) (lf 8412670160794827784246) (lf 1613893) (lf 1613893)) (node (lf 56631493189671) (lf 1130493675819008012) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391835) (lf 882780298318970888) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13490004101) (lf 981870490002604060) (lf 972854491231813644) (lf 13490004101)) (node (lf 59926672416805) (lf 9150620974244193681436) (lf 108864805060676) (lf 59926672416805)) (node (lf 15101190345) (lf 125357211287616) (lf 15101190345) (lf 15101190345)) (node (lf 2023543) (lf 1103500666297057306) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 1008906378532012043) (lf 104463537258516) (lf 5570207763)) (node (lf 3557187603) (lf 981879283881033772) (lf 3557187603) (lf 3557187603)) (node (lf 66526426882121) (lf 15435874390) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 134702523826218) (lf 3227913) (lf 3227913))) (node (node (lf 120407060603027) (lf 1138794) (lf 855785094605422618) (lf 120407060603027)) (node (lf 4362592303) (lf 1026940568519524404) (lf 4362592303) (lf 4362592303)) (node (lf 123710025195679) (lf 137999716098084) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408183) (lf 16845979722) (lf 3408183) (lf 3408183))) (node (node (lf 87650737709102135901454371) (lf 7822239228152575868956) (lf 7969885243834116915238) (lf 87650737709102135901454371)) (node (lf 1026937276495052932) (lf 1008906379203444790) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 59930565173291) (lf 1130485979774369812) (lf 59930565173291) (lf 59930565173291)) (node (lf 3506533) (lf 7305658325498614562824) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 155653) (lf 3539303) (lf 6494019600652427411464) (lf 155653)) (node (lf 12013854883) (lf 819740901202378780) (lf 118758396592166) (lf 12013854883)) (node (lf 56630687899719) (lf 9150620988537844842550) (lf 56630687899719) (lf 56630687899719)) (node (lf 58830516477995) (lf 1103473178103300116) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 221195) (lf 1116978478555529244) (lf 7305658327697637818380) (lf 221195)) (node (lf 11068532859376786292748) (lf 900814488306352172) (lf 130855037943876) (lf 11068532859376786292748)) (node (lf 1646737) (lf 8043735284817523802176) (lf 1646737) (lf 1646737)) (node (lf 974951) (lf 134701180551200) (lf 974951) (lf 974951))) (node (node (lf 12013707411) (lf 100062672109579) (lf 8191246162823429537812) (lf 12013707411)) (node (lf 12282388627) (lf 8486529189186280128556) (lf 12282388627) (lf 12282388627)) (node (lf 103972048137830297584173128) (lf 126458467762266) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3244301) (lf 1130514568553513002) (lf 3244301) (lf 3244301))) (node (node (lf 981870491076804746) (lf 116557292945492) (lf 999900282681540634) (lf 981870491076804746)) (node (lf 4228341807) (lf 1035951066443415604) (lf 4228341807) (lf 4228341807)) (node (lf 123160269275294) (lf 138002266234954) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391803) (lf 1103512765085892696) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204359) (lf 3375481) (lf 7305793433487435923464) (lf 1204359)) (node (lf 94569074278532) (lf 8412580074508629049372) (lf 118758665027626) (lf 94569074278532)) (node (lf 48933166964745) (lf 1008916274136809530) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449960527) (lf 1103466581167652886) (lf 7449960527) (lf 7449960527))) (node (node (lf 702640716170477700) (lf 1026915279751708683) (lf 7453340366678639755276) (lf 702640716170477700)) (node (lf 8707655931444491223180) (lf 9150404810258172526636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569875) (lf 8486529200181396406336) (lf 14698569875) (lf 14698569875)) (node (lf 136905708437720) (lf 138002265882656) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 117108525670547) (lf 123154362794042) (lf 6493992586751244533782) (lf 117108525670547)) (node (lf 11437512784544503480342) (lf 116553870164020) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52233044189211) (lf 116555346788436) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326231) (lf 104465953628222) (lf 3326231) (lf 3326231))) (node (node (lf 121506572230805) (lf 136348770959446) (lf 11140382752) (lf 121506572230805)) (node (lf 106115691421881) (lf 7379562420672666271798) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913040483) (lf 1130494775062216712) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 666607513789169672) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 3359103) (lf 7010429357724455305228) (lf 2483134469)) (node (lf 1035927981061849222) (lf 126454307012636) (lf 999906881764573252) (lf 1035927981061849222)) (node (lf 58829979607107) (lf 119852807929914) (lf 58829979607107) (lf 58829979607107)) (node (lf 811091) (lf 1103490770423824406) (lf 811091) (lf 811091))) (node (node (lf 1695889) (lf 9060401204) (lf 5682272796012252938260) (lf 1695889)) (node (lf 11879702695) (lf 864785693569187884) (lf 11879702695) (lf 11879702695)) (node (lf 121510599237829) (lf 8486457146985404858440) (lf 121510599237829) (lf 121510599237829)) (node (lf 1810621) (lf 1103489671851704356) (lf 1810621) (lf 1810621))) (node (node (lf 10134659209) (lf 1008911876090232843) (lf 104463671476246) (lf 10134659209)) (node (lf 9076653869361651925158) (lf 954873077803057204) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 1035947767908483158) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211559) (lf 1130512370872401982) (lf 3211559) (lf 3211559))) (node (node (lf 4228112411) (lf 136348502524010) (lf 7969759141945038684196) (lf 4228112411)) (node (lf 6644392003) (lf 116560447045686) (lf 6644392003) (lf 6644392003)) (node (lf 13134604253569890156580) (lf 1130525561388253192) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3473749) (lf 6272586614173472079880) (lf 3473749) (lf 3473749)))) (node (node (node (lf 73735) (lf 85765799510027) (lf 7453178237092054122508) (lf 73735)) (node (lf 783720904639398026) (lf 8412697168098940895260) (lf 108864402407486) (lf 783720904639398026)) (node (lf 7449862223) (lf 109964048269376) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 1130494776270176282) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 12214919222) (lf 891794094777696276) (lf 3288473609)) (node (lf 11879702701) (lf 954857684774584364) (lf 11879702701) (lf 11879702701)) (node (lf 47834326425623) (lf 1117002666804592712) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260675) (lf 138001058676774) (lf 3260675) (lf 3260675))) (node (node (lf 32437539397651) (lf 14228217940) (lf 6493992588950267789338) (lf 32437539397651)) (node (lf 1414164371814563866) (lf 1008922871206674484) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832853149) (lf 1026940568922259546) (lf 14832853149) (lf 14832853149)) (node (lf 3506477) (lf 1103500669249847366) (lf 3506477) (lf 3506477))) (node (node (lf 10625756950164884652048) (lf 954848888547082268) (lf 130852890460196) (lf 10625756950164884652048)) (node (lf 117111478853827) (lf 1008906378532274230) (lf 117111478853827) (lf 117111478853827)) (node (lf 13208400242012120989734) (lf 134702523580428) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3318163) (lf 6125057697579801018376) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3457387) (lf 7010555456314998652936) (lf 155659)) (node (lf 8338730055520019054755) (lf 10469457948) (lf 7453277332776530870314) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 954868679756480570) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13355929156955920744490) (lf 1130500273425743892) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1269899) (lf 819749693805658123) (lf 828755799320117260) (lf 1269899)) (node (lf 97318390292621) (lf 1026915279751774252) (lf 8191327255104513048646) (lf 97318390292621)) (node (lf 5839167571) (lf 981890277923536960) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 134701583253536) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 109960223064122) (lf 693636808134836246) (lf 14161207443)) (node (lf 11363716796102272647188) (lf 100059450884148) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136904298930389) (lf 126458870415456) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211535) (lf 16443064362) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236557) (lf 1035944471588290644) (lf 8191210137324945391642) (lf 18143888236557)) (node (lf 106115691372703) (lf 136347495776308) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690051105) (lf 1130480481410842632) (lf 53332690051105) (lf 53332690051105)) (node (lf 3522875) (lf 1130534363252768862) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335435) (lf 3473785) (lf 8191246156226359771144) (lf 1335435)) (node (lf 125355869642884) (lf 109961632350236) (lf 12349472816) (lf 125355869642884)) (node (lf 119310502125765) (lf 14227767354) (lf 119310502125765) (lf 119310502125765)) (node (lf 13503516619794991923246) (lf 1103472078725873686) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 139275) (lf 100059182432267) (lf 7453376395475658784780) (lf 139275)) (node (lf 1433647) (lf 954857684640153644) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 1116998268758081600) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056411) (lf 138003608223776) (lf 2056411) (lf 2056411))) (node (node (lf 117108525670533) (lf 9060565050) (lf 8191102048734865047574) (lf 117108525670533)) (node (lf 105015777091751) (lf 7114014772) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909905995) (lf 8486484175180238897236) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277083) (lf 134703463465030) (lf 3277083) (lf 3277083))) (node (node (lf 846763051944411276) (lf 1035947770391609434) (lf 1507360) (lf 846763051944411276)) (node (lf 869299194305118384) (lf 8043645207327418089526) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15504023779) (lf 134702523547656) (lf 15504023779) (lf 15504023779)) (node (lf 3293511) (lf 8191020976244990836744) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9463472261) (lf 3473791) (lf 5682272791614206427148) (lf 9463472261)) (node (lf 3288653833) (lf 8043735265026314502172) (lf 999907981276201030) (lf 3288653833)) (node (lf 99740291233317385788735498) (lf 1008926169741606970) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023669) (lf 1130522263792844822) (lf 2023669) (lf 2023669))) (node (node (lf 1302663) (lf 119856096297012) (lf 6272586620770541846548) (lf 1302663)) (node (lf 12819226795) (lf 900814489246040108) (lf 12819226795) (lf 12819226795)) (node (lf 9003002018649834406084) (lf 1008916274136924232) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7449862207) (lf 1103492970386636836) (lf 7449862207) (lf 7449862207))) (node (node (lf 14563860617) (lf 105560230330379) (lf 8191327228716233981974) (lf 14563860617)) (node (lf 9076653868811560468630) (lf 109958276907060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224362949183415074970) (lf 1035951066443415638) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3408169) (lf 1130522266477199422) (lf 3408169) (lf 3408169))) (node (node (lf 6375858207) (lf 94568469331996) (lf 7969786163542802956324) (lf 6375858207)) (node (lf 15235326147) (lf 125356540198966) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820260036) (lf 1130534357481406472) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3408215) (lf 7305604282303086018568) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1122439) (lf 10469212171) (lf 738667307118886924) (lf 1122439)) (node (lf 1417261) (lf 8412724189696705167388) (lf 8191327250706466537534) (lf 1417261)) (node (lf 1958095) (lf 8486403099391829803072) (lf 1958095) (lf 1958095)) (node (lf 991349) (lf 134702523695130) (lf 991349) (lf 991349))) (node (node (lf 1187981) (lf 954863185889493046) (lf 8191102047635353419796) (lf 1187981)) (node (lf 11879686289) (lf 8486457131592242069548) (lf 11879686289) (lf 11879686289)) (node (lf 103367511405016791359471638) (lf 125358553464916) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326211) (lf 1130514568285077542) (lf 3326211) (lf 3326211))) (node (node (lf 50031738707987) (lf 14630871130) (lf 7305658335394219212826) (lf 50031738707987)) (node (lf 12684992669) (lf 119852807929908) (lf 12684992669) (lf 12684992669)) (node (lf 1008927827197329564) (lf 9150612004428334268512) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3375413) (lf 16443293766) (lf 3375413) (lf 3375413))) (node (node (lf 10625756967207516209168) (lf 1026906483658752028) (lf 96768163708966) (lf 10625756967207516209168)) (node (lf 117111478853765) (lf 1116992771199778870) (lf 117111478853765) (lf 117111478853765)) (node (lf 1071983720075411622) (lf 1130512367516958732) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490145) (lf 7305649318299359805448) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548883) (lf 3309935) (lf 7969786148149640167432) (lf 548883)) (node (lf 3557138469) (lf 1035913683047759900) (lf 972878685991010346) (lf 3557138469)) (node (lf 927851487757353094) (lf 1026926274868150330) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315742765) (lf 1103489670777962516) (lf 7315742765) (lf 7315742765))) (node (node (lf 24740957921293) (lf 11543085067) (lf 7969759128750899150860) (lf 24740957921293)) (node (lf 103915728511141) (lf 7084369473998944649260) (lf 8781650087062056714310) (lf 103915728511141)) (node (lf 6107619411) (lf 8412697187890150195264) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 16845832224) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 1138746) (lf 7305604289999667413014) (lf 1220629)) (node (lf 34638307680279) (lf 100061329932340) (lf 34638307680279) (lf 34638307680279)) (node (lf 16711885013) (lf 15301689444) (lf 16711885013) (lf 16711885013)) (node (lf 3326223) (lf 1130507971886301232) (lf 3326223) (lf 3326223))) (node (node (lf 51129505521685) (lf 123154362794070) (lf 118757591285786) (lf 51129505521685)) (node (lf 105565935485086) (lf 954863182198292534) (lf 105565935485086) (lf 105565935485086)) (node (lf 12986944728738600517664) (lf 1130485978969063432) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3375425) (lf 5682227753418909384712) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597603) (lf 3219847) (lf 118756383326216) (lf 1597603)) (node (lf 3691372583) (lf 8265042150715703230492) (lf 118759067680816) (lf 3691372583)) (node (lf 119310502125705) (lf 15301640250) (lf 119310502125705) (lf 119310502125705)) (node (lf 1958065) (lf 1130496975025029142) (lf 1958065) (lf 1958065))) (node (node (lf 385035) (lf 105557411659787) (lf 8781541968785162420236) (lf 385035)) (node (lf 7449485359) (lf 1035922479140782124) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 123158724870216) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056429) (lf 138004682096672) (lf 2056429) (lf 2056429))) (node (node (lf 10256632915856606773254) (lf 136347495383051) (lf 7305703369191469744150) (lf 10256632915856606773254)) (node (lf 135802102669479) (lf 954868679756480564) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765570287955625000986) (lf 1008922871877861460) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3490077) (lf 134704671424600) (lf 3490077) (lf 3490077))) (node (node (lf 8117414155484147122316) (lf 1026943867054456843) (lf 999907975236206624) (lf 8117414155484147122316)) (node (lf 106115490054320) (lf 864791191127326774) (lf 106115490054320) (lf 106115490054320)) (node (lf 15504007331) (lf 1103489669972656136) (lf 15504007331) (lf 15504007331)) (node (lf 3195211) (lf 6124994647185017716744) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000375941) (lf 1105931) (lf 8781325796003048243212) (lf 10000375941)) (node (lf 162730942431240) (lf 954848890023739420) (lf 13557497930) (lf 162730942431240)) (node (lf 119860392116362) (lf 1117012562409111610) (lf 119860392116362) (lf 119860392116362)) (node (lf 2007219) (lf 16845553686) (lf 2007219) (lf 2007219))) (node (node (lf 1695903) (lf 126453166161972) (lf 7305604288900155785236) (lf 1695903)) (node (lf 16040583343) (lf 116559775957036) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834291348) (lf 8265123239698251857992) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 210014103650366) (lf 1130525563267301412) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14564139157) (lf 109960223178824) (lf 738675003700281370) (lf 14564139157)) (node (lf 16711688377) (lf 14630469684) (lf 16711688377) (lf 16711688377)) (node (lf 6241869909) (lf 125351439925334) (lf 6241869909) (lf 6241869909)) (node (lf 3195179) (lf 1130534361105285182) (lf 3195179) (lf 3195179))) (node (node (lf 12819095703) (lf 8486276978811053899804) (lf 972878685588357156) (lf 12819095703)) (node (lf 14161633475) (lf 954863182332723254) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820014244) (lf 134699569905676) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3227993) (lf 747672307484590088) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1122313) (lf 954848892238331932) (lf 855760899175350284) (lf 1122313)) (node (lf 59926403964965) (lf 1026906484061798428) (lf 130854635290686) (lf 59926403964965)) (node (lf 14966972615) (lf 12885606464) (lf 14966972615) (lf 14966972615)) (node (lf 2040053) (lf 1130511268944838682) (lf 2040053) (lf 2040053))) (node (node (lf 1204243) (lf 981884783653765174) (lf 999900282278887444) (lf 1204243)) (node (lf 3691421747) (lf 1026915279752052780) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882133) (lf 14630469718) (lf 66526426882133) (lf 66526426882133)) (node (lf 3383707) (lf 16845684774) (lf 3383707) (lf 3383707))) (node (node (lf 85232590957989897410068490) (lf 15301640203) (lf 7305703371390492999706) (lf 85232590957989897410068490)) (node (lf 4362592315) (lf 7114244148) (lf 4362592315) (lf 4362592315)) (node (lf 6510338135) (lf 137998776573974) (lf 6510338135) (lf 6510338135)) (node (lf 3506485) (lf 1130522267282505802) (lf 3506485) (lf 3506485))) (node (node (lf 2886000675) (lf 7084369465202851627036) (lf 8191210143922015158310) (lf 2886000675)) (node (lf 954873085387358340) (lf 981884781439172662) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61030211084387) (lf 16442818572) (lf 61030211084387) (lf 61030211084387)) (node (lf 3391845) (lf 6272640657369000624136) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 12349145096) (lf 1138821)) (node (lf 55528894341157) (lf 105563585773596) (lf 7969849217236121141290) (lf 55528894341157)) (node (lf 1035941177349128326) (lf 13422362682) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676909) (lf 1130525562193559572) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887652997286160605194) (lf 94563771711499) (lf 96766418878476) (lf 9887652997286160605194)) (node (lf 103915460010125) (lf 819749695953223724) (lf 130855440597066) (lf 103915460010125)) (node (lf 14698586323) (lf 8412724209487914467392) (lf 14698586323) (lf 14698586323)) (node (lf 206716307161204) (lf 138001863180320) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 46732801122309) (lf 9060401210) (lf 855766396733489174) (lf 46732801122309)) (node (lf 11437260579116744491030) (lf 1116992771199516724) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16711885001) (lf 981901273039814740) (lf 16711885001) (lf 16711885001)) (node (lf 3162391) (lf 1130525564072607792) (lf 3162391) (lf 3162391))) (node (node (lf 10478164980977407000588) (lf 126453166162006) (lf 999889283538255904) (lf 10478164980977407000588)) (node (lf 35738356162593) (lf 1026920777309962294) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321433) (lf 137997836353544) (lf 15101321433) (lf 15101321433)) (node (lf 3506497) (lf 7305541231908302716936) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 3441021) (lf 6051198665889813790732) (lf 1409359877)) (node (lf 127005875298467) (lf 10469687324) (lf 999903583229689918) (lf 127005875298467)) (node (lf 14564270217) (lf 116554004594746) (lf 14564270217) (lf 14564270217)) (node (lf 958563) (lf 1103486372377247766) (lf 958563) (lf 958563))) (node (node (lf 1187979) (lf 425995) (lf 8191327223218675843084) (lf 1187979)) (node (lf 4228243495) (lf 7822284272944942678060) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726246480931749908) (lf 136352864600136) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007261) (lf 1130500274499485732) (lf 2007261) (lf 2007261))) (node (node (lf 10671546515) (lf 954868683179196480) (lf 12349259798) (lf 10671546515)) (node (lf 100617327796375) (lf 1035933474257109044) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610379350219) (lf 9150621005030519259220) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244321) (lf 2056376) (lf 3244321) (lf 3244321))) (node (node (lf 2214846487) (lf 1117015860944044043) (lf 6494001601647080685604) (lf 2214846487)) (node (lf 5570601027) (lf 8265042165009354391606) (lf 5570601027) (lf 5570601027)) (node (lf 55531981545509) (lf 1103492968507588616) (lf 55531981545509) (lf 55531981545509)) (node (lf 3277139) (lf 8191029983444245594120) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13221666949) (lf 85770967089180) (lf 828747003226963980) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 1026906483659030556) (lf 15973417070) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 125351439925306) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 137999044313114) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 136348770959412) (lf 765693303332274196) (lf 1140957193)) (node (lf 35737416605713) (lf 125355869110316) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232775720983) (lf 9150593976835685220424) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195139) (lf 1130534359360454692) (lf 3195139) (lf 3195139))) (node (node (lf 118759605059732) (lf 109960223342664) (lf 855768595756744730) (lf 118759605059732)) (node (lf 34638576050203) (lf 868404) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820701) (lf 8486511200076538052698) (lf 6241820701) (lf 6241820701)) (node (lf 3375405) (lf 1130525565414785092) (lf 3375405) (lf 3375405))) (node (node (lf 53330676293663) (lf 85765799706652) (lf 108862657576996) (lf 53330676293663)) (node (lf 46734143692867) (lf 8486457137089800208438) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029808136231) (lf 1103473177566429196) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440987) (lf 891787497707929608) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13490069641) (lf 1008892084880637963) (lf 7969732107153134878732) (lf 13490069641)) (node (lf 59926672416781) (lf 1116978477548781596) (lf 111063828348996) (lf 59926672416781)) (node (lf 1695945) (lf 126456722931776) (lf 1695945) (lf 1695945)) (node (lf 991351) (lf 1130525562596212762) (lf 991351) (lf 991351))) (node (node (lf 1812127763) (lf 1008906381418037302) (lf 7305793440084505690132) (lf 1812127763)) (node (lf 3959873587) (lf 9150566939844758159404) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332425) (lf 868438) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260681) (lf 138001058709546) (lf 3260681) (lf 3260681))) (node (node (lf 120407194820755) (lf 16643981319) (lf 882806692369694746) (lf 120407194820755)) (node (lf 4362592287) (lf 1035947767908483124) (lf 4362592287) (lf 4362592287)) (node (lf 123160269373646) (lf 137999850315814) (lf 123160269373646) (lf 123160269373646)) (node (lf 3424567) (lf 1130534361910591562) (lf 3424567) (lf 3424567))) (node (node (lf 11208532131) (lf 8043600157037493141532) (lf 8191246172719034187814) (lf 11208532131)) (node (lf 1026937276696404100) (lf 9150593966940080570422) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 59930564976683) (lf 1130488178797658132) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539301) (lf 7453232278088559411208) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 286725) (lf 3359083) (lf 7010528434717234380808) (lf 286725)) (node (lf 15235080355) (lf 9150404801462079504412) (lf 122056931524646) (lf 15235080355)) (node (lf 56630687883331) (lf 1116992771199942710) (lf 56630687883331) (lf 56630687883331)) (node (lf 13355938164705535475786) (lf 1130494775867523092) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 352267) (lf 1116978478823964700) (lf 7453232280287582666764) (lf 352267)) (node (lf 11068532857727317475340) (lf 11543150636) (lf 8191264204709729747014) (lf 11068532857727317475340)) (node (lf 1843345) (lf 8265096213702441074752) (lf 1843345) (lf 1843345)) (node (lf 974935) (lf 137999715434528) (lf 974935) (lf 974935))) (node (node (lf 14161191059) (lf 100064887128118) (lf 108861583835156) (lf 14161191059)) (node (lf 100067571941522) (lf 9150611975841031946284) (lf 100067571941522) (lf 100067571941522)) (node (lf 12691792317210438565960) (lf 14630600794) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3260685) (lf 1103500667370799146) (lf 3260685) (lf 3260685))) (node (node (lf 981871590588432522) (lf 116554004594699) (lf 12349292570) (lf 981871590588432522)) (node (lf 4228341791) (lf 1117015860944044084) (lf 4228341791) (lf 4228341791)) (node (lf 122610177917086) (lf 138003608412254) (lf 122610177917086) (lf 122610177917086)) (node (lf 3440955) (lf 1130534362850115672) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335431) (lf 3408249) (lf 7453367386077380771848) (lf 1335431)) (node (lf 125355869642914) (lf 8486367050803601473564) (lf 122057199960106) (lf 125355869642914)) (node (lf 48933166948361) (lf 1035937872303685690) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960495) (lf 1130488178931875862) (lf 7449960495) (lf 7449960495))) (node (node (lf 774698310208405636) (lf 1035922481355735084) (lf 104463000387596) (lf 774698310208405636)) (node (lf 8707709976289488486540) (lf 864785690750566444) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 981901281160872082) (lf 1026926275271098432) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 136905708437688) (lf 134704670638112) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10537312389) (lf 125351036928011) (lf 90170020102166) (lf 10537312389)) (node (lf 105015777091763) (lf 5771837492) (lf 105015777091763) (lf 105015777091763)) (node (lf 51133398278219) (lf 1117009263874195540) (lf 51133398278219) (lf 51133398278219)) (node (lf 3162395) (lf 134702926594110) (lf 3162395) (lf 3162395))) (node (node (lf 103914386186381) (lf 1008926169741606923) (lf 101166478606368) (lf 103914386186381)) (node (lf 106115691421873) (lf 105565330604086) (lf 106115691421873) (lf 106115691421873)) (node (lf 7181475939) (lf 1103475376321282056) (lf 7181475939) (lf 7181475939)) (node (lf 3211591) (lf 7231790284410349322248) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 7305577262904345001996) (lf 2483200005)) (node (lf 1035927981531652230) (lf 10469851164) (lf 13154844740) (lf 1035927981531652230)) (node (lf 12175256455500754599946) (lf 123151745466426) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 811059) (lf 1130512368188047382) (lf 811059) (lf 811059))) (node (node (lf 1302667) (lf 5771788299) (lf 82473304375316) (lf 1302667)) (node (lf 12819243183) (lf 9150449846254446313516) (lf 12819243183) (lf 12819243183)) (node (lf 121510599237781) (lf 954873079279550536) (lf 121510599237781) (lf 121510599237781)) (node (lf 1126034063100707004) (lf 1130511269615927332) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 12416376981) (lf 1026926274868150283) (lf 107762206408726) (lf 12416376981)) (node (lf 9076653869361651925142) (lf 109956934729780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 119853881704534) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227943) (lf 909831586185822270) (lf 3227943) (lf 3227943))) (node (node (lf 6375596059) (lf 136347495776267) (lf 93469494558756) (lf 6375596059)) (node (lf 13356277955) (lf 12214517814) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 16442785800) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490133) (lf 6493947543058389352456) (lf 3490133) (lf 3490133)))) (node (node (node (lf 188423) (lf 85771235573788) (lf 7969687071156861091852) (lf 188423)) (node (lf 95669055742090) (lf 8486484144393913319452) (lf 7969903271426765963326) (lf 95669055742090)) (node (lf 1695947) (lf 7822320312737077985344) (lf 1695947) (lf 1695947)) (node (lf 1859763) (lf 765696606900404250) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 12214951990) (lf 972858889278324756) (lf 3288604689)) (node (lf 12953460911) (lf 8043735273822407524396) (lf 12953460911) (lf 12953460911)) (node (lf 52232641372183) (lf 14227783764) (lf 52232641372183) (lf 52232641372183)) (node (lf 3285391) (lf 1130507971215212582) (lf 3285391) (lf 3285391))) (node (node (lf 50029725442067) (lf 1106006) (lf 7305649328194964455450) (lf 50029725442067)) (node (lf 1414162721943142426) (lf 1026937269984591924) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305045) (lf 9150612001129799385178) (lf 15101305045) (lf 15101305045)) (node (lf 3522861) (lf 1103503967784779846) (lf 3522861) (lf 3522861))) (node (node (lf 10625756967207516225564) (lf 85767678754844) (lf 93469628776486) (lf 10625756967207516225564)) (node (lf 125907571876035) (lf 1026920777310191670) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143297191) (lf 138001058463756) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375457) (lf 6272631650169745866760) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 286731) (lf 3539307) (lf 7231916385199915925512) (lf 286731)) (node (lf 1351717) (lf 954848888547131420) (lf 7969786166841337839658) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 105558888153146) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13355938164155175485482) (lf 134702523645972) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1400971) (lf 94561892663307) (lf 7010528436916257636364) (lf 1400971)) (node (lf 103915460059301) (lf 1035922479140732972) (lf 118760544075846) (lf 103915460059301)) (node (lf 6107603027) (lf 1008911876090413120) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 138000118136864) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 109955995090955) (lf 6272586621870053474326) (lf 12013756563)) (node (lf 1387172460461588500) (lf 864791188308672564) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101272277) (lf 15033253984) (lf 15101272277) (lf 15101272277)) (node (lf 3244303) (lf 16845717546) (lf 3244303) (lf 3244303))) (node (node (lf 51129505521691) (lf 1117009264881107028) (lf 104463939911706) (lf 51129505521691)) (node (lf 864796144030826654) (lf 864791188308705334) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690018337) (lf 1103463281693196296) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244351) (lf 16443621486) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597579) (lf 3506553) (lf 108860778528776) (lf 1597579)) (node (lf 1368103) (lf 7822320292945868685340) (lf 104465416306736) (lf 1368103)) (node (lf 110514274869385) (lf 704570) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911055) (lf 1130493676490096662) (lf 16040911055) (lf 16040911055))) (node (node (lf 139271) (lf 9060171828) (lf 7969885229540465754124) (lf 139271)) (node (lf 3288719403) (lf 981879282807029804) (lf 3288719403) (lf 3288719403)) (node (lf 46734814781461) (lf 116561655005256) (lf 46734814781461) (lf 46734814781461)) (node (lf 958573) (lf 2007072) (lf 958573) (lf 958573))) (node (node (lf 954848892909928580) (lf 7114014731) (lf 91269531746326) (lf 954848892909928580)) (node (lf 105015777091735) (lf 136347495383092) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 9150566961834990714964) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293467) (lf 138001998348358) (lf 3293467) (lf 3293467))) (node (node (lf 990878240020267148) (lf 119853881704455) (lf 909831583300042784) (lf 990878240020267148)) (node (lf 106115624304824) (lf 8265006136212335362102) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369789635) (lf 138001058430984) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 81372987424776) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 6272568601973985820684) (lf 10000343173)) (node (lf 3288637449) (lf 8265096193911231774748) (lf 13289062470) (lf 3288637449)) (node (lf 981897982089117834) (lf 1026940568519524410) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056437) (lf 1103503964563554326) (lf 2056437) (lf 2056437))) (node (node (lf 1433735) (lf 123154362794036) (lf 828747003763834900) (lf 1433735)) (node (lf 16040452267) (lf 8265042159511796252716) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834406036) (lf 1026930672914841672) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 210014640652382) (lf 1130514568150859812) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14564139159) (lf 1116998269764829248) (lf 118757322850326) (lf 14564139159)) (node (lf 12953526455) (lf 1117002666804314164) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956382669815962) (lf 123152416637014) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3457321) (lf 1130525565012131902) (lf 3457321) (lf 3457321))) (node (node (lf 10671579287) (lf 8043555121041219354652) (lf 96768029491236) (lf 10671579287)) (node (lf 13624729795) (lf 126456051843126) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820260004) (lf 1130484879725854732) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3424599) (lf 7969687068957837836296) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1237127) (lf 10470121500) (lf 747674506507845644) (lf 1237127)) (node (lf 26941055131685) (lf 8486511165991677591580) (lf 118760007204926) (lf 26941055131685)) (node (lf 13893198023) (lf 900825485704495168) (lf 13893198023) (lf 13893198023)) (node (lf 958565) (lf 138001058578458) (lf 958565) (lf 958565))) (node (node (lf 11879456905) (lf 100064618528822) (lf 91269397528596) (lf 11879456905)) (node (lf 12953460881) (lf 954857686116761644) (lf 12953460881) (lf 12953460881)) (node (lf 1777753) (lf 126458065109076) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 1103500667102363686) (lf 3449251) (lf 3449251))) (node (node (lf 85231410240267290920763402) (lf 15033491552) (lf 828755800259641370) (lf 85231410240267290920763402)) (node (lf 105565801250972) (lf 123151745466420) (lf 105565801250972) (lf 105565801250972)) (node (lf 1826911) (lf 1117015860944126048) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 16845946950) (lf 3391797) (lf 3391797))) (node (node (lf 1335331) (lf 1035913683047710748) (lf 891813892429758502) (lf 1335331)) (node (lf 125907571875973) (lf 8265123229802647207990) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108012517094375590) (lf 1130514566540247052) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3514795) (lf 7453223270889304653832) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548899) (lf 3342703) (lf 96766150443016) (lf 548899)) (node (lf 6778363941) (lf 85769020981276) (lf 999900283755282474) (lf 6778363941)) (node (lf 8486430125394151096454) (lf 1035933474257109050) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693613) (lf 1130512368053829652) (lf 7315693613) (lf 7315693613))) (node (node (lf 80999653353768227677749252) (lf 11543863340) (lf 8191120057635816423436) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 7379517379178834346028) (lf 130855172161606) (lf 97318390243469)) (node (lf 5839151171) (lf 8486484164185122619456) (lf 5839151171) (lf 5839151171)) (node (lf 136356019617974) (lf 134702925594656) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 29139004465171) (lf 116557292929082) (lf 7969687076654419230742) (lf 29139004465171)) (node (lf 30239992635415) (lf 981884780365135924) (lf 30239992635415) (lf 30239992635415)) (node (lf 136904298930377) (lf 136354743648356) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195157) (lf 1130512369932877872) (lf 3195157) (lf 3195157))) (node (node (lf 51129505521677) (lf 123151745466379) (lf 747687700647411744) (lf 51129505521677)) (node (lf 864796144030826654) (lf 100061329965110) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457348640) (lf 1103466580228128776) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3408193) (lf 630578716770140168) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 122054918258696) (lf 7158066364012550996100)) (node (lf 6912598055) (lf 8486403079600620503068) (lf 130853695766576) (lf 6912598055)) (node (lf 14564270277) (lf 15435874362) (lf 14564270277) (lf 14564270277)) (node (lf 1941681) (lf 1130500273559961622) (lf 1941681) (lf 1941681))) (node (node (lf 647179) (lf 109960223064116) (lf 7969903243938975268876) (lf 647179)) (node (lf 3154468903) (lf 94565114003500) (lf 3154468903) (lf 3154468903)) (node (lf 51132995510293) (lf 125357748158536) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056413) (lf 1130494776941264932) (lf 2056413) (lf 2056413))) (node (node (lf 10256777031044682629126) (lf 12886007872) (lf 7969786155846221561878) (lf 10256777031044682629126)) (node (lf 135802102669463) (lf 105558888153140) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765570287955624935450) (lf 9150593983432754987092) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3522845) (lf 134705074077790) (lf 3522845) (lf 3522845))) (node (node (lf 990895282651824268) (lf 1035951068658057312) (lf 13288128544) (lf 990895282651824268)) (node (lf 1597507) (lf 9150449851752004452406) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1130511267736879112) (lf 1876069) (lf 1876069)) (node (lf 3244363) (lf 6272568599774962565128) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074117765) (lf 9060401163) (lf 6051225687487578062860) (lf 11074117765)) (node (lf 1400875) (lf 9150539909450900865052) (lf 999917876880851032) (lf 1400875)) (node (lf 981897982089117834) (lf 1035951066443415610) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056439) (lf 1103512760656707606) (lf 2056439) (lf 2056439))) (node (node (lf 1695919) (lf 9329000500) (lf 7969687075554907602964) (lf 1695919)) (node (lf 1450033) (lf 11543429164) (lf 1450033) (lf 1450033)) (node (lf 48934106587207) (lf 9150566955237920948296) (lf 48934106587207) (lf 48934106587207)) (node (lf 1720439936224313406) (lf 16443015204) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 14564139145) (lf 1008916276754251848) (lf 747682203089240090) (lf 14564139145)) (node (lf 136352328261814) (lf 15033172020) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869853) (lf 1117019159478976598) (lf 6241869853) (lf 6241869853)) (node (lf 3244331) (lf 1103490773510832196) (lf 3244331) (lf 3244331))) (node (node (lf 14966579351) (lf 774704904928591900) (lf 12349374500) (lf 14966579351)) (node (lf 15235375299) (lf 8043735279319965663286) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 137998104789004) (lf 1892455) (lf 1892455)) (node (lf 3342681) (lf 765686706262507528) (lf 3342681) (lf 3342681)))) (node (node (node (lf 4899086345) (lf 85770967367708) (lf 882782497342226444) (lf 4899086345)) (node (lf 59926403964941) (lf 9150611967044938924060) (lf 7969885260326791331908) (lf 59926403964941)) (node (lf 16040714439) (lf 119859653066816) (lf 16040714439) (lf 16040714439)) (node (lf 2007269) (lf 1130512368456482842) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 1008906378532012039) (lf 12349243412) (lf 1543675923)) (node (lf 3959857203) (lf 1116987273641639980) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348809) (lf 15033172054) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178761) (lf 1130534359494672422) (lf 3178761) (lf 3178761))) (node (node (lf 87421711769747) (lf 15435874315) (lf 7969786158045244817434) (lf 87421711769747)) (node (lf 35738356211759) (lf 136347495612468) (lf 35738356211759) (lf 35738356211759)) (node (lf 6376087639) (lf 137999045009434) (lf 6376087639) (lf 6376087639)) (node (lf 3522869) (lf 1130525565817438282) (lf 3522869) (lf 3522869))) (node (node (lf 3422871587) (lf 7379517370382741323804) (lf 104464745218086) (lf 3422871587)) (node (lf 1026930679425286276) (lf 8412724203990356328502) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61030211084363) (lf 16845471756) (lf 61030211084363) (lf 61030211084363)) (node (lf 3424613) (lf 6494001586253917896712) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 1071957875511640072) (lf 1204357)) (node (lf 55528894275589) (lf 7822284264148849655836) (lf 8191210146121038413866) (lf 55528894275589)) (node (lf 1646665) (lf 954873077803057210) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 16442884116) (lf 1957999) (lf 1957999))) (node (node (lf 95118293082253) (lf 981879282806915079) (lf 972878683977744396) (lf 95118293082253)) (node (lf 130303739076749) (lf 8412535047308448284716) (lf 122060286967896) (lf 130303739076749)) (node (lf 14295916739) (lf 8486511185782886891584) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583256) (lf 134703462531104) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10182981046450943836164) (lf 5771837451) (lf 999881586956828694) (lf 10182981046450943836164)) (node (lf 11437512784544503578662) (lf 105557411708980) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1117015867454554312) (lf 1008922871206690900) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211543) (lf 16443113520) (lf 3211543) (lf 3211543))) (node (node (lf 10478164982626875768844) (lf 7114244107) (lf 11006148640) (lf 10478164982626875768844)) (node (lf 175926223028272) (lf 1035927976698921014) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305049) (lf 1103472077786349576) (lf 15101305049) (lf 15101305049)) (node (lf 3522881) (lf 7453115184498247565320) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 3473789) (lf 6124985642184786214924) (lf 2483101701)) (node (lf 127005875364007) (lf 119857237147676) (lf 12752191550) (lf 127005875364007)) (node (lf 972888033719779464) (lf 981901273039798330) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 974947) (lf 1130507970141470742) (lf 974947) (lf 974947))) (node (node (lf 1187975) (lf 1138740) (lf 118756651761676) (lf 1187975)) (node (lf 7449468967) (lf 8043645201829859950636) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400518164) (lf 954873077937373256) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007229) (lf 134702523777060) (lf 2007229) (lf 2007229))) (node (node (lf 12282159251) (lf 105562176667712) (lf 7305766419586253045782) (lf 12282159251)) (node (lf 105015642742935) (lf 105560230330420) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066955) (lf 1117009263874359380) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277089) (lf 134706147819630) (lf 3277089) (lf 3277089))) (node (node (lf 4228128799) (lf 125351439925259) (lf 7305658340891777351716) (lf 4228128799)) (node (lf 5033746499) (lf 8486403093894271664182) (lf 5033746499) (lf 5033746499)) (node (lf 59930162274341) (lf 1130514566271811592) (lf 59930162274341) (lf 59930162274341)) (node (lf 3375445) (lf 82472499068936) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221798021) (lf 85765396856843) (lf 7010456379322219577356) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 85769021210652) (lf 107764890763326) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 126450951569466) (lf 7449731147) (lf 7449731147)) (node (lf 2056419) (lf 1103472078994309146) (lf 2056419) (lf 2056419))) (node (node (lf 2214731789) (lf 100059450884107) (lf 101165002129428) (lf 2214731789)) (node (lf 4362477585) (lf 126455380754476) (lf 4362477585) (lf 4362477585)) (node (lf 48934106488855) (lf 9150611991234194735176) (lf 48934106488855) (lf 48934106488855)) (node (lf 3219847) (lf 1130496976098770982) (lf 3219847) (lf 3219847))) (node (node (lf 118759605059720) (lf 1117002667811340360) (lf 882790193923620890) (lf 118759605059720)) (node (lf 32439015923739) (lf 16643981364) (lf 32439015923739) (lf 32439015923739)) (node (lf 12839366271999406669852) (lf 1008926170412744794) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3391789) (lf 16443277380) (lf 3391789) (lf 3391789))) (node (node (lf 53330676293661) (lf 864776894657495068) (lf 8191327236412815376420) (lf 53330676293661)) (node (lf 55531042054213) (lf 954863183674900534) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400242012121219142) (lf 1130494775330652172) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490139) (lf 909801896485847048) (lf 3490139) (lf 3490139)))) (node (node (node (lf 900799099506311300) (lf 1026906483658555403) (lf 90169349013516) (lf 900799099506311300)) (node (lf 59926403915789) (lf 819749693805723692) (lf 8191327254005001420868) (lf 59926403915789)) (node (lf 1843407) (lf 12885770304) (lf 1843407) (lf 1843407)) (node (lf 8121147495) (lf 16442933274) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570224147) (lf 1026920777309929483) (lf 7969876226739257507860) (lf 5570224147)) (node (lf 3959840803) (lf 8412724198492798189612) (lf 3959840803) (lf 3959840803)) (node (lf 66526963769429) (lf 16643981398) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326217) (lf 1130507971483648042) (lf 3326217) (lf 3326217))) (node (node (lf 711654513434574986) (lf 16644104312) (lf 891813891624452122) (lf 711654513434574986)) (node (lf 34638576148527) (lf 119853881704500) (lf 34638576148527) (lf 34638576148527)) (node (lf 1008928926708908190) (lf 138000118751274) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473719) (lf 1130525566756962392) (lf 3473719) (lf 3473719))) (node (node (lf 11476967587) (lf 8264961085922410414108) (lf 108862791794726) (lf 11476967587)) (node (lf 1630279) (lf 8486529194683838267446) (lf 1630279) (lf 1630279)) (node (lf 61030076801099) (lf 137998641659924) (lf 61030076801099) (lf 61030076801099)) (node (lf 3408231) (lf 7969741112153366380552) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 548869) (lf 3391851) (lf 7453250292487068925960) (lf 548869)) (node (lf 12013887651) (lf 864776894657544220) (lf 130853024677926) (lf 12013887651)) (node (lf 56630687948871) (lf 900825483422728250) (lf 56630687948871) (lf 56630687948871)) (node (lf 13355938164705535475754) (lf 1130496974890811412) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 614411) (lf 94561490010123) (lf 8191102043237306908684) (lf 614411)) (node (lf 11068532859376786243596) (lf 981879282806980652) (lf 111063962566726) (lf 11068532859376786243596)) (node (lf 123159128375440) (lf 8412670166292385923136) (lf 123159128375440) (lf 123159128375440)) (node (lf 974903) (lf 134701314785312) (lf 974903) (lf 974903))) (node (node (lf 10403111059) (lf 1116992772206690358) (lf 118757188632596) (lf 10403111059)) (node (lf 1387172460461703204) (lf 9150620983040286703660) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12691900403601495457864) (lf 136354072559706) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3293453) (lf 1130522265135022122) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 1008922873824018516) (lf 7453340374375221149722) (lf 1286173)) (node (lf 96111964126363120197550110) (lf 1035953265466703924) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843297) (lf 138004682154094) (lf 1843297) (lf 1843297)) (node (lf 3473723) (lf 16443490398) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597575) (lf 3424633) (lf 8191237149027105013768) (lf 1597575)) (node (lf 125355399856260) (lf 864776897476165660) (lf 909828291610361904) (lf 125355399856260)) (node (lf 1477229061188665412) (lf 109958276907066) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 7449927759) (lf 134700240994326) (lf 7449927759) (lf 7449927759))) (node (node (lf 774704907479523466) (lf 1035922481624170540) (lf 8781505939988143390732) (lf 774704907479523466)) (node (lf 8707709974640019669132) (lf 900814488306401324) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1744981) (lf 1035933474525855808) (lf 1744981) (lf 1744981)) (node (lf 1121531563521802424) (lf 138003205521440) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14295474325) (lf 126452897726522) (lf 6494001593950499291158) (lf 14295474325)) (node (lf 101717107957927) (lf 119852807700532) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278171) (lf 8265123246295321624660) (lf 51133398278171) (lf 51133398278171)) (node (lf 3195163) (lf 138001461477438) (lf 3195163) (lf 3195163))) (node (node (lf 121506572230797) (lf 1008926172627337306) (lf 11811553312) (lf 121506572230797)) (node (lf 106115691389105) (lf 7822284278442500816950) (lf 106115691389105) (lf 106115691389105)) (node (lf 6778806339) (lf 1130496974085505032) (lf 6778806339) (lf 6778806339)) (node (lf 3227975) (lf 7305577260705321746440) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 7969660049559096819724) (lf 4630683653)) (node (lf 3288653861) (lf 136349911810076) (lf 1071964475802632260) (lf 3288653861)) (node (lf 12175328513094792527882) (lf 7114244154) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 679987) (lf 1130514567211335702) (lf 679987) (lf 679987))) (node (node (lf 1433739) (lf 119852807651335) (lf 6051225691885624573972) (lf 1433739)) (node (lf 16040468655) (lf 109962706092076) (lf 16040468655) (lf 16040468655)) (node (lf 119311307415701) (lf 9150539933640156676168) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986864191) (lf 1103490771363348516) (lf 7986864191) (lf 7986864191))) (node (node (lf 14563860629) (lf 1035933476472012864) (lf 8191246163922941165590) (lf 14563860629)) (node (lf 9076626847213796245654) (lf 1008916274136809524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029675162) (lf 1117012562409111638) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260711) (lf 1130514569895690302) (lf 3260711) (lf 3260711))) (node (node (lf 4228112407) (lf 774704901304713244) (lf 7010555471708161441828) (lf 4228112407)) (node (lf 13624713411) (lf 119858981978166) (lf 13624713411) (lf 13624713411)) (node (lf 13134604257418382180388) (lf 16845438984) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3539285) (lf 828747002958528520) (lf 3539285) (lf 3539285)))) (node (node (node (lf 319495) (lf 864776894657298443) (lf 8191048000041778364428) (lf 319495)) (node (lf 94569476931722) (lf 981870487788011548) (lf 8191264200311683235902) (lf 94569476931722)) (node (lf 1695943) (lf 900825484362317888) (lf 1695943) (lf 1695943)) (node (lf 1728691) (lf 1130496975293464602) (lf 1728691) (lf 1728691))) (node (node (lf 9731940489) (lf 954863185621057590) (lf 999880487445200916) (lf 9731940489)) (node (lf 106114751766673) (lf 8265096202707324796972) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038939215151174) (lf 119860995244116) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293443) (lf 1103490771497566246) (lf 3293443) (lf 3293443))) (node (node (lf 50031738724379) (lf 1138774) (lf 6272640667264605274138) (lf 50031738724379)) (node (lf 12953559213) (lf 1035944469373550644) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 1035947768177016922) (lf 15101304989) (lf 15101304989)) (node (lf 3178801) (lf 1130525565549002822) (lf 3178801) (lf 3178801))) (node (node (lf 87046201075363972919820304) (lf 981870486713958428) (lf 7305703377987562766374) (lf 87046201075363972919820304)) (node (lf 125908377182403) (lf 1035927976699150390) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846534) (lf 1130507969470382092) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3408225) (lf 6493992579054663139336) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548875) (lf 3244399) (lf 7305703361494888349704) (lf 548875)) (node (lf 3557072931) (lf 85767678803996) (lf 855785095679164458) (lf 3557072931)) (node (lf 98531217821735768159698950) (lf 981890277923356730) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 1103486372243030036) (lf 1941613) (lf 1941613))) (node (node (lf 1663115) (lf 864785690750451723) (lf 7305676342096147333132) (lf 1663115)) (node (lf 95119232770189) (lf 1116987273641361452) (lf 8781623065464292442182) (lf 95119232770189)) (node (lf 5704933443) (lf 1035933474257289280) (lf 5704933443) (lf 5704933443)) (node (lf 16712130791) (lf 138000520839200) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 1105978) (lf 828747003898052630) (lf 14161240211)) (node (lf 1499191) (lf 12214255668) (lf 1499191) (lf 1499191)) (node (lf 136903762026697) (lf 136354475212896) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260687) (lf 1130534359763107882) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 1117009265149542484) (lf 7969885237237047148570) (lf 15944730714125)) (node (lf 105565935550638) (lf 900819985864540214) (lf 105565935550638) (lf 105565935550638)) (node (lf 53332555800609) (lf 1130484879457419272) (lf 53332555800609) (lf 53332555800609)) (node (lf 3277119) (lf 16846274670) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335443) (lf 3539321) (lf 111059801817096) (lf 1335443)) (node (lf 3691307043) (lf 900805693153017884) (lf 108863462883376) (lf 3691307043)) (node (lf 14564270279) (lf 14630469690) (lf 14564270279) (lf 14564270279)) (node (lf 16040911023) (lf 1103473178237517846) (lf 16040911023) (lf 16040911023))) (node (node (lf 253969) (lf 3892740107) (lf 8191246158425383026700) (lf 253969)) (node (lf 3288719399) (lf 1008900880973905964) (lf 3288719399) (lf 3288719399)) (node (lf 51133264076869) (lf 13422477384) (lf 51133264076869) (lf 51133264076869)) (node (lf 893021) (lf 2056224) (lf 893021) (lf 893021))) (node (node (lf 1237015) (lf 9329000506) (lf 828755799991205910) (lf 1237015)) (node (lf 135802505339063) (lf 900825483422728244) (lf 135802505339063) (lf 135802505339063)) (node (lf 50033349713947) (lf 8412724220483030745172) (lf 50033349713947) (lf 50033349713947)) (node (lf 3391773) (lf 134703731900490) (lf 3391773) (lf 3391773))) (node (node (lf 990895282651873428) (lf 119856096428122) (lf 12751192096) (lf 990895282651873428)) (node (lf 106115624304816) (lf 8412580088802280210486) (lf 106115624304816) (lf 106115624304816)) (node (lf 15369789603) (lf 1103486371437723656) (lf 15369789603) (lf 15369789603)) (node (lf 3457353) (lf 5682272789415183171592) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074084997) (lf 3539327) (lf 7231799293808627335180) (lf 11074084997)) (node (lf 162730942447652) (lf 8412670146501176623132) (lf 1071965575314260038) (lf 162730942447652)) (node (lf 113263322349706) (lf 1035947767908483130) (lf 113263322349706) (lf 113263322349706)) (node (lf 2007267) (lf 1130525562327777302) (lf 2007267) (lf 2007267))) (node (node (lf 1695879) (lf 125351036878859) (lf 7010456383720266088468) (lf 1695879)) (node (lf 12819226791) (lf 8486403088396713525292) (lf 12819226791) (lf 12819226791)) (node (lf 9002984002601856041108) (lf 109958277021768) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 210014640652350) (lf 1103500666968145956) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12416360585) (lf 13422878792) (lf 8781623039076013375510) (lf 12416360585)) (node (lf 136902151184567) (lf 14227767348) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810525) (lf 1117015860944044118) (lf 1810525) (lf 1810525)) (node (lf 3522857) (lf 16443228222) (lf 3522857) (lf 3522857))) (node (node (lf 12819095707) (lf 8264916049926136627228) (lf 882806693040783396) (lf 12819095707)) (node (lf 14161600707) (lf 12214681654) (lf 14161600707) (lf 14161600707)) (node (lf 1099004218327990436) (lf 1130485979237498892) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490135) (lf 84671522357256) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1368199) (lf 954848888546885639) (lf 765688905285763084) (lf 1368199)) (node (lf 26941055131661) (lf 1008892085552283676) (lf 8781623061066245931070) (lf 26941055131661)) (node (lf 14966972619) (lf 9150485886046581620800) (lf 14966972619) (lf 14966972619)) (node (lf 958549) (lf 1103486372645683226) (lf 958549) (lf 958549))) (node (node (lf 1187977) (lf 100061329932299) (lf 96766955749396) (lf 1187977)) (node (lf 864788446912544912) (lf 9150539918246993887276) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287348821) (lf 14227947604) (lf 53332287348821) (lf 53332287348821)) (node (lf 3514795) (lf 1130525563401519142) (lf 3514795) (lf 3514795))) (node (node (lf 85232590831888008332066826) (lf 15033524320) (lf 7010528444612839030810) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 125351037157428) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 1117018059967381604) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424565) (lf 1130534361642156102) (lf 3424565) (lf 3424565))) (node (node (lf 2617548835) (lf 1116978477548339228) (lf 999900283486847014) (lf 2617548835)) (node (lf 125908377182341) (lf 8412697182392592056374) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720617126) (lf 1103500665357533196) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539297) (lf 7969732104954111623176) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 909828288926007304) (lf 77978150488493595035746308)) (node (lf 6778429477) (lf 1116978477548388380) (lf 12349423658) (lf 6778429477)) (node (lf 1035937878814244998) (lf 105560230330426) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941733) (lf 1130514567077117972) (lf 1941733) (lf 1941733))) (node (node (lf 9887580933094851559428) (lf 954857684640038923) (lf 8781415867995595816972) (lf 9887580933094851559428)) (node (lf 130304007577765) (lf 100067101294636) (lf 118760812511306) (lf 130304007577765)) (node (lf 5839151123) (lf 981890278997311552) (lf 5839151123) (lf 5839151123)) (node (lf 2039929) (lf 138001460477984) (lf 2039929) (lf 2039929))) (node (node (lf 46732801122323) (lf 116553870163979) (lf 8191048005539336503318) (lf 46732801122323)) (node (lf 34638307581975) (lf 1026920777309929524) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272265) (lf 136354877866086) (lf 15101272265) (lf 15101272265)) (node (lf 3227925) (lf 1130514568956166192) (lf 3227925) (lf 3227925))) (node (node (lf 10478164982626875818004) (lf 126452897726550) (lf 792723697592205344) (lf 10478164982626875818004)) (node (lf 105015575691422) (lf 981884780365168694) (lf 105015575691422) (lf 105015575691422)) (node (lf 1585320401323098144) (lf 1130488177992351752) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3440961) (lf 6272523563778688778248) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 3391869) (lf 8781650052977196253192) (lf 1089541)) (node (lf 6912663591) (lf 9150485866255372320796) (lf 909831590682116158) (lf 6912663591)) (node (lf 13490495625) (lf 868410) (lf 13490495625) (lf 13490495625)) (node (lf 15973843120) (lf 134702523662358) (lf 15973843120) (lf 15973843120))) (node (node (lf 647215) (lf 109955995041803) (lf 8191264172823892541452) (lf 647215)) (node (lf 4228243499) (lf 1116987273641410604) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400632900) (lf 126457259802696) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056381) (lf 1103475378200330276) (lf 2056381) (lf 2056381))) (node (node (lf 10256777044239291965446) (lf 12885426187) (lf 96767089967126) (lf 10256777044239291965446)) (node (lf 105015642841255) (lf 981890277923356724) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765561280206010400794) (lf 1026937270387376212) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3178785) (lf 138003608961118) (lf 3178785) (lf 3178785))) (node (node (lf 1302559) (lf 123152416636939) (lf 999917870841004064) (lf 1302559)) (node (lf 4765294659) (lf 109963377180726) (lf 4765294659) (lf 4765294659)) (node (lf 59930162520133) (lf 1103490769484300296) (lf 59930162520133) (lf 59930162520133)) (node (lf 3260747) (lf 6493929528659879837704) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221601413) (lf 136348502523915) (lf 6125012663782550487052) (lf 13221601413)) (node (lf 58827026571307) (lf 981870486714236956) (lf 14497022040) (lf 58827026571307)) (node (lf 1695823) (lf 123152416636986) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 1130534358420930582) (lf 2023651) (lf 2023651))) (node (node (lf 7600842271574581133446) (lf 136348502523956) (lf 738671705165398036) (lf 7600842271574581133446)) (node (lf 4362477615) (lf 119858310889516) (lf 4362477615) (lf 4362477615)) (node (lf 48934106587159) (lf 8486511190180933402696) (lf 48934106587159) (lf 48934106587159)) (node (lf 3162371) (lf 16845668388) (lf 3162371) (lf 3162371))) (node (node (lf 101165137297544) (lf 1026930675263766600) (lf 765696601867157530) (lf 101165137297544)) (node (lf 34638576115755) (lf 15301640244) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321749) (lf 136347495776342) (lf 6510321749) (lf 6510321749)) (node (lf 3260715) (lf 1130514570298343492) (lf 3260715) (lf 3260715))) (node (node (lf 14966841503) (lf 9150359765465805717532) (lf 104464611000356) (lf 14966841503)) (node (lf 8338874188302428700867) (lf 8265096208204882935862) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808365639) (lf 1103472078054785036) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359067) (lf 792708304429383688) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740205138888510980100) (lf 981870486713761799) (lf 891789696731185164) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 1035913683316555804) (lf 8191246189211708604484) (lf 26941055082509)) (node (lf 16040845519) (lf 123158187999296) (lf 16040845519) (lf 16040845519)) (node (lf 2007253) (lf 1130514567479771162) (lf 2007253) (lf 2007253))) (node (node (lf 1812111379) (lf 1008906381149601846) (lf 7453340371076686266388) (lf 1812111379)) (node (lf 3557187619) (lf 8486484153190006341676) (lf 3557187619) (lf 3557187619)) (node (lf 66526963769431) (lf 15301640278) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211529) (lf 1130500274902138922) (lf 3211529) (lf 3211529))) (node (node (lf 120407194837147) (lf 868363) (lf 96767358402586) (lf 120407194837147)) (node (lf 4362592311) (lf 1008926169741606964) (lf 4362592311) (lf 4362592311)) (node (lf 123710025195727) (lf 16845283360) (lf 123710025195727) (lf 123710025195727)) (node (lf 3359031) (lf 16443326538) (lf 3359031) (lf 3359031))) (node (node (lf 6644097059) (lf 100066027552796) (lf 107763280150566) (lf 6644097059)) (node (lf 8412670170696942895236) (lf 8486511180285328752694) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030211084331) (lf 1130534357749841932) (lf 61030211084331) (lf 61030211084331)) (node (lf 3457381) (lf 7231871349203642138632) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1335429) (lf 3506547) (lf 8191210127429340741640) (lf 1335429)) (node (lf 125905692565667) (lf 864776896133988380) (lf 107763548586026) (lf 125905692565667)) (node (lf 48933166964805) (lf 109956934729786) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449960551) (lf 16845537300) (lf 7449960551) (lf 7449960551))) (node (node (lf 95118293049477) (lf 1008900880973791243) (lf 12349177868) (lf 95118293049477)) (node (lf 6936768500368374268044) (lf 8486322023603420708908) (lf 130856380121176) (lf 6936768500368374268044)) (node (lf 14295916691) (lf 1008911876761583680) (lf 14295916691) (lf 14295916691)) (node (lf 206716307144792) (lf 138001997414432) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10537312403) (lf 119852807700491) (lf 10066591766) (lf 10537312403)) (node (lf 11437512784544503578646) (lf 109955995090996) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 1026937269984608340) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 16845766704) (lf 3227927) (lf 3227927))) (node (node (lf 86322065875085) (lf 9329000534) (lf 792724797103849504) (lf 86322065875085)) (node (lf 175926223028256) (lf 100062672142390) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709958095064) (lf 1130493675550572552) (lf 123709958095064) (lf 123709958095064)) (node (lf 3547567) (lf 76974940848136) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3506557) (lf 6272559594774731063308) (lf 4630585349)) (node (lf 819750800901554310) (lf 123155772080156) (lf 1071961177267748926) (lf 819750800901554310)) (node (lf 1663051) (lf 116555346772026) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 1103489670912180246) (lf 974931) (lf 974931))) (node (node (lf 1302673) (lf 116557292929076) (lf 8781650055176219508748) (lf 1302673)) (node (lf 7449600047) (lf 8412580083304722071596) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530437) (lf 8265096218100487585864) (lf 119311307530437) (lf 119311307530437)) (node (lf 1941725) (lf 138001058660388) (lf 1941725) (lf 1941725))) (node (node (lf 12282224791) (lf 105558888153099) (lf 7969849206241004863510) (lf 12282224791)) (node (lf 135802505322647) (lf 1116998268757737524) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066907) (lf 1008926169741606998) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293473) (lf 138004682702958) (lf 3293473) (lf 3293473))) (node (node (lf 6375612447) (lf 1117018059967332363) (lf 7969741127546529169444) (lf 6375612447)) (node (lf 5570617411) (lf 900819988146356278) (lf 5570617411) (lf 5570617411)) (node (lf 13134604257418382426180) (lf 1103500665089097736) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3391829) (lf 693629111553441800) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7231862348606289805445) (lf 85771235524636) (lf 7231817308207136849932) (lf 7231862348606289805445)) (node (lf 90068884532267570048622602) (lf 1116978477548617756) (lf 7969885257028256448574) (lf 90068884532267570048622602)) (node (lf 6375989319) (lf 1117019159478976570) (lf 6375989319) (lf 6375989319)) (node (lf 2056403) (lf 1130493676758532122) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 864791188308672523) (lf 855765297221861396) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 11543593004) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641470535) (lf 1035937872572366920) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227907) (lf 1130500274633703462) (lf 3227907) (lf 3227907))) (node (node (lf 118759605043336) (lf 1117002668079775816) (lf 891797393312579610) (lf 118759605043336)) (node (lf 1414164371814629418) (lf 116554004594740) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101305051) (lf 9150593986731289870426) (lf 15101305051) (lf 15101305051)) (node (lf 3440941) (lf 1130534361507938372) (lf 3440941) (lf 3440941))) (node (node (lf 53330676293649) (lf 900805692213329948) (lf 118758262374436) (lf 53330676293649)) (node (lf 55531042021381) (lf 9150539923744552026166) (lf 55531042021381) (lf 55531042021381)) (node (lf 13208400242012121219110) (lf 1130496974353940492) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539291) (lf 999873890375434248) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1138699) (lf 85769020735499) (lf 6272640659568023879692) (lf 1138699)) (node (lf 11068262641749675245580) (lf 94561892728876) (lf 118760409858116) (lf 11068262641749675245580)) (node (lf 1843401) (lf 136352327729216) (lf 1843401) (lf 1843401)) (node (lf 8121147479) (lf 16845586458) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 1035927978913873974) (lf 107762072190996) (lf 10134659219)) (node (lf 3959840787) (lf 8486511174787770613804) (lf 3959840787) (lf 3959840787)) (node (lf 66526426865737) (lf 123159932829786) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178765) (lf 1130511270018580522) (lf 3178765) (lf 3178765))) (node (node (lf 8043492070650799079562) (lf 16643981323) (lf 909828290133966874) (lf 8043492070650799079562)) (node (lf 34638576148511) (lf 1117012562409111604) (lf 34638576148511) (lf 34638576148511)) (node (lf 123160269373598) (lf 138000521404464) (lf 123160269373598) (lf 123160269373598)) (node (lf 3522871) (lf 16443441240) (lf 3522871) (lf 3522871))) (node (node (lf 15235063971) (lf 8412535038512355262492) (lf 111061815083046) (lf 15235063971)) (node (lf 47834058006599) (lf 1026920777712959542) (lf 47834058006599) (lf 47834058006599)) (node (lf 61030076801067) (lf 1103472078591655956) (lf 61030076801067) (lf 61030076801067)) (node (lf 3424615) (lf 8191102041038283653128) (lf 3424615) (lf 3424615)))))))
set_option maxRecDepth 524288 in
private def p38120 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x62c9e5c0b9012e4f2638488310dfd4f1e35b86b5278b050c0d753c38d6e1ad4025804d03654ee623293b8a78311742308f60a77f1c3405c47ab90421e9a3a4c7490fc61eaa9dec06700d23ba29ddc1ed04d14ee604493b78d5611429dacf1527670ef4272840ea7631aac2c253ab805e09a29d1c2cb04d14e7e355845d08c24e6678b92e91e294d4630083bd0a5a112a788c08b26a11b769748f66882310449be93571f1e1b747888efaa67b1c7c0994f119f1e104436e82cf0d6e021478883b3071e0e4c187833d036e075c0e793a29e233e3c20886dd1e212736047846501ad1b769be9357059e01bc35b86b50d560cac1cb823f018a034c0db81d7039e00cc0f681fb0362115499e86dd1d1e39a46f08ebb1dee3c6c78b818b0a5a09c44e646dd80ca4e749cc939f0dba09b41378dd8a73f0acc7518ded1cee3dd4072818b08c61b829ccc6b70d6a06c43558ddf1d72399c7468f031e1209dc0c5852d13994cf60e980c526ae4e647194411859e01bc20881fb273e0b3c7c786b7267a06dc0eb81d3039e0ecc1c7830f27554ebe9d480b88dcb1b9405c53ad90421c7a9d5c08927224e7478893a3856638e47498e6d00ca03ec072813327464ea638f88210e191b96372870ea67b0b3c35b933c8ed302e438882df0dd31ba43b453a7a74e39ec0e48e24a74f07040e28e4ea74b1804723539d81060214733539b83f601541114411859e1adc2088393072e0cac1d953958c3e2a32700c8310e3510469ca86b70d660b3c0449391054201bc7c786b50cba195405f81b703ae074c0e7939d010a0ae4700823f04820cac9cd804b00fa02840d7811f006a10442f34e019d7638b472f8e851da6039423186e10112061c0c480a100a63802370c0650dc14e8e71c8f3700ca118c05c53a1859e01bc9cfc32b047d4e76167806f047e0cac77d472b90221caa36ec2b9010a1aac22e860115f209743a986dd0e1602e40728e5b0a5a3aaa9cdcf11049a36b29ccc02f26c600cc35580d303ae074c22a8e351c5a38947238e4f04da18042968af8a72b1adc35982cf01124e441509394a72f1adc05f933ca72b007c9c9c08901d60292762cec51b3e10847645391840209a29c7c39903c14e361d3832b071d1b96372872102654e2e1cc830f071d4e2604480a2a70f070409953858d6e0e5c1c99383869a0eca9c0c8330e4d4dfe07d852d02dd4df635b86b3054a0aa404682cb26f14dee154937983fa09a29bbc46f0b091e8e41887a28f6f20cc385400982de1c9c39586dd0dca1c2c3db80b9001211129bac73703c51b6607d80650db14dce1c980d70732115c9b8c1e101724d3e9a78736a6df1aac9b6c08b03013886710818b011237da9b5c6b7071e0e5c16283b2a6d3198432a806d00de0d1c9a35367817e0bba370c0fb01721b66384870b0e1a1b6436e86e10e6e1c9c38f81e302de15bc09a536584963bd29b1c1cf265d4d8639088110e8d4d7e38d88310de91c5639c88330e294d764228818a6af02349ab53598a5a4d629adc847100f20e4403535988a23dea9a8c6ab26a14d5e1658264844b089400f822aa6ab022c9a853538b0a3e2a9a8c10703094d3e41887089c43061c0c4818b1c4237dc9a6c05301414d2e355845f08b64d267b792e91ef54d1e06580cd072d4d1605f80c1072d4d0e0379341859e4cfe0fd823ea67b0ecc1c9533b8cf61b3c959d2b30d314ce603883c5082d4cde01093358066088a999c05125914cc636786f390861bcc41ac8350d614cbe355932d8116061295ac4730b090e4633d92b4871f0e44068838e8eff0b4c31880d307251bc6378877ea6570d843c086f310461a6a985d30b0f01080e10182050cd14ca628993278ce60d4c35353258ce6143c35153238cf61b42981d3030f014c86412931f90721db2376c8270dda1e5c1ce531d8d12100c27346ef8fd61bbc3cd839ea6371bcc3c953198d0e1b4298bc39f063e4c563c99313908a1dda988c51b26014c3e09381ae8edf1dbc1cf86ed0f2d4c36421930b908a1daa984c30925bb1ac496e876ea51f13d4201928ea60f0bcc11b831c903b207432447c190521f02982c7dd0fda1e223ebc8450fad4c0e4228822a60319cc35152ff89ce1ef43e4c8450f914bf6414876ea5f70bb417280d6a5f30da436252f78592098a97ac59125e7209c41487e8a5e319d42e586bf09954bbe343837706394bb633784f1091612da975c01d00620fca974c08f08da0f3422a52e786ce1b12972c07108254b8e4088720a5c303240678034a5bf1ac43fa92dd905220ea96dc07108da104a96cc0710d461a3c20d52d788ee035a96ac10509491aa633986a8a5a701ac076807ca5a3166436252cf9b7a14b46e152cd811e0f1c22652cb88ce15fe0388429078a10522bdc57f01a615ea964c06b01de4b1e21b807ca58b01ac233843108291136232844ca587119c2188412a5831ac41ce883710721e5295fc84510694af61668264a57719ac34d85c1257320943f9c8390fe54ade2a88532890311e424080d6a56b1a6c36792b390464ac64228842a55f043c0bf52ad8cc619642f685e705a208fa955c66b0d021a72954c49d093e00d2953c2fb06e20d7a298c5510ade124c29852a5a54a13dc27c8c68a54b319c2808c8ca5474a8c5dc850117c54a8e27b84f9177532466488ca109ea31ba34cc66b0d31) (ReplayFast.packedGroup 6 0x193432f8bb3187e14342664bb38d6e1ad40d78a1502322caa3c0c6ab0f0231423bbc6b70c660eba188cf110fb20284a24944f06de1adc1888101265e0ebc0e88e4f0d9618cc72b43118fb23c446b98b9f0d0e1ad4326865f062213343bb92b718c11dde3558c510a16311c2bd942886233c443ec8df9173e1a1c0509449289e30fc3bb831128b62cac1a98c61176613b427f84b302b2309c21b8e40976735cc725869d02aa20946c9883904924f7a3bbcc3f1e222cac3ec8d73173e1a1c0509449289e0bcc190945b0eee0d4c4228c6110464b1c34e47d9973e1a1c3558c5101425124a27836f17664dac1a98b2b18c219c495b8c3f091a154c963869d104a20e43ec87810a654ade3558c510d6a193432f84cd09da1434623869d18ae124c2ba88251ac64ada9b5c6b707592ece0509449289e0dbc35b8bb318c24d061a983ac976702845cf83130cd62ecc979c7750f3e20bc99552c789e6311a5d9c11306122caa497c2c3267d24ae9798592814302849a0945d1ce21aac497812f272238449b58185003a060449586b70d6a193432f8bb31e96133461f84b31e8206d40ac80e7258d2ece3558f2718a22ecc62b85710af63d325d9cb2b0ce214645d98354a6d71aac9b58c50a7231aac6288101265e4dae0e887811e994d060508b9f165624bc495934126d6073c1cb82c505a60b3c32e865527fa08dc2f48c5c97671aac6288353176631829b5c6ab18a21adc35a864d0cbe37ec0d78a15023230fc266850d287a315a9a0c6b70d6650647368d531cd24d0472f8213048e503c73182a1059e4e429a0d4191aa639a49a08e630496053c6cb4d818d6e1ad406880bf28de0bba6a9c3a7071d2ece9958823108a210c99187818aea311a050cd5301420834a0d8b1881433604a308d530f0202840e7839705962ecc1d386b70d660a8458c8aa10ce20bd410993f281432ecc1d39345120a39a49b582cb05a6399c9fe81f3048e028472f536b8d562fcc1cb81d728d239ea3c0cd531632354c17a83610f021e2c422879f1046213ca0e936b18095076338932aa6d7193432a86a70a322fa4a238bf89b03354c58c8d811aa6193432e86b305ea0d843c088450ed60c1c10682170b9a2ffa995c67b0d35354ea3082fb1aa60834995838f1b024fcc59e532ba6563c9c9b581cf1cd94caea3583a726560e5c3a8c2d327c102867c786b70d6a396c7348e6701ca092c6cb941d009e1d440a7826b04de06bc0508dd0a65751ac0e781d71cf61a1c995546b9aa61a1c73894731e2651d40e88f4d26570d4c995946aa8eb022c355818503021adc35a802f003a0404a378222a8e71adc16a83aea8e3163426d856d0b3e3532a37c295036951b64238d6390721f626a9c2fb28da19c41b087810f1621143cf876b109e0c1c10b93190c9a197435985cd0d56358c2ba8d52a8db51bc98c946d108d51be3558b7d0aea2dcaa36c8390f0650da995c66b05f64caaa35c6ab1ad215d46ab54698aea2fa2a33d3ad0ea9519616a94638c3a18daa30c399071e3d42a2fc829104d1c4638880b8a8bb39c47888e3ca87b15eca1e545b9c7251667888e6ca8af1f3c3f6884c8f7f20e43df54558ce20bd4184545388aa3d1aa25c2691df951261cc944b2891514655a83731585513ea258c16a89b0e9c736544b87020dcc5d9531b873a4c6c3c0544986ee2e7aa23c6850ae61b42a22c2f5060d510e7a3845d1ea550fe045943ea883073c1cb543f84ce099401780d1265d50f62b88e7a9e230734788543981161aaca1c543b81161aac01c803b1bce3844a1cc101033e060aa1bc2fb07020d82a1ac84510864c8aa19ce670c0239daa18d40f1e754b3e9678d96a85f139407d93f6a85b11ac06b542b855a0abc76e53f988be116c9fc54298aea393aa11c24d1d6950660809362a81f0b54a0793fd05a60dbc35b86b5284650840e79419035e053c16a93fd285209346e354299de60b4ca1080cb065608fc0fd8ed6a84b07ec11154198c3a509405f80c528324d346fa8e7f03163aba9a6c0bf018a4d32a0cc0a71b9b5064a148dcd03123742a14c191031637eaa0ccdfd1cb6063c6ea540f86de1adc35a940f0c3a0b4ca0c814f284650840e781af284a18741b786ab048e509c57d8ab7151e059ca0dc6712835509e3358390a84b271c4eb86710721508e1a98351071d50861cb834d0725507e75181bb1c8d50760a493e2a8370bd49f954198496371a9f1d3e31c4a06e47145417836e3a340dc81bb1cce3c447195415826603ec07a8dfaa827019c38787470172189c11c541184ba1d9e05c87b70ea51d4604282af00ce1da416f86230ece09744188750a81f0b549f0540d83ae1612a05c6ab1e064ba4780540983e6176c11c5407826638caa02c2470496367aa01c73b2803208437c53ff8d5636f49748db8a7fb104477953fb8d56117423093f99dd64ba477453f780ca02e49d48138a7eb1aac27285851ddd4fce183930b06c14fc64228780a7df176c7b653ed81a60e5a9f5c6ab27d3023c22853e781ca038c6cd53e5811202929f1c1bb0382396a9f0c6b30c6d4f7e3b68306a7bb3bac2ed8f60a7b720cc38053d98d56398c73b85db25d239d295fc6490d624afc40c46f38de61b429ebc66b0de64c8a9aec64926ba1fc29eac0eb27a7015405047438e864f464198752a79f11cc9d853cd8372)) (q (ReplayFast.packedGroup 6 0x3d44a4480d1049252346c08f11039e198432a822d069605840c081d1036e034c031949128fe2044a4b81d11d5e524c7c454978d560dcc5cb54959d464ba474f54938e7a1c840db80c500c61aac099813701e615bc0c1818703c55226124948d2912524676b94291e19523e74694291d0952360708eaea91336040b0818103a206dc06980d100c651fc40887210e7a3abca41c1b7018a018c355813303c203cca414d81839e360418b8f50a69f02e49a781e89b03073c7888d8104964e3a6c0cf111b02373c01c81d11c9e52140e78e3d057638a407081b700c60344a4380b90e1220c439b86ff017e031435594890306061c0f0809529170e6413582eea9133c4471481011bf2064404b4d819e2207447279485039e38f415d8e2901c206dc03180d1290e02e438488310e6e50e41248e2d1b020e0aa43c085010238cca388dcea90b1aac22d845f1c8e4ba47225483830e060a9c7cf13062e38d26c0c1871e2206dc7168e29271e3602a40c1b7017e034435b86b3054e3a149c782eea8ff0ad40f980850e1e1d1c05c82390baa1884318934b1f1551f61629440a8f703ec0e0808506b60c5c0b68827275a1ca2a3cd449182d1ede00b80b90f6e1b6a9bcc7e30eb13aee75d8ef7011a4de2a3bc32d1aa550a60fe9428a8eb115478b547383fa0a923d6c7910f5951c6044828b04c94f269e480b8a8df07f4111546b8e1602e2a0ac6ab282a04cc04580f3030551a677b835b1e25519e04681e4a8c3061c0c583831bc950a6046828904cd50961688636a7bf061c0f053a183f64e82995c059284935de1ad816c9717018c06d809500ee210ea008702904f03ec099476d86b6096a3a8c551092615bc299474d80de24ba34ec1cf058a0e4a1c8c08504b506063308655014239fc78883910696073c0c043918142209c73f8b8b00e64adc1a68391045a35dc6bc43918cd6092c7798d791d5e0cac4128f5110720e6c3b6932a830339fc34e80a100e64adc78886610caa51d40c0834b0ea250820c0d3df0d3a028473f88270d6e022c35581810d6a4cbc08081b5051e03cc03992b7069a2e2c3358d79104a20e43b6932b1056205c3a6826b1e220c3c031822d0656093c07182d7072238a47468e97010a071c1b9813328ce097a1c8cd7910462114421866b0736517477e8391264606ec099808508c64eba7becf7d01714cae60b9445167935e6335932a965718b432e865516551a764138d791cfe3c449ef808b014201cc35b86610caa1acc5c592b70cf650a41a5822d03ca0a9c150943905aa0564276869d1aef35dc41554298d6e1acc0e7942105960b1415053df904e39fc050807328522e2c95b834d27be0cac0e794211d6a0b141258ebaa7bf50fc75c8d791e22198432a834b1d825144a2d8ebb05b24cac60b8b3d104a0d5c41c93dea8b7022c35b86b50d560b0c17780bf01d20604a1ed32f020206d2a14ce7f0142316c1118f110cc2195401781fb26c60d2a9e9c2d90741316e04586b70d6a1aac00e805900aa2efa595c4670bcd209e5c5866b049a39fc05080732656209c414879718b64adc1a68b2b167a4b1e1b9839c99570b041344b8b9cfe02840398cab256e0d445c54cab814239fc03992b706a20d346558c6106e64b1a62dc671014239fc03992b72656209c4148797042e0934106834d0c9a197435993d3073a0dcc2e68c5aa83b197432686b30b994f4e326865d0d66173465252c785ea506c1b0824d26354ade78886610caa055ca0c83449bf7211c3c1c8390f0535d603180e1037607840998bf3a75a1cea58cc1cf059e0e4a550c6ab0af611e42c249038d6a51c2480c07108ce1f661e284128e0f1d643f187068eef03a414a82ee87070224074829527a50c46a2f879683cb0804164826881430c4405083810d6e1ad43ec81e5035e37ec6ba80a12892513c1b783ad0c9a197c5018b1902322f74266814d02aa38941c18d9683cb2a840e8932f01e6022c3558181030e028418889030eee0e044809449037a04cc38d88310e6e07945d9c5870af52a8605083110fb21ddc1c08f110d6e5124a27836f075a1ad4326865f1542386c6c28383258e0d4c0aa84cd17652a863558bf30aea4ada3bbc3811e225124a27836f154250740e88e4f0d961ddc72b541d8d6e5124a27836f28ea0eba550cf110d6e5124a27836f075e38b458c821305d22a82a07c29501494fce7888e52a7230b0c11f536b8d364bce3588825107220da6bbc8170e9a093a61fc8170e99240e050831107021f640509449289e0dbc35b83ad1cb635dc6fe8f111c520e0c4818d9a980b00740258bbf836a060a481cdfd0d6a193432f835302aa30142668ea717ba12cc27f8e9b086e2efa1c1c0f50d6e0284a24944f06de0eb418883850706240c48087d900e604cc1a981590e422c6460284ed10220bd433d869d0eae209441c876d0f060c1c1b2820f042609723ecc0a106221aac3ec808b0202060c99781d1187d4b1e6e19449289e0dbc36587771b954ade1c08be89efb20443874c3f8d6e5124a27836f075a049c1a9815307022ece3558bf317ba30145f4857509e63df23ecc0a12892513c0898e6d06a635d418887d91632301417a92f306111f66188838101411e0635b814f07590c460509449289e0dbc3ec83111c4a1e0435b814507591e0618886ab1bf61e0473d857b0d6a) (q (ReplayFast.packedGroup 6 0xad405c845b276e3cc23a3c25704961d1c7348e6d074e1d5a3a3c1b704960384031808301f6209c6ba8721030e062c40887570e1e1d1c124943b074e37941c18ebe9c0b52040708257036e018c9f98e0504963ae47388f1301f6209c6ba871b030e062c41887d91bce1bd403b8383007a3b0275cc1b727e63814a4080d1018a018c35b82bb0492527413294ab01f6209c6ba871f030e062c41087570f1a0ebc1c3835b1bbe0e0c75c54ab84ae39faa4ece0527e61adc3ab948985d20eba702d3f3025e095c0ec9481036e03440318e631dca03ec41394891aea1c7c6ee818703122084702878d269a527476e82b7294f0d6c1c353f3a9024fcc779549da8e20a3ca118edea913095c7318083290203840db80d1018a062c0f0940f0e7a0d6c4088edd0e0a099413580390129503e07d8083292205b29f9c25701c206dc06980d10196018c35b86b5062e39c4a25808301f652240c381af03624fcc0f08053075e1cec39e94711042204477e86df0df21c7c38782b5026a02e4a078077002e10741ff83b508263d0aa07c0bf018a00f4a078ec0a9130c5ca4e548187325204187838f29120c5c9f9949d8fb2095c09781d90d56529c2bd85872939529e05f80c5006e00e40518de6a93b095c73880e1036e018c03b86f910421ceca4e81e2a897034406281ed03e6512a3ecc12f04ae0764355841d0fb23d042128f4b0b3615ea3ecc2571ce203ec09781d901c206dc06980bf00c61f6409a871b10621cdca4e81e30b0e121aa4ec0bf018a526e0c4818b1c22520c6f347d981a6032c355857b0b363d2c26e87d91e854fce12b830f071e0c5c73880fb025e076407081b701a6032c03186ab030e526c0f1873b10421be438f93f3026a10742bd859b1e9613742128f430fb23d02a4dc257061e0e3c09781d90d562eca9f9c6b70d6a095c0d88187061e0e3c18b8e71025e07642b680e100c601dc01e824b27e64e3aa48c6ab0e4e20cc39c948d9766078aa44c39929020c3c1c783771dc9520e02980a2a9030e643ab8ef2a8ff00e4a3f475784ae39fc0db824b01c2018c04188270e42204438787470eae0924a1d47578eae0924a48547f83160252a3dcf0f28523b6a3abc063036e209c39088110eae1d1c387808301c2034c05f80d103e60ad405c82390baa0bbc318826b04ba096ca3f862106b6075c7a9543b836e034c0688ebb03e60ad405c8239273e17543188f20a7e70344a3887771da63ae40eb947b1d81360606980c5276d095e6c080d301a203143559467294e4cf4a4e8256a67b0214040808718b7377c380d3b91e05095ea33948927e6073c0db806304ae3bf474680e118b602e438687011042000c99e4c5ba8ce0afc1588f0f0c663bda380d3f328ce3a3407081cf1dfa529ca4481b7017e034406280630d561c24386883110421bfc39b871f0266520c07983990736060c77b818705de5204135809484af1c04a4493f3039e06dc0318257000650ec09982b7275d095e38094a729124fcc0e781b701a6034406580c500c61aac12b8183005e00c4079845502661c84408870f0f5202e415b82b904823d1c7a985d50bca4ecc7a1470180e603849f380db18b63a3a12bc07304ae526c0e782572952061ca53948927e606dc03180b90e121c34a40883110421c0439b871f04de04dca468e8ea9530adc1568f1284af061ca5381cf036e018c12b8c5b290202e415b82b90c663d4aa40d48927e606dc03187090e1a20c441087370e3e04cc09b80f5290252362b981e2a9033754a1c8dfc98b705840c080e11baa4ee4a468ea284af061ca338161030206dc031809101b61c04135825704e202e438488310e6e52040fd8c5b04451c0606d94a729124fcc0e781b701a6032c031809517161c0c380841d104220cc38f870b026e02e427282b705723d0c7a985e50831529ea33948927e607440e781b7017e034406280630d563d347558f0901c2021415b94a701721c24386883110421bfc39b871f290604cc1cc839b01e6000c07a8f1b0306386c1778187287209ac04a8df0a94f519c0e88f09010a034c06286ab294a3dd497484551ece00c41e3846103063d6c7c58187007e10849dc8df10c662e2c1378f1aa94b034c068845908ba3d9c7c594a38bca18c2a44d48903a23e22a50c6011ee95226a448d819b023bcaa4fc03900763774a1c8e04a7f31aac9fc548981a6034406286ab2912527622d846308be4d2c31885e508a23d82a44c1cf1ea2519ca448f0ca9270afc7875489a9121e9c410870d02c206040db806300e6021415b80b901c24f9c7479493291b1804a464ec581a6031403180730d563b3497484551d920ed41e384e51d8a1022a44d48929270c3c06980d101960314355823f006611547bc5489a8ce05840c094890c023c3299fc0d101964cfaa44c30f27e603440658063048a17549d98f8f0bca3db276bc24d1dad521e210840aa90b17541204d8183a2073c78881b701a603440318d81291238a471e8e4f01c20aeca429493290e02e438688210e8a092471694291c6607cc11c85d50c621b2c72b54939e2252241258e34a91301cca449493293703849f38e8ea92752246c08f11039e198432a822d069605840c081d1036e034c0688063049609247898f1b1d1e3aeca3f88110e421cf4a49949729055266231934aa91b18cc7595489839e) (ReplayFast.packedGroup 6 0x18c0b5948501723bfca69c1d729a33bf415c8f529dff1124a3381b701a6031403186ab1f1e0ae47198f0909ca14b4a5f8f030e42115440883b5078e1ea420484211dfd52166c081b70d561c2441887371c825234a1d4e418e1a208438f870910621cdc9a883190892095c0db806303b24e347498e41271707849c588269c834d44a5c844901a6034406580c50d56393c2968e4708aa52141e38e40a6a33604a5c94b704ae1124a33939d036e018c09781d327363bf47a982b901721c2c41987b329a24d447a354d184ae1124a33939d297206dc0318d81296e3d4c77e82b90172034c06880cb018a1aac22a9485078e3d020b1c16702c63b4c0eb94b71da63e3c0e9844928ce1aaca2994cf857238cc78484e50c4a3512a29ced303a60c64224938d2972095ca33939d036e018c05c870d10421c7c71c94bf09ca3cda769c1871b0252e4a5b831904ae1124a33939d036e018c77e8f531d2e0ae40c4818b017238446f3870b07064d344198ec104d61b6c3a994529d8b095c2249467273a096c12f81f11db63b4c3008ec4a99b52e4a5b844904ae034c06880cb018a1aaca638455290a0f1c73954c99d1a06247034e2d9c66373c716934d276f07c49db54bf80c604d2a41c0d3017e03143558451014637b42968df09b03095c2249467273a52e40db8063296e524c05c870d10421c7c38488310e6e3604a6394c91e1e3a34a5f9483297a532e3658f08a9071124a3380bf018a061c0c494831c0d5326a5b8d81298e095c2249467273a52e40db8063292602e438588330ea60d6ca65825b04d65322a65d4b708920ff406880cb03da197432a85e704815326a5b8d81298e0d6c12b844928ce4e74a5c81b700c6524c05c870f10221e3c1fe8319017e0344065865d0caa179c12282ef061e0e641c3548b80c602e438788110f1e1c3441087a70e1620cc3a98421076e102c2ea8241048a07b4187825b29160e1aa63c44928ce095ca62c18128663a02a61c601089553061ac92bea97b095c22494671cce06dc03194bca97f1124a338e8d04ae399c0db80631bbe062c3658f09297b07547198827281e0dc40f05493856e524aa42c70d10421e9c1da803300c61084a42840aa9770c3c11f54b9a96e11847c754b78c660c62a5ad38d1d2552cea1d8eaaa95b4e3479b54aba71a38e2221c601088d005615b835b002600540b9844304c10c6618c8f1e9daf4fac7b043199dae3aba189c31906264afaa43d2e91ee9514e22494671dfa095c9ce80d3018a018c355803d03e2005c12e83b50c02514a76bc6b31dae18da9e0d3c11ede11647bd539b9e9a075471e4f5b8e1202e276bcf5b28fe09bc13584491dae4e6c6fa547f88924d66a338f0c9eb71124a338f0d0d66112435b946726b20a949dc80d301a218c42f28257273a06dc03182ad1eb6075c7a8947f073639d473b84590ed151fe15686b308921adca339359054a4ee412b939d036e018c35583af1ea20e6c1ad8769181e305c2208f78a6b31124a3382570d6e50c41d78f511cfe3c349a5c39b06b62a9299fd4a905623bf27adc44904ae3b5c79d933f06620cac0ec444988923bca75dc0e30c663a3a224c449049618cc78f46d98d56116c22f8f4725d23d0a224c6d903a611246eccdd9057a0afc7724dd99dea0aec7a94449a95a1b640e994ab01a203142248ef51d663d4c7c58dd91e1e09a40fe82491db5376612b8e81010606dc031934b01721c2c41987530e4e034c05f80c50d560d6c0f9825b04d638849ac8170889352b436c81d32956095c35584491dde3d3473d8dd91e120d6c75d845d08c21b7636e8f749d77376478481f304ae39ec04181b701a6031403186ab01721c2c386883310421d4c3d382610c023dd497484551ece0ed41e385db290e3d6a6ecc0d1018a09a40fe82491da5112636c81d31bb21124a3f80d10496092475d548f8a5a3c5a224cdd904ae11249ecce63049639a26ecc463295a095c0db80d3018a018c3558dd90302398ca47939d1cce50cc05c860125d2115438693d91cea0ed41e388211ce61e9ca43548f84ae397ea1482491cbd37662248dd91d120924a474dd9a95a112436c81d31bb251fe3658ee49bb3118c0db8063010602e438488310dfe034406294b104ca51c4a14826b049251fc6ec54b18d963bf2224c463295a06dc031808301721c2c41987b30db2074c06980c50d56114404184630d963d1c2968601089152be3008c50a95b1b640e994ab04ae034435580e101c6036c72d8e971d563acc7478dd528e24ee47468ea306b618042968c508db31b6472954ab8db20754729549d81a203140f681f304d238caa4ac6ab08ba1184a4a549784d60992a40c6011df951d61749356a877075c74b46d98db23aba9f9c839103619229dbc26b04b53ae6410871f104d38161bb94968eaf1aac5d58381181d1d1e2ba8c0c8db33814a408ef303ae038412b81b701a6031403186ab0e8e1b643ab873b0e7a208440886df0e1e3ae41258233045e39a478d808301f602e400b845b076a51d275cc0e1036e034c0318001049608cc78d80b908b64fac78b4de584963c7a3abc1b701c207840f48747061e0e3c35b86d90766075c12b824b1cd23c6c0c4858d1c16054c78c46d98e8e0c3c0eb8d531e6e1b641248ebe8db3095c736808301c206dc06980c500c650a4a308efb0db2)))) (q (q (ReplayFast.packedGroup 6 0x943ec4ed79bda0a94766c26f26951f6635b86b3011a099413480d703fa1f6275dc02701ad361e13694309aef4fa47a347d981d60aa2380c08d059a09a401986ab08e2115212bc46b0cba195404681e5059a058e2f68630816f095c05b80e301b6058c7348dd1277218cca6345ffa94618cc78a44499f16139472b416b8d563d3471e8f531bce13949dc816b1a890e0e7848ddf0a5a1c0218cc6331bc23c6c9dc948e82c702dc07180e108923a3ca5a80b701c2036c6ea93b91d461124a338e8d02c63acc3008e9706b630da0b1c0b701c23aea05bc44904ae034c06886ab02c602dc73a92e92946531a05bc0b702c6095c2249467273a06dc06980d100c61aac76681d703aa35dca5b831907064ba42ff87d90e4e20cc38580b91c36510c1ad8c51281e188c75947d982de05c407d835b1c7917fe06880d30892058c0eb8d7704ae519c9ce81b700c6361c2ff80b8863352dc76681d7016e034c355947f06321f6497494431bd70d6c61747d9a7d64f0218cc18728fe52dc06880d30892058c76681d71aee075405b831904ae519c9ce81b7017e018c35580b90e121c2c41888330dea1c9c3a987b31c4237ac9748ed701f605cc1ad8e971e8e1f64a61800700ed3b5e71e8e47002a530a6f5cf4306b637aa766c44928ce3b34a5b80d101a6058c6bb8f8f05720c649c68efa9d9b52dc224831902c64d4405b825728ce4e740db806301723b349c68f8f1dfe3b5c35592e904ae1124a33939d036e018c05c870b10661ecc38488310dea02dc9a494c31e614d2606980cb00c60ed40038413083a01da77fc1631e593b5e22494671df53b3638588330f661d4c393939d036e1aac766817102de004c762835b1e863d4c97494c31e8d3b360db80bf018a061c7628e211d9a526c74b4ecd8d560d6c6f58c5125d23b2636594a09c433acc7a98e2106b609ac0b9801104b53b1677e8e2d9e1238563658f0e9b031c4c05c46f99c9e14b472341659f1614b476940b782c611240db80d301a21aac6c081d703aa02dc6bb86f91c2a0e0c97494a328860d6c70d940f02c9386e72b845d1c8d0e0e0ea81d702c6095c2249467273a06dc74f949107053856a338f012946361a6bbcd77056e0ae47a194a31ea535dea338efd1e02528ca4946f9816e36040ea81d702c6095c2249467273a06dc06980d100c61aac05c870b10661c9c3a9838325d2528c2ff86f902da004407d8261274a395a37ccd81016e17fc38488310e6e075c0db86ab06b6523474b45ff8e1a208438f870910621cdc0eb844928ce3bf4a5e8e8c870739147808f4301f635da05bc5ff296e02dc0b2d4951d6502de224946702c6361c05b816502ce061c18c8257273a034c06580630312062c70a845d27d6385c6f68f6107064d34766826b007a07c412d875510421b7c37c801700ee0ed420e84129c2b059c7698441186d37e641086de9b0f502c22e8f0e8bff36040eb844928ce52dc2ff8d83a92653422ffcd81296e059c0b1831904ae1124a33939d036e018c35580b90e121c2c38688311066208437a87370e4e1d4c3d9871f28fe37ac97485ff1d6650ec7518443802a110a2ffc1650aaa059c0c381d503ae058c18c82570892519c9ce81b700c61aac0c4818b1bf252fc4138493061e15ec2c381e91b0e38542fb85ff0c023d1c6c183129c2b095c2249467273a018c1309449000a1f6403b4d87861e361c7a98ed32892180c2fd83129bf337e46e783831c5937ae0c38e9f0312062c70a8deb07064d349db8ec89b03058c18c82570892519c9ce81b700c636049a88eff03b24d247c782b901721c24386883110421cdc38f8e1b1d8a393c9c58eaa9d8b386c224946702c6360412b8eff26923e3c15c831926a24e740db86ab0a5a3b149748ea30dc2391a762c16304ae1124a33939d036e3a7c3708e449c37095c2249467273a0c640b19351036e018c6c08eff26923e3c15c80b90e1620cc3a986ab030e059c7628e1b1ecd3b160b3818704ae1124a33939d0632058c9a881b700c6360477f93491f1e0ae405c870d10421e9c38588330ea61aac2968ed725d23a8c72381890316385c6f68383269a09ac7624ed78a5a034c76b53498632112412b81d9271a058c06980d129463cb277fc4490632058c9a894671b02095c9ce81b700c61aac0e98e4106b60adc05c93490e1620cc3938753296e05b400882611dfe3d9c7c592e929413bfe0b18efea6a31aac31994991ece5294a435349830e1124a3381631b02074c72082b706b6095c9ce81b700c61aac05c870b10661d4ca5b93491ece3e2c70dceab25d206240c58f751c3637c4300934d04d6097a9a4ce411dff14b43658ed38d564d22720c6ab1e863d34974852d1e8d3606a05852d1e11058e12b844928ce4e740db8063296e52e40b18e811cce533415c80b882d718047a341638d56058c0b58c51296e0ff432e86551f1e187c2f38c4e82d7058c9a88d81036e05ac72081d72876503c71e4e41a6a252e4a5b82570892519c9ce81b700c63e3c72080b905723bfc07d8e329c8339040b5d351297252dc0b28ed303ae3bfca29416382c64d446c094b9296e095c2249467273a06dc031816b290a02e4a6986ab299e3e3aa42d3511b020c6412b844928ce4e740db870b10661c9c0b780fb295638f20b5c16326a23604a5c94b704ae1124a33939d036e) (ReplayFast.packedGroup 6 0x3c7a9ccc6ab27314ff612593fca9af02dc3ec54c784963b72a61cf1b09ca38d2769c7ad081135160c380a290f3531c7c745ffa8560ad476f401584c202dc35582d5002a01bc161887908ae35142ff8f8f01e2035c31189ae9bdb4f3c9dd4d4585860ff475d8633278121e600a82c3016e535c00a82c328ce01bc16a826102c202dc35b86b50d5635147698393072e0e64187833d298617fc7c794e101e23aec06b8089135e06c430088791d46062c6f654e1816e3a3471980f101f6035c6ba80890316377aa61c08300c63cb47af82b901721c34410871f08ce530a769cd45002a0b0ca33806f05aa098405b93490bfe3b4ca75934b29153b4e7c780f11d763b4c06b534b8d564d2aa45d4b11e1d4d26234846b1ebe4d2436594aea693119c7a14f5f88d6119c7b74f2d88ce3c026a2c0150586098405b86ab1e5a0e5c187948b0c663e3c7af8d450b0a4d22a45cf2d002a02dc1618397061e09842358f8f1ebe351423493489ebf3cb400a80b705860e5c19e946704c2020c0318e331d760ae472380b9290e53a43854d4581061aac07d84e51a8a18949fb4f2d802a0b0ca338261010602dc03186331b0602e438588330f66522c0418063002a519c1618f5f0c66360c05c806f04c202dc3558f2d26970d6c490934a9ebf0054a33808300c63d7c2358d8301721c2c41987b308d60054a33846929c13d7e00a82c328ce098404180b700c611ac6c180b90e1620cc3d98f5f29173bf47c78ebb290e3d1a7afc08300c602e438588330f661c9c0618015058601bc13086ab1e5a0d6ca4581730d963d7c00992cd088a3de2796c70b10661ecc00a82c328ce098404180b71d763cb478154d78386535a769ced31e8d53aea338261016e1aac2c294af8d563d9c7848f8b25d20d6ca578f74a9c309840418f8b1e124edca438f74a987209c7225487877a530a75fc6ab1d7d35766ae85731a8952063558c4b0ae6310aa3dc4e502694da617480a49e5b0ef42224ebf9a8a187c20649ab838607147a64015816e00544d58633058a3e3ca4c845d1d764f049e78f749357005416280b707260e9c9b482610d563afc4d580f11d7618cc06b8eeb1f1e02344d786011db926ae00a82611d7e18cc7c782c5016e0e4c1d393690d5626ac79692e901e23cc406b808d135e180477d49ab9d7e005416280b707260e9c9b482610d56197432a83fd29363e3c2f885db13564d2e07880d69d7f3afc234934aa8c302dc1628393074e3a4a75fc46b002a3e3c16280b707260e9c77180b7002a0b141c983a70732020c03182bd01721c2412488311d263afc39b946103c14d2e0e2934a9da71aac0469481135d26a67c78ee50d56197432a83fd0bb617c44d489ab1ace313c06b82c11dfa0b8c12c8af6802b3d4405b86ab002a115c2c28ed2a7771aac22b93e927813b4e355863329323e2c230845d290e538200ad491002938861748264802b18cc00a8eef0d963bd200ac1c30106018c9dd86331bb202e413086ab1c420ff497480151da60d6c7648c509da701c405b94ea802b070c041806301721c2c41987b30ea61c9c130947b002a3b4a710cdd904c202dc355865d0caa17c4a708e210bb626a4627835b29d71b2ca728f089c431c2c41987530e4e070c130808328f603c41ad8e2102e14eee2358dd92776119ca7053bb8cba19541fe85f11de6070c041806301721c34410874501aa032413086ab29d6176c627835b07021b2c78493bb047153ae0e1808300c602e438588330f661d4c393826128f611947bc8015802a1112a74c8330f65539e04682c101ad5396160808d04ca538e17580d6a9c33d9c3658f6ea9bf3b7477f8ddca9bb379c77f8efca9b700c422954d99f121394729538585a602dc9c254cd81724ea409a426184c21aac05b94cd0b09001e05c87090e1a20c441086f50f4e01dc0038408a9af05840dc93e31d2e535619e8396a9a70b1475d54d18d56533e0478454a99b11a413054c785660af476f54bf986e187c61a54bda79e3a7aa5cc317296f18045cf54b580de0b0c06b54ad9d1a3bfc6ea549b8cba1954a4d44438e4e1d4c3d98442a9470b44a5154ab88b23de2a50d4a10b094e2e0e180832715528623984771edd110e0e180830885526e163816288a3023c355846f08a1525605b93b0a92302dca47c6ab291b11a42c2547b9e1e02340f28ef5049251ea12bc3fd08b2095c781548585620aec76f47d9859a1f62a3fc6ab016e514e23b8584a71703ec18b93f684c34edc1305349a692514a130d38b04c2038475554719dde3e2c32e86551ece17c4a07c5db18b93bfe160947084c33bfc9c58f7504c23d34a0794539dde52b4208540fa7164d26a2980b7058a4d241c942619dfe4e2c7c5845d0106018c0e182bf01721c2c41987270ea61ecc130946708863c22130ceff27163e2c22e80830386018c15f80b90e1620cc3a98eef281e3c24300835b03e60982a07d38b1dde3bfc7c5845d0106070c03182bf0172503ca29c24b1e35503e046870910621bfc9c58083058251c41328df104d64e929f5c08f08ca114275dc08f0d563aea9c5d38b276f11949f54ebb88ca03c475d8454a74b00e404c538d81c23a8a9c5c52d1ef14d4623893eaa69b092c7774eff9dfe3e229a5c1b91d554d261d38f369ea73c5c78ac24b1dd53bfe296846b27d63de23ecc08d04d2)) (q (ReplayFast.packedGroup 6 0x11447a9808b1e2205c435580b7030a00bc07982610fb209546fa825708ba07926fad43f04d6021c355808b016e0614079936f030e05c4788806301721c24386883110421bfc38f8df50496527c04a8ddd051e508a6fac0631c6a37d476f47d99ebe52543ec499982c6114400a81811332519c72f8f1102e23c7ca4994911cbe1aac04580b7030a03cc78883fd278200540c08063267e021c05c870d10421c7c702934d0c02112409a534d80c651ec7844e059c0a395a99fc0631e06391c7ba808509ca5332705cf171dee18047904999802a266406c84692699266622881631bb23d4c355808b016e0614079802f1e2205c4130858502c637642288f5301163c440b886ab016e061401780f304c20ff49e08063133202e438688210e3e4cfc0b184511bb23d4c78886ab011602dc0c280f302e20ff49e0824b1c15266632a83fd0cba17c40438f7b1c8e3dd49ee84e51331382e78b938f1c6a530c04393f684c30354134826082c7005405b86ab08d6058c9c2806f05a2528c73a808b26de061406b81011c154e167798de588a237929acc0d71c171adc35a8e0a9ea700549ec452b8a56148495f416388d602dc35b86b50d563aec045936f030a008c080816305a2035c705c0eb0369058e2358ebb269a11440b88163059a382c7a9534d802a02dc355858501b1382e1de8459010e5214355808b016e06140798f1100c602e4385870d1066208436d871f1d92382c99fce3127ea04d2705c6ab011602dc0c2810101e6018c0f980170076092c7054ec9a98e3bda0b1c3fd0cba19540b14ebb802a39fa6f5d4a9267e3bda228c015030202dc35586331bd639c47c7808b030a00c42288601089b11347a344519bd611441608efc9bd718cc05b86ab1bd63aeca3382c3189e4fa472f4ebb9bd6005405b86ab1d763b2404792e908aa39d401881849d933aec3198dd91bd602dc3558ec9189e1614160801501b21f647af825b8d96096a7afc6ab011602dc0c280f31e2200540c08063010e11743008edd1c660c5c099872110221c3c05c80e11d191f6600a80d90d56022c05b818501e63c440318f0f1f164d3404294990e42204438787d901713b2600a80b71cea397c03894e49d7737ac05b86ab0b0a18cc6f58015016e1aac764808f08aa00c49978eba9d9318cc1fe8dd91bd600540c080b727823d7c62782c11c5a02147649358a6cb1b2c7ba53598d56022c05b818501e63c4400a80d91cae112477a83170fb24fda7afc0151d773a043658e7a989f1adc35a86ab189d397e00a94c49bd700540c080b701aa37aca338ebb1cbe3d7a75dc0d5019e18cca338ebb0d56032405b8185005e090432e865507fa179a796ce331aea3a3275dc015030202dc7408ebb286537ae2348dea9cbf3cb43008ebb08ce3d826f5c0d5016e3aec00a80d90c66376406a80c9030202dc3558e5f1e22061401780f304d209840708e2d1bd63aca72fc01503023a047318e5f2865098622b80150302018c130808501721c34410871f269a18047758df51c8d4d360318e571bea3bd2130c45701aa032403182611dba38cc043831701724ea4a034f1f838e395c7238e058c0238ca6fac317026537b678785db1db935de15d8edc989f022c9b781850046040406b80e9036911e63d186f488a3005405b86ab1ce23bf40b9c08b02e5098600a80b70d5639dc7818173a756061206cc1c70396393c7888e7a802b005407080e31d1e036400a80e128c1036600a80e301c23a3c00a80d901c23a5a06cc0b704c2005462782c31d76114406c86ab06b6314449094b508d23b2405b8261002a05cc06c8c4f0d562484a5a84691f16005413086ab00ea308423c9480989f313c7a84d679dca3e3c355865d0caa17c47a185db1acd313e2288261002a0384355835b18a2313c9748d771bd718047514d7782e63e3a627c6ab04c211441ad81730cba19542f88c4f02e61aac1308c510c3e00543ecc0e11d65114600a80e301c23a3c00a80db01c252b20b9c633002a05c60718f1e802b00540b8817308a23e3c20882570db3092c9fd4451a9d205ce0b8801504c21adc355817308a2095c36c835b18a2188c1d78eb30eaf0e6c60746d982e21144355944325d24eea228c17302e2115c22894a326a21b647a184591e8d1b6613086ab1bd511460b88457016e1aac22886d90b0a3d32228c45129c205cc00a8261016e1adc355835b0eae0ebc607839b29791d5e3ab934d29c11d5e0b894e104964fe2228d4e102e605c422b86ab08b235dc0b8845f08b20054130835b0eae1144a55475784aa1adc35586b31eea4ee41528df104de2ab2393ce050ead05ce0b88015016e05cca4c825703ca118422e8ded04b51b761cd875684b71aac36e41e59e1e02340f2936484af4e7c790417382e2005405b817304ae502c22d947f1e11095e22f825708a23c220b9c4570fb105c600a94e102e24ff400a938502e3535c9ea808300c6538400a817128ce4cfc05c870b10661d4c39393591ea20b440378261010602dc355835b124205cc008825b04de11ac06b80eb1be905c60b894d7802a4f820b8d3d529c20054a6b94a902e1535e23594e1002a535ca6353d5838606e474b417184c2020c03186ab01721c2c41987270ea6092c772835b124205cc0b88011030e096c135826f04da37749ea8eb4a9d300549c254e1802a) (q (ReplayFast.packedGroup 6 0xff4330865506961aac62785ff1aee314470286011bdb0c5c77a4d7787fa313c35585851ae917fe23985fe9aeb14b437c83171ddd313e1ad86ab172e2e7c296860129423e2a22ac4510c6639fc32a80150cba17c422a8db11e8e3b947a18f8f00d603b42ed86011ace317429681671e9a29dc9e18aa100f9115632a86330cba17c42288e7f0cc2058c1a5835b08aa3bac7238f7b27ba0c5c5ce445588a218cc73f948f08a926664f88377140d1b2618b8e451cae3814a07452b802a368c6c994b91b9511463198e7f0cc219540b1834b0d563bf47818edd1c663c3c18b8413256a532a221c04b00f9104e7878d7d0d56197432a8f010be237b45ce8bf118020d5e1ac852f0a521b1c130c5fd0bea4afa12dc6c906ae14aa0b8c6ab172e520477783171c9d058e0b886331cfe266420993cf07fa11440b186ab04b63d1c74b8e411f1e180421893c704c2299c0c58de684b74f3c1fe8e7f273a313c12d835b279e1aac22e86011252314429684431d5620cc38580b901ba37c42188260989f0d6c9e783fd0d563acc0b28431278e098450889a9831637da209c6550cba17c422880ed0d6e1ad42098f471dca3d0c7c789a90bb6180462e8167278a29da209c6ab189e3dec3658412989f1aac2c2845586b6115430086cb28e1115622a8f8a933318cc0b884690bff119c2ff48798a5a4d222ffc5ff1e8e1f667ba87198d963dea2ffc5ff1e9a3e2c1ad860128e117fe29684551bca359a22ac6cb1f1d114600a86ab0cba19546d18db11b7a372c1ad860118a24b3c9e785f1281e36e212bc1491e6d05c6319817104ad11369e280a284c3012c076806d00f9095e35585851d8905c6787846929623c220b1c163056e0ad477241639aee3bf205bc52d1e6d005605b816302e209841678393072e0e64187833d002a11349f1825708de313a226c01504c211340b1401582c6098405b82cf072e0cac1c986b707663aec0b18261016e0b3c1cb833d061e0e4c1cc9467189e005412b84771f1d09860b180b70d5611440478261030a00c422a80d508de0e4c1cb8399061e095a228c163016e1aac130808b030a00bc9d182611e22114400a8f8e8303204438c401582e200540c094170c02507a228c163016e1aac1698393072e0e64187945304af1aac04580b7030a03cc9b781871e2205c412b8d7503923aaa12bce29037e393a0f2c477293505c60b1845102e2079412b844da6a2104212bc16308a205c40f280b7059e0e5c19e830f07260e64a33808f0d5611349b7818504ae313c0c380f308e23cb415c8f8e889b02dc228816302e21f640f2417182c602dca69817083cb114404780b70d56079413081850062115406a845708e221e4226445182c600540c080b70d561144a3382cf07260e5c1cc830f067a26649c685ff01164dbc0c28171030e03cc3198f2d1bcb18047c7499982c6114405b82cf072e0caca3389991bca02dc0b1839700e64ada6f2c0151cbe399c15686331cd126660b18451016e0b3c1cb832b07261adc4cc83b304af1aac04580b7030a03cc017936f030e058c1678397067a0c3c1c9839928ce01bc0318c4f1e5a030c22b808526e602e412b8e289333058c22880b70fb30b3c1cb832b002a39b2228c1630cc2195422885ff1e2205c436cc69d28fa0e9c1a345ff81c2005472d445182c602dc35586610caa11441558393072e0e6418786d901163c449b78185068e061c01780f3074e09a42ff8f2c8db3058c05b82ab0726005473182af289a39a2228c163016e1aac130808b030a00bc9d1845103ca00540c087d91f1e1b6470547d988a2115c3558261011602dc0c2802326de058ca0c82d326b1114600a818103ca058c130844d05960b4c7058f8f1d92180478a444d8d56022c05b818501e600bc9b781871e22058c0318393072e09a41cc830f1e5a021405c87090e1a20c441087370e3e07840998e2884c33d4c0f2c163002a02dc3308655058a0e4c1cb83a728b20d1a0b1c015016e1aac0b18e7101160614018844d002a058ca2e8e710d56022c05b818501e6008c017845102e206040438de51dca519c77e8deb0c023e3c168826103ca018c12b80b884c3115c22c94a31e85095e031870d10421c7ca5d813283cb06ec74b416388a2005405b86ab02c6095ca338deb26a2098435592e9011e005405b87d903ca39d23ecc6ab011e02dc3ec81e5002a02dc03186ab1cd238949ce8e8101c6118405c870d10421e9c23294d1076a0f1c7398421081213942c28e7a8fb300540318f111cd24e7474080e308c202e438488310dea1194a6883c71ce600fc210807684c34ddc06c425788a2058c355808f016e3d4c0f2d4db0309058e00a818102c60794a338e5f1e223c7c0b181e528ce397c355808b016e061408080f3006200bc22881711e22524c4cc806304c23d847238e171e0600ec04282570172115ca4c84138b0a3dd212bc06f00c61c24386883110421bd438f807702661074187825684c3058c0f294671cbe1aac04580b7030a04040798031005e11440b88f1129262664031808704c202e422b845b08ba4d4a130c0150302519c03780630e121c3441888210dea1c7c7c786011e02381ca03803b061e01dc20e8257847e035420941e59332114400a80b70d563d4c78881e5038e036495a8e4483cb11444cc81e51e2a4e620f2c1631bb2) (ReplayFast.packedGroup 6 0x5a4510845506b209840f28eee86b31adc1d786610caa14ac755426181ce012c35b83af0cc219545f085ff0386020c0728067290a117405c870d10421e9c35b83af03ca0e6c03584130a5214bc6c2845d00ce197432a85f11ece0ef42ed840f182a329c342835904c12f8633086551f1614b42ff4a218d6e0ebc35a81b108aa288475986cb1d552886355839b17c207946c28df106af062c5108a0706ae289a5f0c6ab1f1637dc296818b14411f6635b83af002a1aac6d481e5291a3c6a12bc08d0d6e1acc9bd826483cb198432a852a82d3058c0b4808d059a09a40fe8025003e197432a81e5017e034c318825717c21f6212bc033004a005432e86551b524b0c2f641e58d661adc04682cd04ca09a40fe82a9004a095c0f287d9802a50146d14257802a36a40f2c0e7285905a67bc87d901a6034431880bf0196058c35b86610cba19541d7816903aa0d2c0f28f0d06b6095c0258be18bda104e218807c84af00546d18da91b36364c1cd83171719079633086550fb205a40ea834b082505a635b8163075e079412b8eef0a5a05a23ecc1630fb23c0c1ad8f170d6e1aac1d78ea30736514c3a3c6ab181e1d1c7ba4a779e063c5c35b86b31dad1f660b186b7075e1f6476e8edf1d1226a61ad839b18111f6623586ab0b0a095a3d2c2a101491d5e0e180830d563bdc6ef8e8d0316037c1cd81e7144e288439e84411ef91b7638780b884af019c35b8163075e52140e1808303ca120436e835b0ea605a42968eab0736039460b844101721c3c408878f294e095c6ba41698d6e0ebc330865502d11d4e33086551e3614ae296816982d214ac39346dd81221adc1d786610caa3bdc74683830bff1b740b4852b82920d2a240c6b70d6a1acc15281b109020d6c29585ff0a5a3aac7668df08bff1aac6078aad073609bc6ea452b8d563a3c6f08f1b031614b450844818d563bdc6ef8e8d1e12062c1cd852d1441079600a86ab1b4e36a46cd92cf06b61d5a0b4c6b70cc219541a183ab0e4d058e73f816301a2031400a865d0caa07940b48db10c66120477e8269006614aa240c1690c66510c7c78dd902c63b94a258f47002a36c40f281b7017e032c300848103b250ec218844300ce00546d880831bce037405c870b10661d4c03e825d009e09c47604481817e07546bb41699ef218cc6ec81e502c60344062865d0caa05a4a148eff04d200cc2958083002a368c6e58d9b1b3e362c033845d008603749e6416982c6198432a8481069618cc0f280bf019605a421884430bfd1b2630094788bff198432a834b02d21adc35a81b10bfe0d6c36486012892285460b87811b991b2677a8eb31bee395c18b818b13e117fe3558f0f1afa3b746ef8e331d1a0c5c0c589fb13e20d5c501452b8bd24b12240c63303ca0ff40b180d1018a075422a8431278e120400f804b04d20592240c0bf019601f20b2c6ab1c5a0d6c0b294af0d9628444d48eb282cb14b40b28eab1be218040c58a1488271adc35a81b109020d6c5c8852b062e3a242098ddc8a5738a42098dce89033a3476e8ddf1c66062c18b89f68827062c50541e58106058c0db80d3277a526c9e08dd903ca3d1c7728f8f1e86512c1de85db082638f407d84810c023bf4a6e94291d82010c00b86db10661c2c3d280b927660374a5944818caa3b94069949b1f1e3d0c2ed80151b6219742f886b70d6a359c62e816714ee3c9c0a781ae88273b94069949b1f1e3d0c2ed86550cba17c435b86b50d5604bc9cd8e970a5a359c3008efd29ba3bfc0c581b114c9079632a816301a6526c32e85f101a2031433081e51dd63dec9ee852b01a6526c7bd81d526c907960b180d32936195432e85f1277a020c06880c50d6e1ad433085ff06963e3c209825528523bfc1328269036209ac0f684810d923ba47188e8929be3ad41de80fb0316010c06e801703ca0252364c3171ca5120677993ef0d562e745f881671401104e32a865d0be2104c2408ef28bff19540b180d329361adc33081d508aa05241a183ad016e1c9a295c34b1c8e0c5c5ce835b06e63c0c7108bb089030c5c364835b1c65104e209817186b652da0b4c0151b4e0d6c29541639cfe058c04682c104d20094224816304aa05c4a6e94291d82010c77280670c66510c7a380831bb20234160826903da3d0c1de81691c7a03ec0e080170db620cc38580b901ba3a5a0b4c01502d236c20b8c163011a0b04134802502e21126078846701ad05a60b1808d058205a4134417182c602341608269004a37d431987d902c602341608269004a18cc6fc80ed0caa17fc330834b003e11246ba807d09020e040b844498caa19742f88ef30d5630045f88be127de11247b74c018a5a14bc2948f8b1b0a4fbc6008b9d0bfa17d4363c3590d8e4afa6fccdf508a917fe0b1808d058209a401285ff1beb03c4627c46901ad17fe3198163011a0b04134816908ab00546e584518d96370a0f2cdf90e0505a601780250cc219540a48343028102669e4809882c7197432a816303ca39fc0e189ab1e8e3b9477e8f8f279e18042f88f431ace176c0b48c5c83cb114473881e501b111464d581e5a79e07920b1c0150d56058c3198e7f08a211546278db11e8e3e3c07686010bfe16146bbc0151b620ff403886ab1c8210c403e804d00964f0c6e68a66989f1aac6278f7b0d964ad47ba4c4f86b6))))) (q (q (q (ReplayFast.packedGroup 6 0x370a12dc0151b4e36a46b886b70d561acca1c81011b160a94997826f28a22af40e88aa50bf6180c12d8dc286af0d5c7a8452989b653321abc0ad1e22198432a834b0d6e03641d780150d6a193432f83571b7a3bac78b8ea31c8e097c0a783170736385c0aa84cd1ee62e9c25992c91ead0d5e05680d91e22198432a834b0d6e0ebc29481550c9a0d5a295cf111c5238d40de80e5073602e438488310e6e07a40f08e4b0b1a061c72781d126dd14a639381610142110404394851e22079404580150d56368c6d493e71b26366c18b81c7073602e4384870d1062208439b871f08a2363c08093df0305114607a813281b3036405684511e8e3c9c00a8db100de519c77e8e9702c2517416181551e9618cc2218f8f1e9a1804481445181b2519c03780ad1e22058435b86610caa1acc22883ad068a516c050892f27220a9c294801f287203a403e843b02b514a606c9467002a36f4240cda70c6618046e544519ef203641618451015a01bc0aa94671e2218cc221852909023e2429589031d5d14ae3658f84890312046f28e148a53395c3658e4e890314ac784445580620fe2228c0d9058601bc05680150c66372c2288443811607446fa44338062007421b83f6845700546d640d9815a03647a380151b62022c35b86b50d5608ac77f82c104d200bc0c181b5029e3c9a115c1611e22198432a834b01423bf40b5c6010c663e3a06cc0ad1e22198432a834b02d6022c35b86b50d56036477f82c1086503660568f110cc219541a586331bb21adc06c83ad0455097e026825e845705840508f1108863cc206cc16b01da1934330865d0caa053c0aa822b0416097c351835507320ba406c425f81161adc35a86ab18090366035816101423c4404586ab0cba197c03e92c9086211fc1eb857b006a03640798e2d08aa3bac723831704bd11567168e050c0237b412f422b82d6053c326865d0d66013c96485cb0455110e7028443070d08ae04586b70d6a1aac113822b005e0a545df4443862e3b743008ef4886709a40178183036a1e040a783fd9c720e1c18b8ee2870f17fc5d243578d460d5212fc1e502661c7c410878d070e096454d94d91ed9079e10b92ba83cb01940338e3082d7058405080151b4636f46cd80670576021c0de86331b9611743008da7287e50a477f826b1b3e362c06e8043013102b60568e7e82d310cc2f3416380660fe2056cf510d6e02b41d7816328ce00540b48dbd1e2e3a8c7818a7707360d6c3a3804b02d505a60b180ad0d6e0ebc0b481e503ce0d6c12f8357011205a41ad825f01de519c35b864d0cba1acc96485cb0f4a07ec1134383827a04421abd467090205ae037816a83cf03bc35b83af28ce37ac0378ef71e1e3a341cd81e70862110c7468d7d0d6e1ad435581b106ae377a0f3d4671dee3a341cd86cb1e12039422e81c3273a1aac780806901721c244188737070602240f3857a870701a43658f090d6e1ad435581b117661d5a18cc0bf018616120f2c163015a1adc1d7816928ce01bc0f28f0d06b605ac12fc04d00964f0c6e68a0a82d703bc355816a83cb0b4423580ef0d6e0ebca33806f0902024404480d703b204fc393852d07060c644d48eaa82d3519c00a8da71b5226a46cd40ad8c6602b40b182c300de1aac32e865502ca03b40b485e70482007c0b5c1e500f905a6076843100fa00849614165802a371a056c16328ce4e7403780150d5626ac0568db11e8e3bf474b8f4d01da116c29686331f1e360c30089ad1aee3d0ca4387b50f66208441987a70e1602e406e8de702d6012c03e814b083a3d2c26c8ebe815b3de44d581630586519c9ce863329261154076816505de09ac29785f50a5202b41fe8f8b1e1218041ad816904be0c3c19887551d72393a1fec5f5058601bc2968727066207641fe934b06b611f4a4045f59e6e1b2c79f452f88b611747c54529a8ce524c4d5939d0a523e2c784860106b624a43b3825e8a53519ca4989ab05864e74037852d0e4e0c3c19881d907fa1b2c9a58e57285e21e21fed46729150596161946700de1adc35a865d0caa0eb429481b102ca0ff42f3834d048914a607682c300de197432a804b00fa0d3421885e704890d6623a94a28627023495e41639cfe058c7a84261859a18c20b8c06b02e1079623f857a82e3013c03e416986b61b220b1c16902c652140e180830d6e198432a83af06b2031406881711dd63c5c7bd8ea300ce0e6c07287191eea07541a58e47289e0c5c5c6835b0c463c0ca4b876882e30d6406880c50d6e058c1d7816903ca07540b8826504ae0a3c1308e891d1e091c742426184d6198432a834b0e4e14a429794850386020c363839b01ca513c22087530bfa17d43c78d7b1c620c4c130478f80ce1da23a9cef5048e3b6a363c6610caa0d2c76f8d7f1e424e3c13085ff86e62e42130c7270a5214bc130944e82e3198432a834b0d6e0ebca4285ff0d8e3a247468eb31c520c5c0b846c78e4e14a429781c301060e6c072944f0882381403280b90e1e20443c786c70c0217f42fa8d7d1dba0c5c9c58b8d0d0a5302363c1c31dea3c3c18b94a68bff382ca34947883cb1adc0b183af002a07943a98da88a5718047c5435982d21aac1ac8719291a3dd2209c73703c10d660b187d9291e0792130c5fd0bea1b1c5c641e78b0e039c0258d4503cd079635b8163075e) (ReplayFast.packedGroup 6 0x1c96408873c8db720cc36d46b190821ac2390c83f0d611c7e41b86b08e3720f4358471990761ac2324c81f0c911bae40c86488abb1f842ae44998f7612620fcc74103f1005e37580168dcf1b9c00b46e38dc6005a36fc6df002d1b6e36d80168daf1b5c00b4713859609a2387c0fb0e1b01949c3470b80de4e42384c67128891be634793248db3023497b46c980e24b0a054c0890151173633a85cc847f01bc11f444f811e113a229c08f08a5090e0378242848301bc120424580de0912134c08d04d1098e046826284cb02341324267811a099a266c6770999151e35585468a931aac2a4454b8d56152a2a2c6ab0a8910560388414828301b40a040a78112029a2e5c6750b95174e33a85d28b9f19d42e745d18cea1742269c67709a5133e33b84ce899719dc26544d18cee134203ec06b00f91a9633986a48d4f19cc35346c781164aba0bfc08b02fd05f6045817c8307022c0c1454d8d56153220bc071082d10660388418814710fc05146a3802a4ffa301c68f260117fe1e692da8bf7013c96945f5802a372a297c0151b8514ae00a8dc08a5300546de4481802a36e2226c0151b69112e00a8da8883700546d343fd802a368a1e1c0151b3d0f0600a8d9a86bb00546c94357802a362a12fc0151b2d096e00a8db083cb0b4ca1641ad850a06ae3b8816b902e1d820b4c367054103660d686c3035502de0e180b717e6078205bc1c300ce0c5c41340ad85620b7a052c0710835028e05086610caa028c78886d881470284051838f28ea028c05280a11aa605a411540a581b239fc05082c501460e5c0eb8d530d6e1ad435581b1015a02dc5338dcd014a05442cf8d5c816f02841cb81d7016d02b600a92cf015905a602580a1058a0e5c062838f268a4da206cc0a30142354c0b440a59d56062c6f840a381420b14330865501460d1c0e9839328ea029432a866101460d1c0f2816b0d6e1ad40d8814301b1079632a8661068e03b4044804b0d6e1ad4226416b814605a60b58efa814b08ac051c30f014a028416283a7072602fc06286b70d6a05940b4804b029e06bc05141698d6e1ad40d8814f01b3373452240ad802a366c73f86b70d6a1aac0d88d8b0316299a052c0a501420b141d3839303ae0314a3b93e303ca021c1b786b70d6a02b4a148eff26ae32ac0d8826b003e03640a794151b9a1c6c38f883110421bfc39481691cb64dfca59416984d6021c12d81691ba1096e04380fb02de520c0b4c0dd0135036600a8d971b364b3c6cf8d8b01f6010c0c580dd012a05bc37f80b990621c92056c0a1058a0e9c1c980ad03ae05ac35b86b50d56399c7468f090a5a05540a7859f1e0e06bca64858d14c102b600a8480814b028416283a70726075c05f947703ca0b54043836f0d5638c47128d73293a393c37c845b05de09ac0568e33014a0ad464b825d18a21d543ac835d073a20843f187950e8a1ee441c82390896206c34183c107861922056c0a128ee0b141d3839303ae389437c8e290d6e1ad43558eff0362373c0c58a3c814b18cc70240a181723cc405680d90172198432a8f11068a1adc1d58f2707fa0284a338dea814302b406c80b90456097c03581610cc21954788834501421adc1d5808b0d6a1aac359872708820ff4a338169265e060c06880bf03a208fc03e81fb054202940da81510a5614bc749416984be01ac788865d0caa00bc080823f0486056c06082d102d201f20c2c08101be09dc0218094817303640568161002a0d5ca338deb030a51746d88f471d2e3c4c03281bb029e021c0728e1101ea05547a580b903a23d343018528817302b40b0945d1d2e036478980e51e8e021c00a8db104be06ec03294671bd601bc04586b70d6a4dbc0da80e700fa4b24218841d0bea3d047a180b9077213747698712830b0d5c03786b701b20ebc0568f11002a1ad40c28dbd1e2e3a8c723814f01ca0e6c0aa8f7304b607447ba859f09b61634646425b9ee63c447238e1701ea00546de806504be3a8ca0f86b70d6a4dbc0c381b503c2039c39d807d10421c7c09a84db15423dd20c2c0d906ae519c6f5806f0d6e0ebc056825b04be053c0aa852b00ca071c0c280d1017e074403e841d0c0614bc6fe8ea71d5603d426d85fe8a5f1ad42cf81c728ce096c2fd80e5073614ba301c45b294914be032808701161aac2978183030e4dc22fdcf191e36136c2c68c8d06e63112297c065010e01bc01780f3047e090418785d502661c84408870f0f5202e40728431276a3c6a0c2c0ad01b21adc1d794671bd6096c29581c700ca097c037808b0d6a1aac9b78185036a03cc073807d083a17d429785fb0bff04d439088110f524b242188e9b1d3e0ee420445fb9d4e136c5508eaa8beb01bc22b80d705a210c49e0452f815a4dbc0c380d90d6e0ebca338deb04b614ac0e38065010e14bc072839b26e114be03780ad04be1adc35a936f036a039c03e808b01b2519c78c852f1c16240c5508f1a8a5f01bc168942c8a57021c06c94671bd61adc1d780ad1e2238a471a839b0a5e14ac22c8e1b06b23912297d46700d2252472283591c09096e0438f11002a36a49f38d931b3601940e3839b04b6363c07a852f03a2370c22d80b90e121c3441888210e6e1c7c0f48133026a0c3c2b787268a5f00547888d9300ca021c355936f030e078439e88110e1e02e422b845b0b0a)) (q (ReplayFast.packedGroup 6 0x43240c890569043023404583651cca2082781cd75054d3c0630c82a49dff1d643c34efd8e361d1c2df4efb81120234045905922ae06448654ef7854e235600d802b044d2226444861311a93b7e044808b1dbb3b7476f4ef38d023bca76ecedd21be063c8394ef58f061de276fcedf22b53b8e3ba8ee29de70c7c34c86f1105d241630989049ddf0bd498448438ae214ca3e2c03900ee210c3e24eeb92de13f44b14ee991d613f447d4ee58112022c2b381b09163046445847af8f5e2122771c82f0d353b7e867819120b93b760c4818b20853b6e0c790789daf0b2410082409d8b0b0c7624ed38ce24c7c38f827d06193b363098259106a4fc41af4ec9840e08243344ec583f60902760d39306d64e2275fc06703de1b5a206c5db08193aee07d8e969d73021c22d879c9d6b1a0c3674eb388ea1062757c2c104c53aaea1a88229d4f4ae434d45c58b4a17124b8c94f07ba25c26b3cd6708111cf6a36853286471cf437e431b86361904191470784de025438383909d470b141c64817808e205a74fc08d0596035a74dc61927c90436086932c9d2f0194a664e938d2619a2747c1cd020e0502746c1bb275e04da744d2fd0f2d3a164d483b29cff4ac43664e7b8a321aa2739c36f075938f62b28e3c9ce3168c2e04e6d891613bc25c4e5f8916397a734c78d1099397e277944709721f044244e5b8a32395e2b3859e9ca715943624e4f8aca132a725c6910d49391e080817c9c8b198c2e54e418936132a71ec59f076626a41d64e398c8a171271ac6170d8938ce3398e3186d60fee30c86c487e30fc401083fa9c5b01741fd4e298cba1b12712c0571c430f1c1f94e1ba602195c2e64e178ec21c8270ac5510b2538462b0849b0999382e3088db09c0f126c2684e0586e60d8a6fec3e909a537e61798377063d37de38d87590c1537c633185cd0b9601741e483f28eb71d143ad4ded89e6378425c4deb8f7e379e2b987e70b2137961f492f08a6b15c429a4de18ec2377641686989bb30b2c1c94dd5904a1a626e8c5af0b5a00d26d4c5591b51373e24d85449b9b0b8ca714d978aa6365a6e5c311073d371e09384cc9b8704640cd4dc18eca0a126dec4f31b5936e641a82f527e20d926dac2f506c936c604380851b3536b697986989b53020c04081dd0331369e3a887db1b47517c34c4d9f88d2121406b4d9b8b4a182a6cbc48d0a6d364e16594409b1f021c22e879c9b1700741114d85878a10ac9724d8380ae4e226bfc059044d35f66bf81c11af935fe6bf91110392462a6bfc1c70386072c88b4d7d838a070c8a04d7b8082019406e8d7708a2380437f4d77832202526bac675044d35ce2b381b49ae300fc210840b1acf11e403b4d5d839a041c0be46c78a7e1b1a43cc09510f2078a6a9c1c7062e04ca3f6c2b503e61fb26a2c1bb01ea137409a85070e7a1c8a655c05727c932462348582980b15a436243d187a20f3c3344c01a6c204ca5f9c3cb07e52f8603681d301ad2efe1d486c49767014c9f24b8d8aa21c62163c2c705dd2e2e31a86c495430ae49df4a7785de299e06a8486944300649c449ad80a64e224a4c0e900aa25224d5c36b0c320a9a4d4c2c503ae37d24a4c29527c921060eb8840925f0edc204492981fe05020f2c1d300da0792481c1e3012e21e69ed8738908b0cfc19c866890830b4c96b483f88e6106238bc7170e0520f61e2883b88e64b923f5d4010e2e4eb43f5807690730bd41af48378e124c2c1af483388ce4b92418c307263e20a63ca839c904f04d414ed2e30dc50a6e14e829b0d8920869f88834903f0f14972481d878a0fca40dc6730d8920663ce9374902f12cc08e4815823a06060c086e290270094111481180aa4e22405c6eb0ed5201623380a48547012c9c4429f85461b0414f4801a5be17123ffc7670c911fde02a87f581d64e223f6c0950e0e09723f5c11d09e204d23f1c6b10f1e0e7a1e5c3cb079219a23f0d35f0e1d1f760c3938886934c4c3b543418682196c1a447498e92102a370c1c50dc1002604380088133020404c47d9857a504a3b6c0850ed91f5603494088fa702045c547cf8ce64b623e6d2a5192111460dd8450889301c422447c581024e923ddc015259d1ece02c82228f6303049cb407780c601da2e1c66d0b85171633685c482db020c0b6425d810a09720b7c08302dd102e034840a812b020404a4447810e111a204c0690811103e034840e881b01a4206423980ce08e209cc065027104d60328134826f019409b413380ca04ca222c0870889025e04080968137020404d430b8ce20c2a184c67106110c36338830c897b19bc25e44bb8cde12ea25cc66f09710c1e33883068d3719ac34d469f8cd61a7a25bc66f096d171e33685c68b7f19b42df45c18cda17023d7c82910391e9e41487fe8f4b20a43e6477b90521dea3d0c8290fe91c7e41c871e8ebb20e43ae472f90721cba36fc8210dbd1e7e41087d28e2f208438b479d90623d6a36bc8310dad1e4641887b08f1f1e7c3ce478b8f3e1e2a3bac79f0ee91d963cf87648e9f1e7c3a747358f3e1cd23c6c7ed0fd51e063f687dc8ecf1fb43e747618fda1f12399c7ed0e651d6640b880a8eaf205c4004753902e1eba3a3c8170fed1bae42286ea83f321140fc4745908a20123a0c79110291cf63c887d48e531e443d047278fc6204a24cc8110931) (q (ReplayFast.packedGroup 6 0x13b406680cb00e201bc28d851312160d4c350835102a60e5444888e703b617bc466861d13261a1c49341db91a2076a466c68d00e201bc2f7861d00d6249c4a088f71199249e03586cd109a1e342c88557127622fc47bc3771ead239e038806f11ee239c47688ff0aae1a142f785910c3a39fc3f248918baa076c11b88f711ce2244476490b8a26146c2768e4b10be242c4a388fe9217032c06785831eb6392c28984ed0d4a19e4347934724763d7c48584030702249a485c0cb019e160c91d851b0702242a7afc0cb019e160c0378993132e260c2ab85910fca4ac436685db24093d6e038924a9eaf0bcc3439319108e212498f877b060e0c741249020936b0ddc98c8955873a25463c7884e91c3091c80a48558d8a15a41f947e98ac61b120edc06f00d6076c4ac89b51316265c47f855709161a342c887e70fd21efc3d284b709ce108480041db80e201bc03688e112a6264c42a898311da24f446185570d160bcc8d1912d23fa43b42c881df03b603d420087e91d2e1dec1ba831c91c323844aa89511123155c448859091c301c4037840323f9224624587e70fd24c7c3df87a5096e4c741ec88e1116a0bcc183820d042e084c4ab88911e63186c2e9494791c223dc4768f3111cd23464da898b11fe251c468855705e616443f387e90fde4c7c3d2878f060e091c1ce899709161a3418b84e89e7f16ac2f647ff8d121ffc98e4f318aae122c98e8f178b221f243f24f15819e02f42434f038d7a3c0a783c1c103864c5a77dc3b7083e10223dcc56909951c1e0108027005a00cc95484ce8e0b469c12591a28a7f0b3ca6a4447878e533a1adc53f265905b6101823e8023111c31587270f7100161ad826f000a05b400180110e0d0016396872b26f21c143b6800501291c1e15687068e2301940e487109dd30f543344ebb82160502732c0e700f9397e6e5869e9c43068472348a58e8a1daa448c8a5263a22425d9c8250fe616fa402c805087926be24e83f4934f0f744cfc5a50b7d18fe31f86411e2925e62ab8e5e920b2ecc0d748fb8b56172a479c5cd0b96017471048f187ca0fb401a4455803a1152475c377073d22a62868e10914f491c80e8421249d22063388f308e9f1fec3a7824e90e708dc8f848619e0201fa2bec11306150dfe28986a680ff244c78d88e50afa01fc1bf85190d4e22a406480c7018a1a3c4538631072e187c1c0923e86ff3c6c79b80c7018a02341bf888104b20e5c1c0920e86ff3c6c06480c501160dfc28f81670b0a460c43082590aea267a430c08d011645b21bfcf1b1e0e21844758259011e022c1bf89ae90c30dbc4308f3710e523ae06380c5011a0e5c907407f80fe26022bec07f0afa2602465c2150b8d15f62be89669113023c04585630a91217e34786a48afb239478d80c9018e031442f857d072e22241c0923a911315d42b989a690e700a400d8e65025a144c3544861818e00ac11f485f9e361a94410c0c9018a023c04586590b0615321bfc55f0a9619641bec5190d4d01fe03f88e484eb0a74228407f9e0e3c6c44a807f06fa1a041bf886d04ea3c7c78688cb1df619ac358871f0eea2094a2a8699022613b40ad42758cd6031c044808d0056022c2aa816705f645b482d910f04ea1ac43c58361062e08fc8b4437f912a01fc78d837d10da25e44b182590c260bec044808d0ab62084845818b23490df679b837d11f509f632480938ec212da03fc8950112022c03f809304fa0da479f427d80fe21b2049c09306fa3c6c04986810cd6022404688730aae13f442f8699104a4c7c38f870904fa09cc845437d85f619ac044808b06d206c406c854f022622f418487751e3e1ac2049c5870cd60224045890510c20da40498ee911d6155c3908761036203642b181131e2d024e1b48f4080ff22543358559111201fc48288eb106a3c343eb88f302ce1d44478407f9e0e3c6c44a86810ab219ac047808900fe02340458f1f0e421c7c3c688250d3213dc4cf82fb0ab20964766916d225e422c908837f06fa024c0c58ebb08b61652444c8951e36156427e8f570ec2129c0c380890052006c4448119025a12e431f869920823b4c412488989fa156433588e525562094444871e9eaf19ac4168721255624127a8d0dd219a062c8204f1b9e363d427a9c775105e1a627a8cf0111293bee2aa896a9dbf022400d808d0056089c1534e659df63b7c1ad8e649e9b022404682a5053e186c46a45098a12132a7a5c5c11e8f1d1c3b84f0186ce022404682e91e013d0e17983089e373c6c4894f418112022c79fc569024e06ca79bc3691dc93c9e86b818b20753c6e1a989811e0e3c6c793802b04d6006c1118f37011a471279bc0c7005608fc04682131e7e3d048f28089011a092479b8fb51f2e0e9c8028fd5062e062c4304f41829e3bec42f4f3f811a022c8b84e658112022c7328ede9e6f092412390029e634b743844f2d904a4c7c3844f2784b225e2790c5a50b813bee0468efb1e42062c0c790da9e433bec044808d207e06248374f1f8c2625e278dc3690112022c77280d90362044c093854f0ac622f4a2a87730ec23bac4b1896b1e33123425c4f17897212344794f0d811e022c2b08f0c9e2b12e4789c3091e1f1dd43e34f0d8936152a784c01b0056088a732ce65062e430c885819120953c1e062802902813996044808b22aa) (ReplayFast.packedGroup 6 0x3df406780bd0032121c7608fdb0d8937760e484e50269288613b809492770f74278927487b70f6c03891b490e30dcc44c48518cfe1d9e27387671bb91fae00983fb82263e621edc3db037601b403881bf228e004c03581131fa90f6e20e80cf017a121c7cd80131f161cec1ed8a2101c200ec038806b090201bc036885122523b9c07a87eb07f647e2428c07100d61204089806d049221440ac83fb8b3a0fea428c071003200946ba8ec687b73e6c009803b0e724f6c089807100de01b40358061127635cc845885102b213b4286851910e221d4441866f091619fc34c882b10461d4c3e4842709d60f6c07a90230db607d4841493b9f36004c070803b0e724f6c038806b09021b0435e86c3218635dc1358f8f2196204c7df893b219b09248e448138032204a865c0cd017a2efc17750c380e242c27c5c5871f36004c07080cb00e2008c0f1818714423e2a845c071002628840c890b09443061c51050238322408a83cc08503e61b6a811c0dd012d3f6e01380190aca0fca481c19112053e6e7c8858700d601c40368fb91b6e12040098113083a009c00c8fdb037641842ce850d07e60fec8118f9b008e0644839c0dd12051c5e02080dd0e2d4186035806d02b140fe33184d09f2718cc2f540139f2601ac009901aa0070abc80150058c2e258620e896080273e4c8028012a02b15b406780cb00da01ac01380230d560d74a68932f09ca1eec4c85003856a400a802c06b02a63eb27c9d0611f2640fc8024f93a02a01c47c9506f8c2e23ea830c421202a004c0388f9302a643fa820c2bd013140fe0a98012a0770964953501580263eae20e81f71f213ea6065802326593e963ba830c9f3301b403581568027004c20e8027004600647c885670aca0fcc7d2812d1f313e9e33f86989f4b008c00c812d00e201ac7d28fa7084a43ea7d2c423083e3e927ccc07100d63ea4880842121f93dd634d93210611238e2b6859e8027238c0094f59a4f210949464f559e2a3d8c2128f549e2b1084211927e91c715b420e859f1e29004e7d58f912076004c4718f99083a108421190151eb2005493f8f7d0d8a01bc0128f7523be40c61249202a02b40fc2cc927c9f3340ec00988e3084601bc901824b24653d661fb8f5891c740ec03888e325193dd614987b291c740ec036806b02ba004c2128f911f5640ec7cc8599002a107403892791ed640547be86c511c63dd493148e380da01c48a4806f23fa0c5c471501580e201bc8fe824b245e01c47b5806f23fa005406680bd069a0bbc5c582930492476a7dfc2d5049624ea7ccc41d00e24a2c212904124ed22667558d7880273e447d5903b206241cc20e859920c201c40358013113241bc1fd8f9b083e3e6244cc06b07ee0fec7cf401380de01ac800907300e201ac7df902d20c210741fb8f7d25a20204036806b00c23ef47f084dd0376037444c863320720af423085db00252266035806d1f7a137480a9079211640241378898a11703340128262a0f301ac7f0806d1f7a1374065836b1c423f3c0c588749f7f01c4035840fa05a107c81440139d2e3efc009840ea0e701ac81943fb817a006476083fb272541be038806b1b7e36dc20f8db2a0c3033c06593b0a0973b8c7a14fe584de09dc7f2504384e2400a1fbc027003219dc33a83f6a0631074038806b206240ac20f90272083167c81fc027003213241f9503b9f223eac035903b0b36054c80c4d879b0e106a4b8c0cf00de01ac01394d10147028c294496192e2258278cc5531e3140ee7c88fab20761084038859b207d40ee7c88fab0b3640ea81fc153249540ee20e850d2076054c921503b804e00641f9501f8c820c2280ec82520274c7c7a14fab9f56401603891049f57107406780bd1f56108c88391090b36121a0fbc027003214341f941f583ee07d43754fab80d63eac0368fd582b2166c7c84fbf8f521eac97193bf001604d27dac771187e09427d1c5a50c2217027cbc5ab0b99238647090009f2b220c0ee894c9b1f363c37a45efa63e0c322f5c5ef0cae17aa7c9d245084249327c8c41d1e293e3e038924c944302f4510471783221c5a7c5c17d1f133e248af818f20ed3e260c8818920c138d633a8e349f0b19ec3664f7d804e006430b83f49ef70dcc9914f79819e009c2274f75819a032c1d183949ee720947b7d31f060d3db610b87089ecf3d847d18f9103163e827b0cf611f2a063c7df4f61832206247c94717812e1c5c08e4f5f8f7e1f9c2ab85929eb7185c2e548cb8c2a232a7abc48b263939fe1b382e907650d3e348834f0d4935c630d86c4932f122c25b483185e620c24a3c4dd224125061db8d70927701c4037806b124f3fe4485d1bd049a479a0edc8cd03b523de1238249202522467a3830683b7076c94e889100da4542448c89109ba01c494848d180e201b403590311f761374815489191a2033406588f712160d4c1a88395112223b2485c1db11a223dc485834f11da08dc3018996921701b446880cd019624f44858351072a23b41bb9140921724f446888f706a223b4461824b04920c5c18a883091ef0334065806f06a60d4449e839511da239e1bb91f291a3076c466806d00e201bc92a924b227247bc26e93010d1e1a444cb823711d9233606780cb0b0504e611c936102712246036806b1f760c5c80f46a1a40a4a442ed92a083b7)))) (q (q (ReplayFast.packedGroup 6 0x448434c52d78d0a15d437952d39cd21642967c0d307294b262b98d409b471e1433d8da2a58719ac3368b889a9b140427c8d4ca57f0dc46e5495d8026257295ec66b0ce2235a760c67f1d814ade017803104d20354a67518b81a2034c8c552b585964ace0e78392a55f03bc03e528f82260c22940c2f3061549f627b8d1e9b3718446cd52778d0e0ddc36752758b5219f49f98db0a49f4c2c41c4eef8ce23bba923c3731af24c0c41c523fa60a365a907c7610ff147e6a2a91e7a64235e28e2c471059a462a8d3d4cf234b0f541e385ca841308240fe85cca31709a401994cea1b7436c424518389e613fc667480b85e6202c7a15171a61a1b3a8b4c3d90b95041e0e6810702fd3fee34c8825263e1efc7fd51619e1e12e26d8c8250d35202633d8db11011407e38f8719104a4bf480f869aa2bf16ac898515783ba0672827d04f0971385e70b84baa2631a3c2f3512f8ed60c1a68dc5710ae6346a65ec4f70a0232f2890c5ef104929ee0ee8a7aa04704648904d3b998e34ec8118d24a25b15d46a5512980ba089a890c1dd1e863a241d0511787420c4434d50fb891643ea887c021044d440632586c49b6b36d498587089d573aac34c50ff88061772306c5a90c3e183287ec1191ccd43ee08c8dec9bc3378425b4ded8cfe37b280ed01d2555437e3e387751e85372e6e592aaa1bb08842e850dba8be35e2867c66b0cde2da2866c71f104a35e2746c0651d19432e1a68340a1530dcca0d48b5802622d2845c4fd09de268283cc15b0872055a832c119097a413e787830c9bef19b46fb502980fa055a813c4fb09de2d12812c2cd0c6d334627d84fd09de3342811c61f251d40566fd86ce9bef18446fb4ffb89723d6632383089bef16946fb4f15a5e61a7a781c3551e653b0627b8dac8023117400840058562001205ec0e5017921a606e88689d371ae47814e8181c2078a275c67f09d539de78a8f58934f18444d34e7581d63a6a206c461081935de0208d768a6b154429a476d856e1db23eac2b90fa91f4e01c87d28a131594284454183a21502429c1d110a5171630885c48a7f074c29f4e6d86ee4c62733c5571cd9398e0758ec088a3019422847b181d21ec2380c0830d56021c73b92e91cea021473394671cc61c04740865d0caa3fea803c6ab030600c49b680d3299e073c0504e65819601ac03884810d56033c80a85850a5d0d6e0e8835a9127012c73246c783a21b1a148c291200d2166040808510fe2164449887ca00f401c9f2801f0042098c06a844ea01b020c0428db4a00f03040618263200b00cc227475b8eb622ea7fdc5db0be225d27fbc49b024e13426e0c21b050936c6a2f869a92e707ec11f475b8c2e1d6c4b948939b62086c6e0880c8eb718643078081010a224c10d8977050a1d6c6d84fed842a18547384fdd858609126b3c7f30e95003e017801d044d001e0038001001e359a7ecc1fb04853eae1838647096d3ea69af80769f3b03ac0534f9180b204b27bec5531ef913ae279848b09d53df62ad8a3c9db7408c76d91609c7f15942664e318d2616ac2f34bb3823225e21adc10f06b50a8e07382a29443126c2a3499383a2391a4c3c6690796242e2d98034920719ec48146d984021b6243cc90b049643322a0c46f0a821602409c813138e085c4e84813842608544f547eb8ace38c231ac36907590fde161824087b719f42d18bb30d3507de0fb898709ee260a0fbc4fd09e6264a009d06500263e4205ec1911441004e31a87eb07b6004c20e8f9d084207dc36080bc83ef07dc2ce806d00d60d743628f7d228907de03683f71c7d02f62cd806d017a07dc0df915083ef01b488f40bd80da447c210841d102602f403680191d8207dc827481381c21af401d859d0b0e01b4035835d00de064443c826b2196204c7d4824b049a44827d4c421083a01b40fb91309f3b01b403586351f793de62a9848d096d25c62a9848d2115240e95986cc90d301044814635a0ca3eac31a48538a8205fa31acf790c691f762ce86c48c6b0f6c3ee88530c6a004c07a80cd00de01ac030802510d23f747fd9025202206ec1db804701ca0abc4b893db0db641e40f790071fda098c135828f1aee3e72434c3db20ca1f7431a8013017a006422c90051d82214c07a841d019e02f4037806b090e166c28688691fee403481382af09ca3f644b0c1bb01ca3a5a434c6c10d86032c0118019004a25844348fa90a8a05f4331836b1ec3088c2e84869822601ac7b080d910d140163f590650fba107406780bd090e42a42ce850d219e1b1403590052051433e035867512c236ca861c6770ce61472854c0cd019650840504f8b8e260eba4b8c71d28d60ffc09a46358fba004c3f59065083a033c05e8f8b00d610746e28635215225c406780bd1716430c28c8486a18725c40358dc5177e432c035826b05320d541878d7b1f3d42a60358fe08fbb41947d587dd07b610848d84f8b8b3a121a3eec3db0842004c832841d019e02f424380e101ea009c00c85870b3614343ee83f3037603d486193ad0e76078c0c890a88fbb161c0dd80e1002a02f400c8f8b0fba430e6ee92809f170fdc7c547dda75a1cec3ee81e2a1171efc25b5083894a19a2832c01302264182811c191031241927edc65926013f561d085970f1a1e6a7dfc6590cce0d2a7cdc52b0d893e3e11586c49f17) (q (ReplayFast.packedGroup 6 0xdcc5d05501987615d461e4c438916310aa7fc77b109153f62b3881aa9f7040c0828668a99319eca6454f98ad206d2a7bd32d01b153d681987d3217953ce2b18544a9e30d441a1524f8e120dcc92754ef85ea0bcc5cc54ed9e5a35e2986d30d24ed53ae11b92eea9d34ac436954e58946151aa71cb370aea2cd2418c3711061538608980d8a9bf159c36250dba1b63e129ffc1d3230714740ac443d8032009c035807107f210f25b9c21b27fd2d2e5a584f916e52b8e57184ff09e62b2a571cae309f22b22662d183198a13e469154dd98ca13e464054db9d1e0562a6cc21b2871535e3418d54a9ab19646e346058b4a1812a69c48d0916322aa66c5192601532e28c8602a41f483c7bc54578d0a515c36654ada95a0a1aa64c6850d0e2faaa63c9510d9d4e8e34793a2a64f146499354c59a0e154c67854c387ba32ea9efc48d27bd53062ab8cea9d8319ac7605435a86a1702485c5b11215512e1ec944aa8af515c2744eab8cf63aaaa5ec4f709fa2b8a2e2c8910b894ae630892b89b4f13dc6d354bb8c2a184458447918f221bfa790cf210d3d37563408dd4a973117422252b98d323c8695c8f20a96f3c3c25d46498d1a0bcc324520fa41e171239ec685092615d439e86d0a65315a499454b582c206ba994d3290cb252c2a4cc68f293152ce736930da61a3ba2a58c1270a261332560c61f158152be2d28606a95b1d943fd54ab843652a64488f209acf359c12954a79d120c22a52c2370bbd40961ee8b4085830b0481252f18cda4bc20b6c2d102d9369e33f8da6a947034c24354a18e3e379aa24c46f27d12026a2488089bd713ec6f592eca93f146ca16549d91e2172aa4dc5cd0b964cd602e933507e552661a886a4a92f0b644da549583f617b2a49c557169d52460618582a91f1c7c42386cca91711bc227548787b23d6aa42c2d1047d4d669ac8d0ea90716ac2e74dbd8cfe36f29eec6171f2d4f0e9e193dca9030f64a3fc6170ba551f61ec906ea8f72f3c3098a96a737185c9cd5479a5ea1a62a3bccef0c262b4a9c8d39116b54ea600f803307e525c64b893a89d2719d42d58e92a8eb1ac43ba83070c8236b29d4cd050c262b5a421c48d10853786686861315b1253e009894e9a77191c3208de09a6b1a0433e8bda99b70bcc340831c99a30b641ce4cbf8a3a34d469d8d3c997b32fc6688cbd28e932fe65f93a919b532fe68e8d3509f232fa6a7d2e50bd5336e66d84f11a9d51d669284f5198d2df62b88b7ca8e313dc5a2546d8d0219fc589546b8ae615c45b554698cd63c5238ac55116a506ce04580890365078e2a88bc6823b047438a81e2a8c30f1c227545d9a32184c570545b8ad2049c28884d2a51f1224323928ea8b30bc418354518c2e206aa27c659097e4c024aac9550d9d51361098306a897122426554499af2433441192b1288b14849e444758bda17a423a92e4a88749dc1bb8954a51f4a3c268544184263ba239ac795074106760ee873503393d7e2778f5ea87709dc18654399af24aec41286451edd50d63208890a8671544682542f8a2650b61a986a88e6b19c439a86b0999f13dc2808cce94e729cc30a89d4a59315c4964542386ee511aa10c2c30c6d507e68385511a1d505e2b893c8a82b15d42b88d4e96ef50544f4855516ed50562a8855913cd504e63b855118e9503e3358daca22f077488b540ba5721a62404c809272d50260898f42a74b185c9d24acd959a13e4578540789f23522a02c4f916d92746308861313a14ffe7a5830ca7fb291c2ac8d0ea7f7144426653f99a12156452053f798ee156450d49878d26261a9fac1dd11d54fbe5aa855913c13d8630b8f60a6b7187c9cb935b1d694f769ee8ce69a63184467546ed8dda1a6a690cd211a614f8e1bb88309d4f1844753899e9a4313dc69053df892634929eec55119d11fe630a871e8127267c04987f8a7b3122c6a3537189fa4dc29eac1a7054d4f3e2a98d00a5bf4b7c4cf53c58eea4f123d0c7a10f2d4f362a98b52a793187c34186cc9bab0bcc9f98dd4a78f15d46a453c58c820c1a9e1c5530aae33fa9e0c255054d4efe325864f0bcd4ef628d86a89e273c4c25e53bb803e1c2a9dcc68f06a61a929dac5730d994586278848b22c14ece2d1867d25754ec6179868b0dd543fe2d4861f21fd49f693e8d2ea75f15cc37950dfa1be399a9d5c48b22c23d0a725c3511c954ea627984ff19953dce7b992aaa74b3d8499f53a38a2a4c029cfc67d0d3502a602a80a8a73b086c774c2f3060d0f4e1e98ee89f4b3e94358539b841a3e5a9ccc21b06190b0630882c09ec300cc0108f60a72f16a430f8604a723184c542538f81e20bba812cd130c2a2b7a160c61315b5098e13182c120493d861ea83c71ec14e3627e938b823218fa9c2d38514724e1e2ac8ce8a70b155c2ad8a3ea6ff13dc524537b83ba1f8a9bbc4f719c94dd616a82a0a6e713f431f4ffb8c2231e231fc63f1ff54dc62798cf4a6df13cc5b6536985424d963fb82a4a6c3091c1ce535f8c3e2cea9acc4ef19f94d4e3088d08a6a3184468a534d8c2229029a5d1a5089d4d2610b8e70a68f13cc52d533f88ca113a7accf5909754c5e27e8d08a61719c46d64f5f8ae63d7c7335309879a11b422753058c221c7a97bc37717a94bce2798a58a5e3169430892dba5be17027b9c2f31ee54b666fb88cea243) (ReplayFast.packedGroup 6 0x493e62c8b85249e35b2aacc37319a1554667885571a1d4ffe0b094e0a41b484c914826f2139470e04793fea1331adc05093630361424ea51907baaa2185caa64ab39566483484c827123952ace559826d04ee424a559d07b04de470a548c37706e62a42557c37306c11b865598aae8787112c05086e10785555e2ab8c70817702ec06382eeaaab0ef430085db0021554e28e9256aaa3049453b54e582f25392a1ec6c5287a06c2aa7c5830a913d867b0844e8597035416554a38c2e41bc99a8f96a6af02fca51530fa6ae159c2b48617261e4cd4837954d9a36552ea908636a61f4d5c20886171f2e159c2b4930f2863548468d541985b2094a9b3c0d126cd4d5e092856714ef03c453b42c7aa420b1a7c5c6170b990b2e06182ee824b104430b867506d204942b394df036206d41659419291104961b484110c2e19d409285690d8a552c30b8569059539969ab943104de106a165c67506d21b1432e8e6505961742092c3690822185c33a8f8b024a1b14165954b85d24df41d747b383fa099a165c369036206d4aa287b2824b104409283690c2e0ba415283af059639fc1a68397017e346a533c0c114cd460e0e7932c824b3e2c30b9183024a088c01985af07e6172aaa4c2591b69460e2b18f8b082203646c5932d017e05c40e691829b1700bc6c555478cf61a7c41192b128c61b3aa89c05d0b953e2e1b484110c2e19d47c586c50cba1744732ce65036206d404595450202506402d80a127ff0f1c01a4f8b88224ffc30b8f972a42158c2e685d31a3616b497582e507e63e2c31853ff88224c3e2b186170b9a174c31b85ad25d603c424383f31f17034c02d94f68f6303d409a452b85d20aa2208c41106d2224c30b86750a5615a4362865d0d563e2c2e8805727d602843d883c30ad20da41d3844b0dc2361caa2930e8f6339fc3d893e49f17104433a861706d214ac2b486c527fe3e2caa387b12a25551e20886750c2e0da42b486c50cba195432f83a72742049c30b84d107ce11d431b847d1bf1544e02a8e7f27c94ffe20886750c2e0da429585690d8a224c1158f8b074e4c3c02a86172a8a088c04e8d1a9f1719d430b83690ad21b1435593eb014114ae30b852b2a2651fa6c3c2e915833e2c1504ab395662ab42b890da8dc34d5c6c3452b88220da444986170cea14ac2b394df0dc219742e546e18dc22b02295c41106d2224c30b867527fe06a4362822b02a632f429553ff88220da4449953d013a0ba41d78a671cfe0d349ff8396aa8b00cc01786ab265a4d8c0699543a9a20282a9ec0552725549633185d09ad350546a385731abd2bee5bf8afb18a6493c6b4476f8ede0c1aa6bc11f2a492bde57c861f15ed433e33890cea6bf1a14a6b4e25868605341a54855859e0902208c41110aa185caa18055044616bc2e54df985a618c259ec90326be2cf25bec11f02211dfe5be8b848e871a1c6fc45f586e60e7a240ccd11d121c22208c85520de224c30b867504d60daca9e8e250ace537c32e86ab0ba2114c14782950efe14a4050841b089617d41c78411055a105c300830f07fa12040f987d50e860972712c09d10aa185c71285d2aa872154a3f55418ac6128c0bc93df2a7f522c2a553df8ac653cc2a3844f02f24b829ecd3df27b234b21a4cee9069237e2a9ec6170b5a21542e5553b82ee151aa9bd46b16a92df65be85710c3e2deaa8acd79104a4c7c3848c089c4b0a5468d485580ae224c04486170cea21547cb95370ace2b041b5809d043e0a5414d86e10c6e399459583e70c5e00d406b81232a291b8671280570112185c0c38675013a0a3c14a829b07e64bac31b8e650a52028420d936308960f1404381e51082097c9f382ad09020d7429783c108b21b82927c259249d54de56088550c2e3e5c04e821f2a6e18b424355398d262b0c3345537890e035423385eb1c6208fa5dad503176954d61b98b8eaa670dcc99d553198b215cc624552f8c020042a96c2131b6954ae6688373164154a624d94f2aa4f084c384551b818202fc1c951d3a452474c1369212967b35e486d950d104a2cf498f944c90ab2154560487190e2240a561c3012a351dfe3bf86c49583015c9c94871958221c45594ab583aa0572559cab30c3e2ad2560cac1158554961aa9523827a0562a90c0c1018618c293ac66b24e9215642a951f88ca5182654c57b093632a2a8ed29f24da1b2c94e551b860600d2a8bc469090d215642a8295013a0dac30b86752a2e346a916d22d2042092c8fa4fbd9f7a1394816551985a20902a8bd4df0c6e1dfe3bf80a09a37121c2358636995315ec2b1854b02ee324262fc58301a218c2369c6cd0da61a0c62f8373195130662b98c2c976b30641c08bb49817346c605551582ea06baa89c0572a230fcc2d685cca6bf2cf417a935eaa1f0dcc3688dfb06c5543648188992a170dcca5f485580ae21529afcc170c3e305259ed35f16793186630861f18bd248e0bb81ae90ab0dac30b86750b9a19742d68854922b245449184ef1235542680d922b049647c2a83c0d902b2073409e932ca04f409c5af84f516854c762498575263954162b492a9006a048c2665015827e05626dcc373202a0d8a693c6711b712e561b9837717292e8693b8ba10d9d347627f8c1e86bf0dcc1af4c0b9a3a15d4693400780d2001a5d3cc0b07022e9aa81c3771743))) (q (ReplayFast.packedGroup 6 0xb8617382e101ad4c3e24981670a65493e12a829ea4770464a2a520d80b60fca8e1c50d1c7d45c6a5385f4a13307742ac8592a1270aa415382e104d140ce045808f0a953fde73b90329f3704f41a34f8f81ce4f9238ac71516a93c8e2d683e70b951ece3d98c749e2b154c4b5400581be00126f5d5110ba532fe332865706891bde9c086f698af19ec9af4c4b86d235ca57dc48d097525c6412897128ed261e23284868f271a4c2f644118936127c996427388a60282013c02704e60dac208812729f10cee2d7821f0b9908261048268824b18bc13440278f2616ac30b88f320de09cc7cb822107e60f14013802d1be24bac10f836b024a104433a833b2126319c15285fb1f1e426457d433b8f2616ac30b906f04e63e5c11083f3078a009c0168df125d6087c1b58125082219d435a85671e2a17ec57d8f930e9a261c19d851d02b92bee1aa8693130e0c9c2f6479384e60dac20886170cea1e4c15282a903fa2bec8498ff695f7104430b827306d61e4c15482a503fa159c78a479384e60dac20886170cea312c3c98c57212617ec139836b0c2e3c8a3c9c2d515f604942b1856718fe35a461c8373073a1e4c9588f9a98972bec139836b0c2e19d46258ec50bf6257410f92eb0442470c05194df2aa20fcc1e283d91a1e32ec3198cbf1bd633f2625c61704e610441b58c4a9f374d7c3684f238cea147465e8f9a95f709cc1b584110c2e19d457d8f232127537c6b981b1287a1aac08f918320f7034c818d3e901413c8e208827306d62bec791821f0c2e19d428e8cbd1fee0a942fd8f9a9fef50a478a4afb8ace2bec28e8cbd24ad3c8e30b8c4b854e0aa462585cc981716bc7c54afb8c2e2bec605827308220dac57d8c57043e088409285670c2e147478a82eb0bf6535c97084869e2b0a94633ca6704d1315e30b82a705521744625c2e30b5e09a2605c5ad0b952d2e08f838295f70f6409283550ace158c2a7827306d6104430b8b4b00662c1caa685fb0a3a15ec65e869f104a1efca838113097a2bea5a5c27306d610445a54ba1a3be40c48194b4b8c2e0fcc00f8221160f0a9c15482e304d12bee605929c90e3049c286859f01b20d6c266427390e241bc57d83e70c2e3e5c02e85ab04e64c3c11181fb09da535423a4afba94621c2452c37322e21c22438c12510e241ec57d8ff7024a4c3c13984ed20f62294583428184b20a02583cab92aba2c1c1099514960f19ac59d8b3710122d2a57dd07b04e613b498781251576229647188a49577537427984ff18cd229644c950b21b51ece2a98c708c73049c708452180fa0562139c61704e63e5c8378639266a3fdc09282730b5641bc30b8f97266a0f9c02e822303f61044987863908ea1a4c33c93a50f66083423e8d4f0c3a18cc1aa838f114a51745708c7f241a2bec5d095030b36211c91b8f232476148438f48a5920615b4434c50d0b3d09ce092827310e11dfe12c9527096b22943034273824a18e413984a70c2e161c2088187096a1a7c417878f26c221a434f882f0f1e209498f875d0cf6315416c8cd127a60dec590821322420c1c14382f901ba010408e44b58d3e20943c18ab90efe2aa2139c125082209cc55e90cf0d3e209441787830f1e2aec9b0952b0d3e20bc3c788250f064c7c25a83730e12312c1ce44b58cf6315478a8213224212d46154abb95522ae48498a8484e70494139887198ae2c1a1abc44b1cca0d5a434c373267651941ce477f86e64cec849939516b509ce31c930f024a10449d2867b0d3220bc3c782730efe2c84542955926c11dfe33d8699105e1e3c412931f0eba161c43893610efe315443448718cf61a64412878310e22ae42b6854902c22aa4555c2f5155d09ce2c3866b04e64e4478a8b5b279a33b44048b6084e719ec34c882f0f1e20943ae866b15564d8413986af10d30b6410993d319a20a1c89081bd10d12aae33d8699104a1efc3c18abb1556424e8fc82f527fe2aba555caab1ef22ab27fbc127115136b68fc8113115134eea8a8b30957b315c5704abb95763de455e4ca9a66a173262bcc7f16ba30e4240c373042612023bfc3730e12491c136839c84e71a7c417878f1e2a54ac34f8825263e1dfc3848273248d1dfe615955b1a760c1a370c3e7093a134231cd093024a185c370906f1f2e0834a8f8639195254a231cc77f28ba31fc57d941f15c230e492783732ab215c43ca87930e3e4ac431c86d08eff1a7c33d882f0f1e557c3bf95590cd631546d68af795ee30c262ac613186d2bde2a88c2e8eff1a7c41192b1104a4c7c55483730e124c8c5448571150d1b868498125261e2bdc3708b0718fe3fdc3bf46e195ee424c092930f1fee1b8257bd093024a4c3c57b8b0718fe1dfc24d8c3906e655643ca87930f064ac4a8f95290a9615b40b08361167b1904368477fa8ba507c61c83732ab21e543c9871f256218e433886cf0efe1b4257bd093024a1a7c41192b12a3e1b84a94856d12064c8ca858b3d15711b86aaf8af70dc1312e136883895ef1a7c417878f2a1a55643358af71bc2315c625880918a92bde2b88c2e8dc321c4370837326762bdc2b88ad8aabf19aca098ab91e2a55763098c7caab7084c59053618d3e2094604931f2a4e2cc2584c25510712c1e55b8ac5151e2c1c58483730d0616a430f86cf108e2124427931f0f4e1e3c38493610bbd) (q (ReplayFast.packedGroup 6 0xbcc2b994471206187408b8131062e176c8a3413180e201bc03691fb2256175c27186ea822f15cc33f84ed00e201bc97a811712b217c42d585a112b6255c30881e6822f01c403785110bd6262a066c4ed12da3e9c41192b1019e032c2c180cd09da25b406780cb0b063e9c41192b100e201bc0368573288e240c92591ef06de1874a8883410bd623fa066c06f0ae61764a23406180c20de44d0406183ee033c065858303be25b4066806f00da01840898153022e076c46b8131120e0d041a3836f0cce511c4bc89310726211c4c695690f06049c26285472aba220c0b389b08263054c08984ed04ea155c1bd8979072a0c5c8f6411783ee25b417b94dc80c307dc06780cb0b0625b47cc801300c2076c28d895280c313b4038806f00da01ac03092bd29ba215c46b895d0a22263408b813112ba14444c685570d0a13b4734894d06e624c2098c557072a004c037806b07320d34483813103ea0c5c7ff950b21d507d62ab8bb312f2046c0fa439589161a14038806f00da01ac27494571f7644ac8a387cb08c2176c07087bf1282265a0fac1312a063ffc34283171cd1045e7ef90e7234246cc88e803b022e07d213ac27513190dee2ab85930fce1efc1fd8e6686f307dc4b681db05ef146ca7c41f589c61a142b985570b261f9c3f287bf256207d44cb9447076e0a746a941f7a0c2033c065858312da01bc0118019004a0bdc096818706f215cc46881db03ee4804009824b049248c48ee822304d60a543e990ba86f30bdc4b6811303be230c4c1837906f64c04a6e437b8aae4dca1bcc96d0aae076c845863f13410bde4b682f72a0e076c1bc88c3134226442a8837b11da0e5427345d9aa1a47ba273c1132646404c4234395932215441bd88ed0702246a1bdc37b072a246c1b9834d12790e56991884d0f1a049c1a68875127a07742ca437b80de01b41a0836f11310de617b950703b64af406780cb0b060dec1ca89b1019e032c2c184e7092625b434281db0226049c1bc890705e63d0c3b592b10fae1bac36685310bfa270a273c07100da139c89c437983b6033c065858312da0d347ca8379236d139e92a84dd24950e561bd88d10d0a25b4089806f09ee4804124912086f7076c4b688d709ee0dec093885a86f723240658023030e05fc8c8816711590bde06780cb0b06126c2b085470196008c6e3817c83bf196417b837b27020bdc0ed95070cb223341bd85630a8e05844b6869129ae077c2c686950d2e243c48a94370f061e542fa437b83be13b4036806b02b20bdc0ed9507119a19640658023003204b42b0817d0a8d0bde4b681df2aca077c34a865912da0dec17b8f9486f7077c1bcc9a112da033c065807100da53742c1911d09ba46ca17bc2f713410cbe4a885f485ef13b46e381f683bf25f445c893503b625b433c81df229626342ab848b1e2e139a13ac51112b9077e34a88b9126a432c0ed895d0a2225f449a81db11721a5448780cf0196160c13a82f70d262704203830f00de01b489590cb11ae215c4b6806b131a0cbc1b7837906f60d040a991a121d6077c08b86e4865f25e48f98113065e055a17bc0cd019601bc483839511cd09d64be893503b622e434a890f11ae4af44b68679229626342ab8275120e0ddc73442758916155c42b867900c20c3c34989c1080a176c2ec86cd28ae211c42687bf27e61e34733955f05ee164c08d8274a2971a5445c893503b6257428890cb819e032c2c181db12da243c32c807100de01b4969928b2402452c4c690cb109a1e3484c8dc7110525f645c893503b6268249ac6951172243c4b680cd019655344d08691072a535c1bb801312a6146c936490f92da253449a81da91731a5445c890f12da24d62b9893c917322e4a83890e917322e4487896d126a153c2b0856312fa4e342b9898292fb15cc43a4935921e22e432c856d0a8e05844b686790d3220943c18573126a557448d493586e6246a487c695126a3aac1b9890e8d2b559caad897d0d2e19e434c882325621a52ab3d56712f9371e2b48dc6aad3032c036806b00460d340be812702ad4bd62ab92f4a06f155ca3c475182ce1d42815c07100d640ac2ed9036aacf25b4ab2c4f712c9558e08c8f42aac315a409393faaabf03f407a84b8aabb0bd41b0555b92ca55362b9896caa570bec18e55298916139aa8ac61d120554462ed8902aa1b01b418b9138aa17046408d950381c20784a01d40300ed25f6a81897ca5a7155c038806f00da48048a5928b25a6432e33c86d10d9a0c5c2ed89070d26270234ac67900e201bc03686d10d9a0dbc30e85eb21961a52a81c96d2a06076aa83c96d0ae615c44c85503a93e53e600989538ae6254aa72c3e91eb553762b989a0a9af15cc4764003800604d2a6ac55b097952c693b94ff25dd47b6038806f23da13948f754af85ea1baaa53d31f05ea1bac38f854f251d528e17d8371063950ee30c82e90c6d507e41293ff8f7e265a81fd03f0ba14f3630b89b987d223ea0fbc1f7131a13bc4dc53878bca546205ec041017918163088604a70315a4a5853618c2252ba9afc55b270d267e308899e9aef03746bb52c38ac6539219dc61b067539062b08e409e0f19c4961437d8d220d441be46e580ca1b92769c1b91e0d1cd69af827b84f63b4c39a535f8e3e1c643ca92fd28760e823fcc66d0ff139a62c88e690da1) (ReplayFast.packedGroup 6 0x528a20cc46708311e7e953837126351cfe8ea922b048e47c239cc95111d51cde337855b0e3d1c9628593008dd347fc94385db2535106e20d818f031241d220dd05f032245720f5c1eb208907a60f4903c87ff22c448c43a990660cce010807c85bf411c86a818b21c909be868818b21c107ae871818b21a507a6864818b21b1079e838818920b506160c79158816f084c10a8b888137026c58b82131539026e10b821514f902461259088808700f403b401383d2234499980912a3e23fc0c280130142112c9be8e648027079c2b288ff0cee1b1497380dd2666004c46881e90732161c0f5873b0e724f6ca8f87250f3e212c263859f0e6e50044c98043030a1cfc374826f01364cac05b409b81ba026c04b80391fca3f9a137c3a302b902de05b82df04de092c804426f84de3fca05bc0b723d509c612282410666080a0f3c8ff0aca19dc97386c501ba4ccc00988d103d20e642c381eb0e761ce49ed879f1096131c2cf94011326061402d815d07460ffa0c2c565098e19dc0b281e68087010c04a826b04e2061417282650836079e5df815c830b010c04a826b030a020448083a903ce3f14808900f0db203ec1de8ebf1fe90ea6138826b041a02441d486d91566108c90448ff9096547c47f88d0920344d47db8423226523fe2b284c70b3e1b0433b84690d662e2c1d781d70982264c2a585849097234426384c11b8d1e7e23f89008e4b004c23f88d1024e28aa05bc0dd245a44dc05b917684df00e404a826f23c90ffe06e86d928de0ffc392879f1fc646fc8de842311cd1e7e1258fe91f6202dc7e04725a246471c8b180b723750ffe06e81850752402c7e28fb7016e3fd21d4c8e7049221e421191e883d323440a2951f0aca131c2cf81d500da13040f490330a96388471e41e98aca131c2cf81d52919079e02181852086025209ac369036102b688484e52209004e4688565015a4ccc0c3818b0026131c2cf8993026a0e8c0f38fc70316212c211917c826b1594263859f030e264c33b80ad083a4ccc0c5879f002604d41d98901075207a47e543a983d245cc47f824b274245aa09ac3a51715004e05693330aca004c46884c70b3e061c4c984c7083a062c48081e922f9004e2b28869015a10740c8818b030e4ccc2b2859b0026133448086c721a63e8421190d48027061c4c981870cee1594056841d2666062c3cf846907520ebc02d83670d82166c00983990b0e0ffc1f381e90e4a362c2e681350b564b2a392c3670d821c942d785cd26564b947e59173049645aa46bc1bd222104d607980ff02691c9601a834d1e350ffe02d8013083a0fd4019802d00620f1411488ff03d3464c2118fce826b037404088d700ca06ec0f4873b0e4a4eb409a88ff09ba0ffc8c4917505621b7247fcfcb22ca09348b948d79f5e4454211911287530ea45c5479fa00e097a056c0ad0d8223440c5879f11ae0ecc0a29119015a1b0446b88d1075e1594263859f03ae061c72348d7815a1b0435985650cee2e2a3cfc56511a2131c2cf818726660e642c384a713261e7a15dc2bb0f390b7e13782ad05bd1e7e0dd812f0316037446b81e90e7650043cf88e70a0a13747e588ed88522402056c56501ba4ccc0c588d1098e167c0c386771326097c36283990b0e02b447386fb0e4a07a40db81bd037623b48bc8565098e167c0c3899308d2130433b815d12520ce419f85850be219a2425c187109523b61d18145222102b62b280dd2666062c46884c70b3e061c33b899304be4b9c362805b0732161c47681bd03d21cfc37480ad11fe3f1413782771f8651bc7e048ff84be19dc47f440b877a116420540ad84be02b447fcbbf1f8d02b61cc80ad1f8923b67e483a31f8d239e01c807691af03747e69115007206eca0181e891a34ccc466c5650a1a057c2cf8159099a0d340ea8eba916b007445a436185f60d82464c1d102f908a602e803507ce08a2461c33d06620ec245fc0850106416245cc5c9045122d601883f4915b013c113822308db186c2e542c984020b2411f43cd88da0f34052488381e210c403e4875878e522a42dc06500ce0c820b4c61902d10a7619085e300ca0a7242bc2d10489212e0c8818b21e2264c8c0483d822647e23f2d4390c7a50d23ebc1190ab618fa3e5c56f1c291ebe3388dd48453017411446f78476088a366c1131c7d1a562458dec8bfb19f430f86cc8be3198c2a3854b07aa522a2f1c31d0642071c09a45d98f5e1b42067c6ab019d175e95484ca8b270e2c1d844e98eae212a273c7750e11086610c8708898b155438f43fb86ce52221cac4f3283e1a7a1a4c68706910dee2ed924c86f30ee402486e285ef00ec07b818901c205bc37b807684eb117c77d41f781de01ac0eb8c4e83eb11641de840883cf10a441e41df887603bc2cd9516826315845104117846e178a067c56310350336a2a80719e1e399a030c96d03ee01844b2807109da3e9c2b988b5105a1e3428888bf0aae1642038c1df03ee01844b2896d00e213b47d380130ae6240c30e811681970fa430d88fa80e304c40fb806112ca033427680cf0196160c4b681530ae65454009806f00da01ac2b9890300e244ac8d08fff03b643aa038c07100da176c81591b3228e440c0edc0e108a200ec7d4413183be07dc030896509da25b47d388232562004c33f866b019e032c2c1807100da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x62c7008e5d027e110c7158ed109b604da012c4670cea4b940198021044e3b0c1348ed91d6e0ae498481631d95006600c8ec51da9006607f83790c660b8c1748ed50eee0a247f483b903de009400c8d748773105c7ae8c051f1a3bc47858f6b061e0edc23087d50bb61d220f7c63301fe3b5414482e905c61ddc7f4806304d611ec227803b036e3d747c68df31eee3bc401f845d2081058e1dc952e81ff19d407f91291da903fe33a8677003e058a01dc6750d7a0bac30c8dcd29ce022477b40238cea19cc17582e9003a003c219803b01fe04040118355023e0c3c0f78e2b1cba3a0c38780e125c61bec1bc88e72712375a0f7c6750cee1154219803b023e007417586d703de3d7236bc0e101b64e246e941ef85d219cc0118355061e00ec08080ff086607bc174867300460d54187803b02a6040407f84331cf20de472487e1008507be21280430dea3804099ce510e1e39f2011c03b01fe10cc099802300523734039901102b904ce01d80ff1c6e04047358675001e3af4219802f0d761944171813303ae3cd42a38e9101c238ec79490130dae1bd40f78e011dc21c3c187870a9c7719d433b84548daf10cc01d80ff0cea003c75e81011cd63a440708e37010600f403180f320261bd470086d71bba0ee479592e91e5d04ce3258653068a08fc1248ee0807710cc0398675001e03cc33982e9201606dc09d815706aa0c3c71d8dff1c563a0c01d813301c2395697186fb1c9b0de403b4e3ba016194c328813b0222073c1748673086601cc0ab8355061e0744079863306f238ec37a804301c23ab271dc1b71c0204cc72a8e3b0d963932805d00b004600a48088dcca0270de402150118ce619dc23d847d0a39402e8058f7e9e0719cc781500b89da10cc039802300520bac1718ff501ae04ec0ac4ff58ce619dc23d847d19793cf623c89b09ad711e471584dd1d8d11e633986771ad611e427784f716d111e66b586731fea11e26b5c6750ce63cf423c84f3042e35aa79ec6750ce619dc27784f71a452dc633a8ebd1e7a3ccc71b8f2b1dc213742ed8b71042e3542219c2eb1b8a0ba417184329ec7137426c8e4c9c87136c4d8498d9c863d8c4c689b08867007403e8675004600a4017864f0c9619dc3198431086611ec2f380d7048206dc09d8f5d0cea003c0798ed50c9e192c2f38049180a3e347288f6b1de20c3c0328133076e07bc2ed92e312ea1b8a666c4f319993ffe33983551b553fd62798b849fcf3b5c76282a686f30de420e86750cee0fc47ae437985d209ac7f38063084a10847bf8f6b180a0c3c79c814d02a6394470e8ead01ea11446bd92e31be60a2c14a8f0b1daa4c2404281f106f23dda7f9c467027e4b9401684489fcf1074327864b0ca61af417486191b8a30143198a2111263f9c2f382a71ed63b5c20f8f7f02aa052c1a34c058ce630127f4c03300423a6a7f3c41d05d60ea27f2c02110653f8e0aa8f389fab15647ea4fcfa3aa47c4124901a8123426c0488f9e8e0b1c147f04fcd82aa23825ccc37306ee2e627e5d0ef1f5a092c8764fc986ee54d27e2c46926ae160a7e1c35106813f060768fbb80a201f27dcc55b19d93b6e21485ca9c8b4aac98192a685bf3b6c16f496390da156c4b1450987d239142844fb58cf64cc24b7c96f0aa225aa4d5c089011a26aa78acf1512c51ce639c8e6c894b00b401484a49f5f0324062808f0116553a7d4c68f26213e8632d86650bcd3e662ac937a9f2b0bd48b84f279e4e431a7c7d06b22a6063c86b47c581b61f127c4c18f20d907ae7c481ea9043023c045865910423dbe2af854a9ecb032478dc0c50b053c5e06480c50b093bee06480c70c0618c275fcfb506153aee30c881a9ccb502c4cf4e3f8d5e256a71ec5590aae293a506ce3d0aaa154c5064e3d9422156c61e4e21a866343270ac61b07de43726f6c2a701d24e2217cc373298e17d208ac2f9022a0c226eac5590e3d35fe35e86b9011a0224152807e9aa707ec9c34d259ede19142e14d23842e34e2627c6811dc63ba2602c3551e712a265c0821515112ece10b821315f926c64d88673176613f467e4bb3936233d43398cfd09fe11fc6574b89852a089253ac645060d26c64d88a74953b1bc44014a758cee2d7c33a8d1f0ce634943f286111a45288633a804f044e07f411286bd0d72224c2fd82a48f471e8c3e849b18cea19dc4d882171a3d11e633a86771a5e085c5b141f588f207d24e1d35d0b7d264e33a8673132629d24e0c61125bd26c633b8b4e93433a747588e8b1d0e555475049938cea19dc52784fd14d526462188892931b137426d8f6486cb0bd412c83649317085ca7649838d1652924bec8571fba18da4bcd1f122760c5c91e496d86e24a9c1ce825526e9259633b836b1809257610a8fa292b7085c3f249598c3617324abc2372a5523864ab88e11fe1255e4ab824b049247324abd1c1049a47aa4a8c06312a1254e35b86b305420f0a4a8c06500d23ee24a6c1fb1afd250633d861529b124f633b86ab0ac21b1249ac5711f0924c628684d2823b03d40dd811c8baf15a42eb492980963e3a48dcab1042e29fa48cd543078e028248ac9a709fe502a480c05b0995079e4cb848b25fd0616480818503cd243e2b484d0920f1af435d81ae920306440f348ff8322062482b48eb982a0e045d848d1859a09a2458c68b046e) (ReplayFast.packedGroup 6 0x1c6e17d93f28b8319c438d86b10e8e1dd42e047a38c2a086c3f9931f0b8329d42e0476d86e651a434f8eab105e162c3c785f48e9b07542c1474986e6511a391c225044e1864a3943018cca0c0c18088f11eb51c760be818303a215121e8c3d125c914162ad90648813117c2c684d908121e8c282470f92ae2a744c1420b86ce082a37dc0530fe91bd61e884168db72e545d445798af200ea36bc217081a0c32353c4fd281d179e2f386a71fae09248cf46a7849a091c7e945e7a32e3f44125919488ab52b42e043d587aa114a228c6111a09110e33892c0887b481c8f18249207110ce28d86910d4d10561b581ae881b3d1c2e143f99a8615cc6ad43bd85d20eaa1dcc27f03560c1a1bcc3e9099e198c7ad4333a5ba5102144c37719a109761b5820b8c3224f2102ce8f01b1080e0eb85828403199432b834283ef0da41d741f1a726008499f41ef89ee13f464041ed840609020b1c0ef02c5074e349823b0bd106de1008268830b074c0a0416388620ccc96241398016003409c4151a77601f204ec36b013a06d2099ccd11d12513207fc4cd1b8e391a04cc1851ea101b60368baf0702304a036c37706e62e6a035c8eb06ee0dcc5ce404395222a4c1c08aa4807b2eb41c08c108077158ca9d4023806608147c583f8803300640118d99004619cc174803b06aa3a4201dc06b0046192c329803d02aa05247528e27026626c426e84db06963a7475481d7007500f60118e90807711cc01d40259d9e38ac07f8ec680470ba4011830f1809008e011803d0032193c32582e305d218cc01280430bce09140a583311b55010e217806d1fe63ffa012c0230032009402188831b89010e2178fe4804b18cc011803d0032193c32586530d7a0bac17186190bce3b147f38ed70482091400f81ed004a0d14021847f00fa3712012c15502a636446db89511b3a36946c68045010a03d4228871d0db60edc1de8db3004a36ea021c32b218610ec6d540239e7200f400c80230cea19cc174835506620cac0218d9102b236bc4a68d9d02a219dc135828b013236940cf81f1036e36520a8c6bd0c32519c1534043808604de0a78e1c8087053c33982e9007a0d54195833104d604cc72480431e92019407a845105160a5438e8f051d9e4f4404281f1056e097402286db076a18cc99f8f830c023dc2099c2e90ce60d54198864f0c961af430c89b10c6601b42f38ec51fce224c23f8d6a80db1b240108882807b0064135803d1b4201b47768ee1029e05247018e2f136235ec26e8ddb13223b9a036c1551dc100f600c803d026601b40a68daa80db01b417480191ffe04fc01d8ff51b7d04ce01e81430292383401e82e90286052c09b814900320b8c0998f32826f01b435d859f08fa075401d41338d761af416a826b1e7a3af43bb8289036a378c77c80dd032201043f689931ace3e8a01ec26b007a04dc099816302aa38dc6bd815102aa38320b1c1551bc504ce09b803d05d209ac099864b0ca63c0c021814f068d04ce09b864b026601ac32982e305d23fd401d80c5180a0d2c0fb898d1ec626c209bc133007a0064325865305d209ac7ff8d911b6e36241a381bb1af636340a98dbf09ba04dc39187ad0c660de42068dc8826700646e2864b0c9e0bac3198467086217a403e80210829010e6f78e491af6386201ec03d003226446e2403d8c66192c32785ed0ca60a54145820b00323714449803d08762dc201ec08900461aec32786bd0ca20bac035804b1126053c999803508f60f5c01d938912464fa200cc13301c23ce4174867306aa00f4196832b061e058c00c802306f2010c37a8e01049219dc71784510e1e380c730819f013104ce79c82e90ce60d5401e832b00320924743403d9d5a3ce4099814d1ca23ce409981531c3a038400c82e90ce63ce41aa830f007a3954228413382c60a2c785816300e619cc1748f3900320d541dc81ef02b219dc0118099033e0c3c13581f10866038409944339d2a389c0db8e58826719cc1748f3900320d541dc81ef1e9e00640f8816300e619cc1748f3902b219dc0118099033e0d54187826b0266392473c81b7836e1c3a099c01903e2058c03981590cee008c04c819f007a09ac0998e230eda1d54a008e4c826706f40b180730ce60ba479c81590cee008c04c819f030e0d5418784331d021cec9d68132886706f400c82e90ce63ce41aa830f007a161c23c8e55026d07be0a2833103dd0ee617486731e720d5400c80730226056480a806d066200ec7fa82491dd907be1248e02836f1c749e8876c82c70de413587c51be503fe26e89b08133014c096402580ae19d433b802480330b8c174801901c2036c74187771ba501be02e83f8807f016c0964025878e0fe200cc0630c9e192c17182e90c660de407f80191d063a647588777051200fc7f48e8b05720094752806f085e4cfc2f38ec5134100963198eb10572374c1bc84ed004a01be99f8ea10c0232e2012c6331d6219d433b826b08f64cfc21e803b1d4206dc22e8098803303fc1bc86330c9e192c17182e90c3209ac00c85d50bd2179c03784670076009421781631d861ddc0fd8d751bd201643e981911c25058e0db8063007e058c14582951d6e3b6415c93091d96363c03b4163807e01cc0b181fb0e9a35d402c901482c706dc03786bd04d63b3c1538dd7059201dc3e9830f0dea)) (q (ReplayFast.packedGroup 6 0x395a795cf2b113128be5178a2c97473f245d18fc90702301a764cec904cd1b3624486cc87b7168c33e866b07b53e5617a8f749f1f15546584a09941215646114f8d84b2366a7c2ca2b0ab232ca7c1c569099a134c24e83f500ae06d27bbc3d91df13dc61ec8acda51e1eba565cacd09ee2b2a7b1d471168d3c867908b5a9e1f073c0d748718ad221c455281270a1a3be42cf805706b63c3a517ca3709e628ba7a8c67f0fa53b4607480a680c3018476844a380c2128a250c0610941378e0308de29617018458549f380c227ca485c061121536960308da48c6b018431a430180c20c024e6c06113993d3e03095389ba301846e8422980c208a22ebc0610bad0b8603082e09e8f0184a824ac380c22b0a478c06111e137360308dcc9b3f01846cf484180c221024d4c061135137d60308df49e7b018497d40d780c2035a01ac06100693bce03092a89da7018495647cb83ba1f2a2aec61504363ada273c4e70ff5063608c80cc81f7184465c40ad815a431205cc2fb06c20dc47798ed3073e03ec0c6816f0172157279ac2170b460bcc9d8912e99bb331ca618cdc9e67144c98046ef8dde165a797c2f302263dd2796c36907653cae2b68e56929f046486f4061929e0182703c5611c0d3ca612491269e4f46747f0824923453c66382819101213c3e0d78e6301b13c2e1b582a09e0b3b2c8a0492b89ee24aa057c0af00ed253e23f894e9e0713948a74e17849a3ff26ddcecb227d05b6332865b0cc2199c2f6816d1f410c266dd83090c8e385a77cc56909a5379632b86590a1e379277bc6170a26386a77ac51106f13bb62d781fb0b992bc617a931f0e124fcc10685a11f152b9ea5e8af109e62b9a544cbb315113b9e7738f269dd729842ba8a589dcf3e3c0c8818920a900160c58004915b427c0c891aa8e7b0204043906287ef059c39e422783f622b4a8c804f044e0fdc111861b0c6d3b860428081010e424276cc56509a53b4695484d09d973b2c27284db24bd3b2e93084dd24d5320e2498c8289471aac33484a189461282763c567082912862508034915b4ccc0fd804f044e16ac4564dbd9472291c51d8f7d1b793b167758980820b041474982268983130496a403f9f2200fc2e8437f86a21a441bf4ec380aa089a46bc40303d5070646b81c10376071c8ad48d791ae06e40e1911a91af235c8854eb78ce2156c08c8fa488e311c42274eb1996e33b41ee8d109d572eec5fb840317c53aa62d182170b853a9679686989d434a0c90f860124f53a7e0df81c9223d3a76678855b148d15262af85770a913a660428081211d3a4607080db20ed2c2e30d8b0b067623c222ac61505b2085422a4e8b89b2136c89e4e878cb619942f44d6fa9762c143098d6e9d0b0dac5234e81841a1c223ffc4f5092615bc3ff438386060e0a73ec6830ae21b423f0c7e1073d2c7659b89dd02ce2c72458c3611dea22c24e0c66d138139e67a994549cd719ac80f4e6989fa3c62188c3730621004615c85f7002139862b88e0c9cbb16a44c14e5986aa056a59ecddb0fe91e063ef87810f16213459e412d825a056272ac2d307250c461cf83111af1394e1208ed705860a7a585cb0b0b9504b6018802102592c2e6e882210ba527ce19d949c93e32c2c4f88119172526664cc837313e53936975803e93e70e044f94b3d967a2aba724cc310ab2282a1b0c37106c127a62ab89e89c7707742fa4e378cca07b26e4c2171b9138be61584fd18610be60ee82f89c571f5c5054e278d861b042f885d09c4731c459887d71435368e6d18aaa931b263434f4e038232380a709c1890be90c2e787830a9c1b0dcc7554e0383ba3e526fec109030937ce38e854a9bdf0e04a234de987024c623b3c67f092615bc3b34de3824204a401a45df8d06177a17bc1b905ed370e34293b48503184c1404db7805e36da45cc55b1b8500160e180048deb193c37a443386a210ca0a8c0ed02a10d5e9be835683ff07fc45c48e781b6239a0b4c2e902d109d626c82748b270d342c9452b8c3214aa6e7c5611b9d22fe04088be839b07349aa4ddb81d6360a404c66b1011361e30c8d8698cf07f463346d39f0a1b4a6dec66f1b7909f6337827c9ba70d9c8494dcb8c322c1a6e4c6112951370633894749b7719bc96e40938c22024a6dbc01d2a8121c62b388709b67184ca554dab8c2a3702295c3670a55210e2a9884299a7156c9c64cc9999215cc6694da5839e3a7a37ac6570cca197437a490b8256048c4854da1859e0912391c723055136762888dfc9b334e4438f4d958912198ca4384b69b2307747ea4d8f8ae639a26c6c5131fb64e024b2c61912c936263bd831c973b15cc5ce4d71846e17824abc68b12ad35ae1208ec50b5e17326b3c8ed0bd524ae4958fa69a8715c47344c138c320ba4391852a98231a3c8af8f3f1f2e0b444b94c058cfe13f481b4ba9893655825cec1dd0e71045e3468403022d2dc61be81408c6b0da47428634954b14346e34a9d822652d2549c66b21992a462d18982934319d46b8499386e20d840c48dca90d3159443449918cee394a4c6c3110be925369c8940e924708dc8fe43bd86ce0ef2475c11929a9220e999815887b70f6c1ec939f104a529c41145df8b52187c2ef47f591a20a7a3f6c085282107b61a28347059e07b23f0d31506391f5634087d38cd64daa3e2c2170b81) (q (ReplayFast.packedGroup 6 0x3012371c68105e63eac93a8c7a893331dc1b2868118f218443538c7086cb1a041b292a5093236c21b2c6e3024e1a0434b8737281e0d94a0947378a4e24e403043658ad21b84786872902c21a0434c88250f061a5c5988c0900c20d9455c4729893654fc09846e398f215a489f4499a8b60f643f9899f20ea31e21f0d40916b50eee5ec8e3f162106067a18b38802f1a0434d8825263e3d0c627804510464c4c179885b100e19ac30885a51c163a9c10881810e6e1f549f981150aaa0eec371801709321ca427c83e08303011434d8825100e19ac2d28e0b1d4e08449f980f90776060440b5159842e3ba2376c6811dd21bb41238cdaa2ab100c2f041238256048c6e8514f94ce0912030c569004e445458583e906760884030514b9e862d5a5c0d4231701451e2ac946895032a0455f944116712a067d186e7842e0854540460584b2187c9b045278c262ae2255c6112556208c34082f309564c2a292d39d0573012470585a50d020bcc7a182110f5e216c1dd80f90dce1b8c9bc84990a4a149c3028d9b06c20ae41c85141a7de1c7a18ac48b0d020c52275c48b0cfe1a7c412866b179616949f98b0f05ea2e4218ac5a924ea100c2f0831509d543be87789f6a27f3dc4598511f8c2637522ddc7d50a9e16ea310c5a90c42101c2ee4a9b97ca250454d476788061d9a566d11f147916ee7b983d90b762b321e7c417079e132a89ec671295d1d9e27b8766827302cc09c402383f6008a0e9c5b303a513060e7936c87930f242604db7806236da39ec0830e7937f619c8dfca2731adc3598b0680971adc35a804b009a06d289bc671294d1cd633887349b0f19b438c470f8d161c3a353c5570d4d27461b38d8690b3274442c4d6b858635aa09cc0b10271008e00f80229f9b3f3439f40ff882203fa89ac671276144ce48a8b4e9b670bcc6d94f718d3e209498f87f30b4a3dc44cf512f93c215545a94a4d949a13f49bf50558c322642821d2632042108492e5033a086113c0698e4720a93c562a790331e2944b69e19468a2570f745e144ab8cd6169475384ab0dd544a651185551925320e6418c80921729142aa8d048bdb371ca2d890b0cb210b42f65127824e15a420a4bd7a1ce290247fd12711fe2f5a893c4fd09ee2f4a6decf7d1b7a44862aa8ce6a23f154451f4fb99f72290a88ec9e10ab62d3a88dca450ab633ba88cc4fd26dd44561f4947e9ab34b246ac511382ea04ec0ec4f898e123ba45cd48ff89e62f8a408c3670c3220440b4416d8ca605b20f4c1e911fe3e248aa5111a79e33aa539ca7319d5442e98b927c87f30fe42b8912ca20753046844fc997ee13f45ed4ed3a66651fa766c6170cea4be271ed49316a934be5e485571785337e4fb855917913096638855b143529ce2ad8a4093a327445394acfa92a3b4a3cfcbc30ab627da2c7ce3d1f9234ba16dcb6509e62dba10cc68105b6086461244b190220a8210cccdf159e086463542db99be2b3c61290d518d5086612c82f30cd64a9c1b8879f0f0a1e0c76682db25fa1dec3ca945504320c7c1cf84b10b1e0472878d0f11a3532e68218e10958f2b1c3098cb8a1f71404955882d0f1a07742ac8596a1e303ac15250ef8aaa2f1a875c50109f233d2873c5551a013eae34c88250f7e4c7c2d5940f0c1e172c7cb83d9041a3eaa872c76b26264bba86ec55f1be5436627c84ff1a3d435e1c7806d2471435612c8e44a1a7184c5224e558cea172472a50cd86d62682849ced72125432e02a805903693cfe2d58f3f078a11d24f4c9e913c615645b1501387ce404a864c5a122d1431e999815e93e7186c4f950bb81aa029284dc0c11b05424e12082c30541404e2d583ef2025378e7798de32385423e2aa8d02967b0cec59e85d2a1170d3473f5077890a11f45f0458183ae160283ac3e928b541c666582e3202141b61209519284141ae0a9814f10090d061a6838b027e0d0208fc11f2a4508f6349862f047a17a2642c42d044e3cfa0f7c1ef191a13cc64250659bc213f4a3b4a4da5e6293272ac4bf0cd121560e78e5490232044152434786de0e9caa343458cca195c1a388550689418e2b99098a0c316bc6f14271858609c242aceed10a9417e1b992d69e8f0f8c7a3505b8942153282ccc9d09ee323a82bc55f0d8935669e38d58a0ab04c42379042a08f056c0ae9045809a4aba66cc15702b613442888fba999f333c66c4905920a04d2821c49b0ac241066f981010a9540f61c583aca06f02fca484c1386ce304a815c6770d56126c334501f88fe11ec101435781460d5a809c6771de63d3a808c47b0906035a805d3ff108d3ffe2a286bb0cd13ff630c86368b6316cc2d84ff58b0607442a54ff39f0a3fca485c5690cc6242c26645b18cc616c46f184cc9fe703eca074ec385423b0c1524fe980324d9a07dc0fb1969240648084cc9fcf19ec2a8857128f10f4623383d093d3156c4f44fe583ae035a7ebc5751ef50fde2aa83f69fab156c87d4fd38ab6154c5314f9b86063e6a744c7091d124b1a7e8c23b0f250186091806089730e2c06b430b8916046418584b8920715cc27b8902925715cc4954fc99c7a156c5354195832a0a1a7d3cf8f14553e8610693c0999b154c24694b728a9066e47186f2832f065c009819a998333346604ccb8d7e18da664ccc90ae215d466547398ae21ce231acf370c6a) (ReplayFast.packedGroup 6 0x4f74340869b104a4c7c7a181130f060864573903b1c5d08660c382f309da371c1bc848924ea086428084f91a950ae6089869706d626ac0308c0b05721b8c01342b9a7ba185c34086970cd63e2c2d0835521261bac43984a91a41011615c8045002e1264255869706ca0d543a94365969e4474340869b104a1efc5a8843906c912ae24c82b9008a005c627820d27ba1a5c1aa875309561f5c18ac6810d36208c3e4882b0eae28ac5218315147512ae340869b10561d5c1bacced195a33941ba85a922a9126615c89a7002d125623f8026887351f44cb4391949229442018a2c86eb08dc67643658d021a6c41187c910561d5c5a78b5116820c545ac42b9802e0ae40228e3d0c2e1a0434d88250cd62d3c5a8893905f62c8215cc017008a1a5c62783650a3a0ae21b2c20d18164f7434b947f041a0d54121925708723f3a022c0450a1a0ae634b835524ad011615c8181008a27845aa81dd257e2c8215cc6810d36209498f86971e86044c15c82db86aa07ba15cc181189e083400b9115008a0ae451d8cf521f632ba15cc6810302313c106801727ba4454022869b05e6208c33582b905b60d946858cff0b52124c89a43658d021a6c416878d213215bc87d8cb085b728ac51f8a43147a16a43ff42b98d020604627820d002e4454022869b104a4c7c7a181130ac21b8439481610d021a6c412878306c2282c60d90fb186101160228016822b37447c54045a0ea149a00bc365008a005c16d86810c223a9c08a84af0fa504565af84f9168611fc05cd11916be13dc5b140178d021a6c412931f0d2e005c7a1910b022601243718ceb2ac64d1a024d0d9198101161b281810b1e12640228b57223a1422022c7cb0b0e01143408a7326150116340869b104a4c7c7a18c4f008a208c98982f310b620bc3c788070f0618442d28e651c1601246d9821109564c2c3d781150aaa064c15c84950172397c36f83750eaa1ed41c893612972366a24cc49916ae12642c7836508fe1a048998b4089331a040c0869b104a313c1068187009220bc3c7878309320dac30c87368b1f0d942fc858f13d214245ab458f8bf20d940c086ed0d02163c98587cb9a621f5c9a646ed8d021a6c412804926be26ba2fcc5f916ae17e434081810d3620bc3c788250f06313c10686ed0932183c1b5873792da30ca376c5f906ca1a04881930a8bf3061c1b286810302184402485259c7a1f4a024c68125723994024869b104a201c70585a50c22208c9898783263e0bcc7a1821126161ebc255885b0a4a125424b88148b77049c37187368933126454590d516511266340869b10464c4c412931f189e12641b886ec8933510448d43658d2e0d54340869b104a4c7c1b28499143e07bc089914a89331a5c1aa8365102e13b409390c71df10d9634b835503020d94286856510e217e486b87d50d021a6c41287f3104619ac73284991ee20f6417d8e4113b61554593436583020d942dd8b5727f21a0434d882d0f1a209498f8f432616044c50385111c224d349a98cf70f9634022ddc18106ca1a0434d8825263e184473285bb13b90d96340869b10464c4c9588825263e0d9451183770dd9288e5c08b6e86cb15a409386810d36209498f86111cca0d941ec85bb1c0e2d54a9b9478943f005c50ec47f0d9b2d0427c8b508bf31434340869b104a4c7c30885f916ae3d0c36687ae8bf318442fc8e451865281e3408ff326a643ec9a64817902e005c4eed3ef0a11205e68484f719ed142630887d486cb1a047b88e650e2a0f6470341ef8aca143486384d283030d940f781810d021a6c412931f0d2e0d542848c71102e2a9459a48178d021a6c2848c71104a19ac24584f30ea6205c2ad89dd15e2281a3a9c51724ad142630b850918c61d4c27c8c728ea7143492b45bfa9a6320a0c0c18106ca1a0434d8825263e16fc59c8a232ac6321a2dfc611184a1f520c0c1ef06ca060224cc5a50b7e512c37541818d021a6c41285650a1a19ac0c081131152134c1ec8ea7225212620c0c6810d36209498f866b03023d0c3088ea713ba1c7c1ec85551c822cda0f7c1ef06ca1d4a40bc6810d32208c3e4882b0eae20943df8a1d166a2cbc599881725d92876340869910461f244158757104a4c7c774820d27ba2874ab18c6519022a046444a1d9432287c50e831514491d4e3a98b310d024a9434c882b0eae209498f8ee9041a4f746318c7318f62a062d484031ae11d4e34092a51501109e416878d10561d4c2c884df084d2a0634c88250cd64fdc24ccffb0e3d07be1b2849915021a040f78699104a185c59893f7263e07bc340866b05e631c449c8aa5aac6287a540c6170a220fa477a93cd222a3c8c8358fd924ae47c411b9058935f19ac982449986ca4fdc3408c790c221f4a1b2c3650932269e23f852692731efc245899721924fca40bc3d9062a41bc59d449989320d9440b86970dc61a042538abb0d3220943f98c79134e318a40bc1130d021a6c412931f1e862cc224cc36509321a5c371881710e22aea40bc68109321a5c37188170d3220943f9931f1501205e63887378ace0dac0da809f154a14344d78ef88dc7159c28b8e591d1e06bc06c859f03aa398c00e814089331a04089812720962cca1b2c3650932149e34b802686cb31dc24c868106ca07bc63885570d4e149c63989391616122c6db86e32a6e)))) (q (q (ReplayFast.packedGroup 6 0x3e742348f6119722334089807f025204846e885cf0cf644bc36681968e5f2dac0b389e4832f005c34c8a5d104a271c53f8a870e5e059c0cb4cc18b3e50341d84cb38faa2fdc2808bbc990f2d242808b829907165c27c8fa6987730ec280947099030264632cd5d02ad315636d8ba3080601aa621cc2b132e30b261dcb6d09f22d1a60ec1d101ad26b64d789ad018209a2606cdd3180b426c1344a4d949a51dc7bc8ad69807185c2d7906d17412e9e3578b99896e51da5cacac709fe51da5c0c4ff1ef12d8e62a8aa89107167c0ea8882966b37442514b3381a6113a594d0d313952b9e43c8ff9048e403a54dc55715a528b6a348a2d0fa5292e52385551a0d292654d8a490926292a567caef15ea13bc5804aa5842a0d7254dc48d0916295a545c48d18852a065408beb0d12300a540c68b0d1a355252ec83d05922aca078c0f1090d248e201892294a705040ac491582aa2452526d4770c263de468249938d0a1a0c6a848019326337220dc66d100109be20d826f209116eea078f7d0b7528be1e59082945b19f43408fc883030604a34403d973200f2511d3511a31287e2788a54870f0e1c50ec38106ee302246bc99917461b6c46b806a940f035496743d78cb2195c1eb47e98d561fa2367c6870d9e362442446db8db60e045ca8c0c93d333ac30a8ad2935f37b41504993932626bc69c49dd974e0dcc1bb8b92912b3c7c44a49af87ba34524c9c3dd19e1260e99f854c8c03499490d860124dd25be355905692db156467f435d8cda4b6a12fc6ab206106e60dc81bb04be3c441ae4807a52e201c91149399ece108c0f541e983d23d9a207c40f1fed245678c8fca831707ac7b384210836412448a818b21a12456870842121c507a6773824903d123de2b292e691cb44ac5e5483d907a23dc7f7824b239520f68f48e17237d205e06e934e902b33146ab8d3d09e2338a403c601253d1ed64038ea108421ed2403d02f2012180481c440f9cee103a3ffc6630cb22b3a009c705002602423e5d2a1244a180494c47b5a52a4a1c30092208f5f03549f647558aea1b42129c74b04a51d4e3bc89568e6f13cc27f8cae8ddb1aac2b189a08b2f165c67941818d5e060456691470aaa33fa370d0ff1a0517e66398c6321fe31ea2ddd1211471165e2aa8a3a8b1f31d42aa8a1a8a1314244f3855313c514262ad855516c113ae7e98d290aaa293a0cac6af27a60b641098194895f19fc67a43bb89361ca41e3854a83df155451f40619556384ca2a4017802e2f3c1dd8061134e07bc00b89f7161e2f147ea8bc283df018400b8697161e0d545c8883d03dd0eee1dd801717950eee2c78061002e165c28488250fe6267c1ec85bb077612bc2758bc48b77153c2868e4109a6049c87745978b2e0eec5e2867f122a11fc5db45978d2e14342dd867b1d4e0f6472090ee83c727f42aa8bec80c3005c2fc80610a9e34bc66f81e320ea049c370872902c24a8c5d28b0f1b462e42030c0610b2e005c47f4597802e17e40308bc3161e2f1434f88250f7e208c33f848b132e0f648378bcd0b5244f45c84061802e01845e484f71789018600b85f900c21a7c4fb882d174a2f243c681dd0b2d018634b9075254651a430988e500c22a5a2fcc0170b1e34bc66f8127178a19fc0f18e111c0e13b41ec8e651795078e0f18bc88b1f005c25d8a928a131a6c33f8a9b28d912ee3088bca8953275408c8aec857312a438d4017802e2d6c34082b90d36209498f944115bd12ae67785571a190d8634d945f1b0d0ae600b836105721a0434d8825263e163c5ad42b989561a0434d8825263e005c15c8b5a8957142400b8b5b189e0834340869b104a4c7c34b84bb0bf212acab18d33222e302c9ee82d506aa090c39f46e391260aa2255c6e3002e0d84340869b104a2d6c2fc86af0976186c627820d0f7e29bc52984fd095629722fcc4bb0c361a04284869b104a4c7c00b8b5b1e86044c627820d06c217e4340869b104a4c7c5ad8f430f0629140c08993186d1b8e1b0801716b61a0434d8825263e163c00b8b5b189e0834340869b104a4c7c7a181130976186c2fc8361148a34340c08559281d17e628883e90ba2198c26744bb86c2005c28484bb0d5e1a0434d882d0f1a29146868cfb03ba13dc2cb458f948a558c67744bb8d021a6ca2f8a451a1a344c2ac8d8687c3190c25d4361802e163c28486810d36209498f83e11d8e1e0c0b08361186d12ae24584ab132d163e00b85090d021a6c41192b11a1a508c67d4509802e31f2255c7af07b212a62d085d0854f023404482a6893316a430f89828873186476f43799616009a1bac6af1b790c5636186c1207d056e786896e808b011427f84f916bd01165a284f31685005e0ad8045002e287427680b9062a3d8c1bc94e5024204a445e8dd0862b1404a0242db983a13e461d42058d2e292427c8a2e82b70b6c00b804502b6081423f831486cb13e46724315989e08349ee86810d36209498f882b0eae0dd4ab1831485b7005c022815b040a1a0434d8825263e0ae67a181130d2e0b6a102c6810d36209498f8f430226313c1068205149a558c10cd37719d10816276818107d2367426786bf2a4906068758caf09ee32ca0adc68103021a6c412931f1e86044c627820d05e60114276801710461a5c15c82190dc60d540af815b1126081210ccc4f041a) (q (ReplayFast.packedGroup 6 0x243a01fc05f022a0d3401f83690cea185c7c58121090651fc60581c50fd241b408b865719560e2c7cd94f702863f3a02fc181007e017ca4183e9270a3e5c30785ab12b20804a34405f807e445408a805f007e0ce41d383a503020e2c30b8f8b28fe302c83681170786198c32b85ad07da3e6c6ae856b25c2160c4c1433d8cc6197471b4339807e185ca3f8c0b20da10dc4704201a70a07b68328a9280bf4f7402f8114838b185c7c58c0b20da08020c0c47f007d017e1a68181067d00fe34b8027007e0ba402f41979972384472083c72065017e08a805f038a065c9ee834d0c2e0c5401f81ed074a06020f6c93d075a320c1b78338832f071401f811527ba065a0e2c05f0d2e32f402f8b9527ba017c08a84ed007e0d3430b8c0b05da0b941208341038a167c823847d139a37c409e8df30b0907162a78a92807f1a5c013811503da017c08a803f038a13b418a93a51972320c5494339a7ae0d941fc8cc90c3e353218ac6cd1bc107161a681c4807f045401f82b986d24e0a01fc69700be32f408a805f09da0d349c186c10d86167c82384691aba04f466085f1007e431c713405f8a4e017a095c569025606d2156c56706d2241202fd3dd00bd03fea7d803e80bf017c17480fe83030eb43608f8b1ad6080207fc11500be03fc0cb86170ba60d341768ed11f76060426184c902bd06067dd867b0d32209492b84bf098e33646ae83bb03024c7c64083391395065e43484691ec2185c1568d6b068103fe07f947e82533dbc43a854681ff065c9d4805f05da0b947dd82411f9d017e9ee869700be04a408a80ff03db0d3415c41c58b261594286886908d20ab466088751c8103fe02f8115032e0ecc07f81c5076207b4999833c83db1adc33a85cf062a198c332814703d90cf62638157067a23820e2c6571f1503fe08a805f032e4e941d986c30b260ab41a28f9d073232e407f857b03890ab62868869197252320e2cee123a648a484e921324a2460492a80df055a116c0e2852d113a1da21e1c6751c5217321a2ca6704c90ce69c8952716c5017e34b8027022a017c30d836705420d3460587130779017e34b8115032e302c133805f0a3a164c7ce8ab313960ce49758e4d02fa0b7a19cc6750b9e198c32e86650cae07b46ae83b10a7e20f40a182de822f0d142e6405f822e185c19c85d10b5e017c1b38ac080bf19d408a83390ba2199432b865d0cc6065c0f6813d0672174432e86570cea198c08a8665032e07b42d785ad067e230c1c48f9d090a0f0c02f814710790f0e2a4807c80bf017c01a8963112a51a219cc339022f0da408b43398c2e4ea419c8367181a0a8219fc34d07610ce67268115090a3eec29293eb07860d3433a83b102ae0e2419c833f17e6152600d90768a4b3eec72681150cea0d3435592eb0b260ec40ab817d07120ce419f8bf300362f84232854886cb19ac7da42b986ce0eca0cbc34d022b1a5c08a8129002e048415c93dd032e34bca3d8a2c8573005c15c8121a7ba04840b442b9822a0ae434b812885734f7430b852506ca065c9e186810cd61a6c516904b104a51dc5b190650f7e29341ec84ad057114960cb8681272214921b2c1150ac6005c130c6ab1d99065e08a811706d2005a094d115004d0486a1d846b04c1045e30b8675283a537a08ac11502522f0c08a8129002e065c29585e70242045a0cbc5f327ba04540948d35032e2b4a090c3651959045e00b81210be64f7408a81291a6a1a64411931319da08dc08b8cda824317cc08a8129024117ce08a8129169d04860908ad28bcf120c6c1947e8253179c27984ff022a04a45dc847f11fd179e2f3811502521e7c31f811913ed179e58781298bce04a4605801713a24e422f3c129022a179c88c911d28d1179e0948115223a51a427f84f308fe2d12094d3dd1816090c00b86810d36209498f82f31eea0464a2089cb05d214ac15188e0822f0dbc1fd4115a22a045c00b8367022a04a429582e91126179c1d7836f254613b434082f30d36208c989831f025e3cbc0ac45e7802e045c0b4852b11260ba410593dd02520d9c08a83af0bce2f245db8bcd178e1d9c5e245e786de0b242f3869f10464c4c412931f27ba336c11b8cf91a16340c5218da703123d0a094cb0f022a30ec00b811702524f741058b4116b22d4c3b38b508253045408b861b002e0d9c5a393dd0a5605a41748b8311260b2411b883d07fa38d42618b6d0ba2100c37a892682431a047a99440822f04549ee8117024217cc09487d50cfa1a0466f8cb28fab1a6c412931f2882337c3e945f3822a048408b93dd190e19f49f787d28243045c09085f3228e272a2f9c11515b1048608b81150be61a7c99081208be7045408b869f104a4fbc335871e822f4f7408a81170be62b2c08a85011bc117ce61d85f30d9b140456345f39792342ca209321273d045e563869f104a4c7c9c886cd10561d5c9ee8add152e19f411b8ad5022e100c2f085f315bd1b36a2095271721065e771944082532b642808f850faa2a52090c2132882337c6e04115a22a159400b811506ce186c4d0865d0b9904560cb81150aca03b47dd807d0a1a1b3208ac01700fe233409481210229065e2b2850d090a065c7dd807d0d9b04a42694197802e2334089850d1f3a19ec0cb86cd1f2a30b44e3c4f918351b3673c8a5d1551065e00b88690a1a) (ReplayFast.packedGroup 6 0xf0ea2a8a9d2ab908ce174820b03ee460c893422f8cfa1d9c174836503ee08341b7867b1af2509c44c88251046118c3f9931f26263e8c5ad8bcf07860bcc66d928127664aec2e3885b063e08cc117804701ea169c315880f12ee1b7a3b3c5b50ebb08941b247518c2a2a9239bc1671085170e1ec85c28e5342242ed90b08d9b498c2ed91f486170bcc18541e383c615642a889fa8d8315cc52b468187ba2e0233ec67d078e08343f28611189e2f3a33ecb0f0d020f1c106869b104a1fcc2dccfa316b50f1e1e3811506ca31e45ab8a411af2163e2138c32823b047418f4427904a20bc98f87830f1e0182029c053160d0f1e1e3842712b64fbc5aa8ec116a1109e1e386cd06ca35e4360882f0f1e163c6bc882f0f1e20946b18783263e109c33e806118ee31d43a88c72884f35e4412931f105e1e3c41187830cf61abc33e806123f21c2463b81130b7216f4708913d09da1444639842718c519f63578c09186207744958c2c8b1f1ca459843c78d9a0d946bc8825105e4c7c3c1878f0e6e2a4c6bc882f0f1e20943c1931f104619ec1e385550b1e19f403081c5185d0f1e52289e1078e282a39bc61116b631f45228061186d163e2c78b311b5a3022394cb551c762c82366c6cd0ddb1abc4ad911c8d9b35e441287bf263e2a4c3088b5b19de291408c830d0b7a3d62360ca0b1316278233ec1c5225d18f628f92e886c319ac1b0863d1df918fe2da8a228c43158439445f98d1218820f7c55103dd17de6f29324820b040c08245ed8a2217b22f9c671101517c633689c28bcf186c59e45cf86d63e0a13dc6af04f5164e17488108617156c18545838d563ffa2a4c6711e6914fe3428d8e84e309c41a54527836a04048c143c78b4a0f1c753452589fe4e2a25fc4ed1eed0f1e1ec9136878718448ac8bce86cb0d941ddc2e90c320fec1b79463284d0e9e17482b886cb0d941bac3751282262c5544375950a35e441287f312ba2d6a1b2c11515b604546bc8825263e2d5ca938c32868b40945a74341a6660ce60a784d285b703bc68d4219a20638fc71e4205803e090a0f6c61515ad04f616d84f31a3904a61b586ec822f1aac786849b1e9d04569ee803f822e086409489ab1616302c7c5861b007e045432b86650cc60dac849813d16960d2c34e82048253086488a947f025208641f683d9022e3e2c60586650cae0d049e181ed06710d0633a8db70ac63ebc59a433f92ca302c1b586171b96027c6f543398d3e25c489642198a4e045a102c713054108063318f151ba104a64d3811682471f4c090c67f0cfa266a029c0531359045e08b803f0d2e445409481230cf630ec34d8825104620bc98f878325621e3c09087cc832b35346674123822e445433d8565025213b401f8d79104a20ac411882f263e1e0c3ab92b10f1e06542fc8123138e08020cacc7d024630da094c67b0d3220bc3c7882d0f1a208c958882b0eae20943c1931f022e445401f8195040a17e4100812904321d240308a3e843330c4a5f8dc2840b31f45228d0d1c7630da0cac67b022e159488a803f038a14340ca4201985a28ec0308b50832b1a6441187c9256220ac3ab82010bf2048c0ca42018402048c6238c5d184e4c74628420198e6329c636931d192d07162868196832b30b461a90ff1835048609084f709f2308c0308a32824304842fa80611ef6163452c4121988a140460f4117822e04840c0d3710431048633d803f022e1a6c416878d0242388c6728ce920c628e2090c67b022e1a6c41287bf270a0484a40899682532d5483189e0824333d45a88cd31475045e33d803f02421a6c41192b1022e06046738c2b19ca3f5c094418189da157c094812308fe0b6a094c47f1575045e09084f30cf600fc34d882f0f1e208c95884ed022e31cc61681230d86186c96382d5054211fc12a92470089048e4718f7a8243045c33d861b007e1a5c09083750246339c0948c2b02ce28e2091c03f0d2e0dd4711869910464ac441287bf0302048c1ec85d10b4206540e2872f1fae2d4a0e2c69910464e2c524913c82430484a3f41298d3220943c1940f1c4604a461541958d3220943c18195184a44742ad8aab1415065634c88250f06503c711812302530dcc6d18e05267617dc5ad41239c562c82090c1950d8619ec34c882f0f1e20943c1803f024204a46128123185504a61ec867b0d3220bc3c788250f7e1e0c01f8e231886048e08b8c0b258e0b5423f8ddb26663934729924f0245048633d8121184a446c7dc855b0c3e54cc505412187b21a6441287bf0f0612dc4cb8e230912191c090812902c22aba0cad47f022e186c605819505d6360c6e54195855212146c141819ef2265c5b5938b14ad048e9238e0513c605840f44121941e4e2c5924117a8fe0f64090938503da045a090c47f02464e140f68121007e4e141b794690d3e20bc3c7938528ee4e449c58e2319a2272a0a1c67b0b75048e090836f007e19d430b81810286048a0c0c697172a205454994270c3e3ee20a1c36d12dd0486090947e82471a5c1ba946928ee4e449c58b28822f1a7c412931f0f7e045ca3b9391174e23ac323944d139504867c586650cba19d432b8bf300a2045433d8617275200fc83681211c4a300a090cabb172a01145718d790fa6209441787370eba1e3c0ca8204822f4e14a34403fa7ba00fa02fc6630246))) (q (ReplayFast.packedGroup 6 0xb9414992d085cb0b9434b86750b321b9c5c542e585ca04542fd86170cea16646fa859b177e2ad23bfc61f16b51d565ed8b6728822baa397c879163516a66148ce315a22d342d4877e8d2b136c94840c98b5a1742063c0c7019218c2299ca1329da27b2284d0210846498a1cac4ed072a2094423869f16ea2cb459f8b7f0d0a0dcc3aa439585e2142427687831ac62f7c1ca94e30a662abc397857516fe279c5b0898d03121a52299cb250aea2c9a1cac2f10a122c744718395165a2c8c4ed8b1f164a2a2c59386950a6621440c484211fbd2f7e6b1878309da15b458e8b2111c7383455788e313dd2c7628485bf163a14cc59b4005a47a46148d592172456001484f41fd83fa098a5e7c0a31d792f264098a8903ba09725e2c4ef0cde52825dcc6a10d961b325d3c8fb02292e562d585cb1b0a30421fac05d07ea143c0374b858cc617242684b8386e6509a199c6710665255616c837712a92e062b383c6952f32846b68b0118b22a5c5c24b6da46a40e412691e296cb0d54559cbb5247924be8f8837b86f6496a3d8c0c503a22acc01a40af808e24bc3d487ad25c61bf405787b0968f3fd42bd4b4585461fac4944b3d8a3e4b3259ac0f51bb92ca628f818295cf11a43a64ae385e643947a141f5884607d24a0c42309ba07d60fa88e6888f147c22348759dda521241bce1f1c3a1b123d0c7952ab1139e3d08fec8957086c2738e708433086441b8ae709562b8c54b8e3c906f20dc9e186ab04324e142a78ecd2206250471e4837906e38f23a7c74f1fd920de2a7938527861aac76691032aa20d3c69782f315c60e0425582190436096441b421995c621d4594821910492ca6aa881810d3d086698f95511c7a1c24106811504311f363e68846960b1a44a784ae7aaae31da571cc310aae30aa43ac875270a153c71986ab27852b7e8748fad049243b256dc4f11ead0d5e0508357274208aa0dcc1b9078117ce24681190be524c62b2893095b319c4358878b11020834221883905aa095455443098cde0c22569d0310d890f863b083e0959b159c1b4852b2196304a565c6710e3d2816070881890f3281408c8bde907b21e441e46a38d4636ea3c8cb5d04262b8204bc791012d2b0606987eb090d2aee2348fe49567198c332811095531864785496d8cda25b2550c0851541258e28f857a92a7258c547425f844a028c76a40b7a196088a051c0a3016e085c54740a3816e2c1200ac021006200b401986ab002a030c12f83fd00ce4edc050852901460e3c9a287af0e26460c043844b0732400c4a9933704d64f84169884117c214bc9d393e708b61da212fc6b30e16509411f40c380fa030c9a2825e954b1ac49e287d2953b1a1c18e94ff263111d62d5868f08ea25cc06a82d125ca457a197c32f0e911dfe309877e92b708341b243bd92b60ef254dc38112ad12d63098259096a515254bc2d9042606ae14081ab2a4d2a5626c84e522992a0e289860280c31e3c3ba878b00c129fe24c8b5a94f331bc66a8b4d146e30a40b3c1672151296663783731851256e1fd8354872b2c8c5968395164923ee110821f00691f9625b8c2a84e3195c3328271197d1b9e013836c8bdb185c25f45d7a6b233c22e7c1dd062116c6917902d049647f225fd1a5267d10e60f48a0513ae27bc52f8a3714f2084c201823723791046670861f19c509763738b3904262afa11dcc8511f504fe574821316c902760938871097e097404e412b80ba015c583409d94ba21c409384bf0b6a0274288836b0ad204ac09f88b5265a06ba09fc56909a210440d7412b90e2049c52e84bf0af60dac52c85691e1e04fc0ec816106c218442288d0d1b4e33ea04ec09d06d610e42b485cf0b6204ac2eb81d3047a08ec31685ed202a035a25fc5b5058212fc2768e1114b20d8225fc5b50582256c3f2436186c212fca34495b92b6085454247e58fca3c822dec5bd24fd2976117801694b338fc38a4a4da02e40642968fc69493105c2074a39871e0282519c6711f49283e10d82f50b89271e0938930928f168c2f04879938e21e44a3824715ce13747d949479fd613747d8487990f209341258946938f271c26e91231e523eda351ce8b1e0910fe1c780a1087e096c62a86a287a70f4c99f49d1a3c240d41249204939b0b247ee829e93973f6c267417da6ae05f4648854c938f2b9c8e442b59dc60c32137d0790b95047e30d869311f63e5c2d58c85023e27ca0f9c1f3056a1fb202fc3e900be172a0f5c26f05be107c0f546c18ae21b024e1c6631c2a3bca274c57309d126b62b2850d1bc63bcc1f384ca934f362c6e84585a6ce0b2c2c2499b8c2e539477a8f2320c125de30f8613291d1bde349906f27ba3cfc02e86f689d31a149e484e921fd25c633f8b6e92db19bc3388b648f03213ca23473786e615c439b81670f01258e577811913ad24ae10b82151505249e10b92f0920b15cc3428e730de523fe10b8a8c91d7085c10a8a8691c7059c5bf445387a6114a466c3692079230e1ee889886bb18541ae489da016370a1aec21b06b909f6245868904f9226627d8683080615cc0f3487595362b62408c5b51d61203e2ba930e83df2b340f7896c90170a5c1e3412b813e04aa04ec569024e02723eac0d101a618c22ebcf470bad1f3698f878307851e7e10b8b5a8dbf1954880467d8af607622d3c033221d) (q (ReplayFast.packedGroup 6 0x450c81090a524c62504936405d893637c202bc02b00363d34111405593e20c32009c11906110046008845b08c64a22008d28508ba4a4a002c47f014e004c32a850d0c2e195c2e593a9055a001402e83d90cf2196c6f8851909da0d5474980110d3e209441587bf0eae01547bc8cad19da33bc87f8ce480ab32c467986e11a09004633a80130caa185c32b85cd014e143423f85cb27520ab411187eb0a320f6410684ed16ba291c2828cf0800b029c28c847f0026015401386550cb6185c2868df11d26195c2e685cb25d64ea4124867520da0044a9087d51b0605fc0908f9102ae211446880571c6a0a4c0024121814e11fc009850d020f185c04cc6572935004602a847f23e2029c28c8013004e195432d86170a1a37c474986570b9a172c15683f3078a0ed4479867909da18dc1bd94291a2e16ec92992170022496a02ac0a70a1a11fc30b80130caa195c2e685cb25d60ab41f9815f002e4ea428c82490cea088c3f58f91148e055c08387f70131004e23f8617014e143400985cd0b960ab49d483f300aa04840afce7f266d048602e834d00290156053847f0c2e004c02a81210a1a37c428c824902ca19d4334832506a90486053850d08fe185c009805511e602846f886750cd21674053851906aa0c9c30b85cd0a1a11fc2e593a9055a088c0138153041a092433a8e3505360a4c09089151d09048617884ed0d3e209498f83070729015630b80130b96029c286847f055a4bac9d488f30b9a1464124867500aa02840138f9102ae041c11180571c6a0a6c149828d0009015e2ce80a680ab185c00985cb014e143423f85cd1be2146423f92eb049219d424a8f910456055c6fe86688027029c286847f0c2e19742d780131bd601542b390cd044501562d585af0c2e41b423f80a70cba004c124805500ae041c0ab805d0cca14641aa84c11c49017628686171bd619d411183670fb90156053850d0c2e11fc0098deb0b5e054c02a80a702a6051c33a80130b56017419e801680bb029c089850d0c2e11fc6f5820d0a3213b49ec94c500ba413c678405d814e14645ae4057814e143430b847f002637ac106865d0cea19945f985ab0dea16bc2d685a11be21464276824900ae017401a8383002e2a040af81211699057e0908cc719aa28dc2f98bc082431fdc0c58a4680bb16ac37a805d02421a7c412931f117a3a94186809187fe219202ec08912be062c44240578cca185c6f585af0b5a37c402b803504023c0444a8a931301015e088814d00ab39fc111401380ba029c28c86650b5e007402b86170ba6088402c85ab20da006c02a84950306057c712859d0c2e16bc2d5906d0ba6083423f80a70dea197428c8249002619d42c3847d01222efc31981c1013227d44398a348383062c4538a47177214ca048c39907aa185c2d782631dc216ac83685d3041a1bd431b83b10c620534155895103820b7c0c58a470e0a02442d885330802205a16fc5ab0dea05344a88caf122a1c1404885b1146a101c40b415f8492185c0af83a3074a055c24281e50c6d057e30b80a70cba19d43ee405d814e146402b86170ba6088432e84950cea0db43ee4057814e146423f8027014e146402e80570b5a11fc286920d003a09242ce83d50c2e37c438e81150b5616bc30b906d0631029e30b80a7055a195c9808617014e0ab4009847f004216ac20b859f003e15942b3824905be0454a3f8ddb241a05640af810705ca0d540838331063307a452342e58a560d34836843885bf185c05382ad002611fc01085ab082e167c2a78249044201742078ac71526345c20885a8855b544c2e640a788fe185c009859f0aca159c35a8485049219d46f580a70b960ab430b80a70b96004c2cf856508fe0fcc1e292eb1bd60834242856727120924354837d06a639342908107030a0b9416f89990a1249b2172ccaf17463b744fa8a191462277c2ba94b2855b0fcc9d482231c9a05640af82ad06aa0cd419483ca85bf24e416f40a788fe0924009859f0ace159430b8deb0cae16b498085ab082e172420780a6855b3c04a1d81e507f5092623f80130c2e19d412485cd28fe1974332865700a221a45f9424988fe013c242807c820b41f484482491f3d02a63098a92814f32bc65d8b4114563f546564013a91a02a4a2481d70142004c1fd80a71e2e0b9442840a98cea004ca2481d701421fac1fd81d5017e0cec0538f170c2e11fc31b87d50b3616642f3906f044205c40ae8355110626b40828f90814f004ca4680a703ae0fea053c0132892185ca4680d303ae028405387d50dce18da053c6170cea4f7483786030d1e4e8c42f8b9504423cfc285832717e5004e05380130b36180a009c0130c2e1614a4687d50c6d029e00980a91579004e009847f1e2e512430b86750b3218dca4689a903aa166c05083568027514c0e883190faa4f74837805d055a029c068847f0c664ccc99b86f712e6004c1f940a98b32045478b861710f20c64a4680d101a6074415680a908fe05c447187d505ca18da471c47f022a4cdc83786f700ba25cc1f98d4f0c66004a43cc6170d2e3c5c33a83190b0a11fc31b802708fa21041b68ad290a3166433a8b8b03aa4d9c149895927ba198c1388b648dcf185c33a85990b362e2ca468e1b05264d9a1abcbbf208d0b9623f9449022a0b944a485fb06ad0b9608a86170cea) (ReplayFast.packedGroup 6 0xe2425c45099b52217227bca4718fe077468744f3a8e60aa2275c6bf135e1afc6028b0689cf0c1c5aa41db83b6394222ec45d16a9048e0ad812289a7168c3a844c18ae63baa257c23723f510f624d948c884f10f47ee8b6c880311cc3e740cd8426085c5d9891b019a2ba215dc06705750c2620b93390e0d030e10b83088097012c06141b3836621ca1d5c3671d750e961b4934085bf153c2658218856b0b7c53641b39b423f741d54197962e04644ff419590820eba093c4ed024e0654022819709da049c0ca804506ca21a4234836d03ae0ad40d98367074a202c1d742b58cbe246472741b3800a08920cbc36d10d2065ca464045824e06540d98045000a21c41e3820d095d06ce0228f510cfe0654093869b036618440028871148231e42c78b56836731f4093819516b621c45228427186d06560d984f319de06540d980450c223d420cac1b309e606540228d371a623d420d9c697032a049c02284d31526184467b4195800a049e0c080498366044c093804919f60b2415a40498366049c022804905924bc2024c0490366044c0228195080233da0cac7d31cd625c2024c0490366044c08a820d032a0ad627b867f056a2d520cac967133501260d98113008a065461d8e6b0c22012408a820d093f479c18641b3808a06cc24f850109ee32bc1e3820d1dea12be67d92f119ed127e0d98b5518620d861e3820d29d90c261098af2836706cc2768ef907b201141848f5106c233da184c0450612100627b8319a6a63432184ccfb138233da0d9c4ed1b8e15a4022811520ea083461d8319062a0dac0d9849f093a2e9a024ccb50a021302022c3090802012423f8044809312bc184840108fe38fc02444d388fe2052200c30910e2139c26984eb0cfe1a6c41287f30802242a275c4d309d6139c71f89e489cf134c273859689d7155467944e789a60c2427c84e709d615547c790e712d6266a273c4e709d7001427544e79f4e2f5c436899a89a713b40cb83090dda001453944af800a0c2618481ef061213b40cb8218861308642768639095e0c22260d407196912be10c84c1043241d4a2d8e21095e0f647538d088983154428084f7195e2ea4679430983de08642a784ed032a049c26984c10a020c22260c67b07b23a9c6848115041a2d54a768c30892b09ac0f9447585e652cc1bb89b5048e2a72238c6b108361dd453a445d8e1230c222dc3fb18264d149c44443aaba0624a2a443989ea5282208c36b0d7e4f521aec5a306b9103e2d19159042e3d2a200c2c91f450fce16c82150e9d0f862738cd087ab04641e5c217061a1b5c1f08772878b19c422188810d620b54106878b16120a82172c00505c90ef63f982171a490ed63438954847708ec7cb43b19fb22732181c30316950e9633b88f6874716cc7e843958aa62bea086c1cf0219056e0ad8218816f193480386b30d6e1ad4aa280b7052a50f40e786ab20f50dee0a98914868305541a041178cee045a1b6c5671096271a1abc3530a3218d213cc55904ee09e40ce433d8d0a122c1b987490de6176442385b727fd09ce1c786ab002a09ca192c00519690c663358aa4861313dc65742818c2e0a0212bd431199508d64ad94ec815b095c30d8235015a0a0683793dd18220f1423a423598622d5498886570cf21a3c7c5803d041a342c11a833d175908d6384876b2626255a056c31904ae2d54140835508323f140568bf71a96327411a85131dee08341c78ecb069108d65fb8d4b0d1a095c64e8c310c362d543388ce909162bc43ca8847046a187493b42358c6e0b5496340ad84ae2d54140835508323f1418c833b04860c241ab8ce9015a1a243458be2815b30c420c82810676090c056838f046a1b3438742358ce2190c5788752815b30c4192867111ea23e45f18eab09e2122c94891fd251a2bc411a814d02aa054c3fe8e9f1f7a02b48da8bf9023217e4502435796aa30c418c825705020d542898ef72602083433c87090ed64c4c4ab833d97f20cd630f88a4864b19c45dd8caf19ae1a2c4ab8779263e2bc4384848b041a3bdc674431984ae00f2184cbad18d2248c6464281871e00f491e42578c360cec14082e5038739fc1a981c305d2120c12b42e584921c4c1fd428187762d54a1d83fb06de39fc1a98bfb0d0e4f74106861d06760ba41b3861b1862049438482a50ed61fdc95881291ad21b5212bc28103ee095a140d43b08d637e212bc2e92876179c110846b06763c041b3861b0fee346c2c98b0b059a00c412b847113420fec2b58abb1b4a416a0e1c33b1e02186c4cd82490e260ef20c7c2190a4a33a202fc61700be009a023c21b0b4a184c17a82590e1236d42e287710ed6011c0b5875927e236ac14086070c1620e406f818f057e11740e193ca85bf046467442c9841a0f1a129c21705b21e8c129429b8c060a3630b906f182210ac1e284751f2d09261b382e921e1088e98f915884031ca486041c19ed610847ae41a1a36a46c42108fe083170a4c31b415f85924d0c150412180c21ac2002c47f000a17b42af861700ba15140af859b090a06847b78e8f0242185c02e818a834305c4769418ba08205620afc0050abe185c02e8121090a12fc2a290dd2082166c00e807d2a45048633a8617000a25bc6db812908fe11f424280271ec20174a7985791ede166c5b881a11c3605c40ac40a7a4d2))))) (q (q (q (ReplayFast.packedGroup 6 0x219a086c4ef1bcd03561d58936801b159428689312386376c966859f0d8e1cf2005cdb706f100064bf83ab08aa05cc000800d00160d440418087010a45fc90892b506e648da005c0010d2200340058087010a223406a836f06a2484436c91a906860e6c1038eaf244d0356041808701aa0d448bf40d5810e021406a869d256a0b6490540d5810e0d4491b40019222002c00680d5071e28e43398083010e02040428e0506e61e2c8c3921921463d1442781a5034e067c87b91ad0002499c368835b0cf23b22000c083010a38143c5884f000223e43a488ee8003020c0428e050f161e143bd8373030e1a1c17d80ab0002043410c858b094e0472086c6b10c1e206a06ac0831212250c46f94370f16213c6f7893e801b020c006856d01aa043448488df286e37ec6f4410d81aa00342b68083010a0434457853711550436005800d0ada035409c838f021a1504298808301020214a8783731b6a1a0c343905d041a086c4ba82911f2e23f209cc083010a15e206ac00d0ada002c0b9813901a905ce005888f1212020c04281cc8273020c0428139186238143c187a08273002c08686d9001a1504380846f02e61e5409c8cd082e71a443398083010e02143c18d631c0a14d448f853d1d9104e61b7874d1f8504360058083010a043444781cd1211043600685410106021409c810d071e23741bb916e821b020c042810c827315b404180852a1e0dcc34186870d0a45bc1c781d707260b3c8b69167065a04e4886400d810a05e40068173121208e41c788dd06ee487211cc351242905ce005800d010a035404181730d0a543c0e6d52d116505ce49f800b001a021406a80831c0a543c3c3878b0d061d640b9897481ab020c042888f111a543c342889a801b002c006889f0ae6226a006c00d186215cc48e400d81aa00344ba8083010202141b1878702d61d640e689b70c26382c142939b13650736006897501aa15cc041808506c61e1c3ac878b02e71a3c0438085133a184c30581730c12168410c861d22624c942ff4173810e0214309860b0c761ac206ac00b0b3215cc3658172801b002c0068173010602142b98683123a36e449f400d82f203542ea83cd039a4cf400641cd8102021474c85db20fe1b2c58c908c82f303540058673010250fc36c8313256a09942c280d102f2150c76486910d1e05041e68975039a162411c86cb2102176c8504239a14e42cc82984e50db5073600585850ac650fc14881a51035035600581cd04ca099c06a9004839b002c0f888be82e7020c0438085128630c444f89b71c0a184c77f8608821b0d448b6400d8ce606940d3875b0d89002e0b9845b021a1cf40408087010a424400590a32a363692005c087021a020422d800b2172167436590b68017116c0408087021a1cf442a90a30a4a0734828859d216e166427284db215642d4005851b1d65002e0408087001a002c05880b30baa17948428317180208e20b9c52508b6043439e80870102021484880d501a605ca086c59d0a4a116c2d4810d117e02040428855211a021404088bf039a413484a92e91d3213942cc410d88b622fc04080851bbe149433985b1071e043434884528b63020422d8085212e167484a86cb211916a629291c50b5237642c2859d08b6020c040906720d21b2c82e45a98a4a462a2cec5250af5166649f83731239165e806891088b70dac30c80cf08b61c044b2859712d2020c04385350fbe1e2c2cc8909201a22ca2ccc083010e14d43ef878b010a381448845978106021c0428943134a30c4674923f1c09163e3c5878088b7069c22d44558ace115422dc45b1c65162684390bf0bb642ba2c2d18b256e4cb222dc7012a8a1aac99e871304d2028406a93e888ab021c040808508aa1c04a1f8c5a88ab0eac23f851908b622cc4438081000a233c30189750b46115222dc51908b61d6ca7e445b86fa21c472d856d0b12161448b890d123a13c4301845a8b13020c042888f0af3226c446888b0d1a543a29bc6872a1d14c6484949711b9116e486891d010602044ba8419080642b40d2918e87570eac22d84bf8a3250b222dc3ab097e2714705880d0f16116c49944bf800a26fa22dd00d11b10eae1d5845b12fe25a4a1685130a360d4c2988353285a146c28984bf0fbe1e2c80685368a6312fc3ed87a5118a22dc29888c08a6f12fc3ed87a5122e247448685318ade2b6c42f8974897f020c0438d970a62261222dc3ab0106021c4dd89a5285a26542498b550a26086429b87df0f16403461843ab92fe15e40418087010202141d58b55186226dc43d900d0f0e1e243ac87330c1a382c45c8975136633a437c834f05010eae04380850756218c457892d0ab219c46fb8925069e23743438353293e0a0448e8e7f12ea15cc4bb888c87571aac22d84bf0b12153c2ac83ab10b221722c4c087010a162496c8b5a8b13020c0428d26897f116c25f834f0106021c0428d2716b622ac1c0949f26b60a044ba44bf8ab221aa22dc4bf0c1e0b041a7943b0b12234400f845a8b130ba41b3936502d112fe307858905d250ec19d84bf0bce23443fb8ee08b131abca1684ed0b12184c5ad900d0f06379c4ce45898d5e50b42768887201a1e0c6f3889a8b0b403417a878525fa51322bcc67306d21d6c3f445258ac61aac7194521986a31ec71d8a4289731db42c48f7a8713) (ReplayFast.packedGroup 6 0x289204ac20d000a0b5411d809501b64f8c8138b5481b72fdc27a8be6812b083400282d5012a2fdc6c88a00812b4f8c5aa8d9113d900e630b81d302ca0a243bb861703a60a4420c897d000a061c2b1857b000318cc9c780f10d420804043826b08ae072c031803901b6025437f819900020afc90340118c2e074c148841912fa00142e985cb0eee197432b86a526020a240a6856312a217b42bd8ba30db601ac0d084030c664e3c0de902d1d2200443da91fd092a4882148c4190c2e25f400282910ac615ec93883f90d9a18cc939429184b60a2630b90cd058e087a06ac21b01a90a16938858d235d04ce179813284772ef451a8b491986335c8118c6a843f4e3c31b40c987ce0322074c94901d232ac2e941d38bf63f042e941438c424cfc6c5871c827b185c2e680050bf60b6a08bc94d1d4a2d8ca3440cb93aa1f5c57640918286024205cce2b185502469cd811727ba087c2d58285021e032c05c8d79104a4c7c384813d0cea1a4c3df8697060e0c3432382f10122128c506800520de14742bd83d9253a12dca80410f81961bdc05c8d79104a4c7c2d58115041a1c2448986750d26087c4e1810f0d6a5164334410f822a087c30d8143041a02e46bc8825263e270c0879007024e41bc7918f81098e0e0c47d41438d2e032c013410f8b5619d43499013021e19a208bc0cb0ded043e33382f10afa1342065c0b9022e032c0e982190a2e1abc349861b047609ac6bc8825263e0454106830d02260c1c1788709083a049c087808907fe53d2087c6930c3608ec0b28e930b56045410f8285019619d44f984a3021e3b1c0a141d38b56045c23683d9017204540658d79104a4c7c10683070c8e1c243df81270fc9045e08b80b91af2209498f8115041a0c1c32086470f7e049c002906f04320f645cc930a822f35e4412931f022a083405c830d022626e435f8d9c817316ac05c94e50b5602e408a8693000a185c8378b5518763c8c1568f3f022e089ca35857b02ca4a7492c83271ca902e600282191af2517c33580b90c1e1c6205cc00501722d5483785ab055a08f45ad8b51120618742f68e3103a620742158269100d0a1e2808ce8850b088408a42838d5e0e841ce8287037a41ca07fc67501fd09fe97593a9060909d623a834909c21522000c0010575099e000882684cb000440c425180020a7211cc0010f6d08260008960840f000438841e180021b920efc0011d1907360008e96834b00046c0419f80021b720ccc0010f39063600087d882ff00043b4410b9a322b8412c8c3881e716ac7c585ab02161e4c926817f083a1754113901b08d641bca30925308161eb437e80f30112239c84f40f38216493420e85d502fe11ac837946124a6102c3d492e307da0f942d583a31e7619d447880f31e9d042e2d5810a82ff16ac718810b88523d6a079c30f01e6042c087913b0e1a46120bcc2132a9105ce46a89aa82d7322427d8c9c8273281c101411d8b1e20e207bc5710aea2f8a06ac6150b8102f6ab1811922c102d619d86170412234417186368167083408a8d0081631a6c412931f0e12284404b8c3c81571a6c412931f0e1230ba04bc119093d00de07780011126427c03e81711f7601348ea924521ea00dc92c83a9249a117c05587030e76025c92b814b22763a7c8d588ad01ea139406e80bd1aee078474b922b04d60e6415582ee812f0edc259841f081246aa01bc07d004200dc41d924c806f05c44498fbb00fa013404b803721ea49148ea80b309da12cc20f8ef91686084c10b8ac91e6232d204bc8ad21e900de03e802108d200dc972924c806f01f47dd9245006e0074449909f076e46ac06e80b1230a07440bf88530a3e494c22c8097088902c6449909f00fa3eec922804d21ea46ac07b80b10167077c92b40b189661c5a055c7ab275a09d492b814b166a44ea043d001205a176c81c40859a1e291c67e8cf1031a30e2041cb5529de139a038c071061902064398bea808f11a460e400d800a288a003c047000300046bc8911104a1e0c80688ba800303540438001110e04740438001000e227c6d487310f8225fc006888b06fe225c87e889a801b021c000811d000e227c6d4873125fa25fc774956322b2083444b8ef71145001e000808712fe02ac05a80b101660014451837d0a32222c30182f312ea456410b82370d16168c3b8876b0e8e30fc3ab93131d5209442f083210842001c2718548800304740418081010a0b64000816b05061abc0cc87330f364f4a000c001042604740ee8b550002084c10a8005119d000616c8139023a00040418081010a09fc3af876325fa1ccc6d48179117205cc18688f911d2044c454800c82d705ac3cc93d282f30b64040808504fe05ac3cc8139051222aa0b9c2f30102021416c8213077104e6725897e823b000443540878756020c042811d010e24b44a58e050f0a1e2497e87331b5226dc00289bd1eda2d6a043c3ab010e04e40418085115e381445941398b2e021e08e897f010e02143c387890eb21ccc705860d12ea05cc09c89250c06392c146417380020eac4598509119e00145aa413992fe1a3c1d58083010222e409c8945131236a439289b28273020c042861b1f2e08346da411d8002020c043808510c621fc08e86190f0e1d64705860d10fa25d47cb820d1b6a217208ec0010756020c04288631c0a)) (q (ReplayFast.packedGroup 6 0x15ac30d81250052392c05382731035029e98881cb0dbd00e630d80390dbe3cca01cc61b08da130c30180290bee132418493010d2204946ed893d000a4d5c9b688d7024a0e3c002857b1dba49c4a9b84c1017100a6002846d01e60864725861b019e0494056833b0af60e3c2f68a391c6a03fc301906d00720314053802920e218741c783d9266618cc087c10f0db648b2087c38f245a040e4ee84ef1139029e23683e50c0604941c7861b055a02b419d8b0b25c205040448efb014a547499980a70db613bc4ee40c5818a444c58540398c0600e207fce4b0a360a3401cc46d266604941c7861b0b9a001412b82e3007201ac14840f3a89e4e02078c5ad0676186c47d80350256174a056c005015902e600280f1017202b672580ac81e3049463940b980ea0bd451d81dd06e60e7c3b78795041a4c7c91d8ef719c901d659080051862021403a81250c3602e427686032602386c348820d01e203cc30f8c09261a2e42079cc17188e2e7c2b98474817300147248c31024a302450581dd0dde392c1c340b1a63e1c248a040858d2e012603a8005024a045410680bf1af2209498f845d105a1e3441192b10162043c024867b010a3a9405c8cf90a66418c60a40b98172305c6239063142902e660c85fc810b35e4417878f037901d6092800518fe30e45ae808500ea345c05c820d222a068205cc37305ea05d46878a7b0edd02160028084816335e408a8825041a4c7c22e80b113c22c842e78b3081631c2461584fd017101d605f80710676001430d86750b5641bc9ee80910d260ab41ec820d00ea1e4c2f48f3f085a10ac31689b9269603cc05880ff0cce0c04045854c81e7186c4dc841d000a09ac0c3811f01123b14a7a4075824a186c19d8071017e03cc34985ab047a41bc33a8327065601d423d89b902060444444800a822324643348a2f094a444c8084103817e024400293dd041a41bc1ec861b0b560ab4349833b0cea03fc05888ed1c6101d6079833106560c9c9ee82270b5608f4134820d20de0f64156869301220c3c0028675004e03fc6b48a790cea059433483c924e248948a8903522120adc0e380f500ea078422b881f234e4a4422c929881ff128c8158ec5020503ce2d582ad0d2608f404893dd20de001433a80f31e7e089c92c8d6901fe48f419b8393018a128a07fd01b24b235a452c86cb24b60d64926951f0846373caa940d3930646942a640bf824a0d5400b838f156501c619d81a901a209a40eb81d503a202fc062810901fe15b409280050c3615ec35580d328a2033c49e854f0a7614e409684b1041a088416a815d0faa074c58581110226392c988851b015a195c33c846d07b2070c0b5830d0ed64ac436889dd00e21b6a0b5c23b0ef21f9c2ca81e509de1b6c0b5423b847631c44da8b1084771efc7338b5083cb31c40ee89e2838716443f3931f0f7e0c3425e8b5b13ba18020aec6750b561a3c25140d3800a15ec355833b0352034413481d703aa031408480ff0ada049430d800b01a6005c022809104820d2c32b85cd08da08346ed82a5000a19d45c5854f02b9034e002857b0352031400581250676034413481d703aa034c08480ff03ca090468b8b6506963efc32b846d2a3e2d1c2b080850385079619d861b0cea16ac83782ad0946376c4768693054a08fc7c941a9800a32420aecd79104a20b498f878d0b221172096c1d5017e0cec30d89590ba62c1c2d6812b1b0606a43d84109800a186c361812d12b2174c3318469021104b6002861b052618dc234812d0b56317a096c4690d860014236951f168e04b4110833b000a12842bd412d800a3d9207fc0ff0cca11a433380050d8611b4084d51f168d040e46d898f0a0a221207fc0051eca00142bd90370c361994236865b0cc204b40818fbb15ce00140ae8157098e03fc067851c8207199430d8b0b02060424137412d8cb60494096931106020d52096c66508da196c7dd812d06a24c04289827e825b186c33282ad024a0014005835506522b0c791812c83a700147e241cd83920732000c1d31e4e11ac000842683a715cc67c4001820a1b3456f81910001072e00285f70ad5070e3418b5513de2cfc596877f05f106f65ad8b210a422cc430f8b82825b147409641a19a1e346467e84e9197506663608a3e82eb1a0c19a4167846e2c6a058c005024a187410681671af2208c958867b02ea02c4a768935186105d686d8b550ae22cdc5c18b2682cf0014092861d041a05d40b38a2914d2285c53883730e1215c4a74876a82cf049400281671a5a314c6af8e031931059e1068125033231c40b38c4083330014092861d041a0464186876b0ee64ac43b0839507b241bc6b486d282eb2d545b48b2d16fe27bc39b8b3e82db12c4468801f271213ca092d08b0c36049419d82e482d30b342328630824b3c0430d8b0b090650ec235812502d2164c1fd81e505a60e5c6fc81750b563b6c0b687ff16f90496a1d833b000a04940e1416b99f22c944ab8b12825f2d6c54686130d2e2a4c0028b5511a608642ac805f13d903c65e68c7b19f21a34179820d1dd21dac9898c3510620dc418f812f000a0b541b88fd90c3633e431b838f0faa48b44bc8c9102aa058c35140db86ee0bcc3c787750de20e74774824725dd03561bf821901a9025600282d50476083404a8c711676323c0b58bb10616) (q (ReplayFast.packedGroup 6 0x108400c86b901d218dc7b5824b049a3bc46a98ed481d3006478e40af9e7237140748f87086a10bc20e814d02a61aec35e86b91ed63d74728883708be139405740ed80321ae431b40bb8cee02ea074c47f0ce619dc0628f7e817719cc062408d832e2f6201dc0190cea1af435c81fb007501fe23380d5103e0172022c6bd0ce63b941e3898080773b0c11240198c66006401d80d5008a37140768fc100fa3d7401084171ed6107c7f18f7e808b006401d93bf1b8a03b41d4401980fe011401d86750c9e192c419841908ce00cc00c86330bd20b0c385938f0eba047a03fc03b01aa19d433b83f1038101762128f5c808b022400d808d00563a6c05d807f069a006c046802b01123a6c05d867511aa0d94083403b81d2107435d86bd0d7200ec18781111e7201140aa8153029a371475681db106d00ee23f86770cf619d452e910b0d32209498f803b16aa2fd4a20801915f900ee33b867b0cea29748858699104a4c7c10c864f0c96194c328812b28f215b4084858308ca04a45b78be50fae510452d8af30076017407941298cee19ec33a8a5d22160864094412b8cee19d452e910b043219ec68f81298ae651e208fc6bd069a041c1738389075904461a68f3881d300640744045808a3dfa084c6750ce60422087c6750ce603fc79241099ad229746ac41078cea19cc1128bce81ff2ed452e806c81e700647f4867306aa19d41128ebd04ba026c75183771e4903a633a867304bd035606a80e9299603ca07dce8928ca2292079c0e901e60d44074885f01a903ce07480d52772318c06a80e901e603fc07d8b550ce2036c5418218820b28e400a8b2b29a103fe5dd80fb81e603a40008cb50cda035430184ed195e144c10c94a081e703fc07d40db81b61ac206accb7168203cc06a80ff124e32d2079c0e901e603545ad85b501f61f12081c5d5036503e611b93e3261a152423a834904ea2b8c16b82dd0c4e03e40e640fd842e1a0c2a4823705e60ddc081834927c609d43f086290c4e03f4104410386ee0bcc34185a30cda3ad498688471092213c10e8211263e4fcc3bd87a70f1e17747a180f90e860e7c1df84e30376099a07fc00101d1035606a8b4081e3168c1c082fb0d0608dc54d8a9d0ef21df438d875709be178206ac6af01d20354000840f1969035606a86af01d2000465a80f101fe2e3c9a487f125621d14081837d1411040e074854f0d5e38cc3558c27184251149cb40ff81d2000465a82f50d5e4d2410b889081e303a40008cb50d5e2a9c17a892b11224d2206ac0f101aa03a40008cb51fda1fc43a280e9000232d458f860516b503560748001196a3fb43fd87752a4e2e3c34880ff180e4c9c06a40ff9fda1fec3ba944d05e203a41f083f306de08b458240f181d203c4079c001196903c63578fed081e1fc49898a9b163d03a665d80e901e20c9433585b51af2209407d871e81e332ec07480f1196a35e441287f301e616e45ad820d133e0d1443883c681e732ec0788e3f196903c600280e9997603a465a8d79104a4c7c08a8c1b1d022d02074ccbb1af220942da866b01f61c7c10c8f851682027465b83db183503761b983c28027156c00940d389fe0a1a063c155006d03160c085d681734a5c94e852d232502d65ad8613015b2d6c0978e5d14f9029e8978f7321dd026614a8364812b003c1b2408786d2149c09a40759512117202ec17305c100462b0849b266e050a000ce4b00ea527c14d80010022001430b805c80eb074c008405d992203443ea821e80230044a178001293e0d4c08386a48023392c0028001002229dc30b829b12fa004400093671d460b2c28d931101d217b470d8657266e362c2e582c70f9e050421b80390db601ac35086e900ba01d426c8f0280eb176c9018201010e2a540fa405d8d964a5201cc6a319f200a636692728023000430b8e4b053600441a9942f293e026435240119c960e3c30b863710ea187400280c700524c444cd865704320042014c6170c6e11ac002805c8023172c1ec8437245a00f408186da8003001430b81250052000432e86570b56433435280b506a24c4419f935714ce17241c6801104ad00061358005024a02b4014865d0cae4c04352809500ea15ac30d881b00e2199433a845302aa02d419d85ab20da00e417582e30c660a4c14c85d31e4e0414476843502a64bac06e93571c96121c0c18141071a000422b89511afa1f2c90281f3244900e600281250052195c98086a50c36055419d85ab20da23843fb8e4b0a364d5c533838d0071025601486571e6501d6014865d0252029c71a80750676186c2e9812b09d501d630d8129014e00a432e8675127a02d49b486330cae4c04352815505c60b54276833b0b5641b433180ad024a08342e4807100ea034c04581611aba4acc078827102f64c4422480950d4202e46c888b11332410c5db40b9817215cc36d40b9a086506c59740a78052197432b86650cc619d4361810907a6151201cc6a52602392c1bd8999245900a601c861b0b9a00a41498e4b0c6e11ac002828100bb299c31840398c36173401482930c6e18742369333024a0f64056833b000a17dc21a82190c064c048368691071e043a014c61b08da00a401c80a700ba4c444108b0b0bda196421a9333017201c42a640b99aba04040ac405d800a017447992eb02f9029e01c8029000a) (ReplayFast.packedGroup 6 0x15c994804e80cb217c681405d80ba015ca4f807b00ca012c59b804b1756015c027851b2622180c32c8c95270216fc2a4407b8866015a032c04b00ae527c649404b96a601ec057804b00ca07b40594065809602bc03d804f030e23ac054930d27c652cc1a480e50b1606fc23182b300ca0992025c0bb0a9e012a05dc0af0166114403d40b38ce2036a025c057015e0ddc1878399009e0dac30c8e330dbe0e3c988804b04b502be02b8e4b178d02a617983770edd01fe1b983c480f7340402ec00100af015c68380171a0e01ec03f805d1af220943f9895c80ff017403d86131a0e013c054807f000a009c10c805f279a048a03fc07b00ba01fc12c8d0700ae324c9238b7880ff341c02e807b0c262a4c0278af7000a21c4888407b985e01ec6838d79104a4c7c5a980b30e1101ee617805d0c22341c0278057152601ec3d98871282501ee6838a930a9e013c56b836b00ba35e4417878f10464ac44128783263e061c18892c717063dec25c80dd037e0acc0728623118e099202ec05d1a0e35e4417878f00ae325c628955915f101766178d071af220bc3c78823256220ac3ab88250f064c7c187867b009e061c03d8311258e2e0c7bd80e5037e0b54159846300ba0954554820d0e122d4a03dc05718e901761b9835f06c6191417f82fd02de1cb43958727031a067c31580690bc1015e02e8d0700ae08bc1d3804e80bb341c3b380579a02341c02b82351a0a04946838005150e1c5405440579a0e3404092867b009e00144908c5118622ab402f86130d4e30f2027c07b000a017405d8d6506fa013c28c86031ac21a2c11b8b7905e619c4531807f00ae02bc1bb8ae30aca1f840c9819a81772d4c05d805d00ae292c3e240bb8cda01fc02b807b06fa146430180bb17e2299484780da817701ec1be8057081e43bc3e240af96f2298c5f78d291ac20464055c23715c5015e02e8057015e326460780ab00ae01ec02e8c9906fa2eac28c86ad0c0632540788c8a815f02bc02e8d06815f000403d851906fa1ab40578b27162a2de43018b7b01e22daa057c07b0a3202bc3018d02815f01ec1be80bb015e21dc53180fd13f502ee5cb80bb189902be03d837d178e1a0c1b982f5015d02ee10b80f8815f22c411b8ae303121f8204bc3dd01a9017651e8b5300ba0f1c106809719cd017603d805d1af220941e3820d16a64c7c3f985ef060e044c32285c31261017603d80af1af2209498f807b078e0834384805c815f00145bc40ab8002324a03dc0ab00f62c5403f8b5513ce2e745b5407b80f600040558b7916ee2d54348837f29324c445b08b7b16d6230c06a40ab80f602ac0008d00815701ec725807b0ce201fc05787710ed61dd498f874725624c4c3ca80bb0d62078c10c82f31cda4bbc2538513033208dc05586031ab502ee057931f0f2a1dac98992b100fe18445e382f306ee1a1c73692770e864bbc1cf839d10b6118c0e482bd01ca00ec07e862a815f45645e340ab8ce23e649fa92f70a26180c9a48bf080f701ec03fc05718e901ee67f8c2f00f6279c2e78b7e80f701ec10694ed1a0d01ee1e38a6903ba0cbc6a3405d800a313202bcb5300ae341c33d82c90155015e1a7805d00ae341a02ecb53078e08346278bc680af50b428c949f01aa50bc1a9805700ba2dac5b082190002217c5bc88c316f50176000805700ba01ec6a08bef129e298a03dd42f000234a202ed42f04320d4c02e8bd510be34ac1ae8ae506ce040a02ec057285e08641a9949f01aa50b427683dd00ba085c282405d94ae226442f8a6480af50bc10c949f01aa2d545308bed19d202f469f404f80022fba022c215283100ee3a08727034a081c033831a804b41bc9ee812526690066076801900763ce40aa81491efe39447218f86803300ec79c86b90d7a009433a8225009e35d40a7801909e6052407388d5044e015c325865310820d2c05d402580ae00ec21d807f00ae011401d86750ce619dc7bf8025085a3b547ae84b31a462da2012cf7f1362015c79c803b0292009423f847880af00ec00c86bd0d720174371805680bb288401d40578076224c01d8f39029e055406a80450d761af43398677036a015c02e807b1d06375c7678191143e26c203dc0450cea19cc051405d803237fc70482772091015e06a86730cee2bbc4a98e1909e22bd2022c05d08ee006435e807b00ae011478d407b80ba01fc08980af01763ce401d807b029211dc325865310820d2c11382d101ae074448383c6817700ec03d8f390292055400c86bd0ce639646bf8194815f03540578f39007605547bf40af89f226c203fcf39026e00ea02ec03b00ba10ec2188f871efe3dac26c89b080bb017401d80ef08d6121a02ecf3900761aec0aa859e8077194c35e80e900ba11fc057803b0032192c64881d5075e0d2c03f80bb1b5d03a6057901f00b902ee02e847f015e11a420e80190d7a32442bd820303a2147c1d7807f1d2a39bc05d82f71e92383c0a9810e80ff19d433980fe8077006435c863705a206dc057861d0ada006435e86b900760a8476a86750ce6436c051405d80ba03a46e2405d80ba01fc6e2405d80ba36fc057859b2185017605780e900ba11cc35d86510bfe166c5a340e981aa19d433b83f11eaa02bc339859b0a39017633a867707e2035402e8f7e815f02bc33a867707e202bc6e28f5d01aa)))) (q (q (ReplayFast.packedGroup 6 0x84c5aa402580ea005c012800b10c2266a02cc3e91eb601644d340b18776002a00bc01700ea002c0598219010b04946bc8825263e19ac08a820d0e122d8c38f4017801601d40928d79104a02cc10c866b1b31002e03a80b1001635e4412931f010a005a069c9d5139e505c4e9400b80ea1a5c0588d79104a4c7c005802b06d6037408a8c2b041a1c245a7402b912a017ca3b400b80ea02c46bc8825263e002c00bc11516c63a049c8400b80ea02cc058802b0d2e009c35780171af220946b187bf263e002c58581150096083422e84fd1b2a0c0c0b088428057129c34b86af1af220943df931f011600ac00d802d01123b1408a88951b2a083403893df08ba012ca708e6881631a5c05980750162034c54940dd9e82017a069c21902b6017a058cd79104a02cc03a866b022a08340588e491525032e52480d48167001403a409d93aa2d6ca938a1480eb01d41e3820d01f101d604e8c3300ea032c04e8075016603741b58d79104a1e0c98f856701a5037604e804b1af220bc3c788232562209498f80dd1fae556457940b3813a01d435580af01660da40c38c331af220bc3c788232562209498f8587013a03749638b830bea3decaac82d705ba118c0df88a104c9037604e8abf2a4e2ce2059c0751af220943c1931f0ace02740598c3301a7034c63c40b38d5602bc3ae407580ea02ca069c0dd16ad02ce059809d186235e441288230f064ac41b280d3193608640788b5481a719ec18c87d2816708346bc8825263e117403ac0750c32034c059804a81f302745ab94ed186502ce1b580b281a7049c7f340758eba35e4412931f00ea208c958809d0cd60b0438f8c33097231e2065c04f0eb902d6703804a813b02d4065837501a60dac30c809d010e31cc63d8d7910464ac407c899118ee15cc2fe8c7c81f31aac63e804b0aea17f2043c08712c9034e1e3820d1af220943f98fa301960dd405a80d3041630dc0258d79104a358c1b08b5113c244bc40740d3878e083469d40b59af2208c95888250fe6032c09380b501a618442d2899f1f460f6410683c7013a03e461694bf120630c207cc67b0eda44dc5aa40d399f634343a48c36816b040c6bc8825263e1fcc06583750c22267c7d183d9041a0f1c1b58619016a02bc04e804b0cbe243c4048113186a51545ac40cb81f203fc6bc88250f7e041c06a80cb00961a04638810901a633a47308c2a821303fc6bc88250f7e041c06a80cb00961a046388375078e0dac3c1931f17022d3c06e8c2a820f11fc065804b020e30c47178fe6820f03fc4c58b4f16aa2cc427e8e60820730dc4c58b5a81970dd41e3836b019503fe1b280f9841a35e441287f31f464c7c2dc8709186d03ce2a2804a81e32aac7bd81610ada148c05bc131009502b68dc8d7b2179021e02783690d661aac35a804b010e0ba415082b9075e0ecc3d78d930b024fa40d7814f0f75021e35a8369015a1ad4355804f06d2061c1cc82b9075e1ebc9a180870b020a3c9f480b7078206e422583fd0a5e14a49f3942b00ce3ae420940b78d6a1aac1b483af010e0a3c1d986b3029e06bcaa281251d8502b614a80b70361026628a942c809f159c1b4835706da11fc09280f11002013c1b2834d2706233404c8297015903c6092847f06da0fc40578acd11261132076c4f101a903a607487350339039e0c380e681d31abc13d91570e621ccc97e879b061a09e41d040e79d0a032e30c80b2817f490c920852d22f5025630c8094803300645a240bd80322b0205dc01907a102d600c896e816700643f440af80321faa056c0192879029e00c8bbe813f00645c5409580321b12035c38f0072019636d803d00d615bc350403fa336454c2969198800f001c25a4025809e1a5c06a8005007e034c10c8027017e1a7c4158757004a16ac0328b5b28d2184c057406581a61a7c4158757104a4c7c10c8065013e51a404a8a032882032a04ac61301650196069869f10561d5c0c78a6f14da12644fe4025802e013c01f8025009e1a5c05f803f004e035400280d30c2e19ac33d8699104a20ac3ab80950ba208340328b5516b604bc053911f272a02b2053c02709322762032c0d30cf61a64415875700ca032c059818f013f1f5c04f406581a619ec34c8825263e0864335944100ca0c340538a2d0232184c50140b393a612644e440af8d2e02fc5ad93950169027e4158757104a4c7c3358755014e027c53f40a797ba27e488f8a98813f20ac3ab8825263e08dc80e94410bbe12a204ac04f007e1a5c05f8617195101965aa8ee9031e27f201fc04f0d2e01940138005007e4f74837820d1e12362c11481fb0cf6049c6b3862d28c2121c81b8dcf014e045a01fc04f00ca1a5c01f820d0cf6009c002801103de045c18a8a9280f70bb4aa54065809e1a5c05f405da58e09b41af404f809e005a02bc50d110624c2027c75d00ae08bc06a805d009e0f1c10680650a02313c5fa4065878e0834117869f104a4c7c7c4404f81aa017404a823301a60174117804f1a11017602e836700ca044c6b98099013e3cb40fb836f1e5613b473a834680cb35e4412931f00ae08bc8fc8b9b12b64a0202ec057045e0f1c1068c4f1795015e1178b56809f00641b486191fce1fa4025c04f009631d2027c057009e0d5c03d821900ae017406a8cff19ce000468083dd19e60d4c44c806480f7) (q (ReplayFast.packedGroup 6 0x392c0398163005200dc42b86a90292053c9808659099e010401c9263251a452409c8694808300049998e4b00e6058c42b86a9029e4c0432c84cf007205243198029004a24a40218405080e01a432c84cf008a48cc8a69203220e42f415881c7046203d402080df0471011626e9145218a12cc4ee40438cb20b7c26786790c3a49e47b4928d220a452425984db13d2523a01cc47f01aa100c49188e524f100de0398e4b006e01e401c802526021964999847f083a1aa40a784cf005201cc0b18e4b000208940a4838f0086450c87c926324da49748d784b302e5010e0368043007a277436d8215008900e67258073006e01e4354814f266600a40b193010cb2133c00081c301aa0e3c01c407982c603bc21d815500fa081449740738c06055442f403782c600a40128e4b26660004077803708fe035403e81710a32013476c8add071e00e40238ca306ee2ff2023c811042a476201cd26d24c6107c92e403799f200b42a782190a260d04354402d805200947259333000201cc01680d508764c449de8659029e133c01b8225008e15cc01c8c7104ba011627791de807300e454f8a8d11fe52ca01cc0450ff21d2a016c029004a392c999800101de01cc20e807d02e201340168155139625b401b8039008f2d5457f8253193900e627a84390b7a477a01bc00119462ff41bb81b6805b107401b4029a85a10ec0634025802e39fc0aa942c80370ad45aa4017803610ec354814f26664c0432c84cf1c961864301897d086211ec23f838f04d600040a48017005a169c1eb8029008e18dc01c806b1b9a009402581d902ee0a8a023c63302d2021a014c01b08624ccc21d9301002e0f5c354814f0cb2133c000896d029211fc16f86790caa392c1c7826b0ada32442bd81d10a7638cc15180251dba1bcc9a689f716b611d45134017803610ec3548149260201e423f93330cb20b7c0a784cf0cf2392c30c8603086211ec1c7826b000200a431b804701ce0094361836b011215b464881d1168e3b740b48087041a28ec3688847109a4c7c3c68083002e164427789e281134c0433c86a318e602248d781dd14750226639800116aa3524618821701f5011e30c801b08761aa403c814f26664c0432c84cf0caa392c23d847f071e0a8c7318e33019e113c0d3804b0af601d401e86db13ba13bc05c4029803610ec3548149260203bc0a78655086211ec23f8e4b071e186499982d505c618cc014808905460a641458949202238cc06784110cf900a69808659099e1864301897d071e09ac01280391eca00e422780290d862d1a012c03d0db627742779107143a0092014c6190072011c06c8edd005203aa00dce4b26660004077807d02e2224c00f801b003a008402686c9227207241718633018e272c0a885eb071e03bc35481c3029249b492e90f90966498c2f580391bea02f406a88c903d60e420e4c6190fea18da0e1c0d50db631544ee893b00d90706083812f095604c20dec12f00022d5a0dcc12b000231e20dbcbfd1606328c0998b8681d7284c4f68a2501d620a20dacb5518622a24440417f844a3f3a024c0010091059e40280ca81f303e40b391f081f3084c43980f882db062482a415f825e086c09840eb8f064c7c3848fa11071039e30c8722810f0a7c55482a280cf18641b380e7009e0ba4a1d848502d90056845820b06ce039c82a8085010e0fec00a804b06ce0ba41cc861904d64df43d7815f1126533c22583fd0a520abc033844127ce06e40bf40e7810e0ba430c82491a36319c075852a818b04640924087a876021c23d8df907f5021e17481b508fe06dc04380e703ee0dbc0258219299204a40628d42836f1864241943b05d20d9c0b641b58c32120ca1d862f1e0211ec06b82e906ce0e2c0fb816c836704bc043836b025a04ac2b48129020e0dcc3e6874881bb01241b580dc83631a0c73e8af1108d03a60ee80e88017002c68a40e78016039a0b3c00b02cd06a60058ace801b002c006410b8016042a040c00b0101069600595308343002c397419f801613da0cec00b152d066e00589528333002c68b40a38016028a0cbc00b0f2106560058a4a8327002c4004191801618fa0c7c00b1d3906360058d6e8313002c742418380162ed20c0c00b18c105f6005945c82f7002ca0a417580164ff20b9c00b1a8905be005898082d7002c46d415d8016268a0adc00b0a05053600585068287002c624413f80162dd209bc00b19e104d60058bd08263002c570412f80162d72096c00b19f904ae0058c7e8253002c6874127801625ea092c00b148d048e0058a70823f002c4eb411780162cb208ac00b16d104460058aee821f002c580410980162b12083c00b1871040e0058ab681ff002c62040f980162a8a078c00b142d034e0058af48167002c54740b1801627ba056c00b14bd02760058a548123002c51140858016346203ad18d24e214b49344055a586012a015c49b00950096056914c802f3ba43848054802304fc08c8812801701d40128091002e002c03a80110ad2098403a80170022045410680b31af2209498f845d094e002c34b804b0aa204940158a928023002c03a8125010a01d408a8011002d02160058075024a012c6bc8825013a19ac2aa84c5001601d40429390813b012c6bc8823256202cc05880d31af2209498f945f0cd602743098b8d08ba) (ReplayFast.packedGroup 6 0x324472380b702f601a4038407b809e003488a86170192105c0cc807b025a047c0cb834d23a101ee006804f222a001430b914f0192105c0cc807b01f2020408f91d080f700340279115000a185c8a7804b0192105c0a7814502a601c4044807a80e305ec4b1807080f7185c04180a7107a04b2038c199229e04b409a811f095d01a61a6812d023e492a02ec069025d012e02e804f001a185c03883e907de3e2c2d7807b04c601f4025405d809e003403883e907de07fca37813d0097013c006861700e20fa4013800500f6346c0b2800d0c2e3c8c002805d011200ac02580a718c901c60068617000a51fc05a81fd00bb05ec4b1810b244901560158172809f003400a8199031a002c0068015038100a6044802b01f5003602e804f0052086402a8067001a0d34034c131066604d202ac05500bb013c5aa8115001a011c09f4055809e0154109802900ce043c10c90cf001a034c0d494a080ab01c40278219219e00a40068369110230c44828142809f04dc0978085000a05a40148019061a1dac00585a5025a013c17a8106809f19bc24586850dd500a6097812b009e01a402a8029219e003410c883527e22b2c3ca82f5110201fc02e811080ff08640068881219e1c843b0883527e22b2c3ca82f500fe265c02e81a880ff01740694069809e003403480fe80ab013c006813700aa01a60348c3080ab0034095804f043201541b98ad880ab04dc02a812a809f04dc0978029219e00340278775020e001400586b1005a154c04180af0262283c042404f800a002c7b6812b000a002c014800d009e0244081821b00fe0c1c3fd8e388123001400580af010a020c2d28553042e106a03fc7650f1e00140c3800b0b0e086c9cc817102360b64141404f8052003400980f0805304ac09b812f00520034027861906d6024410c807f020d0246002800b08fe025a027c00d009e0244005809708fe003410c81b4812300140ce404f8aae0f64027888100d3011c0a1404f841a51fc051402987b2433c006804f026e0244034809d005200340504029833600a47af80d2814300b407480470159027605880b31baa07740a84091809e04bc00280a300e300b4062800d146501a65aa8123021e00342ae8eb700160834a3f404f805a433c006812f009e03fc090809c809f433c097802d001a013c38c87c100aa02f4733814280ab0034016812f1dde04bc30c802d001a01a2027d0cf025e1864016800d00aa013c034c11906e606241e24055805a003405e8c310e32001497e800b042e0c32024c2370d9d00360be800d012205bc038804900aa0de2006c067020e04dc034800d025101a609785710d5e1ab417a80a1001604ac034812c814302841b9812a8143123435681b103324f748378049041a0f64050941b199a0584089841481d304640744177aa4e084c0d6417580560224288816309960f8c07dc0fb0095057e925917d0a5a4922067c57519f1012e067948b00950316062813682030bcc34387e081f7040438e8b331c8d03ae12e8a8901362f2439c40d7823e079a05ec0f1023203fa050c0bd025604bc05086bf020e0dcc05c8569026e12342b381290d5a06c40cc8f97041a03ec342812c817b153c2b490cf0d621e3c41a93f1025e041c095854f11020bd436186bf06be4b1c03f826d0261028600581910a9e027e097810702d22202047c08f019d0266097815f060d013e0168eee8033013c04c8175026e013c00c8099023204ba00cc019009e0264092404f82ea006425f800500ce002c051819b044a18541f881930b8e473c3fd834d0eea0684774812e8033044c2b38369035e013c79b8c4b013e074405081f7017a0064a9e8d9f059e238205ec1d1265e00749c940a18ace0da40d781d11e6e3cf405e82ed009e312c9f2801d01d5027e2b3811306d206bc0278c4b272607c400e80d7013e4d8c05040d78ace044c625804f2a7a11f42428e5706d206bc79b81f7039e035c1678fcc82eb044c02bc8692386015c21e4173811203ca0b8c66d08e105a60058217025d058e01580890999056e2a8812882ab15cc07a909882a31e549e94077883a01da0a6c41d02b5052620e814c81ab108406a41398846035208fc40301a903d627a80d481df13ec06a40eb8a3e4cb2025c5470095033e2a5804a817b15dc02540b98ac6012a044c5610095021e2af804a81071aac02540798ce2192202bc56500ad01ce345930680bf000402f406989de0cf2023c5571789010e00286710dee06940c08c57291d010608c8f5e80731fbc3c793d2805b063c0ca81c502e900a608f81dd021100960398e4b266600dc3198857007233e402093010d5219640a784cf004a086401640258002392c0128073005200dc30e803901de18cc42b804126021aa40a793330cb2133c23f817115ba011c65183b517f901060778040807301cc725803710ae18cc0778039008310ec0aa81710e7d00e60398e4b006e215c31980ef02c60094999800126021aa432c814f099e00e4021841d008205c491791fd048e476a021c02918e64ccc98086590c3a0094725800101aa11fc16f8ad5076a134c5f240418d52053c20e8171008208dc901841f23ed010604d8bd321d2476425991de807303bc3548149006e010401c840301aa11fc0218f651082011693684dd2285010e54a915109ba4a7201cc0012666))) (q (ReplayFast.packedGroup 6 0xce2005c02500160174010800d001600540a580cb028e010c0258007001e43d400d80b9018605fa007c021001a002c00a91f11d1e051c0a580430096001c4b1801901b2006c879800f005d00667e78b892a11004605c80c2801b0084005805d019e004400c8007229e08ac00f82250b4e030ca8480b90016001c06682eb082e261ca8b800d0346055a00fc0cf0032453c7e740118016012c00380cf04320084075801f005e00440488051004e016c43780fd14a1004600584ed00220bcc01690df005203a2016c055015633e2008c00b09da2d540168041012e12f43de87c725621f243c7801100722792008c00b09da508c2b9801100ed01064f58075173a2dba017c219001613b402c802f16aa2c4c4ec806903ba3d7a017c02f01ce03a45f2806703ba010200fc0eb0042033c089801f003747c4005801b00b2023404b80c7248a38b47e7401b846e33e400d8573018201dc5ce89ec818311d406b401f848a090c060801f205103ae02e800a81d32fd49d58d4881cf296c4ff90df14d5037e1218245006642ea06ec5ff107e03ca06bc0910232027a052c473006f0024052857f093a132a000c0010371001601b800480d7000403540d580020412069c00118a903466c68004819f39ec00240cd87ea0012065c001087d032600086da818b00041c340c39c660012036c00100d902fea668004817b000412e40b7a702001205ad311000902ce0008c2481631f3c00240af8a2a0012056d3010009029e34780048147143c00240a18002329204fc001144902760008c08813300045d24091800231c2047c00118ed022e0008c7c810f000450d408580022cc2040c00118f501fe0008c7880fb00041c7407b8002326a03bc001167501d60008b3880e3000464f406980022c32033c001175d01960008ab880c3142c002405f9f52001202ec51b0009016e0138a4e80b3009c4fc4055800231ca029c0971381014601389e2809f01dc1918148809b0014044802b09960f8c3018401079a0152025c5130009010e28c8004807f002499c83ce807b3f6c0024039800231cc9fa8b12806b2a0c002402799ca00940138ce9000231c45ce81dd065e2e4a013c027169d00c6a658004804f33940138001000a31c423a8575010e15b428c859e804f2f0c012ce4b000900765ee89271621000600283530001004608f9528800300140008027006a39fc0188005004a12fc00e80c3019a009400e8010806b009410b80319cfe08948ea402f812e0f2a016c6830d0a33e2014c0971e25009e00284bf004e0d3c1d2836907660b149ab8396804f527c0024025800a527c0028001003a2d3c002835310be009c00e84bf16aa0864a1684ed004a2d4400284bf003a08641a9942d09da265c3e18747119639fc5424027803a0d145ab402596de2e1c4c9857301ad008642f8004803b50bc002400d801a02fa00ac245048603440178140801f08dc067400d949a03540af4009800a009400293010cb2007400684c90d86000400486910d1e1afc4be80890aca258c2b4942d1bb62cf447680e70c66536c00a8159001e06140328074803b007404485690aca00149808691285a000411280eb12c611ec010863d0f9e00c4594803f000a50b41c791df23c2475c2c6803c80430014a16838f23be47848eb91db09b21b6a00ec00526021a44a168001044a159434786bf12fa0064533938f11c100660128004802f180c0024015801a376c00286c30d7e0aa41bf8001001a13242b28015116a3f040ac93570281005600683e308f6001436186bf05520dfc00489af054e180c00684c9285a373400a8035027600940ac40158112111c76b856512c613240178b29071e4ccc03a81e91331003626584cf0f72001400386c30d7e50b400b80050c06059c2d3803300a5002e35480048013001401080090c060fac267804d1009002600584cf009a0022005c0051202159400e84c900a24d5c980869114a50026002802100b6180c065400780020016002800b01ba0032002c0070256002c00281310012005400c8007025a04a40cf81250072055200cc00d0112002ca7291150b5a00a45c2401580120034044802b002a017c00540158116023a004c17d000e002c00680190012050c08b86850aea19c4a4786f3030606049e680428013002c0068373002a057409f86710012017c056401586e60fdc82f8671002a02c200cc00b000a056a00ac00b001a05ac02f400b8016005400c81b30019002e003812b002a00640068187004e041c1b9802d025e0bd4005866d010a1694096868509261762016c019002a00340c3812d0aea009e041816c8033041c0978019000e12040954019800e0054097800b001a042408180d3003221c4087401985ea1d24423931f01310056003812b024a04bc083800d00c20dcc427812d0d0a1d2436881290ada21a2004c6b10f161c6497e84430fc5001e0338131000e0064042812f000a002c2d2861516e5001e013800700b200b404f4007801a005401380a3001602142d281871e0e0164027812f024e04b409481070216027c00386852a4e0bd40d5817902ee04740ad86250c461dc43b586eb01be0e143ac849700123e32013c04b001a00549e686f7004e00b402e8059801a00540be404f801a0054098404b80ce013c002800d00f63c24025805900be4cdc20b819926ae) (q (ReplayFast.packedGroup 5 0x1f467c84190012018402b9045204249b409c9262801330c45f18d49001e168c387400380fa00640518009094e02b432c93fb0996002c21b926d228640848d7814d01c206ec3e8804f1c02000a00cc07d003e028c004802100160062010c0a3001202b432c84cb0852008200fc07d009600240568659014e133401f801e80430114931401fa4c6002c0224017842e007c9864015802a1a1c30e8021014e005c01880b501aa13b4025896d0432009c014837700462d6c5aa8611275e014c5af40298432015404880970916265c3b087bf0052024c5ad402980f216946f38070804f00840188017009608644b684ed014e02d406a80150c3a009c02a806d0a7e01ea013c01709da0ddc0118b550a7e2dba011c377014e0bcc06d860f0c6e0b541ce87970ef64bbc11685eb1d0e02ea010c021000a3442010c005010200540028b59003f0ddc00282f322b2085c23a876b01524f8c2319313037e0acc072803b1b9218aa00ac005002a00765fe8bff00622fd400b804b17ca2f6425d8046802b00145e6800d802e00c4025800d16b62d5458980151621003601880170096029c05a800c802b1844023400d8432085c00e92f1012e2fe45f483bd021900160128007001e187c31386290baa187400f805d002a00142d3847b0161001600680df00ba11fc0028bdd17d22fe42778ba0801b037c05a865500ba00340048037009a0294013847d01ee274200ac0b50caa196402e85d50c3a008400484cd00160054011802723be476c8ce91251fe2038426e81de804f001c112861903160252011c05d001202d432c84cd000e11fc06886fb0016026c0ba83b112c601aa010c61d000e1754011802700421e7c5ff402780ba001c2d3806f004d008e02e82430066008c013c00502cd007e003800f0baa106403e801f044a026c8ed80d323ad007e03e85d50832007c007861f0c3225f43668373173d00868e085db23b5007e0128099001f003c3bf401b881a3ba2007c237003e006c00f82f30d06003c010809100aa025c2d180ed091609f435785f08043007c00785a305e619c434185d500aa047c2f087fd10064fcc378848909260c8404484d701ba012c946400f803e168c1798671001e0e0404e400f8d060c743bc877d0de24fcc3ab884f0bc20154a2384e30926122c26a800f012245340058162803f187c00f837702660bcc30f86270c52187411b801f06ee11d4a7581010ef21dec0df931f0f061e5c774839d041e0b5416e80071ffa22843f688391561007e00380a080370bcc1bb8683063a088c3bc4019807a1332005c145001500560a7800a801f02bc0518ce8801b002c0258009085a) (ReplayFast.packedGroup 4 0x700020094007800505e6000c00a800880030004001800b004a0032005c017001d0006012800f00060054000800505e60026a21930d048e52c2000c025001e000c00b800117990016000801c8007000c000805f0101000e004800300fe00140598010800b000c1f8807f0122025c00285530016089405e91d8800b000c03f80130122025c002800e8027000c00d8090802300c40018091012e000400783d5013d0026001807f0122025c0078219011e03bc002c08b0c22004c043800500120192002c0030122002c10b920e800300140088000800b001c012800f0022001400c8bca803703b402a401985e60ddc0244011800600440488005001e1a0c10b88a51855004601280050d06003c10b8011013222945c84011801e168c10b801b0a92122c2478491046e085c34582f30b460f7c25692811d7e17bc3b580630e961de43fe824f00e6178c19082511522251c07193ad038e07e42308aa0801f06f401285b5002a02140078b0f24ee21243d38a9116b1003e05380b5014e02fc001821916b60d144e0400b81060042004c21b02e1000e012800b0006161c0048963005602dc0ba40098016000c03e80c501460022005c04b015a029c01f80030b0e01f47e280090192034c07a928c80130a149364003818a001c01a80030032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38120 : (runProg 6 (evenMask 217) (s38120,get4 s38120 0) p38120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h52 h63 h64 h76 h80 h84 h90 h93 h102 h104 h107 h116 h117 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38120 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3789,(R (R Z6816 u52 52) u116 116),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z4961,Z7627,(R u65 Z849 65)⟩,⟨Z1771,(R Z5499 u117 117),Z1771,Z1771⟩,⟨Z2735,Z6116,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4108 u117 117),Z6962,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5195 u90 90),(R (R Z7815 u52 52) u116 116),(R Z1098 u30 30)⟩,⟨(R u104 Z2074 104),(R Z5608 u107 107),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u57 Z3022 57),Z6292,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4353 u117 117),Z7154,(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),Z5296,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2259,(R (R Z5726 u38 38) u102 102),Z2259,Z2259⟩,⟨Z3373,Z6468,Z3373,Z3373⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4548 u38 38) u102 102),(R Z7358 u28 28),(R Z649 u93 93)⟩,⟨(R u63 Z1566 63),(R Z5397 u90 90),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2451 u127 127),Z5918,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3589,(R (R Z6696 u52 52) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3854,(R (R Z6854 u52 52) u116 116),(R u65 Z23 65)⟩,⟨Z909,Z4983,(R (R Z7671 u52 52) u116 116),Z909⟩,⟨Z1822,(R Z5524 u93 93),Z1822,Z1822⟩,⟨Z2837,Z6168,Z2837,Z2837⟩⟩,⟨⟨Z294,Z4229,Z7002,Z294⟩,⟨Z1124,(R Z5218 u117 117),(R (R Z7852 u52 52) u116 116),Z1124⟩,⟨(R u121 Z2126 121),Z5636,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3107,(R Z6326 u80 80),Z3107,Z3107⟩⟩,⟨⟨(R u76 Z470 76),(R Z4392 u93 93),Z7202,(R u76 Z470 76)⟩,⟨(R Z1365 u28 28),(R (R (R (R Z5329 u38 38) u90 90) u93 93) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2297,(R Z5756 u107 107),Z2297,Z2297⟩,⟨Z3427,Z6532,Z3427,Z3427⟩⟩,⟨⟨Z684,(R Z4614 u107 107),(R Z7420 u80 80),Z684⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5429 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z5978,Z2507,Z2507⟩,⟨Z3641,Z6732,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,(R Z6891 u28 28),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R (R Z5006 u38 38) u102 102),(R Z7742 u28 28),(R Z966 u84 84)⟩,⟨Z1885,(R Z5549 u93 93),Z1885,Z1885⟩,⟨(R u57 Z2941 57),Z6204,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4275 u90 90),(R (R Z7036 u52 52) u116 116),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),Z5242,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2171,Z5666,Z2171,Z2171⟩,⟨(R u126 Z3208 126),Z6368,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4442,Z7262,(R Z545 u107 107)⟩,⟨Z1388,(R (R (R Z5352 u38 38) u90 90) u102 102),Z1388,Z1388⟩,⟨Z2336,(R Z5790 u107 107),Z2336,Z2336⟩,⟨Z3477,Z6572,Z3477,Z3477⟩⟩,⟨⟨(R u7 Z716 7),Z4702,(R (R Z7499 u52 52) u116 116),(R u7 Z716 7)⟩,⟨(R u1 Z1677 1),Z5452,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2582 u52 52),Z6016,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3710,Z6765,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z88,Z4064,Z6925,Z88⟩,⟨Z1049,Z5029,Z7779,Z1049⟩,⟨(R u7 Z1996 7),(R (R Z5582 u93 93) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2960 121),Z6242,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4322,(R Z7074 u80 80),(R u7 Z339 7)⟩,⟨Z1210,(R (R Z5266 u38 38) u102 102),Z1210,Z1210⟩,⟨Z2202,Z5700,Z2202,Z2202⟩,⟨Z3322,(R Z6410 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z599,(R (R Z4514 u38 38) u102 102),(R Z7303 u80 80),Z599⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5374 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),Z5823,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3531,Z6632,Z3531,Z3531⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4941 u38 38) u90 90) u102 102),(R (R Z7564 u52 52) u116 116),(R Z779 u12 12)⟩,⟨(R Z1734 u38 38),(R Z5473 u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2637 u52 52),Z6060,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3742,(R (R (R Z6791 u52 52) u80 80) u116 116),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3805,(R (R Z6827 u52 52) u116 116),(R u1 Z11 1)⟩,⟨(R u65 Z856 65),(R Z4967 u93 93),Z7636,(R u65 Z856 65)⟩,⟨Z1787,(R (R (R Z5510 u38 38) u93 93) u102 102),Z1787,Z1787⟩,⟨(R Z2743 u61 61),Z6126,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4192 u90 90),(R (R Z6969 u52 52) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R Z5201 u90 90),Z7822,Z1103⟩,⟨Z2083,Z5612,Z2083,Z2083⟩,⟨(R u57 Z3032 57),(R Z6300 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4371 u93 93),(R (R Z7170 u52 52) u116 116),(R u65 Z427 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5308 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2279,(R (R Z5732 u38 38) u102 102),Z2279,Z2279⟩,⟨Z3382,Z6484,Z3382,Z3382⟩⟩,⟨⟨Z653,Z4567,Z7366,Z653⟩,⟨Z1584,(R Z5406 u90 90),Z1584,Z1584⟩,⟨Z2455,Z5954,Z2455,Z2455⟩,⟨Z3595,(R (R Z6704 u52 52) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R (R Z6861 u52 52) u116 116),(R u65 Z28 65)⟩,⟨(R Z915 u90 90),Z4989,(R Z7693 u28 28),(R Z915 u90 90)⟩,⟨(R u104 Z1845 104),(R Z5530 u93 93),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2843 63),(R Z6176 u80 80),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4240 u117 117),(R (R Z7014 u52 52) u116 116),(R Z298 u102 102)⟩,⟨Z1128,(R (R (R Z5224 u38 38) u93 93) u102 102),Z1128,Z1128⟩,⟨Z2140,Z5645,Z2140,Z2140⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6338 u80 80),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4405 u93 93) u117 117),Z7220,(R u76 Z481 76)⟩,⟨Z1370,(R (R Z5334 u90 90) u93 93),Z1370,Z1370⟩,⟨Z2304,Z5762,Z2304,Z2304⟩,⟨Z3445,(R Z6538 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z696,Z4630,(R (R Z7447 u28 28) u80 80),Z696⟩,⟨Z1643,(R Z5434 u107 107),Z1643,Z1643⟩,⟨(R u57 Z2518 57),Z5988,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3647,Z6744,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R (R Z6899 u52 52) u116 116),(R u1 Z45 1)⟩,⟨(R u20 Z973 20),(R Z5012 u107 107),(R Z7748 u28 28),(R u20 Z973 20)⟩,⟨(R Z1895 u38 38),(R (R Z5557 u93 93) u107 107),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6218,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4282 u90 90),Z7055,(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),Z5248,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2180,(R Z5672 u107 107),Z2180,Z2180⟩,⟨(R u63 Z3230 63),Z6376,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4453 u117 117),(R (R Z7276 u52 52) u116 116),(R u76 Z580 76)⟩,⟨Z1392,(R Z5358 u90 90),Z1392,Z1392⟩,⟨Z2345,(R Z5796 u107 107),Z2345,Z2345⟩,⟨Z3505,Z6586,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z723 7),Z4922,Z7515,(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),(R (R Z5457 u38 38) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,Z6026,Z2596,Z2596⟩,⟨Z3716,Z6770,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4078 u38 38) u102 102),Z6931,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5034,(R (R Z7785 u52 52) u116 116),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5591,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2964 121),Z6252,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4331,(R (R Z7093 u52 52) u116 116),(R u71 Z363 71)⟩,⟨(R u120 Z1223 120),Z5271,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2212,(R (R Z5710 u38 38) u102 102),Z2212,Z2212⟩,⟨Z3326,Z6424,Z3326,Z3326⟩⟩,⟨⟨Z615,(R (R Z4523 u38 38) u102 102),(R Z7322 u28 28),Z615⟩,⟨(R u126 Z1542 126),(R Z5380 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2393 126),(R Z5833 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3550,(R (R Z6645 u52 52) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R Z783 u12 12),(R Z4945 u90 90),Z7584,(R Z783 u12 12)⟩,⟨Z1752,(R (R Z5477 u107 107) u117 117),Z1752,Z1752⟩,⟨(R Z2661 u116 116),Z6070,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3760,Z6797,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,Z6833,(R u1 Z15 1)⟩,⟨Z873,(R Z4971 u93 93),(R Z7646 u28 28),Z873⟩,⟨Z1794,(R Z5514 u93 93),Z1794,Z1794⟩,⟨(R u62 Z2777 62),Z6136,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z247,Z4206,Z6976,Z247⟩,⟨Z1112,(R Z5208 u93 93),(R (R Z7830 u52 52) u116 116),Z1112⟩,⟨(R u57 Z2093 57),(R Z5623 u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3048 121),(R (R Z6310 u28 28) u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z436,(R (R (R Z4379 u38 38) u93 93) u102 102),Z7179,Z436⟩,⟨Z1352,(R Z5317 u90 90),Z1352,Z1352⟩,⟨(R u76 Z2283 76),(R (R Z5738 u38 38) u102 102),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3388,(R Z6496 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z663,(R Z4590 u107 107),Z7392,Z663⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5420 u38 38) u93 93) u102 102),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2475 u40 40) u64 64),Z5962,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3613,Z6713,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,Z6878,(R u65 Z32 65)⟩,⟨(R u20 Z921 20),Z4994,Z7727,(R u20 Z921 20)⟩,⟨(R u104 Z1851 104),(R (R (R Z5535 u38 38) u93 93) u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6184,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4260 u90 90) u93 93),(R (R Z7020 u52 52) u116 116),(R u7 Z308 7)⟩,⟨(R u7 Z1137 7),(R Z5229 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2149,(R (R Z5655 u38 38) u102 102),Z2149,Z2149⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z6346 u80 80),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z512,(R Z4414 u93 93),Z7240,Z512⟩,⟨Z1375,(R (R (R Z5341 u38 38) u90 90) u102 102),Z1375,Z1375⟩,⟨(R Z2316 u61 61),Z5769,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3454,(R Z6548 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R Z702 u80 80),Z4642,(R (R (R Z7466 u52 52) u80 80) u116 116),(R Z702 u80 80)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5438,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u121 Z2547 121),Z5996,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3661,Z6750,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3899,Z6911,(R u65 Z65 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z5016,(R Z7755 u28 28),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R (R Z1921 u102 102) u117 117),(R (R Z5562 u93 93) u117 117),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u121 Z2952 121),(R (R Z6226 u52 52) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4294 u90 90),Z7060,(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),Z5256,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2187,(R Z5678 u107 107),Z2187,Z2187⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6390,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z587 76),Z4474,(R (R Z7290 u52 52) u116 116),(R u76 Z587 76)⟩,⟨(R u76 Z1430 76),(R (R (R (R Z5364 u38 38) u90 90) u102 102) u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 Z2351 62),(R Z5802 u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3517,(R (R Z6596 u52 52) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z746 71),Z4931,(R Z7524 u28 28),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),(R (R Z5462 u38 38) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2611,Z6040,Z2611,Z2611⟩,⟨Z3725,(R Z6779 u80 80),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4082,(R (R Z6936 u28 28) u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,Z5040,(R (R Z7794 u52 52) u116 116),Z1082⟩,⟨(R u71 Z2019 71),(R (R Z5598 u38 38) u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6260,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4336 u107 107),(R Z7133 u28 28),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1235,(R Z5278 u107 107),Z1235,Z1235⟩,⟨Z2244,(R (R Z5715 u38 38) u102 102),Z2244,Z2244⟩,⟨Z3339,(R (R Z6442 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z623,(R (R Z4530 u38 38) u102 102),(R (R Z7341 u52 52) u116 116),Z623⟩,⟨Z1554,(R (R Z5385 u90 90) u107 107),Z1554,Z1554⟩,⟨(R u63 Z2404 63),Z5874,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3568,Z6658,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z817 1),(R Z4952 u93 93),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u1 Z817 1)⟩,⟨(R Z1759 u102 102),Z5483,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2665,Z6092,Z2665,Z2665⟩,⟨Z3775,(R (R Z6804 u52 52) u116 116),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R Z6845 u28 28),(R u65 Z19 65)⟩,⟨Z881,Z4979,Z7654,Z881⟩,⟨(R Z1816 u107 107),(R Z5519 u93 93),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6154,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4218 u107 107),Z6988,(R Z270 u38 38)⟩,⟨Z1116,Z5212,(R (R Z7840 u52 52) u116 116),Z1116⟩,⟨Z2105,Z5630,Z2105,Z2105⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6318 u80 80),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z459,(R Z4384 u93 93),(R (R Z7186 u52 52) u116 116),Z459⟩,⟨Z1360,(R (R Z5323 u90 90) u117 117),Z1360,Z1360⟩,⟨(R u76 Z2287 76),(R (R (R Z5748 u38 38) u102 102) u117 117),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3417,Z6520,Z3417,Z3417⟩⟩,⟨⟨(R Z676 u30 30),(R Z4603 u107 107),(R Z7405 u80 80),(R Z676 u30 30)⟩,⟨Z1606,(R Z5424 u93 93),Z1606,Z1606⟩,⟨(R u104 Z2482 104),(R Z5970 u80 80),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3617,Z6723,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R (R Z6883 u52 52) u116 116),(R u1 Z36 1)⟩,⟨Z943,(R (R Z5002 u38 38) u102 102),(R Z7737 u28 28),Z943⟩,⟨Z1859,(R (R (R Z5540 u38 38) u93 93) u102 102),Z1859,Z1859⟩,⟨(R u57 Z2933 57),(R Z6196 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4270 u38 38) u90 90) u102 102),Z7026,(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R (R Z5236 u38 38) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2159,(R (R (R Z5659 u38 38) u102 102) u117 117),Z2159,Z2159⟩,⟨(R u126 Z3204 126),Z6356,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z519,(R (R Z4428 u38 38) u102 102),(R Z7254 u28 28),Z519⟩,⟨Z1379,(R Z5346 u90 90),Z1379,Z1379⟩,⟨Z2322,Z5777,Z2322,Z2322⟩,⟨Z3470,(R (R (R Z6562 u28 28) u52 52) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z707 7),Z4666,(R (R (R Z7484 u52 52) u80 80) u116 116),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),(R Z5445 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2567,Z6004,Z2567,Z2567⟩,⟨Z3668,Z6757,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4055,Z6920,(R u65 Z69 65)⟩,⟨Z1032,(R Z5022 u107 107),(R (R (R Z7766 u28 28) u52 52) u116 116),Z1032⟩,⟨(R u7 Z1990 7),(R Z5570 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),(R Z6234 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z334,(R Z4307 u90 90),(R Z7069 u80 80),Z334⟩,⟨(R u20 Z1193 20),(R (R Z5261 u38 38) u102 102),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2194,(R Z5689 u117 117),Z2194,Z2194⟩,⟨Z3318,Z6398,Z3318,Z3318⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4494,(R (R Z7297 u28 28) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1459,(R (R (R Z5368 u38 38) u90 90) u102 102),Z1459,Z1459⟩,⟨(R u62 Z2364 62),Z5817,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3524,Z6614,Z3524,Z3524⟩⟩,⟨⟨(R Z754 u80 80),(R Z4937 u90 90),(R (R Z7544 u52 52) u116 116),(R Z754 u80 80)⟩,⟨Z1712,Z5467,Z1712,Z1712⟩,⟨Z2629,Z6048,Z2629,Z2629⟩,⟨Z3735,(R Z6785 u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4092,(R Z6942 u80 80),(R u76 Z182 76)⟩,⟨Z1089,Z5049,(R (R Z7801 u52 52) u116 116),Z1089⟩,⟨(R u104 Z2061 104),(R (R Z5602 u38 38) u102 102),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3018,Z6278,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z396 1),Z4343,(R (R Z7143 u52 52) u116 116),(R u1 Z396 1)⟩,⟨(R u57 Z1245 57),(R Z5288 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2250,(R (R (R Z5720 u38 38) u102 102) u107 107),Z2250,Z2250⟩,⟨Z3353,(R Z6454 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z632,(R (R (R Z4540 u38 38) u102 102) u117 117),(R Z7353 u28 28),Z632⟩,⟨(R u63 Z1562 63),(R Z5391 u90 90),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2431,Z5898,Z2431,Z2431⟩,⟨Z3574,(R (R Z6668 u52 52) u116 116),Z3574,Z3574⟩⟩,⟨⟨Z833,Z4956,Z7614,Z833⟩,⟨(R Z1763 u102 102),(R Z5490 u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2726,Z6104,Z2726,Z2726⟩,⟨Z3782,Z6811,Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3792,Z6818,(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z4962 u117 117),(R (R Z7628 u52 52) u116 116),(R u65 Z851 65)⟩,⟨Z1773,Z5501,Z1773,Z1773⟩,⟨Z2738,Z6118,Z2738,Z2738⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4114,Z6964,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1100 u30 30),(R Z5196 u90 90),(R (R Z7817 u52 52) u116 116),(R Z1100 u30 30)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5609,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6294 u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4355 u117 117),Z7155,(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),Z5298,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2263,(R (R Z5727 u38 38) u102 102),Z2263,Z2263⟩,⟨Z3375,Z6472,Z3375,Z3375⟩⟩,⟨⟨(R Z650 u93 93),(R Z4554 u107 107),(R Z7359 u28 28),(R Z650 u93 93)⟩,⟨(R u63 Z1568 63),(R Z5398 u90 90),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2452 u107 107) u127 127),Z5930,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3591,Z6698,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3858,Z6856,(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4985,(R (R Z7683 u52 52) u116 116),(R (R Z911 u84 84) u90 90)⟩,⟨Z1827,(R Z5525 u93 93),Z1827,Z1827⟩,⟨(R u63 Z2839 63),Z6170,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R Z295 u102 102),Z4231,Z7003,(R Z295 u102 102)⟩,⟨Z1125,Z5220,Z1125,Z1125⟩,⟨(R u121 Z2128 121),Z5638,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6328 u80 80),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z473,(R Z4394 u93 93),Z7204,Z473⟩,⟨(R Z1366 u28 28),(R (R Z5330 u90 90) u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2299,(R (R Z5757 u107 107) u117 117),Z2299,Z2299⟩,⟨Z3430,(R Z6533 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z685,(R Z4616 u107 107),(R (R (R Z7421 u52 52) u80 80) u116 116),Z685⟩,⟨Z1633,Z5431,Z1633,Z1633⟩,⟨(R u57 Z2509 57),Z5980,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,(R Z6733 u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,Z6892,(R u1 Z41 1)⟩,⟨(R Z967 u84 84),(R (R Z5007 u38 38) u102 102),(R Z7745 u28 28),(R Z967 u84 84)⟩,⟨Z1888,(R (R Z5551 u93 93) u107 107),Z1888,Z1888⟩,⟨(R u57 Z2945 57),Z6206,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4278 u90 90) u107 107),Z7037,(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R Z5243 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2173,Z5667,Z2173,Z2173⟩,⟨(R u126 Z3209 126),Z6370,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z574 76),Z4443,(R (R Z7263 u52 52) u116 116),(R u76 Z574 76)⟩,⟨Z1389,(R Z5353 u90 90),Z1389,Z1389⟩,⟨Z2339,(R Z5791 u107 107),Z2339,Z2339⟩,⟨Z3500,Z6576,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z719 7),(R Z4714 u117 117),Z7508,(R u7 Z719 7)⟩,⟨(R u1 Z1678 1),(R (R Z5454 u38 38) u102 102),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2584 u52 52),Z6020,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3712,Z6767,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4067 u93 93),Z6926,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1072 u117 117),Z5030,(R (R Z7780 u52 52) u116 116),(R Z1072 u117 117)⟩,⟨(R u7 Z1997 7),(R (R Z5587 u38 38) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z6244,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4326 u38 38) u102 102),(R Z7075 u80 80),(R u7 Z340 7)⟩,⟨(R u120 Z1212 120),(R Z5268 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2204,(R Z5703 u117 117),Z2204,Z2204⟩,⟨Z3323,(R Z6412 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z605,(R (R Z4516 u38 38) u102 102),Z7309,Z605⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5375 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),(R Z5824 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3533,Z6638,Z3533,Z3533⟩⟩,⟨⟨(R Z780 u12 12),(R Z4942 u90 90),(R (R Z7566 u52 52) u116 116),(R Z780 u12 12)⟩,⟨Z1740,(R Z5474 u107 107),Z1740,Z1740⟩,⟨(R Z2638 u52 52),(R Z6062 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3756,Z6793,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3806,Z6830,(R u1 Z12 1)⟩,⟨Z859,(R (R (R Z4968 u38 38) u93 93) u102 102),Z7637,Z859⟩,⟨Z1788,(R Z5511 u93 93),Z1788,Z1788⟩,⟨(R Z2744 u61 61),Z6128,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4195,(R Z6972 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R Z5202 u90 90),Z7827,Z1105⟩,⟨(R u57 Z2086 57),(R Z5617 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),(R Z6302 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4374 u93 93),(R Z7173 u80 80),(R u65 Z428 65)⟩,⟨(R Z1312 u28 28),(R (R Z5313 u90 90) u93 93),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2280,(R (R Z5733 u38 38) u102 102),Z2280,Z2280⟩,⟨Z3384,(R (R Z6486 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z654,Z4570,Z7367,Z654⟩,⟨Z1585,(R (R Z5413 u90 90) u117 117),Z1585,Z1585⟩,⟨Z2458,Z5956,Z2458,Z2458⟩,⟨Z3596,Z6708,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,Z6866,(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4991 u38 38) u102 102),(R (R (R Z7695 u28 28) u52 52) u116 116),(R (R Z916 u84 84) u90 90)⟩,⟨Z1846,(R (R (R Z5532 u38 38) u93 93) u102 102),Z1846,Z1846⟩,⟨(R Z2848 u56 56),Z6178,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4255 u90 90),Z7016,(R u7 Z302 7)⟩,⟨Z1129,(R Z5225 u93 93),Z1129,Z1129⟩,⟨Z2141,(R Z5648 u117 117),Z2141,Z2141⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6340 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z484,(R (R Z4406 u93 93) u117 117),Z7224,Z484⟩,⟨Z1372,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1372,Z1372⟩,⟨Z2306,Z5763,Z2306,Z2306⟩,⟨Z3446,(R Z6542 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z699 u80 80),Z4632,(R (R (R (R Z7451 u28 28) u52 52) u80 80) u116 116),(R Z699 u80 80)⟩,⟨(R Z1654 u128 128),Z5435,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2535 121),(R Z5990 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3649,Z6745,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,Z6901,(R u65 Z62 65)⟩,⟨(R u20 Z976 20),Z5013,(R Z7751 u28 28),(R u20 Z976 20)⟩,⟨Z1897,(R Z5559 u93 93),Z1897,Z1897⟩,⟨(R u121 Z2949 121),Z6220,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4284 u90 90),Z7056,(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),(R Z5249 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2183,(R Z5673 u107 107),Z2183,Z2183⟩,⟨(R u63 Z3231 63),Z6378,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4455 u117 117),Z7287,(R u76 Z581 76)⟩,⟨Z1393,(R (R Z5359 u90 90) u117 117),Z1393,Z1393⟩,⟨Z2346,(R Z5797 u107 107),Z2346,Z2346⟩,⟨Z3509,Z6588,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4926 u38 38) u102 102),Z7518,(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),(R (R Z5458 u38 38) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2607 u116 116),Z6028,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3718,Z6772,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4079 u38 38) u102 102),(R Z6932 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,Z5036,Z7791,Z1076⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5593,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6254 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4332,Z7104,(R u104 (R u71 Z364 71) 104)⟩,⟨(R u120 Z1224 120),Z5272,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2213,(R (R Z5711 u38 38) u102 102),Z2213,Z2213⟩,⟨Z3327,Z6428,Z3327,Z3327⟩⟩,⟨⟨Z618,(R (R Z4524 u38 38) u102 102),Z7325,Z618⟩,⟨(R u126 Z1546 126),(R (R Z5382 u90 90) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2396 u102 102),Z5841,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3563,(R (R Z6646 u52 52) u116 116),Z3563,Z3563⟩⟩,⟨⟨(R Z784 u12 12),(R Z4946 u90 90),(R (R Z7586 u52 52) u116 116),(R Z784 u12 12)⟩,⟨Z1753,(R Z5479 u107 107),Z1753,Z1753⟩,⟨(R Z2662 u116 116),Z6076,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3762,Z6799,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3824,Z6835,(R u1 Z16 1)⟩,⟨(R u20 Z875 20),(R Z4974 u93 93),(R Z7648 u28 28),(R u20 Z875 20)⟩,⟨(R Z1813 u107 107),(R Z5515 u93 93),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 Z2781 62),Z6138,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z261,(R (R Z4211 u38 38) u102 102),Z6978,Z261⟩,⟨Z1113,Z5209,Z7831,Z1113⟩,⟨(R u57 Z2095 57),Z5626,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),(R (R Z6312 u28 28) u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z440,(R (R (R Z4380 u38 38) u93 93) u102 102),Z7181,Z440⟩,⟨Z1353,(R (R Z5318 u90 90) u107 107),Z1353,Z1353⟩,⟨(R u76 Z2284 76),(R (R (R Z5739 u38 38) u102 102) u117 117),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3390,Z6500,Z3390,Z3390⟩⟩,⟨⟨Z665,(R Z4594 u107 107),(R (R Z7393 u52 52) u116 116),Z665⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5421 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2477 u64 64),Z5964,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3614,Z6715,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R (R Z6879 u52 52) u116 116),(R u65 Z33 65)⟩,⟨(R u20 Z922 20),Z4995,(R (R Z7728 u52 52) u116 116),(R u20 Z922 20)⟩,⟨Z1853,(R (R (R Z5536 u38 38) u93 93) u102 102),Z1853,Z1853⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6188,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4263 u90 90),Z7021,(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),(R Z5230 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,(R (R Z5656 u38 38) u102 102),Z2151,Z2151⟩,⟨(R u126 Z3197 126),(R Z6348 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4415 u93 93),Z7241,(R Z514 u12 12)⟩,⟨Z1376,(R Z5342 u90 90),Z1376,Z1376⟩,⟨(R Z2318 u61 61),(R Z5770 u117 117),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3456,(R Z6554 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z703,Z4651,(R Z7471 u80 80),Z703⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5439 u117 117),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u121 Z2548 121),Z5998,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3663,Z6751,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3931 u38 38) u102 102),Z6916,(R u65 Z66 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5017 u117 117),(R (R (R Z7757 u28 28) u52 52) u116 116),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5564 u93 93),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u121 Z2953 121),(R (R Z6228 u52 52) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4296 u90 90),Z7061,(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),(R (R Z5258 u38 38) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2188,Z5680,Z2188,Z2188⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6392,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4478 u107 107),(R Z7293 u80 80),(R u76 Z588 76)⟩,⟨(R u76 Z1439 76),(R (R (R Z5365 u38 38) u90 90) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2354 62),(R (R Z5803 u107 107) u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3519,Z6600,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z748 71),Z4932,(R Z7527 u28 28),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),(R Z5464 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2612 u116 116),(R Z6042 u80 80),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3727,(R Z6780 u80 80),Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z141,Z4084,(R Z6937 u80 80),Z141⟩,⟨Z1083,(R Z5043 u117 117),(R (R Z7796 u52 52) u116 116),Z1083⟩,⟨(R u71 Z2021 71),(R (R (R Z5599 u38 38) u102 102) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6264,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z387,Z4340,(R Z7134 u28 28),Z387⟩,⟨(R u57 Z1239 57),(R Z5279 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2245,(R (R (R Z5717 u38 38) u102 102) u107 107),Z2245,Z2245⟩,⟨Z3341,(R (R Z6444 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z625,(R (R Z4531 u38 38) u102 102),Z7346,Z625⟩,⟨(R u63 Z1557 63),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u63 Z2407 63),Z5886,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3569,Z6660,Z3569,Z3569⟩⟩,⟨⟨(R u1 Z823 1),Z4953,Z7602,(R u1 Z823 1)⟩,⟨(R Z1760 u102 102),(R Z5484 u117 117),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2720,(R (R Z6094 u52 52) u116 116),Z2720,Z2720⟩,⟨Z3776,Z6806,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R (R (R Z6846 u28 28) u52 52) u116 116),(R u65 Z20 65)⟩,⟨Z882,(R (R Z4980 u38 38) u102 102),Z7656,Z882⟩,⟨(R Z1817 u107 107),(R (R (R Z5521 u38 38) u93 93) u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2816 126),Z6160,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4219 u107 107),(R (R Z6990 u52 52) u116 116),(R Z271 u38 38)⟩,⟨Z1119,(R Z5213 u107 107),(R (R Z7842 u52 52) u116 116),Z1119⟩,⟨(R u121 Z2115 121),Z5632,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6320 u80 80),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z460,(R (R Z4386 u93 93) u107 107),(R Z7193 u80 80),Z460⟩,⟨(R Z1362 u28 28),(R Z5325 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u76 Z2288 76),(R Z5753 u107 107),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3422,Z6524,Z3422,Z3422⟩⟩,⟨⟨(R Z677 u30 30),(R Z4604 u107 107),(R Z7408 u80 80),(R Z677 u30 30)⟩,⟨Z1614,(R Z5425 u93 93),Z1614,Z1614⟩,⟨(R u104 Z2485 104),(R Z5972 u80 80),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3618,Z6724,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,Z6887,(R u1 Z37 1)⟩,⟨Z958,(R (R (R Z5003 u38 38) u102 102) u107 107),(R Z7738 u28 28),Z958⟩,⟨(R u104 Z1862 104),(R (R Z5542 u93 93) u107 107),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u57 Z2935 57),Z6198,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4271 u38 38) u90 90) u102 102),Z7031,(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),Z5237,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2161,(R (R Z5661 u38 38) u102 102),Z2161,Z2161⟩,⟨(R u126 Z3205 126),Z6360,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z520 76),Z4430,(R (R (R Z7255 u28 28) u52 52) u116 116),(R u76 Z520 76)⟩,⟨Z1381,(R Z5347 u90 90),Z1381,Z1381⟩,⟨Z2323,Z5781,Z2323,Z2323⟩,⟨Z3471,(R (R (R Z6564 u28 28) u52 52) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z710 7),Z4667,Z7490,(R u7 Z710 7)⟩,⟨(R u1 Z1668 1),Z5447,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2570,Z6006,Z2570,Z2570⟩,⟨Z3703,Z6761,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4058 u90 90),(R Z6922 u28 28),(R u65 Z70 65)⟩,⟨Z1044,(R Z5023 u107 107),(R (R (R Z7768 u28 28) u52 52) u116 116),Z1044⟩,⟨(R u7 Z1992 7),(R (R Z5573 u93 93) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),(R Z6236 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4308 u90 90),(R Z7070 u80 80),(R u7 Z335 7)⟩,⟨Z1196,(R (R Z5262 u38 38) u102 102),Z1196,Z1196⟩,⟨Z2196,Z5691,Z2196,Z2196⟩,⟨Z3319,Z6400,Z3319,Z3319⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4498 u117 117),(R Z7298 u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1461,(R (R (R (R Z5369 u38 38) u90 90) u102 102) u117 117),Z1461,Z1461⟩,⟨(R u62 Z2367 62),Z5818,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3527,Z6620,Z3527,Z3527⟩⟩,⟨⟨Z768,(R (R Z4938 u90 90) u93 93),(R (R Z7550 u52 52) u116 116),Z768⟩,⟨Z1714,Z5468,Z1714,Z1714⟩,⟨Z2632,Z6050,Z2632,Z2632⟩,⟨Z3737,(R Z6786 u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4095,Z6955,(R u76 Z185 76)⟩,⟨Z1092,(R Z5052 u117 117),(R (R Z7806 u52 52) u116 116),Z1092⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R Z5603 u38 38) u102 102),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6284,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4344,Z7145,(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),Z5290,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2253,(R (R (R (R Z5721 u38 38) u102 102) u107 107) u117 117),Z2253,Z2253⟩,⟨Z3355,(R Z6456 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z638,(R (R Z4545 u38 38) u102 102),(R Z7354 u28 28),Z638⟩,⟨(R u63 Z1563 63),(R Z5392 u90 90),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R Z2448 u107 107) u127 127),Z5902,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3575,Z6672,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z840 65),Z4958,Z7615,(R u65 Z840 65)⟩,⟨(R Z1764 u102 102),Z5492,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2729,Z6108,Z2729,Z2729⟩,⟨Z3783,Z6812,Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3801,Z6820,(R u1 Z6 1)⟩,⟨(R u65 Z853 65),Z4964,(R (R Z7630 u52 52) u116 116),(R u65 Z853 65)⟩,⟨Z1779,(R Z5504 u117 117),Z1779,Z1779⟩,⟨(R Z2740 u61 61),Z6120,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4116,Z6965,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1101 u30 30),(R (R (R Z5197 u38 38) u90 90) u102 102),Z7820,(R Z1101 u30 30)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5610,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6296 u80 80),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4356 u117 117),(R (R Z7156 u52 52) u116 116),(R u65 Z422 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5301,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2264 u12 12),(R (R (R Z5728 u38 38) u102 102) u117 117),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3376,Z6478,Z3376,Z3376⟩⟩,⟨⟨(R Z651 u93 93),(R Z4555 u107 107),(R (R (R Z7360 u28 28) u52 52) u116 116),(R Z651 u93 93)⟩,⟨(R u63 Z1569 63),(R Z5401 u90 90),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2453 u107 107) u127 127),Z5942,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3593,Z6700,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3859,Z6857,(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4986,(R (R Z7685 u52 52) u116 116),(R (R Z912 u84 84) u90 90)⟩,⟨Z1833,(R Z5527 u93 93),Z1833,Z1833⟩,⟨(R u63 Z2840 63),Z6172,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R Z296 u102 102),Z4234,(R (R Z7007 u52 52) u116 116),(R Z296 u102 102)⟩,⟨Z1126,(R Z5222 u93 93),Z1126,Z1126⟩,⟨(R Z2131 u107 107),(R Z5639 u117 117),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6334 u80 80),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4399 u93 93),(R (R Z7213 u52 52) u116 116),(R u76 Z477 76)⟩,⟨Z1368,(R (R (R Z5331 u90 90) u93 93) u107 107),Z1368,Z1368⟩,⟨Z2300,(R Z5759 u107 107),Z2300,Z2300⟩,⟨Z3441,(R Z6534 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z686,Z4623,(R (R Z7424 u28 28) u80 80),Z686⟩,⟨Z1634,(R (R Z5432 u38 38) u102 102),Z1634,Z1634⟩,⟨(R u57 Z2512 57),Z5982,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3644,Z6740,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,Z6894,(R u1 Z43 1)⟩,⟨(R Z968 u84 84),(R (R (R Z5008 u38 38) u102 102) u117 117),(R (R (R Z7746 u28 28) u52 52) u116 116),(R Z968 u84 84)⟩,⟨(R Z1893 u38 38),(R (R Z5552 u93 93) u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2946 57),Z6208,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4279 u90 90) u107 107),(R (R Z7051 u52 52) u116 116),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),Z5245,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2175,(R Z5668 u117 117),Z2175,Z2175⟩,⟨(R (R u126 Z3210 126) u128 128),Z6372,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u76 Z575 76),Z4447,(R (R Z7270 u52 52) u116 116),(R u76 Z575 76)⟩,⟨Z1390,(R (R Z5354 u90 90) u107 107),Z1390,Z1390⟩,⟨Z2342,(R (R Z5792 u107 107) u117 117),Z2342,Z2342⟩,⟨Z3501,Z6577,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z720 7),(R Z4715 u117 117),(R (R Z7510 u52 52) u116 116),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),(R (R (R Z5455 u38 38) u102 102) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,(R (R Z6022 u52 52) u116 116),Z2585,Z2585⟩,⟨Z3713,Z6768,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4068 u93 93),Z6928,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5031,Z7783,(R (R Z1073 u93 93) u117 117)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5588,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2962 121),Z6245,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4328 u38 38) u102 102),(R Z7078 u80 80),(R u7 Z342 7)⟩,⟨(R u120 Z1217 120),Z5269,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2207,(R (R (R Z5708 u38 38) u102 102) u107 107),Z2207,Z2207⟩,⟨Z3324,Z6416,Z3324,Z3324⟩⟩,⟨⟨Z606,(R (R (R Z4518 u38 38) u102 102) u107 107),Z7313,Z606⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5376 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),Z5826,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3534,Z6642,Z3534,Z3534⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z4943 u90 90) u107 107),(R (R Z7576 u52 52) u116 116),(R Z781 u12 12)⟩,⟨Z1741,(R Z5475 u107 107),Z1741,Z1741⟩,⟨Z2658,(R Z6064 u28 28),Z2658,Z2658⟩,⟨Z3758,Z6794,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3809,Z6831,(R u1 Z13 1)⟩,⟨Z864,(R Z4969 u93 93),Z7639,Z864⟩,⟨Z1790,(R (R Z5512 u93 93) u107 107),Z1790,Z1790⟩,⟨(R Z2745 u61 61),(R Z6130 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4199 u93 93),Z6973,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1107,(R Z5203 u90 90),(R (R Z7828 u52 52) u116 116),Z1107⟩,⟨(R u57 Z2089 57),(R Z5618 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),(R Z6304 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4375 u93 93),Z7176,(R u65 Z430 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5314 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u76 Z2281 76),(R (R (R Z5734 u38 38) u102 102) u117 117),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3385,(R (R Z6488 u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z656,Z4582,(R (R Z7368 u52 52) u116 116),Z656⟩,⟨(R Z1600 u93 93),(R Z5418 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2461,Z5958,Z2461,Z2461⟩,⟨Z3609,(R (R Z6710 u52 52) u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R (R Z6867 u52 52) u116 116),(R u65 Z30 65)⟩,⟨Z917,Z4992,(R (R Z7703 u52 52) u116 116),Z917⟩,⟨Z1848,(R (R (R (R Z5533 u38 38) u93 93) u102 102) u107 107),Z1848,Z1848⟩,⟨(R u120 Z2857 120),Z6180,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4258 u90 90) u93 93),Z7018,(R u7 Z303 7)⟩,⟨(R u7 Z1132 7),(R Z5227 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2145,(R (R Z5653 u38 38) u102 102),Z2145,Z2145⟩,⟨(R u62 Z3188 62),(R (R (R Z6342 u52 52) u80 80) u116 116),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4407 u93 93) u117 117),(R (R Z7225 u52 52) u116 116),(R Z491 u90 90)⟩,⟨Z1373,(R (R Z5338 u90 90) u93 93),Z1373,Z1373⟩,⟨Z2310,Z5766,Z2310,Z2310⟩,⟨Z3447,(R Z6544 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z700 u80 80),(R Z4633 u117 117),(R Z7455 u80 80),(R Z700 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5436,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u121 Z2541 121),(R Z5992 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,(R (R Z6746 u52 52) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,Z6905,(R u65 Z63 65)⟩,⟨(R u20 Z982 20),Z5014,(R (R (R Z7752 u28 28) u52 52) u116 116),(R u20 Z982 20)⟩,⟨(R Z1919 u102 102),(R Z5560 u93 93),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2950 121),Z6222,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4286 u90 90),(R Z7058 u28 28),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),Z5251,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2185,(R Z5674 u107 107),Z2185,Z2185⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6380,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z582 76),Z4462,(R (R Z7288 u52 52) u116 116),(R u76 Z582 76)⟩,⟨(R u76 Z1426 76),(R Z5361 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2347,(R (R Z5798 u107 107) u117 117),Z2347,Z2347⟩,⟨Z3512,Z6592,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z742 71),Z4929,(R (R Z7520 u52 52) u116 116),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),(R (R Z5459 u38 38) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2608 u116 116),Z6032,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3719,Z6775,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4080 u38 38) u102 102),(R Z6933 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,Z5037,(R (R Z7792 u52 52) u116 116),Z1077⟩,⟨(R u71 Z2016 71),(R Z5594 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6256 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4334 u107 107),(R (R Z7105 u52 52) u116 116),(R u71 Z366 71)⟩,⟨(R u120 Z1228 120),(R Z5273 u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2242,(R (R Z5712 u38 38) u102 102),Z2242,Z2242⟩,⟨Z3333,Z6434,Z3333,Z3333⟩⟩,⟨⟨Z620,(R (R Z4526 u38 38) u102 102),(R Z7333 u28 28),Z620⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5383 u90 90) u107 107),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2401,(R Z5848 u117 117),Z2401,Z2401⟩,⟨Z3564,(R (R Z6648 u52 52) u116 116),Z3564,Z3564⟩⟩,⟨⟨Z811,(R Z4947 u90 90),(R Z7590 u28 28),Z811⟩,⟨Z1754,Z5481,Z1754,Z1754⟩,⟨(R Z2663 u116 116),Z6080,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3763,Z6800,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3825,(R (R Z6837 u52 52) u116 116),(R u1 Z17 1)⟩,⟨(R u20 Z877 20),(R (R Z4975 u93 93) u117 117),(R Z7649 u28 28),(R u20 Z877 20)⟩,⟨Z1814,(R Z5516 u93 93),Z1814,Z1814⟩,⟨(R u62 Z2790 62),Z6144,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z268,(R (R Z4212 u38 38) u102 102),Z6979,Z268⟩,⟨Z1114,Z5210,(R (R Z7832 u52 52) u116 116),Z1114⟩,⟨(R u57 Z2097 57),Z5627,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6314 u80 80),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z446,(R Z4382 u93 93),Z7184,Z446⟩,⟨Z1355,(R Z5319 u90 90),Z1355,Z1355⟩,⟨Z2285,(R (R Z5741 u38 38) u102 102),Z2285,Z2285⟩,⟨Z3413,Z6508,Z3413,Z3413⟩⟩,⟨⟨Z667,(R Z4595 u107 107),(R Z7398 u80 80),Z667⟩,⟨(R Z1604 u127 127),(R (R Z5422 u93 93) u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2478 u40 40) u64 64),Z5966,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3615,(R Z6716 u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R (R Z6881 u52 52) u116 116),(R u65 Z34 65)⟩,⟨(R u20 Z924 20),Z4997,(R (R Z7732 u52 52) u116 116),(R u20 Z924 20)⟩,⟨(R u104 Z1855 104),(R (R (R Z5537 u38 38) u93 93) u102 102),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6192,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4266 u90 90),Z7023,(R u7 Z310 7)⟩,⟨(R u7 Z1141 7),(R (R Z5231 u93 93) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2154,(R (R Z5657 u38 38) u102 102),Z2154,Z2154⟩,⟨(R u126 Z3198 126),Z6352,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4426 u38 38) u102 102),Z7244,(R Z515 u12 12)⟩,⟨Z1377,(R (R Z5343 u90 90) u107 107),Z1377,Z1377⟩,⟨(R Z2319 u61 61),Z5772,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3458,(R Z6558 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R Z704 u80 80),Z4654,(R (R (R Z7472 u52 52) u80 80) u116 116),(R Z704 u80 80)⟩,⟨Z1659,Z5441,Z1659,Z1659⟩,⟨Z2560,Z6000,Z2560,Z2560⟩,⟨Z3665,Z6752,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3939 u107 107),Z6918,(R u65 Z67 65)⟩,⟨Z1023,Z5019,(R Z7763 u28 28),Z1023⟩,⟨(R Z1923 u117 117),(R Z5567 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2954 121),Z6230,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4300 u90 90) u117 117),Z7064,(R u71 Z332 71)⟩,⟨Z1182,(R (R (R Z5259 u38 38) u102 102) u107 107),Z1182,Z1182⟩,⟨Z2191,Z5685,Z2191,Z2191⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z6394 u52 52) u116 116),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u76 Z592 76),Z4486,(R Z7294 u80 80),(R u76 Z592 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5366 u38 38) u90 90) u102 102),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2358 62),(R Z5809 u107 107),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3521,Z6602,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z749 71),(R Z4933 u117 117),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),Z5465,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,(R Z6044 u80 80),Z2613,Z2613⟩,⟨Z3732,(R Z6781 u80 80),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4086 u107 107),(R Z6938 u80 80),(R u20 Z160 20)⟩,⟨Z1086,Z5045,Z7799,Z1086⟩,⟨(R u71 Z2022 71),(R (R Z5600 u38 38) u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6268,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4341,(R (R (R Z7135 u28 28) u52 52) u116 116),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R Z5283 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2247,(R (R (R Z5718 u38 38) u102 102) u107 107),Z2247,Z2247⟩,⟨Z3351,Z6448,Z3351,Z3351⟩⟩,⟨⟨Z626,(R (R Z4535 u38 38) u102 102),Z7349,Z626⟩,⟨Z1558,(R (R Z5388 u90 90) u107 107),Z1558,Z1558⟩,⟨(R u63 Z2413 63),Z5890,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3570,Z6664,Z3570,Z3570⟩⟩,⟨⟨(R u1 Z825 1),Z4954,(R (R Z7603 u52 52) u116 116),(R u1 Z825 1)⟩,⟨(R Z1761 u102 102),Z5488,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2722,(R (R Z6096 u52 52) u116 116),Z2722,Z2722⟩,⟨Z3778,Z6807,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,(R Z6847 u28 28),(R u65 Z21 65)⟩,⟨Z884,Z4981,Z7657,Z884⟩,⟨Z1818,(R Z5522 u93 93),Z1818,Z1818⟩,⟨Z2825,(R (R Z6162 u52 52) u116 116),Z2825,Z2825⟩⟩,⟨⟨Z287,Z4221,(R Z6997 u28 28),Z287⟩,⟨Z1121,Z5216,(R (R Z7849 u52 52) u116 116),Z1121⟩,⟨(R u121 Z2117 121),Z5633,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6322 u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4387 u93 93) u107 107),(R Z7199 u80 80),(R Z462 u12 12)⟩,⟨(R Z1363 u28 28),(R (R Z5327 u90 90) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2289 u107 107),(R Z5754 u107 107),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3424,(R (R Z6526 u52 52) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4607 u107 107) u117 117),(R (R (R Z7409 u52 52) u80 80) u116 116),(R Z678 u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5426 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u104 Z2491 104),Z5974,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3619,Z6725,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3877,Z6888,(R u1 Z38 1)⟩,⟨Z961,(R (R Z5004 u38 38) u102 102),(R (R (R Z7739 u28 28) u52 52) u116 116),Z961⟩,⟨(R Z1868 u116 116),(R Z5543 u93 93),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z2939 57),Z6200,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4272 u38 38) u90 90) u102 102),(R (R Z7032 u52 52) u116 116),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),Z5239,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2162,(R Z5663 u107 107),Z2162,Z2162⟩,⟨(R u126 Z3206 126),(R Z6362 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4434 u107 107),Z7258,(R u76 Z522 76)⟩,⟨Z1384,(R (R Z5348 u90 90) u117 117),Z1384,Z1384⟩,⟨Z2332,(R Z5784 u117 117),Z2332,Z2332⟩,⟨Z3472,(R Z6566 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z713 7),(R Z4679 u117 117),Z7494,(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),Z5449,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2579,Z6008,Z2579,Z2579⟩,⟨Z3707,(R (R Z6762 u52 52) u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4059 u90 90),Z6923,(R u65 Z71 65)⟩,⟨Z1046,(R (R Z5025 u107 107) u117 117),(R (R Z7774 u52 52) u116 116),Z1046⟩,⟨(R u7 Z1993 7),(R (R Z5577 u93 93) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2958 121),Z6238,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4315 u93 93),(R (R Z7072 u28 28) u80 80),(R u7 Z336 7)⟩,⟨(R u20 Z1199 20),(R (R Z5263 u38 38) u102 102),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2198,Z5696,Z2198,Z2198⟩,⟨Z3320,Z6404,Z3320,Z3320⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4506,(R Z7299 u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1464,(R (R (R Z5371 u38 38) u90 90) u102 102),Z1464,Z1464⟩,⟨(R Z2370 u38 38),(R Z5819 u117 117),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3528,(R (R Z6622 u52 52) u116 116),Z3528,Z3528⟩⟩,⟨⟨Z774,(R Z4939 u90 90),Z7561,Z774⟩,⟨Z1726,(R Z5469 u117 117),Z1726,Z1726⟩,⟨(R Z2634 u52 52),Z6052,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3739,(R Z6787 u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4099,(R (R Z6957 u52 52) u116 116),(R Z190 u84 84)⟩,⟨Z1095,(R Z5193 u90 90),Z7812,Z1095⟩,⟨(R u120 (R u104 Z2064 104) 120),(R (R (R Z5604 u38 38) u102 102) u117 117),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u57 Z3020 57),(R (R Z6286 u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4347,Z7148,(R u1 Z402 1)⟩,⟨(R u57 Z1253 57),Z5292,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2254,(R (R (R Z5723 u38 38) u102 102) u107 107),Z2254,Z2254⟩,⟨Z3359,Z6460,Z3359,Z3359⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4546 u38 38) u102 102),(R Z7355 u28 28),(R Z646 u93 93)⟩,⟨Z1564,(R (R Z5393 u90 90) u117 117),Z1564,Z1564⟩,⟨(R Z2449 u107 107),Z5906,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3577,Z6692,Z3577,Z3577⟩⟩,⟨⟨(R u65 Z843 65),Z4959,(R (R Z7616 u52 52) u116 116),(R u65 Z843 65)⟩,⟨Z1765,Z5494,Z1765,Z1765⟩,⟨Z2731,(R Z6112 u80 80),Z2731,Z2731⟩,⟨Z3786,Z6814,Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3803,Z6823,(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R Z4966 u93 93),(R (R Z7632 u52 52) u116 116),(R u65 Z854 65)⟩,⟨Z1782,(R Z5509 u93 93),Z1782,Z1782⟩,⟨(R Z2741 u61 61),Z6124,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4191 u90 90),Z6968,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1102 u30 30),(R Z5200 u90 90),(R (R Z7821 u52 52) u116 116),(R Z1102 u30 30)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5611,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6298 u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4362,(R (R Z7168 u52 52) u116 116),(R u65 Z424 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5305,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2266 u12 12),(R (R Z5730 u38 38) u102 102),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3378,Z6480,Z3378,Z3378⟩⟩,⟨⟨Z652,Z4562,Z7364,Z652⟩,⟨Z1574,(R Z5403 u90 90),Z1574,Z1574⟩,⟨Z2454,Z5950,Z2454,Z2454⟩,⟨Z3594,(R (R Z6702 u52 52) u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3860,Z6860,(R u65 Z27 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4987 u117 117),(R Z7691 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R Z5528 u93 93) u117 117),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u63 Z2842 63),(R Z6174 u80 80),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R Z297 u102 102),Z4236,Z7008,(R Z297 u102 102)⟩,⟨Z1127,(R Z5223 u93 93),Z1127,Z1127⟩,⟨Z2136,(R Z5643 u117 117),Z2136,Z2136⟩,⟨(R Z3120 u128 128),(R Z6336 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4402 u93 93),Z7216,(R u76 Z479 76)⟩,⟨Z1369,(R (R Z5332 u90 90) u93 93),Z1369,Z1369⟩,⟨Z2302,Z5761,Z2302,Z2302⟩,⟨Z3443,(R Z6536 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z687,Z4624,(R (R (R Z7442 u52 52) u80 80) u116 116),Z687⟩,⟨Z1637,Z5433,Z1637,Z1637⟩,⟨(R u57 Z2515 57),Z5984,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3645,Z6741,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,Z6897,(R u1 Z44 1)⟩,⟨(R u20 Z971 20),(R (R Z5010 u38 38) u102 102),(R Z7747 u28 28),(R u20 Z971 20)⟩,⟨(R Z1894 u38 38),(R (R (R Z5555 u93 93) u107 107) u117 117),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2947 57),Z6212,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4281 u90 90),Z7054,(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R (R Z5247 u38 38) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2177,Z5670,Z2177,Z2177⟩,⟨(R u63 Z3229 63),Z6374,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u76 Z576 76),Z4450,Z7275,(R u76 Z576 76)⟩,⟨Z1391,(R Z5356 u90 90),Z1391,Z1391⟩,⟨Z2344,(R Z5794 u107 107),Z2344,Z2344⟩,⟨Z3503,Z6580,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z722 7),(R Z4921 u90 90),Z7513,(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),(R (R Z5456 u38 38) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2586 u52 52),(R (R Z6024 u52 52) u116 116),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3715,(R Z6769 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4071,Z6929,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5032 u117 117),Z7784,(R (R Z1074 u93 93) u117 117)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5589 u107 107),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2963 121),Z6248,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4330,(R Z7079 u80 80),(R u71 Z361 71)⟩,⟨Z1222,Z5270,Z1222,Z1222⟩,⟨Z2210,(R (R Z5709 u38 38) u102 102),Z2210,Z2210⟩,⟨Z3325,Z6422,Z3325,Z3325⟩⟩,⟨⟨Z609,(R (R (R Z4520 u38 38) u102 102) u107 107),Z7320,Z609⟩,⟨(R u126 Z1541 126),(R Z5377 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2390 126),(R Z5828 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3545,Z6644,Z3545,Z3545⟩⟩,⟨⟨Z782,(R Z4944 u90 90),Z7581,Z782⟩,⟨Z1746,(R Z5476 u107 107),Z1746,Z1746⟩,⟨(R Z2660 u116 116),Z6068,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3759,Z6795,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3821,Z6832,(R u1 Z14 1)⟩,⟨(R u20 Z866 20),(R (R Z4970 u93 93) u107 107),(R Z7643 u28 28),(R u20 Z866 20)⟩,⟨Z1791,(R Z5513 u93 93),Z1791,Z1791⟩,⟨Z2772,Z6134,Z2772,Z2772⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4203,Z6975,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,(R Z5206 u90 90),Z7829,Z1108⟩,⟨(R u57 Z2091 57),(R Z5620 u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3046 121),(R Z6308 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4378 u38 38) u93 93) u102 102),(R Z7178 u28 28),(R u65 Z431 65)⟩,⟨Z1341,(R (R (R Z5316 u38 38) u90 90) u102 102),Z1341,Z1341⟩,⟨Z2282,(R (R Z5736 u38 38) u102 102),Z2282,Z2282⟩,⟨Z3386,Z6492,Z3386,Z3386⟩⟩,⟨⟨Z657,Z4584,Z7379,Z657⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5419 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2467,Z5960,Z2467,Z2467⟩,⟨Z3610,(R (R Z6712 u52 52) u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R (R Z6872 u52 52) u116 116),(R u65 Z31 65)⟩,⟨(R u20 Z919 20),(R Z4993 u107 107),(R (R Z7716 u52 52) u116 116),(R u20 Z919 20)⟩,⟨(R u104 Z1849 104),(R (R (R Z5534 u38 38) u93 93) u102 102),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u120 Z2858 120),Z6182,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4259 u90 90) u93 93),Z7019,(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),(R Z5228 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2147,(R (R (R Z5654 u38 38) u102 102) u107 107),Z2147,Z2147⟩,⟨(R u62 Z3191 62),(R (R (R Z6344 u52 52) u80 80) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z493,(R (R Z4408 u93 93) u117 117),(R Z7228 u28 28),Z493⟩,⟨Z1374,(R Z5340 u90 90),Z1374,Z1374⟩,⟨Z2313,Z5768,Z2313,Z2313⟩,⟨Z3452,(R Z6546 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R Z701 u80 80),(R Z4636 u117 117),(R (R (R Z7459 u52 52) u80 80) u116 116),(R Z701 u80 80)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5437,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u121 Z2542 121),Z5994,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3656,Z6748,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,Z6909,(R u65 Z64 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5015,(R Z7753 u28 28),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5561 u93 93),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u121 Z2951 121),Z6224,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4291 u90 90),Z7059,(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),Z5253,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2186,(R (R Z5676 u107 107) u117 117),Z2186,Z2186⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6386,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4470 u38 38) u102 102),Z7289,(R u76 Z586 76)⟩,⟨Z1427,(R (R (R Z5363 u38 38) u90 90) u102 102),Z1427,Z1427⟩,⟨Z2348,(R Z5800 u107 107),Z2348,Z2348⟩,⟨Z3515,(R (R Z6594 u52 52) u116 116),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z745 71),Z4930,(R Z7523 u28 28),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),(R (R (R Z5460 u38 38) u102 102) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2610 u116 116),Z6036,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3722,(R (R Z6777 u52 52) u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4081,(R Z6934 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R Z5038 u117 117),Z7793,Z1079⟩,⟨(R u71 Z2018 71),Z5596,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6258,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4335 u107 107),(R (R Z7126 u52 52) u116 116),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1229 u84 84),Z5275,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2243,(R (R (R Z5713 u38 38) u102 102) u117 117),Z2243,Z2243⟩,⟨Z3337,Z6440,Z3337,Z3337⟩⟩,⟨⟨Z621,(R (R Z4528 u38 38) u102 102),Z7334,Z621⟩,⟨Z1553,(R (R Z5384 u90 90) u107 107),Z1553,Z1553⟩,⟨Z2402,(R Z5858 u117 117),Z2402,Z2402⟩,⟨Z3566,Z6652,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z814 1),(R Z4950 u90 90),(R Z7594 u28 28),(R u1 Z814 1)⟩,⟨Z1758,Z5482,Z1758,Z1758⟩,⟨(R Z2664 u116 116),Z6086,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3764,Z6802,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R Z6842 u28 28),(R u1 Z18 1)⟩,⟨(R u20 Z879 20),(R Z4977 u93 93),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u20 Z879 20)⟩,⟨(R Z1815 u107 107),(R (R Z5517 u93 93) u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6148,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R Z269 u38 38),Z4215,Z6981,(R Z269 u38 38)⟩,⟨Z1115,(R (R Z5211 u38 38) u102 102),(R (R Z7838 u52 52) u116 116),Z1115⟩,⟨(R u57 Z2099 57),(R Z5628 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3071,(R Z6316 u80 80),Z3071,Z3071⟩⟩,⟨⟨Z450,(R Z4383 u93 93),Z7185,Z450⟩,⟨Z1358,(R Z5321 u90 90),Z1358,Z1358⟩,⟨(R u76 Z2286 76),(R (R Z5745 u38 38) u102 102),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3415,Z6512,Z3415,Z3415⟩⟩,⟨⟨(R Z675 u30 30),(R Z4602 u107 107),(R Z7400 u80 80),(R Z675 u30 30)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5423 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2480 u40 40) u64 64),Z5968,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3616,Z6719,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,Z3874,Z6882,Z35⟩,⟨(R u20 Z926 20),Z5000,(R Z7735 u28 28),(R u20 Z926 20)⟩,⟨(R u104 Z1857 104),(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6194 u28 28),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4267 u90 90),Z7024,(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R Z5233 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2157,(R (R Z5658 u38 38) u102 102),Z2157,Z2157⟩,⟨(R u126 Z3199 126),Z6354,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4427 u38 38) u102 102),(R (R Z7246 u52 52) u116 116),(R Z518 u12 12)⟩,⟨Z1378,(R Z5344 u90 90),Z1378,Z1378⟩,⟨(R Z2320 u61 61),(R Z5775 u117 117),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3469,(R Z6560 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z705,(R Z4659 u117 117),(R Z7483 u80 80),Z705⟩,⟨(R u1 Z1663 1),(R (R Z5443 u38 38) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2566,Z6002,Z2566,Z2566⟩,⟨Z3666,Z6753,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3967,Z6919,(R u65 Z68 65)⟩,⟨Z1027,(R Z5021 u107 107),(R (R (R Z7764 u28 28) u52 52) u116 116),Z1027⟩,⟨Z1977,(R (R Z5568 u93 93) u117 117),Z1977,Z1977⟩,⟨(R u121 Z2955 121),Z6232,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4306 u90 90),(R Z7068 u80 80),(R u71 Z333 71)⟩,⟨(R u20 Z1187 20),(R (R Z5260 u38 38) u102 102),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2193,Z5688,Z2193,Z2193⟩,⟨Z3317,(R (R Z6396 u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4490,(R Z7295 u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1458,(R (R (R Z5367 u38 38) u90 90) u102 102),Z1458,Z1458⟩,⟨(R u62 Z2360 62),(R (R Z5812 u107 107) u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3522,Z6608,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z751 71),Z4935,(R (R Z7537 u52 52) u116 116),(R u71 Z751 71)⟩,⟨Z1706,Z5466,Z1706,Z1706⟩,⟨Z2625,Z6046,Z2625,Z2625⟩,⟨Z3733,(R Z6782 u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4089,(R Z6939 u80 80),(R Z163 u12 12)⟩,⟨Z1088,(R Z5047 u117 117),Z7800,Z1088⟩,⟨(R u71 Z2023 71),(R (R Z5601 u38 38) u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6272,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4342,Z7139,(R u1 Z392 1)⟩,⟨(R u57 Z1244 57),Z5287,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2248,(R (R (R Z5719 u38 38) u102 102) u107 107),Z2248,Z2248⟩,⟨Z3352,Z6452,Z3352,Z3352⟩⟩,⟨⟨Z629,(R (R (R Z4539 u38 38) u102 102) u117 117),(R (R Z7351 u52 52) u116 116),Z629⟩,⟨(R u63 Z1560 63),(R Z5390 u90 90),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2429,(R Z5894 u80 80),Z2429,Z2429⟩,⟨Z3572,(R (R Z6666 u52 52) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4955 u38 38) u102 102),(R (R Z7610 u52 52) u116 116),(R u1 Z827 1)⟩,⟨Z1762,Z5489,Z1762,Z1762⟩,⟨Z2723,Z6100,Z2723,Z2723⟩,⟨Z3780,Z6810,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3840,Z6853,(R u65 Z22 65)⟩,⟨Z897,(R Z4982 u107 107),(R (R Z7665 u52 52) u116 116),Z897⟩,⟨Z1820,(R (R Z5523 u93 93) u107 107),Z1820,Z1820⟩,⟨(R u63 Z2836 63),(R (R Z6164 u52 52) u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z290,Z4227,(R (R (R Z6999 u28 28) u52 52) u116 116),Z290⟩,⟨Z1123,Z5217,(R (R Z7851 u52 52) u116 116),Z1123⟩,⟨(R u121 Z2119 121),(R Z5634 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6324 u80 80),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4391 u93 93),(R (R (R Z7200 u52 52) u80 80) u116 116),(R u76 Z467 76)⟩,⟨(R Z1364 u28 28),(R (R Z5328 u90 90) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,(R Z5755 u107 107),Z2295,Z2295⟩,⟨Z3425,(R (R Z6528 u52 52) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z683,(R (R Z4608 u107 107) u117 117),(R Z7412 u80 80),Z683⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5427 u93 93) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2503 u80 80) u128 128),Z5976,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3620,(R (R Z6729 u52 52) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,Z6889,(R u1 Z39 1)⟩,⟨(R Z964 u84 84),(R (R Z5005 u38 38) u102 102),(R Z7740 u28 28),(R Z964 u84 84)⟩,⟨Z1871,(R (R Z5547 u93 93) u117 117),Z1871,Z1871⟩,⟨(R u57 Z2940 57),Z6202,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4274 u90 90),Z7035,(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),Z5241,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2164,Z5665,Z2164,Z2164⟩,⟨(R u126 Z3207 126),(R Z6364 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4435 u107 107),Z7261,(R u76 Z525 76)⟩,⟨Z1386,(R Z5350 u90 90),Z1386,Z1386⟩,⟨Z2334,(R Z5789 u107 107),Z2334,Z2334⟩,⟨Z3473,(R Z6568 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R u7 Z714 7),Z4687,Z7497,(R u7 Z714 7)⟩,⟨(R u1 Z1674 1),(R Z5450 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2581 u52 52),Z6014,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3708,(R Z6764 u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z87,(R Z4060 u90 90),Z6924,Z87⟩,⟨Z1047,(R Z5027 u107 107),Z7778,Z1047⟩,⟨(R u7 Z1995 7),(R Z5579 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2959 121),Z6240,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4319,(R Z7073 u80 80),(R u7 Z337 7)⟩,⟨(R Z1206 u56 56),(R (R (R Z5264 u38 38) u102 102) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2200,(R Z5698 u117 117),Z2200,Z2200⟩,⟨Z3321,Z6408,Z3321,Z3321⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4508,(R Z7300 u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5373 u90 90) u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2377 126),Z5821,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3530,Z6628,Z3530,Z3530⟩⟩,⟨⟨Z778,(R Z4940 u90 90),(R (R Z7562 u52 52) u116 116),Z778⟩,⟨Z1732,Z5471,Z1732,Z1732⟩,⟨(R Z2635 u52 52),Z6056,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3741,(R Z6790 u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z194,(R Z4107 u117 117),Z6959,Z194⟩,⟨(R Z1097 u30 30),(R (R Z5194 u90 90) u93 93),(R (R Z7813 u52 52) u116 116),(R Z1097 u30 30)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R (R Z5606 u38 38) u102 102),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u57 Z3021 57),(R (R Z6288 u52 52) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4350,(R (R Z7150 u52 52) u116 116),(R u65 Z415 65)⟩,⟨(R u57 Z1254 57),Z5293,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2256,(R (R Z5725 u38 38) u102 102),Z2256,Z2256⟩,⟨Z3372,Z6464,Z3372,Z3372⟩⟩,⟨⟨Z647,(R (R Z4547 u38 38) u102 102),(R Z7356 u28 28),Z647⟩,⟨Z1565,(R Z5395 u90 90),Z1565,Z1565⟩,⟨(R (R Z2450 u107 107) u127 127),Z5910,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3579,(R (R Z6694 u52 52) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z847 65),Z4960,(R (R Z7621 u52 52) u116 116),(R u65 Z847 65)⟩,⟨Z1770,(R Z5495 u117 117),Z1770,Z1770⟩,⟨Z2732,Z6114,Z2732,Z2732⟩,⟨Z3787,Z6815,Z3787,Z3787⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38120 ok38120)
