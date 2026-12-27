import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s31814 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123156846174252) (lf 8560181054193896308774) (lf 57349)) (node (lf 1035927981531652230) (lf 105558888153140) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6376005711) (lf 1103466580496564236) (lf 6376005711) (lf 6376005711)) (node (lf 9224480056518695862450) (lf 675614716265152520) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1269899) (lf 1035944471588290644) (lf 909835989131280454) (lf 1269899)) (node (lf 35737416605713) (lf 100061598629942) (lf 35737416605713) (lf 35737416605713)) (node (lf 1549287205854937160) (lf 134700509429786) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3383707) (lf 891787498379329544) (lf 3383707) (lf 3383707))) (node (node (lf 10403111059) (lf 1008906382558543900) (lf 10403111059) (lf 10403111059)) (node (lf 105565935550638) (lf 123158187917376) (lf 105565935550638) (lf 105565935550638)) (node (lf 1876069) (lf 1130511270018580522) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 693635711844433940) (lf 3506491) (lf 3506491))) (node (node (lf 15944730714125) (lf 819749695953223724) (lf 15944730714125) (lf 15944730714125)) (node (lf 127007486189767) (lf 1053967664244621398) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030211084331) (lf 1103509465343000646) (lf 61030211084331) (lf 61030211084331)) (node (lf 3342703) (lf 828755800259641370) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1138823) (lf 15032811531) (lf 909820588586516522) (lf 1138823)) (node (lf 90067113590792198824411146) (lf 116554273030196) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1513254010252492816) (lf 1103509461450686476) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 7986798679) (lf 74772159660040) (lf 7986798679) (lf 7986798679))) (node (node (lf 11611119757) (lf 125353654517850) (lf 909835981749305414) (lf 11611119757)) (node (lf 3959840803) (lf 9150639002936354357302) (lf 3959840803) (lf 3959840803)) (node (lf 12765570287955625001034) (lf 1103500666297057306) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3293455) (lf 828743704692031500) (lf 3293455) (lf 3293455))) (node (node (lf 10537312389) (lf 8412580074508629049372) (lf 10537312389) (lf 10537312389)) (node (lf 106115490054320) (lf 954873077937373256) (lf 106115490054320) (lf 106115490054320)) (node (lf 61029942616103) (lf 1130512369932877872) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342663) (lf 891813891221798932) (lf 3342663) (lf 3342663))) (node (node (lf 2214846491) (lf 8486367059599694495788) (lf 2214846491) (lf 2214846491)) (node (lf 57729259986953) (lf 1053967672163516516) (lf 57729259986953) (lf 57729259986953)) (node (lf 1126029114627145898) (lf 1103509466550960216) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3375485) (lf 909811792493494298) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1409392645) (lf 116553870163979) (lf 12752191568) (lf 1409392645)) (node (lf 7315234859) (lf 136347495645236) (lf 7315234859) (lf 7315234859)) (node (lf 102762974726248130400632900) (lf 1130514567077117972) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1121531563521802424) (lf 7231889363602151653384) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1695883) (lf 1053968765970890854) (lf 1695883) (lf 1695883)) (node (lf 105015777091751) (lf 1053958868151468090) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 138002265882656) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 747674506507845644) (lf 3522845) (lf 3522845))) (node (node (lf 12416376981) (lf 9150539909450900865052) (lf 12416376981) (lf 12416376981)) (node (lf 1613893) (lf 1035951073020133448) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 16845832272) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490133) (lf 1071938082557263892) (lf 3490133) (lf 3490133))) (node (node (lf 10625612834976808796176) (lf 123156845740076) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 119310502125705) (lf 1130488177992351752) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911055) (lf 7231754255613330292744) (lf 16040911055) (lf 16040911055)) (node (lf 85765396856843) (lf 972886377069330464) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 581639) (lf 1026926274868150283) (lf 1044943977549987910) (lf 581639)) (node (lf 3154468903) (lf 7822284278442500816950) (lf 3154468903) (lf 3154468903)) (node (lf 52232775721031) (lf 134702926315542) (lf 52232775721031) (lf 52232775721031)) (node (lf 25636487262) (lf 999900281473581064) (lf 25636487262) (lf 25636487262))) (node (node (lf 3288604689) (lf 9150359765465805717532) (lf 3288604689) (lf 3288604689)) (node (lf 136902151184567) (lf 1117018059967332410) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101296856) (lf 1103489671985922086) (lf 15101296856) (lf 15101296856)) (node (lf 3309873) (lf 891817189219811340) (lf 3309873) (lf 3309873))) (node (node (lf 32437539397651) (lf 8634112140179386712092) (lf 32437539397651) (lf 32437539397651)) (node (lf 117111478853765) (lf 1053965472334954580) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258185) (lf 138004280098920) (lf 7047258185) (lf 7047258185)) (node (lf 3342687) (lf 909831588400414742) (lf 3342687) (lf 3342687))) (node (node (lf 827427) (lf 100061598367796) (lf 827427) (lf 827427)) (node (lf 99740291233317385788735498) (lf 1130512367248523272) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13651122103079349665842) (lf 7453151213295266594824) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 1116978477548142603) (lf 882806693175001126) (lf 1116978477548142603) (lf 1116978477548142603))))) (node (node (node (node (lf 548871) (lf 1116987274916986924) (lf 8560199068592405823526) (lf 548871)) (node (lf 860199) (lf 1035933474257109044) (lf 860199) (lf 860199)) (node (lf 7449731147) (lf 1103473177566429196) (lf 7449731147) (lf 7449731147)) (node (lf 958517) (lf 828747002958528520) (lf 958517) (lf 958517))) (node (node (lf 80999653353768227677749252) (lf 9060434006) (lf 1044943977952641094) (lf 80999653353768227677749252)) (node (lf 12953460911) (lf 123157516861494) (lf 12953460911) (lf 12953460911)) (node (lf 15101272277) (lf 1130496975293464602) (lf 15101272277) (lf 15101272277)) (node (lf 3260681) (lf 909801896888844296) (lf 3260681) (lf 3260681))) (node (node (lf 14161240211) (lf 864776894657544220) (lf 14161240211) (lf 14161240211)) (node (lf 105015575691422) (lf 1035933474257322048) (lf 105015575691422) (lf 105015575691422)) (node (lf 7315693667) (lf 134701583564842) (lf 7315693667) (lf 7315693667)) (node (lf 3408193) (lf 104463537012756) (lf 3408193) (lf 3408193))) (node (node (lf 10478164980977407000588) (lf 900814488306401324) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1035941177416278150) (lf 1117021358502264918) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030076604459) (lf 134703731048522) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473779) (lf 882806692369694746) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1204363) (lf 125353654517812) (lf 104465954111536) (lf 1204363)) (node (lf 96218878664867) (lf 1053958868151468084) (lf 96218878664867) (lf 96218878664867)) (node (lf 1728595) (lf 1103466581033435156) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 6494001586253917896712) (lf 16712130743) (lf 16712130743))) (node (node (lf 385041) (lf 125359359058020) (lf 8560262136579375169606) (lf 385041)) (node (lf 100067571941522) (lf 1053947873035026490) (lf 100067571941522) (lf 100067571941522)) (node (lf 12765570287405265141786) (lf 1130534358689366042) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326229) (lf 666609716033650700) (lf 3326229) (lf 3326229))) (node (node (lf 954848892909928580) (lf 7822320292945868685340) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5033746499) (lf 8486457146985404858440) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798886) (lf 1103500667773452336) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260747) (lf 7305793440084505690132) (lf 3260747) (lf 3260747))) (node (node (lf 6375596059) (lf 900814489514475564) (lf 6375596059) (lf 6375596059)) (node (lf 57730333745221) (lf 9150621013826612281444) (lf 57730333745221) (lf 57730333745221)) (node (lf 1639370194860933164) (lf 1130531064717836382) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3473789) (lf 104464745021472) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4630683653) (lf 15033524282) (lf 130854635896942) (lf 4630683653)) (node (lf 97318390292621) (lf 136354475212852) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726248130400518164) (lf 1103509461987557396) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958573) (lf 7231916385199915925512) (lf 958573) (lf 958573))) (node (node (lf 1433759) (lf 1117021358502264843) (lf 1433759) (lf 1433759)) (node (lf 135802102669479) (lf 128649974693946) (lf 135802102669479) (lf 135802102669479)) (node (lf 12913148743045081579550) (lf 138003608223776) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3277089) (lf 891789696731185164) (lf 3277089) (lf 3277089))) (node (node (lf 14564139159) (lf 123155772031004) (lf 14564139159) (lf 14564139159)) (node (lf 55531042054213) (lf 9150611991234194735176) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076843046387410583718) (lf 134705745166440) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473751) (lf 909809593067241494) (lf 3473751) (lf 3473751))) (node (node (lf 352291) (lf 1053936877918961708) (lf 352291) (lf 352291)) (node (lf 128106595131529) (lf 1130494775062216712) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927409) (lf 7969624018563054534664) (lf 16040927409) (lf 16040927409)) (node (lf 900805696441352220) (lf 1044946171204288544) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 1630343) (lf 109960223178824) (lf 999910180299456586) (lf 1630343)) (node (lf 11879702695) (lf 7822320307239519846454) (lf 11879702695) (lf 11879702695)) (node (lf 52232641470487) (lf 1103490770423824406) (lf 52232641470487) (lf 52232641470487)) (node (lf 3219847) (lf 909831587460890632) (lf 3219847) (lf 3219847))) (node (node (lf 11879456909) (lf 954848888547082268) (lf 11879456909) (lf 11879456909)) (node (lf 32439015923739) (lf 7822320312737077985344) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181492323) (lf 134701315129382) (lf 7181492323) (lf 7181492323)) (node (lf 3473717) (lf 7969885229540465754124) (lf 3473717) (lf 3473717))) (node (node (lf 50031738707987) (lf 94561892728876) (lf 50031738707987) (lf 50031738707987)) (node (lf 125908377182341) (lf 9150621005030519259220) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835916005) (lf 134703328395332) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506533) (lf 909809593470238742) (lf 3506533) (lf 3506533))) (node (node (lf 434181) (lf 1053942375476805684) (lf 434181) (lf 434181)) (node (lf 14832722117) (lf 137997836746760) (lf 14832722117) (lf 14832722117)) (node (lf 2007251) (lf 8559955857719852957704) (lf 2007251) (lf 2007251)) (node (lf 819749693805658123) (lf 972878685722574886) (lf 819749693805658123) (lf 819749693805658123))))) (node (node (node (node (lf 548883) (lf 105557411659787) (lf 8191327237512327004198) (lf 548883)) (node (lf 401417) (lf 109956934729780) (lf 401417) (lf 401417)) (node (lf 13893198023) (lf 138001461116940) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 7453178234893030866952) (lf 2023543) (lf 2023543))) (node (node (lf 9887652997285959254020) (lf 126452897726550) (lf 1071967774740168778) (lf 9887652997285959254020)) (node (lf 12953460881) (lf 1116992771199811638) (lf 12953460881) (lf 12953460881)) (node (lf 136904298930377) (lf 134702926348314) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244301) (lf 999873890375827464) (lf 3244301) (lf 3244301))) (node (node (lf 46732801187861) (lf 1035913683047759900) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691421881) (lf 1035951072483262528) (lf 106115691421881) (lf 106115691421881)) (node (lf 107598678076773038304280644) (lf 1103509463463952426) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178821) (lf 828753600833699860) (lf 3178821) (lf 3178821))) (node (node (lf 103914386137229) (lf 1026915279751823404) (lf 103914386137229) (lf 103914386137229)) (node (lf 48933166964805) (lf 136354475212890) (lf 48933166964805) (lf 48933166964805)) (node (lf 13355938164705535279146) (lf 134704670638160) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3408249) (lf 999900282681540634) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597587) (lf 136347495333899) (lf 909831590145245232) (lf 1597587)) (node (lf 1053937981860438154) (lf 125351037157428) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5839151171) (lf 1103475377126588436) (lf 5839151171) (lf 5839151171)) (node (lf 13872496543863466164312) (lf 7305658325498614562824) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 81605370723245044590002182) (lf 136354475335800) (lf 1044946171204337738) (lf 81605370723245044590002182)) (node (lf 30239992635415) (lf 123158724673594) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241820701) (lf 138000118136864) (lf 6241820701) (lf 6241820701)) (node (lf 3277079) (lf 675616915288408076) (lf 3277079) (lf 3277079))) (node (node (lf 10256777044238822162438) (lf 8412616103305648078876) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 13624713411) (lf 1026930672914841672) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777095) (lf 16443228344) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244369) (lf 7969885233938512265236) (lf 3244369) (lf 3244369))) (node (node (lf 14966579355) (lf 954857684774584364) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852041) (lf 1103458883646619656) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449960527) (lf 5534653800828964536328) (lf 7449960527) (lf 7449960527)) (node (lf 3383707) (lf 909820588183601184) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221568645) (lf 128649974464523) (lf 972885284000301124) (lf 13221568645)) (node (lf 96768634470540) (lf 1053968763756265524) (lf 96768634470540) (lf 96768634470540)) (node (lf 121510599237829) (lf 137998775877654) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056381) (lf 7969786148149640167432) (lf 2056381) (lf 2056381))) (node (node (lf 1187857) (lf 7379472334386467536924) (lf 1187857) (lf 1187857)) (node (lf 135802505322647) (lf 128649974726714) (lf 135802505322647) (lf 135802505322647)) (node (lf 123160269275294) (lf 1103475378334548006) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260711) (lf 7453232280287582666764) (lf 3260711) (lf 3260711))) (node (node (lf 14564139145) (lf 1116978477548650524) (lf 14564139145) (lf 14564139145)) (node (lf 13490495683) (lf 1026937269984608340) (lf 13490495683) (lf 13490495683)) (node (lf 66527500755045) (lf 138001864179780) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359067) (lf 7453232285785140805654) (lf 3359067) (lf 3359067))) (node (node (lf 3422904355) (lf 8486529189186280128556) (lf 3422904355) (lf 3422904355)) (node (lf 1044945627757707400) (lf 1130500272620437512) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15973810352) (lf 5682263782215928414216) (lf 15973810352) (lf 15973810352)) (node (lf 85770967400476) (lf 7453250308979743342630) (lf 85770967400476) (lf 85770967400476)))) (node (node (node (lf 13490069641) (lf 1035937874518523976) (lf 127555697705040) (lf 13490069641)) (node (lf 12819226795) (lf 8486403093894271664182) (lf 12819226795) (lf 12819226795)) (node (lf 65426780905495) (lf 137998776270870) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293443) (lf 1044939576282251272) (lf 3293443) (lf 3293443))) (node (node (lf 1812111379) (lf 1026906483658752028) (lf 1812111379) (lf 1812111379)) (node (lf 1414162721943142426) (lf 954868679890862144) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772459235) (lf 1130525563401519142) (lf 15772459235) (lf 15772459235)) (node (lf 3408183) (lf 7305586274501646270484) (lf 3408183) (lf 3408183))) (node (node (lf 711654513434574986) (lf 94563771777068) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 47834058006599) (lf 126450683035734) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835915977) (lf 1103509465208782916) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391851) (lf 101165404782618) (lf 3391851) (lf 3391851))) (node (node (lf 6912598055) (lf 6040272948) (lf 6912598055) (lf 6912598055)) (node (lf 14765605060) (lf 1130525561388253192) (lf 14765605060) (lf 14765605060)) (node (lf 2023635) (lf 6124994647185017716744) (lf 2023635) (lf 2023635)) (node (lf 900814492534374444) (lf 891817190964641830) (lf 900814492534374444) (lf 900814492534374444))))) (node (node (node (node (lf 1138821) (lf 6040223755) (lf 909831589742592042) (lf 1138821)) (node (lf 1400875) (lf 1035937872303685684) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 134699570298892) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 101164196823048) (lf 8121147447) (lf 8121147447))) (node (node (lf 11611021453) (lf 15033491546) (lf 891820483728162884) (lf 11611021453)) (node (lf 3557187603) (lf 1117015865104990262) (lf 3557187603) (lf 3557187603)) (node (lf 1117015867454554312) (lf 1103490770692259866) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162383) (lf 8560262102494514708488) (lf 3162383) (lf 3162383))) (node (node (lf 10182981059645083369476) (lf 7822284264148849655836) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 869299194305118384) (lf 8634103152771341254720) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 134155788370116) (lf 134702523875376) (lf 134155788370116) (lf 134155788370116)) (node (lf 3162439) (lf 7453250299084138692628) (lf 3162439) (lf 3162439))) (node (node (lf 990895282651873420) (lf 864785692227010604) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 57729796874311) (lf 1053968763756265562) (lf 57729796874311) (lf 57729796874311)) (node (lf 129207851638955) (lf 138004279394384) (lf 129207851638955) (lf 129207851638955)) (node (lf 3506553) (lf 999903581216423962) (lf 3506553) (lf 3506553)))) (node (node (node (lf 872488965) (lf 123157517230134) (lf 8781560002974881234992) (lf 872488965)) (node (lf 3288703019) (lf 15033122868) (lf 3288703019) (lf 3288703019)) (node (lf 1744981) (lf 134702926299156) (lf 1744981) (lf 1744981)) (node (lf 136905775325369) (lf 8560036922513145774088) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1433745) (lf 1035953267949748324) (lf 1433745) (lf 1433745)) (node (lf 11437512780695877238806) (lf 116554004594746) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101304989) (lf 16443228192) (lf 15101304989) (lf 15101304989)) (node (lf 3195163) (lf 828747003226963980) (lf 3195163) (lf 3195163))) (node (node (lf 12282159251) (lf 954848888681562140) (lf 12282159251) (lf 12282159251)) (node (lf 15235342531) (lf 123158724821064) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 138001998348358) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375445) (lf 8191264177221939052564) (lf 3375445) (lf 3375445))) (node (node (lf 999903581552459926) (lf 8486457131592242069548) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 119310502125765) (lf 1130484879457419272) (lf 119310502125765) (lf 119310502125765)) (node (lf 13503516619794991923246) (lf 6272523563778688778248) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3539327) (lf 12348686368) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1105927) (lf 123158188318784) (lf 909835988728627270) (lf 1105927)) (node (lf 1433647) (lf 100061329965110) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406036) (lf 1130496975025029142) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 137455329837244) (lf 891813890416492552) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 5435957261) (lf 1008900885000323100) (lf 5435957261) (lf 5435957261)) (node (lf 9076626847213796245654) (lf 128657893703738) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709958095064) (lf 101166210785318) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244331) (lf 104465953816588) (lf 3244331) (lf 3244331))) (node (node (lf 972878684649324680) (lf 1117015863360159772) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 125908377182403) (lf 1026937269984641108) (lf 125908377182403) (lf 125908377182403)) (node (lf 8121032807) (lf 16845881424) (lf 8121032807) (lf 8121032807)) (node (lf 3539291) (lf 909828289865531414) (lf 3539291) (lf 3539291))) (node (node (lf 12013887651) (lf 100059450884148) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 138001461084168) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 828743704423596040) (lf 974899) (lf 974899)) (node (lf 1026906486276390940) (lf 792724799251415078) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 221195) (lf 1117002668079775816) (lf 891820491110137924) (lf 221195)) (node (lf 16040583343) (lf 1008922876978036790) (lf 16040583343) (lf 16040583343)) (node (lf 48934106603593) (lf 1103509462121775126) (lf 48934106603593) (lf 48934106603593)) (node (lf 3416479) (lf 7969876220142187741192) (lf 3416479) (lf 3416479))) (node (node (lf 10134659219) (lf 819740897981153308) (lf 10134659219) (lf 10134659219)) (node (lf 105565801250972) (lf 8486457142587358347328) (lf 105565801250972) (lf 105565801250972)) (node (lf 15504007363) (lf 1130500274902138922) (lf 15504007363) (lf 15504007363)) (node (lf 3359035) (lf 828747003763834900) (lf 3359035) (lf 3359035))) (node (node (lf 1286173) (lf 1035922479140732972) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768226848774) (lf 126458870415446) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16712016073) (lf 138001997496390) (lf 16712016073) (lf 16712016073)) (node (lf 3309933) (lf 828753601236353050) (lf 3309933) (lf 3309933))) (node (node (lf 127005875298467) (lf 128649974464564) (lf 127005875298467) (lf 127005875298467)) (node (lf 14765555852) (lf 1130534357481406472) (lf 14765555852) (lf 14765555852)) (node (lf 2056371) (lf 855766401699463176) (lf 2056371) (lf 2056371)) (node (lf 94564040146951) (lf 1044939578295517222) (lf 94564040146951) (lf 94564040146951)))))) (node (node (node (node (node (lf 155653) (lf 1026915282369413164) (lf 909818389563260966) (lf 155653)) (node (lf 8486322024707295297670) (lf 105559156588596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449747535) (lf 1130488178260787212) (lf 7449747535) (lf 7449747535)) (node (lf 991349) (lf 7969669054559328321544) (lf 991349) (lf 991349))) (node (node (lf 1400971) (lf 1035944469373550603) (lf 108864402489414) (lf 1400971)) (node (lf 4362477585) (lf 123157516828726) (lf 4362477585) (lf 4362477585)) (node (lf 1549304248486510664) (lf 137999044313114) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3178761) (lf 7969885227341442498568) (lf 3178761) (lf 3178761))) (node (node (lf 12013723795) (lf 8412535038512355262492) (lf 12013723795) (lf 12013723795)) (node (lf 105565935550622) (lf 1026926274868330560) (lf 105565935550622) (lf 105565935550622)) (node (lf 59930430972003) (lf 1103490771766001706) (lf 59930430972003) (lf 59930430972003)) (node (lf 3522875) (lf 747678904554356756) (lf 3522875) (lf 3522875))) (node (node (lf 51129237069845) (lf 1008906383632285740) (lf 51129237069845) (lf 51129237069845)) (node (lf 927851487757353094) (lf 1117018059967332438) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 59930565173323) (lf 1130531063107223622) (lf 59930565173323) (lf 59930565173323)) (node (lf 3482023) (lf 7453250302382673575962) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204359) (lf 15033524276) (lf 7969903260431649685546) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 123159530078260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 184723389923344) (lf 1130531059214909452) (lf 184723389923344) (lf 184723389923344)) (node (lf 7986798647) (lf 972852292208558088) (lf 7986798647) (lf 7986798647))) (node (node (lf 6346382602072256233604) (lf 128652189450330) (lf 972886377069412422) (lf 6346382602072256233604)) (node (lf 3959840787) (lf 105559156588602) (lf 3959840787) (lf 3959840787)) (node (lf 12765570287955625000986) (lf 1130522264061280282) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3326223) (lf 855765302456254476) (lf 3326223) (lf 3326223))) (node (node (lf 14295474325) (lf 8486367050803601473564) (lf 14295474325) (lf 14295474325)) (node (lf 1597507) (lf 954873078205808712) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 1130514568956166192) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457353) (lf 909828289731313684) (lf 3457353) (lf 3457353))) (node (node (lf 2214846487) (lf 8633941012189639344172) (lf 2214846487) (lf 2214846487)) (node (lf 48933703852101) (lf 1117018066946818148) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742821) (lf 1103512765085892696) (lf 7315742821) (lf 7315742821)) (node (lf 3391869) (lf 8191264180520473935898) (lf 3391869) (lf 3391869)))) (node (node (node (lf 106501) (lf 5771837451) (lf 118760007991384) (lf 106501)) (node (lf 3288702989) (lf 125359358771252) (lf 3288702989) (lf 3288702989)) (node (lf 102762974726248130400632852) (lf 134700107169812) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9187586568371679461560) (lf 7453250292487068925960) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1302663) (lf 1117019160485757030) (lf 1302663) (lf 1302663)) (node (lf 105015777091735) (lf 6040502330) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909938767) (lf 16442327072) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178785) (lf 765688905285763084) (lf 3178785) (lf 3178785))) (node (node (lf 14563860629) (lf 123155771998236) (lf 14563860629) (lf 14563860629)) (node (lf 46734143692867) (lf 1053965471529648200) (lf 46734143692867) (lf 46734143692867)) (node (lf 9076870068535266394310) (lf 134704671424600) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539285) (lf 828747003898052630) (lf 3539285) (lf 3539285))) (node (node (lf 1297071879269629968) (lf 1026915279752052780) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 128106595147913) (lf 134699301470216) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911023) (lf 7305541231908302716936) (lf 16040911023) (lf 16040911023)) (node (lf 85771235524636) (lf 111056043720736) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 1122439) (lf 1026926277485690944) (lf 1071965575314260038) (lf 1122439)) (node (lf 7449468971) (lf 864791190053584950) (lf 7449468971) (lf 7449468971)) (node (lf 52232775720983) (lf 138001461198870) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162371) (lf 1044936277747367944) (lf 3162371) (lf 3162371))) (node (node (lf 5436088337) (lf 819740897712701468) (lf 5436088337) (lf 5436088337)) (node (lf 16711622839) (lf 1053968763756265530) (lf 16711622839) (lf 16711622839)) (node (lf 1859683) (lf 1103490771497566246) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 909831587729326092) (lf 3375413) (lf 3375413))) (node (node (lf 50029725442067) (lf 9150620974244193681436) (lf 50029725442067) (lf 50029725442067)) (node (lf 15369674949) (lf 1117015867118256212) (lf 15369674949) (lf 15369674949)) (node (lf 8121032777) (lf 138004682752110) (lf 8121032777) (lf 8121032777)) (node (lf 3514795) (lf 972881983183716374) (lf 3514795) (lf 3514795))) (node (node (lf 6778429475) (lf 123157516566580) (lf 6778429475) (lf 6778429475)) (node (lf 15772278987) (lf 1103492968507588616) (lf 15772278987) (lf 15772278987)) (node (lf 2023669) (lf 666607517010395144) (lf 2023669) (lf 2023669)) (node (lf 1116978478823964700) (lf 891813892429758502) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 155659) (lf 3892740107) (lf 8781559997477323096102) (lf 155659)) (node (lf 3288653833) (lf 1053947873035026484) (lf 3288653833) (lf 3288653833)) (node (lf 6375989319) (lf 1130494775330652172) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 855768600722751496) (lf 2040053) (lf 2040053))) (node (node (lf 9887580933094851559428) (lf 15033491542) (lf 111063425744970) (lf 9887580933094851559428)) (node (lf 106114751766673) (lf 1026920777310224438) (lf 106114751766673) (lf 106114751766673)) (node (lf 136903762026697) (lf 1130500273828397082) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326217) (lf 8191264170624869285896) (lf 3326217) (lf 3326217))) (node (node (lf 7748434236364146507923) (lf 900805692213379100) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581121) (lf 1053947873035239488) (lf 1581121) (lf 1581121)) (node (lf 59930430971973) (lf 138000118448170) (lf 59930430971973) (lf 59930430971973)) (node (lf 3440961) (lf 891794094777696276) (lf 3440961) (lf 3440961))) (node (node (lf 86322065875085) (lf 954857684640153644) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035941177349128326) (lf 125359358771290) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 58830516477995) (lf 138002265931850) (lf 58830516477995) (lf 58830516477995)) (node (lf 3506547) (lf 891813891624452122) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1335435) (lf 126450682724359) (lf 909828291610361904) (lf 1335435)) (node (lf 129204227498147) (lf 1117009263874179124) (lf 129204227498147) (lf 129204227498147)) (node (lf 5839167571) (lf 1130488178797658132) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 828753600028393480) (lf 16577781943) (lf 16577781943))) (node (node (lf 647185) (lf 126458870685798) (lf 8560289158177139441734) (lf 647185)) (node (lf 3557187605) (lf 954873077803057210) (lf 3557187605) (lf 3557187605)) (node (lf 1810525) (lf 134701314785312) (lf 1810525) (lf 1810525)) (node (lf 3162391) (lf 855766401967898636) (lf 3162391) (lf 3162391))) (node (node (lf 1237015) (lf 900805693153017884) (lf 1237015) (lf 1237015)) (node (lf 5570650179) (lf 8634031099575349706824) (lf 5570650179) (lf 5570650179)) (node (lf 108203214755541699262988326) (lf 1130525564072607792) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293515) (lf 882786896194338836) (lf 3293515) (lf 3293515))) (node (node (lf 6375596055) (lf 1008916279237083180) (lf 6375596055) (lf 6375596055)) (node (lf 48933166948361) (lf 9150639029324633423974) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 1130534363252768862) (lf 1957999) (lf 1957999)) (node (lf 3506557) (lf 891803990382395424) (lf 3506557) (lf 3506557)))) (node (node (node (lf 565253) (lf 125351036928011) (lf 891820490707484740) (lf 565253)) (node (lf 103915460059277) (lf 1035953265466703924) (lf 103915460059277) (lf 103915460059277)) (node (lf 119311307530437) (lf 1130531059751780372) (lf 119311307530437) (lf 119311307530437)) (node (lf 893021) (lf 7305703361494888349704) (lf 893021) (lf 893021))) (node (node (lf 1695903) (lf 774704901304713244) (lf 1695903) (lf 1695903)) (node (lf 105015642841239) (lf 15033122874) (lf 105015642841239) (lf 105015642841239)) (node (lf 15034212558) (lf 134705744511008) (lf 15034212558) (lf 15034212558)) (node (lf 3293473) (lf 909804095509102604) (lf 3293473) (lf 3293473))) (node (node (lf 12416360585) (lf 1026906483659063324) (lf 12416360585) (lf 12416360585)) (node (lf 55531042021381) (lf 9150620998433449492552) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076870068535266164902) (lf 138004280049768) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490135) (lf 82468741054486) (lf 3490135) (lf 3490135))) (node (node (lf 2886000675) (lf 1116987273641672748) (lf 2886000675) (lf 2886000675)) (node (lf 128107668906121) (lf 1103475376321282056) (lf 128107668906121) (lf 128107668906121)) (node (lf 1949928) (lf 8559919828922833928200) (lf 1949928) (lf 1949928)) (node (lf 954848891969896476) (lf 6494019617145101828134) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 1122313) (lf 109960491647048) (lf 1071967774337515594) (lf 1122313)) (node (lf 12819243183) (lf 900819986804178998) (lf 12819243183) (lf 12819243183)) (node (lf 47834326425623) (lf 1130512368188047382) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227907) (lf 104462732099592) (lf 3227907) (lf 3227907))) (node (node (lf 11879456905) (lf 85767678754844) (lf 11879456905) (lf 11879456905)) (node (lf 172627285393450) (lf 900825484362317888) (lf 172627285393450) (lf 172627285393450)) (node (lf 6913024067) (lf 137999850012710) (lf 6913024067) (lf 6913024067)) (node (lf 3506485) (lf 909804095912099852) (lf 3506485) (lf 3506485))) (node (node (lf 85231410240267290920763402) (lf 864785690750517292) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8412670170696942895236) (lf 9150639019429028773972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108608659657) (lf 138001863278660) (lf 128108608659657) (lf 128108608659657)) (node (lf 3457383) (lf 972859988790345750) (lf 3457383) (lf 3457383))) (node (node (lf 827445) (lf 105557411708980) (lf 827445) (lf 827445)) (node (lf 13624713357) (lf 1103500665089097736) (lf 13624713357) (lf 13624713357)) (node (lf 2007219) (lf 8781316786604770230280) (lf 2007219) (lf 2007219)) (node (lf 819749699509993516) (lf 999900283486847014) (lf 819749699509993516) (lf 819749699509993516))))) (node (node (node (node (lf 548899) (lf 109960223064116) (lf 7453277332776530870314) (lf 548899)) (node (lf 860209) (lf 109957203165236) (lf 860209) (lf 860209)) (node (lf 14966972619) (lf 1103490769752735756) (lf 14966972619) (lf 14966972619)) (node (lf 991351) (lf 693629114774667272) (lf 991351) (lf 991351))) (node (node (lf 9887652997286160605188) (lf 126450683002891) (lf 118760007204944) (lf 9887652997286160605188)) (node (lf 864788446912544912) (lf 1026943872557416502) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101272265) (lf 138001461231642) (lf 15101272265) (lf 15101272265)) (node (lf 3260685) (lf 1044909887320621064) (lf 3260685) (lf 3260685))) (node (node (lf 46732801122309) (lf 1053928081825677340) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115691421873) (lf 1053965470992777280) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108474425541) (lf 1130531061228175402) (lf 128108474425541) (lf 128108474425541)) (node (lf 3195205) (lf 7305658332095684329492) (lf 3195205) (lf 3195205))) (node (node (lf 846763051944411276) (lf 1053936877918699564) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57729259987013) (lf 1035953265466703962) (lf 57729259987013) (lf 57729259987013)) (node (lf 13355929156955920744490) (lf 134705073340496) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3424633) (lf 891817190159335450) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1597603) (lf 136348770959412) (lf 972881984928546864) (lf 1597603)) (node (lf 1053936882281627786) (lf 126450683002932) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14295916739) (lf 1130496974890811412) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583272) (lf 7453232278088559411208) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1187979) (lf 136354475212811) (lf 1071967769371213898) (lf 1187979)) (node (lf 1396146124410372118) (lf 1026930672914726970) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1567303803656110108) (lf 138000520839200) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3293463) (lf 6125012663782550487052) (lf 3293463) (lf 3293463))) (node (node (lf 10256777044239291965446) (lf 8486403079600620503068) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 14161584323) (lf 1035937872303800392) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777063) (lf 16845881528) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260753) (lf 8560181044298291658772) (lf 3260753) (lf 3260753))) (node (node (lf 12819095703) (lf 954857685043019820) (lf 12819095703) (lf 12819095703)) (node (lf 57729796874249) (lf 1130480481410842632) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960495) (lf 5682227753418909384712) (lf 7449960495) (lf 7449960495)) (node (lf 3408255) (lf 909823886718533664) (lf 3408255) (lf 3408255)))) (node (node (node (lf 10000375941) (lf 128652189450298) (lf 999906881764573252) (lf 10000375941)) (node (lf 846773498580123788) (lf 1117019159478976564) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 119311307415701) (lf 1103473178237517846) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007261) (lf 8560081958509419560968) (lf 2007261) (lf 2007261))) (node (node (lf 1140957193) (lf 7822194192156302082076) (lf 1140957193) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 136347495645242) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123160269275294) (lf 1130496976098770982) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309863) (lf 747674509326467084) (lf 3309863) (lf 3309863))) (node (node (lf 101165137297544) (lf 1026943870812586012) (lf 101165137297544) (lf 101165137297544)) (node (lf 117111478853827) (lf 1053958868151484500) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273498697) (lf 138001998397510) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391835) (lf 747680006884605974) (lf 3391835) (lf 3391835))) (node (node (lf 11476983971) (lf 9150611975841031946284) (lf 11476983971) (lf 11476983971)) (node (lf 8560262138234951729288) (lf 134702523547656) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1900720) (lf 666607513789169672) (lf 1900720) (lf 1900720)) (node (lf 85767946993675) (lf 828759099599880230) (lf 85767946993675) (lf 85767946993675)))) (node (node (node (lf 900799099506311300) (lf 1035937872303685643) (lf 130854232637520) (lf 900799099506311300)) (node (lf 16040452267) (lf 9150485880549023481910) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151174) (lf 1103500666028621846) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3318163) (lf 1071961174046523400) (lf 3318163) (lf 3318163))) (node (node (lf 5570207763) (lf 1035913683047710748) (lf 5570207763) (lf 5570207763)) (node (lf 12953559213) (lf 954868680159297600) (lf 12953559213) (lf 12953559213)) (node (lf 15369789635) (lf 1130531060959739942) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 675621313334919188) (lf 3424567) (lf 3424567))) (node (node (lf 86871888846986) (lf 94564040212524) (lf 86871888846986) (lf 86871888846986)) (node (lf 56630687899719) (lf 128649974726742) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712016101) (lf 1130534361507938372) (lf 16712016101) (lf 16712016101)) (node (lf 3441003) (lf 104463939665946) (lf 3441003) (lf 3441003))) (node (node (lf 6912663591) (lf 15032860724) (lf 6912663591) (lf 6912663591)) (node (lf 13557596300) (lf 1103509461182251016) (lf 13557596300) (lf 13557596300)) (node (lf 2023603) (lf 6272568599774962565128) (lf 2023603) (lf 2023603)) (node (lf 954857688331354156) (lf 909831589474156582) (lf 954857688331354156) (lf 954857688331354156))))) (node (node (node (node (lf 1204357) (lf 9328869428) (lf 972881984525893674) (lf 1204357)) (node (lf 58827026571307) (lf 1053952271081603124) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040845519) (lf 137998105182220) (lf 16040845519) (lf 16040845519)) (node (lf 974951) (lf 882780298318970888) (lf 974951) (lf 974951))) (node (node (lf 95118293049477) (lf 15033122827) (lf 7969885260326791331908) (lf 95118293049477)) (node (lf 3959873587) (lf 8486529194683838267446) (lf 3959873587) (lf 3959873587)) (node (lf 52233044189211) (lf 1130512368456482842) (lf 52233044189211) (lf 52233044189211)) (node (lf 3211535) (lf 8560289124092278980616) (lf 3211535) (lf 3211535))) (node (node (lf 10537312403) (lf 864776896133988380) (lf 10537312403) (lf 10537312403)) (node (lf 106115624304824) (lf 9150611986836148224064) (lf 106115624304824) (lf 106115624304824)) (node (lf 134155989721284) (lf 138001058758704) (lf 134155989721284) (lf 134155989721284)) (node (lf 3211591) (lf 7305703368091958116372) (lf 3211591) (lf 3211591))) (node (node (lf 8117414155484147122316) (lf 864785692495446060) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535120453641) (lf 1117019159478976602) (lf 44535120453641) (lf 44535120453641)) (node (lf 1126030764498763978) (lf 134706147213392) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3539321) (lf 7305793443383040573466) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1409359877) (lf 1035927979182309430) (lf 107764891713604) (lf 1409359877)) (node (lf 26941055131661) (lf 125351037190196) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132995625029) (lf 138001461182484) (lf 51132995625029) (lf 51132995625029)) (node (lf 136904835801273) (lf 6494019600652427411464) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1695889) (lf 1053967664244621323) (lf 1695889) (lf 1695889)) (node (lf 1396180759362191382) (lf 116554273030202) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1810645) (lf 16845881376) (lf 1810645) (lf 1810645)) (node (lf 3277083) (lf 855768600991186956) (lf 3277083) (lf 3277083))) (node (node (lf 12282224791) (lf 1008922875233206300) (lf 12282224791) (lf 12282224791)) (node (lf 14161633475) (lf 1026930672914874440) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 134703731900490) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391829) (lf 8781559987581718446100) (lf 3391829) (lf 3391829))) (node (node (lf 35736342732817) (lf 8634031084182186917932) (lf 35736342732817) (lf 35736342732817)) (node (lf 128106595147973) (lf 1103464381204840456) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943847) (lf 6493884492663606050824) (lf 16040943847) (lf 16040943847)) (node (lf 105562176487435) (lf 111063425695776) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 73735) (lf 123158187737099) (lf 108863999836230) (lf 73735)) (node (lf 3288719403) (lf 100061598400566) (lf 3288719403) (lf 3288719403)) (node (lf 9002984002601856041108) (lf 1130500273559961622) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 210014640652382) (lf 909828288926007304) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 2214731785) (lf 8412490002516081475612) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651826838) (lf 136354475212858) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709958095064) (lf 134702523793446) (lf 123709958095064) (lf 123709958095064)) (node (lf 3260715) (lf 891813890684928012) (lf 3260715) (lf 3260715))) (node (node (lf 118759605059720) (lf 8486529180390187106332) (lf 118759605059720) (lf 118759605059720)) (node (lf 14295834821) (lf 1117009263874228308) (lf 14295834821) (lf 14295834821)) (node (lf 7047274569) (lf 134704671473752) (lf 7047274569) (lf 7047274569)) (node (lf 3178845) (lf 101165136740374) (lf 3178845) (lf 3178845))) (node (node (lf 15235113123) (lf 900819985864507444) (lf 15235113123) (lf 15235113123)) (node (lf 12175256455500754599946) (lf 1103489669972656136) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 811091) (lf 855765302187819016) (lf 811091) (lf 811091)) (node (lf 1035913685262712860) (lf 7969786164642314584102) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 352267) (lf 116557292945492) (lf 107764890861636) (lf 352267)) (node (lf 1450033) (lf 8412670160794827784246) (lf 1450033) (lf 1450033)) (node (lf 66526426882133) (lf 1130531059885998102) (lf 66526426882133) (lf 66526426882133)) (node (lf 3449251) (lf 8560172030501967134728) (lf 3449251) (lf 3449251))) (node (node (lf 10403094675) (lf 7822239228152575868956) (lf 10403094675) (lf 10403094675)) (node (lf 106115691372719) (lf 8634031095177303195712) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007331) (lf 134702523826218) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 855768601528057876) (lf 3391803) (lf 3391803))) (node (node (lf 18143888236565) (lf 1116987273641361452) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217821735768159698950) (lf 128657893703766) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117020816129425608) (lf 1103500669249847366) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3342701) (lf 7305658335394219212826) (lf 3342701) (lf 3342701))) (node (node (lf 819750800901554310) (lf 136347495383092) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 1103463281961631756) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 7231799291609604079624) (lf 1859795) (lf 1859795)) (node (lf 94567328858156) (lf 882796791798988838) (lf 94567328858156) (lf 94567328858156)))))) (node (node (node (node (node (lf 286725) (lf 1116987273641295879) (lf 7969903258232626429990) (lf 286725)) (node (lf 401447) (lf 123158187737140) (lf 401447) (lf 401447)) (node (lf 5302214727) (lf 134699569905676) (lf 5302214727) (lf 5302214727)) (node (lf 958565) (lf 8559964864919107715080) (lf 958565) (lf 958565))) (node (node (lf 1663115) (lf 1117009263874179083) (lf 972886383914582086) (lf 1663115)) (node (lf 11215908654132681342992) (lf 1026920777310191670) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709622493385) (lf 1103473178505953306) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211529) (lf 8191246156226359771144) (lf 3211529) (lf 3211529))) (node (node (lf 14161207443) (lf 8486322014807327686684) (lf 14161207443) (lf 14161207443)) (node (lf 105565935485086) (lf 123158187950144) (lf 105565935485086) (lf 105565935485086)) (node (lf 57731139264581) (lf 1130512369530224682) (lf 57731139264581) (lf 57731139264581)) (node (lf 3350935) (lf 765693303332274196) (lf 3350935) (lf 3350935))) (node (node (lf 18143888187405) (lf 8412535047308448284716) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486430125394151096454) (lf 1053968763756265558) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930564976683) (lf 1103512763877933126) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359091) (lf 7305703371390492999706) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1335431) (lf 125351036878855) (lf 8191264189316566958122) (lf 1335431)) (node (lf 90068884532267570048622602) (lf 1026937269984591924) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1513254010252492816) (lf 1130534357749841932) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 7986667575) (lf 1044909887320227848) (lf 7986667575) (lf 7986667575))) (node (node (lf 139275) (lf 136347495645195) (lf 1044943972181082182) (lf 139275)) (node (lf 12282388643) (lf 123158187737146) (lf 12282388643) (lf 12282388643)) (node (lf 12765570287955624935450) (lf 1130525562596212762) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195157) (lf 7305577262904345001996) (lf 3195157) (lf 3195157))) (node (node (lf 14295408773) (lf 8633941003393546321948) (lf 14295408773) (lf 14295408773)) (node (lf 4765294659) (lf 1008922878185996360) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 134701986218032) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490121) (lf 101165002522644) (lf 3490121) (lf 3490121))) (node (node (lf 6375612447) (lf 7822320301741961707564) (lf 6375612447) (lf 6375612447)) (node (lf 57729796874309) (lf 1117019166458445926) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742765) (lf 1130534362850115672) (lf 7315742765) (lf 7315742765)) (node (lf 3416479) (lf 8560199061995336056858) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630618117) (lf 6040272907) (lf 122058542874718) (lf 4630618117)) (node (lf 7315234829) (lf 126458870415412) (lf 7315234829) (lf 7315234829)) (node (lf 102762974708232082422267924) (lf 1103500665894404116) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1121530463204868280) (lf 765686708812726280) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1433735) (lf 1117019159478976523) (lf 1433735) (lf 1433735)) (node (lf 135802505339063) (lf 15033090106) (lf 135802505339063) (lf 135802505339063)) (node (lf 6376087639) (lf 16844980256) (lf 6376087639) (lf 6376087639)) (node (lf 3211553) (lf 101164465258508) (lf 3211553) (lf 3211553))) (node (node (lf 12416376969) (lf 1026906483659030556) (lf 12416376969) (lf 12416376969)) (node (lf 55530236715075) (lf 1117015866312949832) (lf 55530236715075) (lf 55530236715075)) (node (lf 9076870068535266394278) (lf 134705074077790) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359063) (lf 7453178242589612261398) (lf 3359063) (lf 3359063))) (node (node (lf 1335331) (lf 123156845772844) (lf 1335331) (lf 1335331)) (node (lf 128107668906181) (lf 137997836353544) (lf 128107668906181) (lf 128107668906181)) (node (lf 131407411994831) (lf 7453115184498247565320) (lf 131407411994831) (lf 131407411994831)) (node (lf 819740897712504839) (lf 972888576092618784) (lf 819740897712504839) (lf 819740897712504839)))) (node (node (node (lf 1237127) (lf 1035933476740448320) (lf 111063023091786) (lf 1237127)) (node (lf 7449468967) (lf 8412580088802280210486) (lf 7449468967) (lf 7449468967)) (node (lf 48934106488855) (lf 1103489670912180246) (lf 48934106488855) (lf 48934106488855)) (node (lf 3187075) (lf 882809989696618504) (lf 3187075) (lf 3187075))) (node (node (lf 5436219409) (lf 864776894657495068) (lf 5436219409) (lf 5436219409)) (node (lf 16711688377) (lf 1117019159478976570) (lf 16711688377) (lf 16711688377)) (node (lf 6913040483) (lf 1130512369261789222) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 999903580276899852) (lf 3391797) (lf 3391797))) (node (node (lf 50031738724379) (lf 9150638988642703196188) (lf 50031738724379) (lf 50031738724379)) (node (lf 14295801989) (lf 8634103163766457532500) (lf 14295801989) (lf 14295801989)) (node (lf 13282196222757368004680) (lf 1103490773510832196) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391845) (lf 999903580947988502) (lf 3391845) (lf 3391845))) (node (node (lf 434221) (lf 1026920777309929524) (lf 434221) (lf 434221)) (node (lf 15772246211) (lf 1130514566271811592) (lf 15772246211) (lf 15772246211)) (node (lf 2056437) (lf 7969660047360073564168) (lf 2056437) (lf 2056437)) (node (lf 94561490010123) (lf 909828290939273254) (lf 94561490010123) (lf 94561490010123))))) (node (node (node (node (lf 548875) (lf 9328607284) (lf 972868784883367974) (lf 548875)) (node (lf 7046832167) (lf 1116998268757737524) (lf 7046832167) (lf 7046832167)) (node (lf 7449731143) (lf 1130496974353940492) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 7231817306008113594376) (lf 2007269) (lf 2007269))) (node (node (lf 9887652990688889487364) (lf 15033090059) (lf 972888582937837642) (lf 9887652990688889487364)) (node (lf 12953460909) (lf 1035927976699183158) (lf 12953460909) (lf 12953460909)) (node (lf 14564368585) (lf 134702523695130) (lf 14564368585) (lf 14564368585)) (node (lf 3178765) (lf 8781559980984648679432) (lf 3178765) (lf 3178765))) (node (node (lf 1220629) (lf 123155771768860) (lf 1220629) (lf 1220629)) (node (lf 21475369008) (lf 1116998268757950528) (lf 21475369008) (lf 21475369008)) (node (lf 7047258181) (lf 1103500667370799146) (lf 7047258181) (lf 7047258181)) (node (lf 3522881) (lf 909808493555613716) (lf 3522881) (lf 3522881))) (node (node (lf 121506572230805) (lf 94564040261676) (lf 121506572230805) (lf 121506572230805)) (node (lf 1646665) (lf 126458870415450) (lf 1646665) (lf 1646665)) (node (lf 13355938164705535475786) (lf 1130525565817438282) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3252619) (lf 909828290133966874) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 126452897726516) (lf 101166881570864) (lf 1597579)) (node (lf 783720904639398026) (lf 6040502324) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107603027) (lf 137998641659924) (lf 6107603027) (lf 6107603027)) (node (lf 136356019617974) (lf 855775197792616456) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 647179) (lf 126458870415371) (lf 972888576092667978) (lf 647179)) (node (lf 1387172460461703188) (lf 109956934729786) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6241869909) (lf 137999849668640) (lf 6241869909) (lf 6241869909)) (node (lf 3211543) (lf 7305586270103599759372) (lf 3211543) (lf 3211543))) (node (node (lf 10256632915856606773254) (lf 900805693421453340) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 6644392003) (lf 9150539933640156676168) (lf 6644392003) (lf 6644392003)) (node (lf 128108608643271) (lf 1130531061630828592) (lf 128108608643271) (lf 128108608643271)) (node (lf 3178833) (lf 7453376399873705295892) (lf 3178833) (lf 3178833))) (node (node (lf 10671579287) (lf 8412616112101741101100) (lf 10671579287) (lf 10671579287)) (node (lf 57729259970569) (lf 137998776573974) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960551) (lf 1130534363923857512) (lf 7449960551) (lf 7449960551)) (node (lf 3539325) (lf 909818389160312864) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9463472261) (lf 125353654517818) (lf 909834889216999492) (lf 9463472261)) (node (lf 103915728511117) (lf 1053967664244621364) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311307530389) (lf 1130534358286712852) (lf 119311307530389) (lf 119311307530389)) (node (lf 208914994790492) (lf 7453277314084833198088) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1695919) (lf 6715389547731715719196) (lf 1695919) (lf 1695919)) (node (lf 105015642742935) (lf 125351037190202) (lf 105015642742935) (lf 105015642742935)) (node (lf 123160269275294) (lf 138004279394336) (lf 123160269275294) (lf 123160269275294)) (node (lf 3326241) (lf 828753600296828940) (lf 3326241) (lf 3326241))) (node (node (lf 14563844233) (lf 1035913683048022044) (lf 14563844233) (lf 14563844233)) (node (lf 11953868501719538221060) (lf 9150639012831959007304) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9076870067985174806694) (lf 134706147819630) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178841) (lf 828753600967917590) (lf 3178841) (lf 3178841))) (node (node (lf 3422871587) (lf 1026943871886327852) (lf 3422871587) (lf 3422871587)) (node (lf 1044953874296258756) (lf 1130496974085505032) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15973810352) (lf 8781280757807751200776) (lf 15973810352) (lf 15973810352)) (node (lf 85770967367708) (lf 828755801064947750) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 9740205138888510980100) (lf 123158725189704) (lf 118759604551760) (lf 9740205138888510980100)) (node (lf 16040468655) (lf 1008916279908171830) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 1130514567211335702) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260675) (lf 972881982244192264) (lf 3260675) (lf 3260675))) (node (node (lf 1204243) (lf 85767947190300) (lf 1204243) (lf 1204243)) (node (lf 172627285393434) (lf 1008916280579260480) (lf 172627285393434) (lf 172627285393434)) (node (lf 6913024035) (lf 1103500667102363686) (lf 6913024035) (lf 6913024035)) (node (lf 3522869) (lf 8191264172823892541452) (lf 3522869) (lf 3522869))) (node (node (lf 85232590831888008332066826) (lf 900814488306352172) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1630279) (lf 15033122902) (lf 1630279) (lf 1630279)) (node (lf 16712016103) (lf 1103500669115629636) (lf 16712016103) (lf 16712016103)) (node (lf 3539303) (lf 747682203089240090) (lf 3539303) (lf 3539303))) (node (node (lf 6778429485) (lf 109955995090996) (lf 6778429485) (lf 6778429485)) (node (lf 14832722061) (lf 1130522262853320712) (lf 14832722061) (lf 14832722061)) (node (lf 2056439) (lf 5682272789415183171592) (lf 2056439) (lf 2056439)) (node (lf 94561892663307) (lf 1044936279760633894) (lf 94561892663307) (lf 94561892663307))))) (node (node (node (node (lf 77978150488493595035746308) (lf 116553870114827) (lf 909828291207708714) (lf 77978150488493595035746308)) (node (lf 860169) (lf 123158724673588) (lf 860169) (lf 860169)) (node (lf 16040714443) (lf 1130512367516958732) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 747672307484590088) (lf 8121147495) (lf 8121147495))) (node (node (lf 95118293082253) (lf 136348502523990) (lf 122058542137424) (lf 95118293082253)) (node (lf 3691421747) (lf 1035951071812173878) (lf 3691421747) (lf 3691421747)) (node (lf 16711950553) (lf 1103489671180615706) (lf 16711950553) (lf 16711950553)) (node (lf 3293453) (lf 1071931485487497224) (lf 3293453) (lf 3293453))) (node (node (lf 10182836931262867980292) (lf 1116978477548388380) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115691389105) (lf 1117015865776078912) (lf 106115691389105) (lf 106115691389105)) (node (lf 1099005867797004484) (lf 1103512761998884906) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3227973) (lf 7453232284685629177876) (lf 3227973) (lf 3227973))) (node (node (lf 990878240020267148) (lf 1116987273641410604) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 40136939708425) (lf 1053967664244621402) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355938164155175485482) (lf 138003608223824) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3449251) (lf 909831588668850202) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 900819990092513334) (lf 909823887121399856) (lf 7158066364012550996100)) (node (lf 1053937981793255562) (lf 128649974693940) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14295916691) (lf 134702523645972) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583256) (lf 747672310303211528) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187975) (lf 136354475368568) (lf 1044953867785797712) (lf 1187975)) (node (lf 1396180759362289702) (lf 1053952271081603130) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 15101305045) (lf 16443179040) (lf 15101305045) (lf 15101305045)) (node (lf 3326231) (lf 6272586616372495335436) (lf 3326231) (lf 3326231))) (node (node (lf 84023517546408279781031942) (lf 8633977032190565351452) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13624729795) (lf 1053952271081717832) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288199) (lf 134703329247300) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293521) (lf 8781541973183208931348) (lf 3293521) (lf 3293521))) (node (node (lf 14966579351) (lf 1008922876306948140) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745161) (lf 666607519493423112) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927759) (lf 630578716770140168) (lf 7449927759) (lf 7449927759)) (node (lf 3441023) (lf 108863999754272) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221601413) (lf 136347495383051) (lf 1044942878038360132) (lf 13221601413)) (node (lf 103365704237196) (lf 1117021358502264884) (lf 103365704237196) (lf 103365704237196)) (node (lf 121510330671253) (lf 1130494776001740822) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007229) (lf 104465953783816) (lf 2007229) (lf 2007229))) (node (node (lf 2214731789) (lf 774704903586414620) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925158) (lf 125359358771258) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14966964382) (lf 1103478676869480486) (lf 14966964382) (lf 14966964382)) (node (lf 3162411) (lf 7453250294686092181516) (lf 3162411) (lf 3162411))) (node (node (lf 118757323341960) (lf 1035951070067343388) (lf 118757323341960) (lf 118757323341960)) (node (lf 14295802051) (lf 1117009263874195540) (lf 14295802051) (lf 14295802051)) (node (lf 7047274597) (lf 138002266832970) (lf 7047274597) (lf 7047274597)) (node (lf 3440987) (lf 7305676347593705472022) (lf 3440987) (lf 3440987))) (node (node (lf 12013854883) (lf 9150620983040286703660) (lf 12013854883) (lf 12013854883)) (node (lf 1044953874296258696) (lf 138001058430984) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 974947) (lf 6124985639985762959368) (lf 974947) (lf 974947)) (node (lf 123155772399644) (lf 7305703377987562766374) (lf 123155772399644) (lf 123155772399644)))) (node (node (node (lf 1138699) (lf 1035937874786959432) (lf 999917876880851032) (lf 1138699)) (node (lf 12819226791) (lf 954863182332723254) (lf 12819226791) (lf 12819226791)) (node (lf 103367511405016791359471638) (lf 1103503964563554326) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326211) (lf 7305793433487435923464) (lf 3326211) (lf 3326211))) (node (node (lf 1812127763) (lf 1053928081825628188) (lf 1812127763) (lf 1812127763)) (node (lf 12953559197) (lf 1008922877649125440) (lf 12953559197) (lf 12953559197)) (node (lf 15369789603) (lf 1103512761730449446) (lf 15369789603) (lf 15369789603)) (node (lf 3473719) (lf 6125012668180596998164) (lf 3473719) (lf 3473719))) (node (node (lf 85772310036618) (lf 123156845461548) (lf 85772310036618) (lf 85772310036618)) (node (lf 98530627489893313900199942) (lf 136347495645270) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241481) (lf 1130514570432561222) (lf 15638241481) (lf 15638241481)) (node (lf 3457387) (lf 891797393312579610) (lf 3457387) (lf 3457387))) (node (node (lf 30239724199971) (lf 125351036928052) (lf 30239724199971) (lf 30239724199971)) (node (lf 14765605004) (lf 1130531058946473992) (lf 14765605004) (lf 14765605004)) (node (lf 2056419) (lf 6493929528659879837704) (lf 2056419) (lf 2056419)) (node (lf 94563771711499) (lf 972881984257458214) (lf 94563771711499) (lf 94563771711499))))) (node (node (node (node (lf 1335429) (lf 15032811527) (lf 7453376411968333201450) (lf 1335429)) (node (lf 58827831877675) (lf 1117002666804314164) (lf 58827831877675) (lf 58827831877675)) (node (lf 1071978770998051014) (lf 1103500665357533196) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 974935) (lf 891787497707929608) (lf 974935) (lf 974935))) (node (node (lf 10537246853) (lf 15033524314) (lf 972885277557784644) (lf 10537246853)) (node (lf 3691405347) (lf 8634103147273783115830) (lf 3691405347) (lf 3691405347)) (node (lf 52232909905947) (lf 1130514567479771162) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244303) (lf 6124985642184786214924) (lf 3244303) (lf 3244303))) (node (node (lf 14295408787) (lf 864776896402423836) (lf 14295408787) (lf 14295408787)) (node (lf 106115624304816) (lf 9150620994035402981440) (lf 106115624304816) (lf 106115624304816)) (node (lf 1892455) (lf 138001461411888) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 7453277320681902964756) (lf 3227975) (lf 3227975))) (node (node (lf 990895282651824268) (lf 1008911881190506540) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 57730333745223) (lf 1117021358502264922) (lf 57730333745223) (lf 57730333745223)) (node (lf 1126030764498763946) (lf 138004682096720) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3187075) (lf 7453376403172240179226) (lf 3187075) (lf 3187075)))) (node (node (node (lf 73733) (lf 1053942375476805643) (lf 108864403341382) (lf 73733)) (node (lf 59926672416811) (lf 126450683035700) (lf 59926672416811) (lf 59926672416811)) (node (lf 48933972254741) (lf 1103490770289606676) (lf 48933972254741) (lf 48933972254741)) (node (lf 1121531563521933528) (lf 828755799051681800) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1302667) (lf 1117018059967332363) (lf 1302667) (lf 1302667)) (node (lf 105015777091763) (lf 123159530078266) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832803997) (lf 134703462531104) (lf 14832803997) (lf 14832803997)) (node (lf 3293467) (lf 7305604284502109274124) (lf 3293467) (lf 3293467))) (node (node (lf 819742003734659206) (lf 8412670146501176623132) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15235375299) (lf 1117002666804461640) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 138002266783818) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424597) (lf 972858889278717972) (lf 3424597) (lf 3424597))) (node (node (lf 10625612834976808796176) (lf 9150539918246993887276) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 110514274869385) (lf 1130485978969063432) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943823) (lf 828739306377019400) (lf 16040943823) (lf 16040943823)) (node (lf 15033491467) (lf 122058542137376) (lf 15033491467) (lf 15033491467)))) (node (node (node (lf 188423) (lf 1026926274868150279) (lf 972886383511928902) (lf 188423)) (node (lf 3288719399) (lf 123157516599350) (lf 3288719399) (lf 3288719399)) (node (lf 9003002017000365523092) (lf 134702523662358) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 25636552814) (lf 101164197216264) (lf 25636552814) (lf 25636552814))) (node (node (lf 3288473609) (lf 8486276978811053899804) (lf 3288473609) (lf 3288473609)) (node (lf 9076653868811560468630) (lf 1035953265466703930) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101313244) (lf 138001058676774) (lf 15101313244) (lf 15101313244)) (node (lf 3309867) (lf 909828289194442764) (lf 3309867) (lf 3309867))) (node (node (lf 118759605043336) (lf 8634103132980131954716) (lf 118759605043336) (lf 118759605043336)) (node (lf 15369576645) (lf 1026943874570682452) (lf 15369576645) (lf 15369576645)) (node (lf 66527500738633) (lf 138003206357080) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277151) (lf 999900282413105174) (lf 3277151) (lf 3277151))) (node (node (lf 1017911383730471075) (lf 954863182198259764) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 12175328513094792527882) (lf 891787500862357512) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 811059) (lf 7231790284410349322248) (lf 811059) (lf 811059)) (node (lf 1053928084040663068) (lf 8560081975002093977638) (lf 1053928084040663068) (lf 1053928084040663068)))) (node (node (node (lf 614411) (lf 116554004594699) (lf 972885284402954308) (lf 614411)) (node (lf 4362477615) (lf 8486457137089800208438) (lf 4362477615) (lf 4362477615)) (node (lf 66526426882121) (lf 1103512760656707606) (lf 66526426882121) (lf 66526426882121)) (node (lf 3514795) (lf 8781532959386884407304) (lf 3514795) (lf 3514795))) (node (node (lf 12013707411) (lf 819740899860201500) (lf 12013707411) (lf 12013707411)) (node (lf 106115691372703) (lf 9150539929242110165056) (lf 106115691372703) (lf 106115691372703)) (node (lf 15772442819) (lf 138001058709546) (lf 15772442819) (lf 15772442819)) (node (lf 3440955) (lf 7305604288900155785236) (lf 3440955) (lf 3440955))) (node (node (lf 18143888236557) (lf 7379517379178834346028) (lf 18143888236557) (lf 18143888236557)) (node (lf 113812943986883) (lf 136354475212886) (lf 113812943986883) (lf 113812943986883)) (node (lf 1925227) (lf 1103503967784779846) (lf 1925227) (lf 1925227)) (node (lf 3285391) (lf 7453232287984164061210) (lf 3285391) (lf 3285391))) (node (node (lf 1035923583015338118) (lf 900825483422728244) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 1130484879725854732) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 7305586267904576503816) (lf 1859763) (lf 1859763)) (node (lf 123156846141484) (lf 891803991053746214) (lf 123156846141484) (lf 123156846141484)))))) (node (node (node (node (node (lf 548869) (lf 1116987273641295883) (lf 8191264187117543702566) (lf 548869)) (node (lf 319497) (lf 1026926274868150324) (lf 319497) (lf 319497)) (node (lf 6375989323) (lf 137998104789004) (lf 6375989323) (lf 6375989323)) (node (lf 958549) (lf 693629111553441800) (lf 958549) (lf 958549))) (node (node (lf 1155085) (lf 1117009265149542484) (lf 999907981678854214) (lf 1155085)) (node (lf 11879702701) (lf 1053942375477067830) (lf 11879702701) (lf 11879702701)) (node (lf 136904298930389) (lf 1130494776270176282) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227913) (lf 8560181037701221892104) (lf 3227913) (lf 3227913))) (node (node (lf 12013756563) (lf 8633895967397272535068) (lf 12013756563) (lf 12013756563)) (node (lf 864796144030826654) (lf 1026926274868363328) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 59930162520133) (lf 1130514568553513002) (lf 59930162520133) (lf 59930162520133)) (node (lf 3375425) (lf 101165002129428) (lf 3375425) (lf 3375425))) (node (node (lf 51129505521685) (lf 8633895976193365557292) (lf 51129505521685) (lf 51129505521685)) (node (lf 1035937878814244998) (lf 1117019159478976598) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030076801067) (lf 1130534361642156102) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391859) (lf 7453277323980437848090) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597575) (lf 125351036878859) (lf 8781559999676346351658) (lf 1597575)) (node (lf 90068884532267569981440010) (lf 1035944469373550644) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 184723389874192) (lf 1103464382010146836) (lf 184723389874192) (lf 184723389874192)) (node (lf 16712130791) (lf 6272640657369000624136) (lf 16712130791) (lf 16712130791))) (node (node (lf 253969) (lf 136348770959450) (lf 8191327255104513048646) (lf 253969)) (node (lf 12282388627) (lf 1026926274868150330) (lf 12282388627) (lf 12282388627)) (node (lf 12765561280206010400794) (lf 1130531060154433562) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227925) (lf 7453151215494289850380) (lf 3227925) (lf 3227925))) (node (node (lf 117108525670533) (lf 9150449837458353291292) (lf 117108525670533) (lf 117108525670533)) (node (lf 5033730115) (lf 8412670170690432434248) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798918) (lf 138000521101360) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195211) (lf 909831588266197012) (lf 3195211) (lf 3195211))) (node (node (lf 2080595991) (lf 900814489246040108) (lf 2080595991) (lf 2080595991)) (node (lf 44535120437257) (lf 1117021365481701482) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693613) (lf 1103509466953613406) (lf 7315693613) (lf 7315693613)) (node (lf 3441021) (lf 101166210138144) (lf 3441021) (lf 3441021)))) (node (node (node (lf 172037) (lf 9328869434) (lf 127556101013608) (lf 172037)) (node (lf 103915728511147) (lf 128657893703732) (lf 103915728511147) (lf 103915728511147)) (node (lf 102762974726246480931749908) (lf 1130525562193559572) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056427) (lf 828759097586614280) (lf 2056427) (lf 2056427))) (node (node (lf 1695879) (lf 1117019160754192486) (lf 1695879) (lf 1695879)) (node (lf 101717107859607) (lf 125351037157434) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376087631) (lf 134704670638112) (lf 6376087631) (lf 6376087631)) (node (lf 3244321) (lf 104463000141836) (lf 3244321) (lf 3244321))) (node (node (lf 14563860617) (lf 1116978477548617756) (lf 14563860617) (lf 14563860617)) (node (lf 55531042021443) (lf 8486529204579442917448) (lf 55531042021443) (lf 55531042021443)) (node (lf 8781695141208057757862) (lf 138003608961118) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408215) (lf 693636811356061718) (lf 3408215) (lf 3408215))) (node (node (lf 319523) (lf 1026915279752085548) (lf 319523) (lf 319523)) (node (lf 119310502109321) (lf 1103473177297993736) (lf 119310502109321) (lf 119310502109321)) (node (lf 1076488969238724782) (lf 630578719991365640) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 85765799510027) (lf 999910174259494944) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 1368199) (lf 954873081225707592) (lf 972888582535184458) (lf 1368199)) (node (lf 11879702699) (lf 8633941017687197483062) (lf 11879702699) (lf 11879702699)) (node (lf 52232641470535) (lf 1130511268676403222) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195139) (lf 891817188951375880) (lf 3195139) (lf 3195139))) (node (node (lf 9731940489) (lf 900805692213329948) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261814) (lf 1117021358502264890) (lf 136352328261814) (lf 136352328261814)) (node (lf 7181475939) (lf 1130514568285077542) (lf 7181475939) (lf 7181475939)) (node (lf 3424565) (lf 1044939576550686732) (lf 3424565) (lf 3424565))) (node (node (lf 50031738740763) (lf 819749693805723692) (lf 50031738740763) (lf 50031738740763)) (node (lf 15369543813) (lf 9150611997831264501844) (lf 15369543813) (lf 15369543813)) (node (lf 15638257893) (lf 1130512371275055172) (lf 15638257893) (lf 15638257893)) (node (lf 3424613) (lf 882787995705966614) (lf 3424613) (lf 3424613))) (node (node (lf 827437) (lf 1035927976698888244) (lf 827437) (lf 827437)) (node (lf 1053955576127045770) (lf 134699301863432) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2007267) (lf 8191020976244990836744) (lf 2007267) (lf 2007267)) (node (lf 94567328546860) (lf 101166210482214) (lf 94567328546860) (lf 94567328546860))))) (node (node (node (node (lf 286739) (lf 105562176487476) (lf 1044926379995037734) (lf 286739)) (node (lf 7046750217) (lf 954873077803057204) (lf 7046750217) (lf 7046750217)) (node (lf 7449862223) (lf 134702523580428) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 7305604282303086018568) (lf 2007253) (lf 2007253))) (node (node (lf 9887652997286160605194) (lf 15033524310) (lf 1044946176975896650) (lf 9887652997286160605194)) (node (lf 11879686289) (lf 1053942375477100598) (lf 11879686289) (lf 11879686289)) (node (lf 16711885013) (lf 138001058578458) (lf 16711885013) (lf 16711885013)) (node (lf 3195149) (lf 972852292208951304) (lf 3195149) (lf 3195149))) (node (node (lf 46732801122323) (lf 1026906483658801180) (lf 46732801122323) (lf 46732801122323)) (node (lf 21475368992) (lf 1026943873228505152) (lf 21475368992) (lf 21475368992)) (node (lf 7315693637) (lf 1130525563669954602) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 81369229426708) (lf 3547567) (lf 3547567))) (node (node (lf 103914386186381) (lf 123156845510700) (lf 103914386186381) (lf 103914386186381)) (node (lf 44535120453701) (lf 128657893703770) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355938164705535475754) (lf 1130534361910591562) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3375481) (lf 101165405175834) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1335443) (lf 126450682724363) (lf 972878686393663536) (lf 1335443)) (node (lf 8633859947400709554314) (lf 15033090100) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6107619411) (lf 1103473178103300116) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 7231871349203642138632) (lf 2039929) (lf 2039929))) (node (node (lf 647215) (lf 128657893703691) (lf 999910174259544138) (lf 647215)) (node (lf 1499191) (lf 109957203165242) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 134701583253536) (lf 6241869853) (lf 6241869853)) (node (lf 3227927) (lf 7453160222693544607756) (lf 3227927) (lf 3227927))) (node (node (lf 10256777031044682629126) (lf 1008916278163341340) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13356277955) (lf 123158724788296) (lf 13356277955) (lf 13356277955)) (node (lf 128108608643239) (lf 1130534360165761072) (lf 128108608643239) (lf 128108608643239)) (node (lf 3211601) (lf 891794095449096212) (lf 3211601) (lf 3211601))) (node (node (lf 12819095707) (lf 9150485875051465343020) (lf 12819095707) (lf 12819095707)) (node (lf 57730333810761) (lf 16845881461) (lf 57730333810761) (lf 57730333810761)) (node (lf 61030076833871) (lf 5460866824533992112136) (lf 61030076833871) (lf 61030076833871)) (node (lf 3359103) (lf 91264834125856) (lf 3359103) (lf 3359103)))) (node (node (node (lf 10000343173) (lf 126450682773515) (lf 107764488208452) (lf 10000343173)) (node (lf 103365905588394) (lf 1117018059967332404) (lf 103365905588394) (lf 103365905588394)) (node (lf 117112149942421) (lf 1130488178931875862) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056413) (lf 792708306576998408) (lf 2056413) (lf 2056413))) (node (node (lf 7600842271574581133446) (lf 774704901707366428) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802505322663) (lf 126450683035706) (lf 135802505322663) (lf 135802505322663)) (node (lf 15034212510) (lf 138004682096672) (lf 15034212510) (lf 15034212510)) (node (lf 3227943) (lf 7305658327697637818380) (lf 3227943) (lf 3227943))) (node (node (lf 14564139157) (lf 1053928081825939484) (lf 14564139157) (lf 14564139157)) (node (lf 11953940565910847266820) (lf 123159530094676) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1908841) (lf 138004682702958) (lf 1908841) (lf 1908841)) (node (lf 3277145) (lf 855775198732140566) (lf 3277145) (lf 3277145))) (node (node (lf 6644097059) (lf 1117015864433901612) (lf 6644097059) (lf 6644097059)) (node (lf 972888033719779464) (lf 1103478674856214536) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1949872) (lf 5534689829625983565832) (lf 1949872) (lf 1949872)) (node (lf 85767678558219) (lf 855777398829170726) (lf 85767678558219) (lf 85767678558219)))) (node (node (node (lf 13490004101) (lf 1026930675263766600) (lf 122058139484240) (lf 13490004101)) (node (lf 11745452199) (lf 8412616117599299239990) (lf 11745452199) (lf 11745452199)) (node (lf 65427317907479) (lf 134700241387542) (lf 65427317907479) (lf 65427317907479)) (node (lf 3285391) (lf 999903580008464392) (lf 3285391) (lf 3285391))) (node (node (lf 1543675923) (lf 123155771719708) (lf 1543675923) (lf 1543675923)) (node (lf 172627285327898) (lf 8412616123096857378880) (lf 172627285327898) (lf 172627285327898)) (node (lf 15504023779) (lf 1103503965637296166) (lf 15504023779) (lf 15504023779)) (node (lf 3359031) (lf 972854491232206860) (lf 3359031) (lf 3359031))) (node (node (lf 87421711769747) (lf 954857684640104492) (lf 87421711769747) (lf 87421711769747)) (node (lf 47833655337027) (lf 125351037190230) (lf 47833655337027) (lf 47833655337027)) (node (lf 15638257865) (lf 1130525565414785092) (lf 15638257865) (lf 15638257865)) (node (lf 3228009) (lf 765696601867157530) (lf 3228009) (lf 3228009))) (node (node (lf 3691372583) (lf 116553870164020) (lf 3691372583) (lf 3691372583)) (node (lf 14832672909) (lf 1103503963624030216) (lf 14832672909) (lf 14832672909)) (node (lf 2023651) (lf 675614713043927048) (lf 2023651) (lf 2023651)) (node (lf 94567328596012) (lf 1071957877524906022) (lf 94567328596012) (lf 94567328596012))))) (node (node (node (node (lf 1106053) (lf 9060401204) (lf 972878685991010346) (lf 1106053)) (node (lf 7046832137) (lf 1026930672914726964) (lf 7046832137) (lf 7046832137)) (node (lf 14966972615) (lf 1130514566540247052) (lf 14966972615) (lf 14966972615)) (node (lf 8121147479) (lf 792708304429383688) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537279629) (lf 136347495612427) (lf 999917877283504216) (lf 10537279629)) (node (lf 3959857203) (lf 1053965470321688630) (lf 3959857203) (lf 3959857203)) (node (lf 16711885001) (lf 1130511268944838682) (lf 16711885001) (lf 16711885001)) (node (lf 3326221) (lf 8191327221019652587528) (lf 3326221) (lf 3326221))) (node (node (lf 10182981046450943836164) (lf 7379562406379015110684) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115557171377) (lf 8486529200181396406336) (lf 106115557171377) (lf 106115557171377)) (node (lf 134155989721314) (lf 1130534359763107882) (lf 134155989721314) (lf 134155989721314)) (node (lf 3342661) (lf 747678907372978196) (lf 3342661) (lf 3342661))) (node (node (lf 990895282651873428) (lf 7379562415175108132908) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 48933703852103) (lf 1117018059967332442) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411765419) (lf 134705744511056) (lf 131407411765419) (lf 131407411765419)) (node (lf 3473785) (lf 972881983452151834) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1089541) (lf 100064618528822) (lf 8191264192615101841456) (lf 1089541)) (node (lf 1417261) (lf 136347495612468) (lf 1417261) (lf 1417261)) (node (lf 116562394103954) (lf 138001058529300) (lf 116562394103954) (lf 116562394103954)) (node (lf 1693419988130267224) (lf 7969741112153366380552) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1302673) (lf 1035953265466703883) (lf 1071975465952673872) (lf 1302673)) (node (lf 1396180759362289686) (lf 1117002666804314170) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1843421) (lf 16845832224) (lf 1843421) (lf 1843421)) (node (lf 3162395) (lf 6493947545257412608012) (lf 3162395) (lf 3162395))) (node (node (lf 10671546515) (lf 9150485866255372320796) (lf 10671546515) (lf 10671546515)) (node (lf 14161600707) (lf 1117002666804428872) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 134703463465030) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342673) (lf 909808493958610964) (lf 3342673) (lf 3342673))) (node (node (lf 14966841503) (lf 8412670155297269645356) (lf 14966841503) (lf 14966841503)) (node (lf 99135754527523827993837576) (lf 1103463281693196296) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449927727) (lf 6124949611188743929864) (lf 7449927727) (lf 7449927727)) (node (lf 3473791) (lf 111063023042592) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13221666949) (lf 900825487650652224) (lf 1071964475802632260) (lf 13221666949)) (node (lf 103365905588364) (lf 954863182198292534) (lf 103365905588364) (lf 103365905588364)) (node (lf 9003002018649834406084) (lf 1103475377260806166) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1810621) (lf 882806691161735176) (lf 1810621) (lf 1810621))) (node (node (lf 3288473613) (lf 774704903854850076) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925142) (lf 126458870415418) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025212121) (lf 1130500274633703462) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195179) (lf 7453277316283856453644) (lf 3195179) (lf 3195179))) (node (node (lf 118759605059732) (lf 1053965468576858140) (lf 118759605059732) (lf 118759605059732)) (node (lf 15369543875) (lf 123159530127444) (lf 15369543875) (lf 15369543875)) (node (lf 66527500755017) (lf 16443228240) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490139) (lf 7453250300183650320406) (lf 3490139) (lf 3490139))) (node (node (lf 15235080355) (lf 9150638997438796218412) (lf 15235080355) (lf 15235080355)) (node (lf 1044953874296242312) (lf 134702926200840) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 974931) (lf 6493920521460625080328) (lf 974931) (lf 974931)) (node (lf 1026906483658555399) (lf 7453277330577507614758) (lf 1026906483658555399) (lf 1026906483658555399)))) (node (node (node (lf 106507) (lf 1117002667811340360) (lf 1044953873154637912) (lf 106507)) (node (lf 16040452263) (lf 954863182601158710) (lf 16040452263) (lf 16040452263)) (node (lf 1777753) (lf 1130525562327777302) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 882780299124572168) (lf 3350935) (lf 3350935))) (node (node (lf 5570224147) (lf 1116978477548339228) (lf 5570224147) (lf 5570224147)) (node (lf 12684992669) (lf 8412670166292385923136) (lf 12684992669) (lf 12684992669)) (node (lf 15772475619) (lf 1130534359494672422) (lf 15772475619) (lf 15772475619)) (node (lf 3522871) (lf 6272586620770541846548) (lf 3522871) (lf 3522871))) (node (node (lf 86871821664394) (lf 1026915279751774252) (lf 86871821664394) (lf 86871821664394)) (node (lf 98531217785703672605851654) (lf 125359358771286) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835899593) (lf 134703462613062) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539307) (lf 909811792090497050) (lf 3539307) (lf 3539307))) (node (node (lf 88859811120685952352403462) (lf 126450682773556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120959836651660) (lf 1103512759717183496) (lf 120959836651660) (lf 120959836651660)) (node (lf 2056403) (lf 828744803935240200) (lf 2056403) (lf 2056403)) (node (lf 94567328825388) (lf 999903582021730342) (lf 94567328825388) (lf 94567328825388))))) (node (node (node (node (lf 1597573) (lf 15033491508) (lf 8560181056392919564330) (lf 1597573)) (node (lf 58827831894059) (lf 116554004594740) (lf 58827831894059) (lf 58827831894059)) (node (lf 1513254010252492816) (lf 1130525561656688652) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 974903) (lf 909801896485847048) (lf 974903) (lf 974903))) (node (node (lf 11610988677) (lf 125351037190155) (lf 1044942872669454404) (lf 11610988677)) (node (lf 3691405331) (lf 9150620988537844842550) (lf 3691405331) (lf 3691405331)) (node (lf 52232909840411) (lf 137999044706330) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 6272559594774731063308) (lf 3260687) (lf 3260687))) (node (node (lf 117108525670547) (lf 1008911880116764700) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115624272048) (lf 9150639008433912496192) (lf 106115624272048) (lf 106115624272048)) (node (lf 61029942616135) (lf 1103490772168654896) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260743) (lf 792714903646765076) (lf 3260743) (lf 3260743))) (node (node (lf 1302559) (lf 8412580083304722071596) (lf 1302559) (lf 1302559)) (node (lf 48933166964745) (lf 1035953273654001764) (lf 48933166964745) (lf 48933166964745)) (node (lf 1126030764498567338) (lf 1103503968992739416) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3219847) (lf 891797393983979546) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 109960223064122) (lf 111063426596938) (lf 4630585349)) (node (lf 3020251149) (lf 128649974726708) (lf 3020251149) (lf 3020251149)) (node (lf 51132995510293) (lf 1130512368053829652) (lf 51132995510293) (lf 51132995510293)) (node (lf 1121531563521933496) (lf 855777396815904776) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1433739) (lf 1117018061242564708) (lf 1433739) (lf 1433739)) (node (lf 101717107957911) (lf 1026937269984591930) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810589) (lf 138001997414432) (lf 1810589) (lf 1810589)) (node (lf 3490077) (lf 7453178237092054122508) (lf 3490077) (lf 3490077))) (node (node (lf 10134659209) (lf 8486457122796149047324) (lf 10134659209) (lf 10134659209)) (node (lf 8338874188302428700867) (lf 1026943873765376072) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941351) (lf 16443179088) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473749) (lf 1044916484390387732) (lf 3473749) (lf 3473749))) (node (node (lf 1297054836638056464) (lf 94564040491052) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 128107668906183) (lf 1103466580228128776) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943791) (lf 855760904141242376) (lf 16040943791) (lf 16040943791)) (node (lf 774704907143184412) (lf 909835981346619424) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 319495) (lf 1026926277217255488) (lf 999907981276201030) (lf 319495)) (node (lf 7449485359) (lf 1026920777309962294) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834291348) (lf 138001058545686) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 25636552798) (lf 972878683709308936) (lf 25636552798) (lf 25636552798))) (node (node (lf 5435957257) (lf 8633850931400998748188) (lf 5435957257) (lf 5435957257)) (node (lf 12953526455) (lf 1053967664244621370) (lf 12953526455) (lf 12953526455)) (node (lf 15101313240) (lf 138001461329958) (lf 15101313240) (lf 15101313240)) (node (lf 3326251) (lf 101164465651724) (lf 3326251) (lf 3326251))) (node (node (lf 1269787) (lf 9150611967044938924060) (lf 1269787) (lf 1269787)) (node (lf 125908377215173) (lf 1035951073825439828) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121032805) (lf 138003609010270) (lf 8121032805) (lf 8121032805)) (node (lf 3318163) (lf 891817189890899990) (lf 3318163) (lf 3318163))) (node (node (lf 434211) (lf 100061329932340) (lf 434211) (lf 434211)) (node (lf 12175328519692063694858) (lf 1103490769484300296) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 679987) (lf 7305577260705321746440) (lf 679987) (lf 679987)) (node (lf 1116978478555529244) (lf 104465954029606) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 1155211) (lf 123159530496084) (lf 999906882167226436) (lf 1155211)) (node (lf 4362477613) (lf 8634031089679745056822) (lf 4362477613) (lf 4362477613)) (node (lf 66526426865737) (lf 1130534358420930582) (lf 66526426865737) (lf 66526426865737)) (node (lf 3547567) (lf 7453376393276635529224) (lf 3547567) (lf 3547567))) (node (node (lf 14161191059) (lf 819740900128636956) (lf 14161191059) (lf 14161191059)) (node (lf 864796144030826654) (lf 105559156768832) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15772442787) (lf 138001461362730) (lf 15772442787) (lf 15772442787)) (node (lf 3473723) (lf 7453178241490100633620) (lf 3473723) (lf 3473723))) (node (node (lf 51129505521691) (lf 7822239236948668891180) (lf 51129505521691) (lf 51129505521691)) (node (lf 127007083520195) (lf 1035953265466703958) (lf 127007083520195) (lf 127007083520195)) (node (lf 61030211084363) (lf 1130525565549002822) (lf 61030211084363) (lf 61030211084363)) (node (lf 3309935) (lf 6494019610548032061466) (lf 3309935) (lf 3309935))) (node (node (lf 1035927981061849222) (lf 954868679756480564) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465223) (lf 1103464381473275916) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 7453160220494521352200) (lf 1728691) (lf 1728691)) (node (lf 123156845395979) (lf 7969885243834116915238) (lf 123156845395979) (lf 123156845395979)))))))
set_option maxRecDepth 524288 in
private def p31814 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x320c0c08c06a3e70b941718300a3e30c2416f8304a3df09ec2e751ed9982068c63651d1a3a2313c0d08c50a3d7067c65881a1034632248bc8c58a3d304b407a80ef1855479e02f869f0da202c42da81f6a3cb088c05886690dad1b563ce86d4a3c7191c68391151a0947860e5852503ed477e3c68686a3bb339c88a8ce4826b017405886e10269476e07280b0a3b31ec437c51d781960c228eac647222a35e28e9c0e101ba2f128e8c1a3034e320a8e7c79f0d1d43662f0864d21b21e128e6c6990daa02c40b382268d031a0432f51cb9af2455c6ca51c98f3e1b5a8e3c6990f3a1a328e2c07f009a028a8e1c6510c9e04fc0cb51c1881210346ba46778e4202c433b86a2a37f1a7405851bd8f1a1c728ddc05f00c233928dcc6510bf217b416c8321060146de194846d06f546d60178234a36709c411a51b18b120ca424f83e0a35f44546bf51ad81da03d48c48c88a3571b84058466f8cde02c28d4c78d0d5d469e2368c5e8dc31abc3c6869c8cdf19bc34f46738ce61b828d2c1a7035231da8d1c07900f632228d0c79d0d55467e2b78542a33b01748c75177a2ee1a0a873c46d026936963be86ba9a37346c1088bd49a9f194405b9164937f191c6d246658ca2191c4df866500fe0a2c13a8d4f049e36960e982349a9f0a2c6268d4e9ae707ac5bb4c4d862a0b04180428b8cca0a2c32785f70bca33dc103820917f2353c6d68063009a01cc1e483c3079605140a58d731b0e369422b8c7f189a439c232843d169d19be33786b10259466e185918b855e0c028c3c1a70259309616f83208ccb199405e8c24a2f7462c3554c25937e46641359187060919964df86650ca2095235bc79f0d71199661289bf2332333c06a917b04d601dc11b8647046a00bc0198043231232a40be80890d1a199435b919b060a032c0db81b307ce36ac63f8d8f01ea127c0b6519b937e461c8ccc65104ad0a2e4df8651016e02e4182828b04ae02644df47198f3a1c628cbc3ff00c206a4394c0b122861a62334c79f0d3500260b686b90d7619a4337869b0e5202c400483da937f26fc6a75195860a033c8c9c30b07f606f405891770d8505ce0408172a30717e42f6806500ce0b648b649bfa30626fc6978315060a464605b8292937f461468b8239137d463e058918d8d32462e33286c3037d46260d79158a307461468b89bf04d608e4697517d8d561e7434151758d8a1a963cf86a4937f45f46a783151a5e26fc1028cf722ea0b04184517d937e45d418249bfa30626fa8bac27504d633dc1028d2e937f1fec3fc917d230a345c32380b7036e06cc0d78dab18fe32a407a91751b1e44546c3846d137d461e18a8d4ea30b191c8bfc08322fd43fe04290fe8da719cc36951838c9e06dc6d584c509ba27023b8c7a50ee1460636980b10ce61a828bfc271046145f6667917b833e06840d18ca918fe45e6040810102ed45de3ce8698a2eb32a4667917522e201e4323849f1392263410f816d0d7219a434d80b101c636728bac17902f605f46268c2522e7014c05151718c8e102c203916f9b0e44546c7516d81860314184516b816e02e4184516780c6459a8b4c4c109b9459e328807302a202dc05c80eb22cb0c84182516380a201ca8b0d0c90c61457e034832f070d457632e86818f5e1a048adc7a10c9945660408176a2af105c26a50cd8c264332181c54f0b950c0618180c90601455632382790b8e454e06583048def183c1ad84bb08ad19fe33f86f68cf30bb437c86fb0d0219e43c786f10c66082415a41d783aa075c3005151891e182c17286408cfb19f43cc514f85ea45363078658a297025c1fc51498c26197a894d1290df1451e3c886e58f4a1b9233dc7930cf64516385830ca28719943968420a28318841b98472a27f18a489ec60b05c61902898c1b722620c1289dc6290c160b8432051278c16449a89cc6810e0d44de30f865ea26b1c1c377c7b10ddd44ce25e8658a2630334269512f892e4492896c5790b9518d630186348e7b1e5439e512b8e721d463d88750a2531ec43c751278ada18f2892c60b0af218f2891c67b0de60ada3a2c7b10e891b9e3ca86e6a2430a4414480cea1bf17d42f390dea23f0bd432c511d84e208b288dc26f045d1c461a680150e221e7433145158c1a145288cc61f0569445e30384790856110288ac08508220cd41f35113a2263a3c1cc8e82a2274434749839d1d01444620b81b50999443e1798658a21b0ebc1cb8e86a21701a41c14001800e000c00083ff072e11941ba812f22131c7c29ac77d0d6114b629685350c01441e06080c70069441632687670f2a1e9a881c06908220e0a880c0850c8e2fc487fc41307cd43f62e585d304da43ee20d80cea1f303fc21b50f7896e0fd287ac3fd084543ce25b83f88c8b124432250f18c161912877c06301d601ca876c063079201ca875c41f21d31c643ce872ca1cf193c27044cf97ca127c5f844cb899e032c26550e58c9a0c343d187a50e11438e25f90e185ee196286fc2f521bb12fc32c50db894219343a890d98f621e8286bc273046143560e9822ca1a71e443b2c7a50ec943462fb85e9219f12dc32c50cd8c66432e32e90c98f1e431e3d887aea18b180c30c8634a18710cc21a8034a1830a6c17550bf83a609bc10150bd885e128285dcb0108fa2bb285cca8308fa29b2318c6030c61) (ReplayFast.packedGroup 6 0x492c6c38537042a36b2925c541248608546c15249872a0dda923c51d03f949168bc81af18c5490e06580c90c8e14cc2e35241881e45c291fccc1222a32fa91ec0db01be331291dc30b046e0a4a91cc1af1976036c0d88d5f033e016c3239239187603bc097846d1aa644546aa807d080e02c291cc1af1976036c0d88d5f033e016c8fb8c1100ee02c4368c4070802102c8ea8d548b5f09840e5807b0c8e1a7c36880b103ee14742d785c722e236aa91bc26b23f519a600a80b10cd2199a91ac75f0db948ce161883ca46309b42e347158f1a1c52390c7050e4133de12c922f19a6098c67b522f80fe191c124823099ef172467b51c7a38e02c2916c69b016148ae13685caa3d347a4096808101da05d2914c08314cd489e0748292a44b016c069808900da488e8ef8690a44303d4096521f835e09ac182521d814209528ffc07b0441451630191fe955317042e54a0ba2b203ec0ce4793a28a180c10a821111ea085c035864723fe1e4c3ca870b1552486c16f830d1415451647a821700d6191c8a2921b05c629528a2c21711ea01ac90d82e305be191c58f921d15cd2aa610a8211042e23d4035921b05be182432391ff243e1e4c14b8795228a2aa290fc2150c12085c47a806b243647fc3c987950e161e443d286fb04220b7c186921e94cf191c533521f8c8e0bb4554521d852e0bb41089138a43745e42fc85ed02a6300c16b52198f66328e3d286fa9857016c06d81a3037a04b45c4d1a90d8d2a3e3be86da91eb23d46158a8f17122f02547c217151e322c1058c8f190e0b046494b898296323a547c8f518562a3c0a6813f1946313c5c48ca5242f193c8bb4b898c9e191c5c44a8f951e2f025cac7370e0a1a5a547ca8f11ea30ac0a78c8e951f328c5478b94994f0cbc1c14b95842a2e5465352158dba1d7c34a4b9580b600f45ca806d0d0e1e3439885c9193e32a4900c403084945de27084ca972b037c64f4a8f8762327a47acc8f042e23d48e882c3192523d66498a8f19161944327810d032e323c10b82df11ea2ff407482af05820b0c1358c87189e0a4c02f81c723d208dc12486b11912468c3be82610db6088a47ac64711ea24944898aa1852e4802547c217191e324c10282c1190d2a1e906870a94cf074c137823493f309a40fd49e98c66214e32687910f4a1e8a37cc0b122ee01b233ec01b009a06740ba467985ca0c6a2f2c67d0e81085e33c82170c8e193c2f284e115b117963238d3315b2191c4fc8609092a124c1738ae7156a158c37c42178cf2191c4fc8853042e17940d78309137f09ac5ca46f98c8e2b4417286f915cd179632386510c9e17942fb8c2b032e244c0888ac108b2122456c42178ca2300c647883d191607941028217190e093c13a89be907b0c5418046f9a3fe1e3c3d887af229213145644679a42a20f433c86f9150e06bc18482710c8e299c18a8651049e27a40f28986950f191c5338315172a191c5478309036e2a1c65246f98c8e19e44f486470cf20a5c17686f90f621e3c90c92171541486630486470bca17d430986330a9e157c28b8a9ca42f191c2f285ed0c82125454b52159a66191c33c89e9175e191c41e867914ce17942fa829705da1be43d8878f03d62a7428b854f23fe0b9455051ff8c2618ca5cac2790b9d2e2623184c109b62dea5c2c7b30ea71e943a946798c3e0a6c33c91ff05da1bf438187950e1e1bcc3dc82b503d607cc5c28b890cbd2e1689b85e50bea2e5490a8647173213145c24b958c8e2e542628b80a42b15a428b51ffa42a44dc8ff87b2a42b191c51f84c5146919e630f8678a3ff1e9437d91f48cf3180c14d8678907b20f414d82ed0dfa1e5437991ff2423081488c4b898c8e2e742628b88a41f186431982b5041a0c3241ec647151e20f418583012416483c550921105da0bbc0e882a3242a1c3438787b922922a1e2628a86a42b0174186830f04fe09f40d18223025a484e8d486d8a423184c1858301175e1be438187b10e1e1c1c3c787b9061a18cc32e827b0a9e16ac2e6520f8c8e0c2c18089e9052e0bb437c87b10e0e0c3410981eb1ac215cc54e520d8f2a1e4a350c6a10161482e649917918c51cee3d2873aa413182414b82aca40f0f9c6aa5205846a33fa901c315191d480689c82eca3ff47d489cc30d22721be28fecd550812358a8fdc1af061145e60d69178a3ef02048fb51f9810200e401d8c11187647de07d818b02e947d614d82eca3e71ec43d79148a2cb32242c48c9c850747bc10b827b0ca209e41419164899f133c5e051b984f6174a141c279042e461413d86510c8e032c0cf81af036606dc2e391a3064246e42a08301055e47cc69c8d47081609f41418c5f191e11b407a8134a3e7266c4cc84c51a8d477612d825d19a546b620d84d0a1cf01746878d05235a06ac87351c58816101c8ee4ccd83660b0c1844c2381ce4712601c0fb2311085e13d82050b9e09e4328864f0c8e47cc8f880cb035e171c10b8197029609ec2e782790c8e47c406585c7042608445fa85331791085e2d582171196238430482132199085e06580b7017a300c0a59173184647d40be8cad178a14cc10b8ccca3eb321c5e08533042e329a611cc0b176614cc10b8c22a2e702dc05e91729807193c3238bfd0146007c02a83e707e12ff68fa91f717fa05ec60151f7830a05f461551f5985a)) (q (ReplayFast.packedGroup 6 0x31ec009836d0d1e32b491491a3033e016c2fa85ed037249cc33280b10b5a1ae456792850a8615bc07a8aaf073631c20b5c1612362067c9238c67036e49440b58c6298cf46c463d80130d1e32b491491a3033e016c0dc866518ce02c41318d0101ea3162633cc67248f46c463d801302c649a40db8d01250105860b091b118f6004c3478cad2452468c0cf805b248e1ae4058928b24e7191c0dc92830cc91ae68d892630d1e32b491491a3033e1a6c3cf86b902da03d49398c62a48f05848d88c7b00261a3c65692292346067c02d8169248e02c4680928b836e4a2667f82631ac5340665692290d1e067c06580bd00b6191c0dc866504c63164687846d093e49f468386b107ce1df419183310e3e0dd41ca8d00a48f067c34c879d0d86319c0df925098cf1a743c686af0d321e7436191b124c632b4347819f00b606e46268cb718ce466e0de919b2441319e8d88c7b195a032c06480c3017a191c63b849f18da0f9c923833118cd46c663d80130d1e32b491491a3033e016c09581b324ce33fc6b1826301621a6c3cf8727250e46c46aa52878d1e32b491491a318f6067c02d80131ac633fc13180b10196032406180bd0c8e0f9c92383311aa105860b28161250b49a40db801324d219940d98cad2452191c940928384c63164687846d0b662dca940d2690366498c6568c4d18f61a3c91491a3033e016c058869d0f1a1abc62f927d08da351a934c17918f6004c3478cad2452468c0cf805b19fe358c65d826302f605f40588c3b18221a6c8b9879f046e199c36b9268a4ff1a3c6569229234607241104c9798f6004c656868f0196032406180bd0c8e49ec1f392470662325a619ccb102f630ca679d173039233ca93ec05b025d49ee65692290d1e49e63c99165a2ca32a293bc58907c1491e34e878d0e3a0c8c019805b072a491c1bb4d99855e07ea63dc013081a0ffc6ce40138026102c1ff8d95036e3562009d263195a1a3c0098c93189a323a009c0cb0c8e03242e3851d195a490c0cf80131ac236640d981b7073631ec93b8da88027004c93c8cbaa1d743ac1bc5279a4c632b46268cb6a40f494466440138742032c32380c90b8e147402d9207098206dc9338d590026493687583768027001c009924ca40f498c65692071abe49d66268d46a40f0e8406586470192171c28e819f00b6481c0d9927524ef03d49375207819602f43238d59084a1cc43c6871d06ee0c8c1949206a4eb498c656868f037249ce6268c5ea4e3477c398526f80b611b4097910906f148e63239238a4db44546c6526b88da04d2934ccad245233fc34791a3019602f402d8647007a072400a8223064616249035263a4c6173a8e0d1c11b0e10146c752679abe06d46315263a4c632b2932c6990161498e92185d2a4c330b467f525f87661092696cd2d0a62348292ecd6304ca337a92dc20719e146be8d78d8c995b32b40d99170a4b3081c64352498a4a492292bc39b083d0f7e2c483de995b32b41038c54a4ab032405e8647038a072c11a8c58a47f191c204840d247d494e1469184a4a306dc65d524f8f4a1e1c2f04cad840e32b2679c237044132b66569171040e493c67982af107a3372679ccf3040e1a3c64380db033e016c91086ab0f3a1b0c0e1524fa2e206dc10380cb0192191c2e785c70ba633c432785310ade33ac26e8ce508da0e6c5975171840e337a67bc28d063905ae07a807922e205aa679c30b19e60abc1808cf7194e481401e924d8d1e324c07a8079025606e406d80cb018602f402d864f0c8e01b4341879d0cc6005419183e7099635542708327065235446a983b90705481606480bd0c8e07140e59204994f35641c680cb01860e6c1d38d53194e3542922c05b007a01b28b8c6b90f3e1b140df4cf7861633cc157830119bd33ce18580db0d1e067c05b80c900b6081c643807924421aac358879d0efa1a3434f91c5016200f410a821119e6335c1498cf7046e45c460551c5a38a33c40db8cdea2e305f40444dad8efa1b240df468f835e081c66f92450362032c0648647245249346d691710d1d36b6327807b00fa478c23684dd11191a3e91481af19fe06bc8fc923d249a36b492281af033e032c06480c3017a016c323868f02ea00bc01880ed07ce04b4358877d0d3e1c7c058826303fa35546b1851d0a8246dc6a94c2d84b63472347c179249a49140af8793036206bc0cf80cb0192016c32786470d1e48f461680b104c6087c6b185c70a8213746a9922588da2b12616cdad248a067c02d86990d3a1e743c686c30d5e04b407781bf180e47dc616468f82f208fc069924d1b5a49140d7819f0196030c02d8089244a1a44347838d0f1a1e7c357869b026602c423682631aa6358c2a08388a49b06c40d78d5e9b57032c0648647080a10246bf8dab247315042e34dad9b5a06c4157820719e248a4687815f0f26032c06480c3017a191c10a81fb1b5200cc92183e71b5616246c64dad840e06bc6d68cdea38b191c8e24dad819603243238dad22e3103c200840b22e2171c2a08d789b5b48a492281af1b5a1c7438f878d0efa1a743588cff2472098c6b18215248635826d6cdad055e06bc06580c9018602f432381fb0066481a6d6d229055e49140af87930192030c02d8dad0b1208541008d130a3a14dc8db8d049b5b0abc92280c90186016c100851d236e) (ReplayFast.packedGroup 6 0x10848748d04992f0e0c64b8ca784da09dc6894c978706365464b8ca71a1e333c0d08cc89a2734ac1058cf0999f191c2e3851d070636340098d5f0612333c6898cad87fa016c1948cac9a2735fc91c853119e2083c6d44d0580b632b61cd8376994f0e0c6534c978706365406084191afe357c64b8d0f1a0a32b48d24d0580260c141cd83831b1a037c03c805b19e6096c6958d01862a351a679c3fd0e51333e1578d8d07fa037c03c805b0e3a1c7c3c6877d0d3a1ac4058826119e22126166922104490e0e1c1827704da096406680bf093e191c351911507ce0cc44248c4799d6082c6934849835201e402d80df08022b3c0588d670d320e9c8a146a3997e348a1c1c6a30026193c3238383188e171c4248085222a0f9c0138331019e0fe404c80e909ba174c2b78ccf15620e6c1ca8d6a9093191c62385c70d46127c009864f1aaa0c146668c7b09ba2122666c5d31a4614cc65fc20b19cd31ee89083152305311e351849f0c9e106420a8d75188e089423684dd15890e0e24f80130c8e0e0c2e38c7b010a307c1f38d0b19fe478c013830522422b3c2e98cf90a66477263dc0130c8e355468383050106299c1188ce7051a082c6914383818210541c18d0698d7193c1fa46a382ca05a463586a318f609e46af4c7b98ee004c6af8309060a0abc1858c2b19911a8e03c8c7b04b209e46ac86a302d531ee3238cbf010a105432783e706620fe40138c1f222a127c635816902ce004c2e380cf0a3a026407480970ba615bc6668ccf18f635641418d26999f05ac690828384720a0a666d1e31a163164205839b24dd32fe24f8c6b02d2059400982251aaa09e41848305055e0c2c6158cc098d731ac6af8279195b33346a34ca78106325e533925a98d70194635816b04f2004c1828ccd093e311c0428415019e0a446a74c6b893e31ac64b825904f22b3c6ac4c978c8e127c6238085082a193c1f3833107f2019400980cf0b8e03a404b85d30ade31ec6ac8ccd1a9d31ee0b2839b159e087c49a4c479aaa09e46234c6b80ca004c327864718d6021420a8c1f07ce33fc1988279199a0fe406780e91a9d31ae6838d5504e2311e6668d3c983f020c3238273046a00cc20a83e6959f01e4351c0df0736465a347c0830707299c1038ce6844348e46bc4013a47a32b434780cb0192191c00982211936445491c927a8443311c1c181b70026191c11086a3222a47f2351cd872382100c8ea42218d46311c06480cb195a004c1c181b70d0e088434792292346067c02d864701621a6434d879d0f3e1a0c3938d631aa644546aa8ca724ee001c03646a3988e03240658cad00260e0c0db8687036a48a45678c6a870732b491483830d46032406580130d0e199413192630d73313467e43838d4632b49318013183e088434792292346067c02d80b10d7231343328c9718f6191c88a868f195a48a48d1819f00b602c434d879f0e4e1a643ce868304420e0c93b8d3c8707032c061805b0646001c1c1838d00d9325e0098d3898f732b4620d22919f91ae634d879f0e4e468c32383df99fe358c6a9911507be3552351ccad0026307c34792292346067c06580c900b61ae463d873703661c1434386a30161089663b849f18d908860098cad019603243238225036e1a1c1108c41222a48e48fe4c41836e004c6a94687844e098c6a992391ac508863478cad2452468c0cf805b0162089411086990f3a1b0c0db819f037e32ea113d22919fd08861138c47044248fc6674221995a48a40098acf015e058c0b281790d1e468c06580c300b605ec0be8c97080610248ea8c41182e35d48b98237007a072411086d90f1a19ac343801500da0c8c1c68382992f319c61fc3fd1b392b3e8f184091a2d089e11281b7195a48a46239289044a06d4623816500261a3c65692292346067c02d864701621a6434d879d0f3e1a0c36b8c6b187e44540b281b71ac62b3c3478cad2452468c02d8227000a329c0364c3f82f232fc0bd817d187e33cc60a4c6b8d1e32b491491a3033e016c058869d0f1a1abc00980c90186341462c9221055e085410085371a25311e0098cad01960324323924b0b8d0896009868f195a48a48d1819f00b6058460f8c47037231ec332826301621a6434e879d0f1a1b0c357822518d631dc8cd8cc898d708946569229002605843478c47037231ec3328263183e468c0cf8647093e31ac88a8cc1233a31b2635c0130d1e32b491491a3033e32fc8ce8c6a844b1a3c65692292346004c60f819f00b6058462381b918f6199413180b10d361e7c36b864702f2059464b82251afd325e0b281790d1e32b491491a30026307c0cf805b02c2311c0dc8c7b0cca098c058869d0f1a1abc34d879f0dae191c24f8c97222a33040bd817d1882305c8b9823724fd325e0b1819f18d6131493e4c7ba4c632b434781b9189a004c06580c9247234e2623c013036605aa60fc0cb0192191c60f92411afe36ac9364c1fa47235fc2008d78844b332488a817b02fa36346238c1f0b1245cc11b822498cf191c8b746b9802632b406580c9248648e46c1925f1af105ae3238d531abe445424f8d5482c3478c24f8d0e80271a3c65692292346067c02d801318f605846548c89192e098c0584161802632b4914864702c205ac56886b9036e33fc6b19287159f16246aa46b982c2191c0b58ad12362))) (q (q (ReplayFast.packedGroup 6 0x58c6ac43df9a021a6a0b1d0e904d2004c56783df21d2058c3438c4d182a351a343c3df188243a40098269060a058c09a864f0c8e130426e8acb18f60a34451821d0ff50f7e03c805b02c643a41348cc10d0e02c434d879f0e4e1a643ce872d245204d432383df02c635ac8744cc182c6330460a8d5e99830e6c8749229026a01e402d8c5e98db01fc04283f498bf13048b7872882c743a413492290026466c1848c4d159e0abc16681630e3a199403c805b19fa098c058869d0f1a1abc9108c5e8e3b106469c4163a33643a4009826906120b34182830b159e3134914813500f2016c63686650e3a058c2098c4104c602c434c869b0f3a1e7c3618727233e070c660519f865249da620d0e9189a310238ec39b026a01e402d84c1235e098c058869d0f1a1c748d38647233d31b68cd90e9189a106c6a3919b21d2004c1348309059a106c32784dd159e48a409a807900b6191c8d78c6d01622b2c10f8b8e98db10548cd90e9002609a418482cd159e016c34e878d0d5e46c463680f5239b11b409751b18d361e7c393813500f246c28d7c64f09ba31642368b6ca337466c8d79197082e354a8d7d19b21d248a48b89289026a01e402d864701621a6c3cf872707bd466e8748013235e069c8cd8c62a35f43a49149171251204d403c805b016246bc34d879f0e4e357c2098d5523630ca41ed51af873645c4874813500f2004c02d80b10d3a1e3438e8ccf235e466e8cd8d32a35f191c631846d233f2dcc2d68378a337019c16389f9005e04f28cbc1a91abd45be32784dd22dd45c62e482151ac145be3238acb171e087c67f50eb8c06433265bc01304d60c1418a8cb6a1d345c41358013060a0c541038cdc9b53193c32384dd171e16b45c64d9d8e36363e3cf87269b1b020c13380ce9b0f191c20083fd235d34b614780ce9a031e7c39383da99cb30441c18cfe800f016c0034cad87060fd209ad23d02691b8605886e1025d302e32382790b8e174c2a785311a5a05861058ce4826b04d4009816109a9001e036800706e91ae613b86b8959f057c0d091d119762b2616683088d730ffc32385c70a3a43aa351c6470b6702141f34161826a106c2e78013019a04d420b8acf026a106c2e78013019a05846ac8305062a35020b0c1350836173c09a84130b6605846aa8c4d1a79058635185b3026a106c667816104c60e6c20b83fb019a031c03c805b0b121ae40fe81c52286473235cc64707362ad42fa85ed233d1a8e1fd8079026a106c667816104c6016c0b38d048b6704d40b08413019a004c2d986a31aaa0c1418a8d3c8d4704d420d85ed082e17d42a68ccf019a004c323858915c6149435145b3826a106c667816104c6104c1fd80cd00f2004c02d816701621a743c6871d0d9e2b240e58525195a07dc2d98d5482c304d420d81610b9d19de12f826519ad05860b092290d7233fa0b0c1350836333c20983fb019a030403c801300b6302c6c381610706334c1328d0123d619da0b0c1610342301a6c3c64f1acf021c1fa4c0b8c8e341c6aa8231051a0c120b0c1350836333c20983fb181a302c13281609ac717d42f686471ac5339e13b8d66988f104c0098ce7188d360e1d3841e9aff021432383e70662009c13480cf01d243ca6b7c2772471339e2fa85ed0c8e09b42e3915719cd35ae13482212472172421283b31b05359e2e385330ba5358e13685c719cf17242a44c15802613520b0c08300f2016c05881350026191c1338383046208d411b81c502c2455c34c879d0d1a01e44248c1482c301e402d80b10d361e7c33386990f3a1a3401e820719ce302c1948161011134062928cad1a15325e009868f883613520b1c163192d0e0e133922e826b0e0c09a8d5f0d1e325e67892750b9d1a3e09a816382c6004c1358d010609058e1058d2a82c3058c00a4135a47a0e0c2e78383248201e40d481350d1e0584667826300b602c434c879d0e5a09a464b8d591a9f31346a04d1780b6341605886990f3a1cb492b416182c2341406e80df1ab209ac6934d0587061a3c0b080850c8e03341f383310646096492081a900f2016c058869d0f1a1c74682826b0b9d34161c18ccf00b605ac66f92491aa1058691e83830b9e0e0c9208079035204d4667826300b602c434e878d0d9e1a643ce872d0c8e1a3c88a8161192f191c88a801324ae2b3e6a98305062a34e20b0c1611af12b2600986a399be341418245b3855e0c220b0c2630026016c6758d590396149418482af03ed04d63238383248206a403c8013199e1a8c914816119fe09d41848305192e0abc166830b18b232c407a846d185604d40b285b315911a8e56786a304e2099c66f8d1384163472351cacf0706333c3478013192e1a8c92e825f04ca0c1466b8d05862a3372351c647010a08c411b9241035201e402d80b10d321e7434686a2999f19946b14acf8706345c669826502c22b3c6854c9781ba034c06f8d0b1a4e48bc60d46a38b9e48bc351884980720232351c20718151a3e24f868f1aaa09d413586a28d1f0e0c24f8d8f0d1e341c1319241035201e402d88490162036c6604849893e06a4009805b0d3a1e343578d5506120c141578c971092339a347c49f0d1d329e13485ce992f082c69e83151a450e0e3238383192e021488a841507ce35fc19183311ade0e546ca8ca707fe037c32385c70a3a) (ReplayFast.packedGroup 6 0x1fec034841904da193c38e80eb0f251fee2fc85ed05ba358c1108d5519be354c6af8c6308da127c54081f30b822dc23c9c7fb019d04d609a879311452e668ab836d1aaa05ac5b9cccf0b12299e327864709ba2e3a451d16511e91e4e38e8793028a34f23c9c5ed026a17d467f871d0f26455c2a6864719be354c66785250b12058c5718165238625823c9cd550c9e13746af8647093e333c2c48b8e8e3b004c5ec413584da019410d80130e3a2f0464f8c8301d6038c09a88a3019d1c7638e8d6322ae0db40b5864f22ae1374136806500262f64075889d019d1c7610d85b102691be626e849f159516c66ac80e319750f9e0098bc501c62fa210dccff04c2337a09ad1a30269058624f8d46826b0fec20c91bb01621a643ce872d0b9235646a98d6107321092009c01302c2086c1f38275060a0c2418582af059a04d437c91d10b62104c38e46f9826a311c1f3413582c20f9c009827506120b04182865106421be40b083e7002609d418482cd055e0c1418592290e3a04d42d8841b0cc91be60b08c1507cf058400986470df20214533817700620f9c0668413060a0c2418582af0b611be60b080130c8e299c0408177005e46cc533917902c21be43328135843604d43c991eb0b1247b237cc161002609e4182830906160abc34785b18102004c0bb80ed02e605e48bc821b0b6230ac0d58cc88b6331440d28c768443106c6b1421b843648f41108c4702c2086c91e8221002609d418482cd055e0c141859229010a16c40b9817718821c740bc80ed082a2dcc13186648b63004c0b0923d0b62088610d80850026191c8748a6702ee00c41f380cd07f6105433b86f8843748f40b08221002609d418482cd058248a4616821b00260584184806b2435086e0b08013060a04d43c98b991912096c10f821b1916313463d828d0fdd3136627864f0836106465284dd244a326a616c1610442004c13a830905820c143288c2d06423106040801302ee03b4017817302f2058413a8309059a0abc182830b2452019c02d871d16e602ec1fd807b232a02c46338c50985b05841108c15802616c613a8309058204d4647422182c217e42f682210b6245e460a8c0ba43e48dc18a82d88b63036c09a8c828443058400985f90bda191c1108259060a0c2418582af0b6202048bc817302ee0b640bc802f01da0c5411a8c2d16e516c60b0801304b20c1409a8c8704ba480c64542218442058409a8793181616c43324c0b84420fec0b090e90c8e09e42e38c0b080a3332110c1350f2643a40b08a670df209c413c8c410cca08842c48cbe8df30204009817701da00bc0b9817922f2058402d8647060a0c2411a830b055e2dcc03d80b10d321a743ce878d0d861abc0de812d18a1058609a801300b6191c37c8c93241602048bc8177182a00bc01880ed18b6355488a83e71aa603341fd84150826058411a92891abe01ec0d58c4d0161316e09a920b19260204009817701da008c01786f9182a1e4c03e8c5b19be48a467f92610b12333c13b8c7f192e06ac6af841b1585325e02d8c67016131fe1fd84051ade354a633c05b0d3a1e343578d990259316e37c8d12988f311c2e74c4d80b61a6434e879d0f1a1cb4357925718e247346ca4c47882a2b0a61fc409187d2b3e5678c7e9883348c67c85891a5d305606d80dd19651be609a87930026016c32391711926482c667808102ee47e40188c1500f6098c2c48d55222a0f9c6a983fb082648f46ac8d5f073606ac37c4c1582c2099c67f471d8ca2193c38e4b99826a49e25b9cc59185632c2567c58918b1299e09a92589147193c636471d810205cc0bb802301f61c7406747fb80fe0fd238ec0e903391a1e38c868282c304d40098647192633fc04091b502ed04d609a80dd01be349c0b0813501b632da0b1ccdf199e17d42f686470a9a354c2928b9882c304d406f8d58826b1c740b081350026191c0b18d79222a362c20391ca82c7058c0b083fb158604d4202840b1b16311c6ca416182c605842e74227a22a15320b0c8a302c204d40b1801304f20c24113825b14ce0abc03c8ceb059a2b0c63886870ff603d40d3926a94cf082c0b0422782c204d4685808314ce089a451c1351ab11c760b185ce844f082c6754161826a058c6934135826a0ffc20183fd1b0e325c633413582c6173c09a81630026089c13c830902c22b0c160871c82c3058c45181611815228e69084191ade302a113c13502c6228c56184191aa5058620c8160826b058c2e782270736058c09a86470b562b3c13c85c70ba615bc2b3856d0a9e2cec59e860521992b3e0b1822711462b0e3238ce69147228c1058cde9147058c68e422782c6173c56780cd0026106c113919715924692113c41508362b3c91480cd0736058c09a801300b6191c1138309055e0b344518c1504b631045b9821f15853106695846d18b5228e1b68d0f1a0e316419490e708da1ad43908374844f0e6c0b1807900b6228c1138ace8cef497433b828a985b47741308cd6982b01e468b4acf8422058c1038cd687bf02c419483de914730b4394422199f2082c6694163802643a4134816307f6228c60a82212482333c2048ace982b228c1fd840508162b3e6ca8d8b1afe1342451c3fb07fe100c1fe8d8718ce13446b78d7f1ae91a1e20c8d7882c7058c8748d4f0d0d1fee20d8d948d0f)) (q (ReplayFast.packedGroup 6 0x24c135800902d505860bb88f5012609ac0048309036e20f4328864f0c8e06640b18161129e2ff40a684db171d05860498309036e05820b1c013099e058a10fc09304d60c24065864f1ac60ef41f841778126002441e8c8f0012193c0498177107a09ac18481b7060233f426e828d159608744e24177812609ac0b5c309036e20f40b04009812609ac2fc85ed00120b640d9830524a605ac004864f07ea024c2f685f905b2460c04981b304d603ac03f80cf009a17e42fa85f700e6077409c803506fa0d4419f416b870600263fd809304d60c5418280b7018602f4919864f0bf217d42fb800918d60134039814b03ba042c01a835107e100261578009012609ac18a8305036e02dc91991d10e4e01f40098bc917e22f34203826103960a4c11b82230b0a1b5a0b1c013178a23d4328864f0c8e06645d9817d129d00263fd809304d60c5418281b7017a48cc8e8864f02d600240b18261043e321c37c8cf082c7024c1358315060a032c3278cd304ca0a2c6b182e907e90026049826b062a0c1491991d1017a05ac0b181b7019601f40bb85890516358c1748699044a320c903814b01ea101c24f8bfd00110ba6049826b062a1e4c18242258196474439386510c9e06642c5814b23d21ac43be869f0b5e471405841778ca2193c6448d0f093e05440a584db032e30cc4a4416b80262f245e682610b121a745fc4163812609ac18a8305036e032c05b923323a21c9c13d807d0c8e31546278c51175a495463b8225080e0a4c11b87fb18b2058c1308b0b04462b4436c86dd05d20c343c6875f0e121b3c39587a503ee0f843c3861b06560cb42f0416380fa191c62c8acf04c2171c638851d01c646040fb409382c60e0c049867d00c6058c8bc864f02d602dc0398c6b23ee1d6c0ab416b812619f4031816322f20204328864f02e605dc07d819d02ae039c3ae416382c6024c0af80130b6248a4930920b17b2355465d8d1d00ba068c0a5807d01c230ec07781511aba05ac0d88d5f0da21ae20b5c09302be482c65d81631a3a35540d1805d245249840b581728da3101c6d545b182c6024c8bc815f00261c9c9058bd91aaa337c65d8d1d0346052c03e80e104ba30ec07781511aba16c40b981b11abe1b4435cc4630dc116c665d8cdf04ba068c393816b82f23564070807d231a05aa10dc0ef0259058e10d80931aaa34cc0af920b00262f6433e806701d6052c61d80ef00e60e3465d81a300ba48a467f8d590b620ff44b0821713f216240178ccf22b2058c06581b11aa6357c23686b892c30174157812d0d57450c35547af8a1a2dda1c1c01317a9086e0498d5500262f6404086510c9e191c10d838304ce08d40178175033a052c699421b80262f6433e806301d601cc1c6807d1976057c90581a322f21c9c10d8d590b6233ca3d0c3fd083d19f602780810ca2193c33e475d80e61d6e1e383f08e4f017402f8c548d3b01f402f80130c8e09b45f483e707fa02c434e878d0d9e1c9c0fb81c5039608d45e6472784da004c323851d0b8e172420c8bf50a462f82049c093192512ce0718728812735540499229234612cc2e78c7f1976068468e80e1245249840b18d5300c202c434d879f0e4e0ca4561841b1abe127c1ed46fb816e02ec26a44b3812612cc0098bd901d6019c3278c6b0b96013454080728b0b1e7c34d83e7016112ce259809304d2191c20d81630b8e172428e8d5518fe35642d88d530b0a358234cc58b198a0364603458b81c6035460d458587320184194924c8967024c91491a3232e355467f8d5f093e2dcc6af84072452058c2d88d5322de01841ef4163883235ba049c093192504d604190d6812704d46aa85cf19be12cc20d8d1d197603840d08cdf04ba017c0098bd900c601e43238d5902c61a643ce868d09aa032405b85c70ba62dc44b08c11006e05f41218092896732ec0d080791a3a038402f825d1abe101c058869f0efa1d7434c879d0eb6127c2d58baf0c9e13745338acb0992187432e87af0f661ec43d287a10df61e1c25982eb052e28e2259c5850b160ba432685e102fe10ac2594b71809a25862b7807283731a7c058416b87fa476a0b1c3fd016203940718cb2826b324c09a816302d617b40098bd9019602dc061864f0bea31ac02688a307e2151419783bd070905ae0098bd90c9e05ac4b08d3282d705ac0dc4ae383ba00d23c9c04d016e030c327879282d735546ac83fd026a17246b0816306da01e4327812b036a499c2d8816b195a337c02f801317b2067c05b80c318be0e341d291631aa125860a89176929b124c27041b9837204d20b1c079026a067c06591bb1ac6470492e8d5519be333c6a99205065214944a68c6301ea058c2c48ce500860054333879f0d361c6c05891b701aa481a0b1c5ed19be032c6b18ccf1aa614940098bd90bea1534328864f0c8e058c571816512c234cc0a58196929b337c0658d63199e354c29285ed0bea1534328864f0256499c65d849f02c6162467f8ce5070605f40cc894c95030f241f848a3878601ca09ac1350ff70e0c6354221a38e023209ac5f50bda191c09a82211146465c6aa8cdf19fe333c8ab85890a9a354c0b1852502ce2b8a110cc93232e455c1104135826a228c67f8b9919fe04d4451801317b23554667858902c6127c6af8d3302a2485a3c9c3f1077a01ca09acc93026a) (q (ReplayFast.packedGroup 6 0x2fb67a8805d1e2a05ec0789005034203ac03180791586401c0db8bd12016098c4b0822282d70bdc12a416382c605ac8154be981f204f25f2c51d07092f86018910a97b306fc04591cf0d892f5620b821e97a309e487d4bcd882e0e225e4c4f10b412f161978bc1882e442a0b1c16302d63f5c7c390131dae09847d9817d01aa1e9611f87a482d708140b54bbd852e0baa5dcc737084d2a3e0d0807900e24084547918e82ef088c91a8695011d05ae7be816b1fa1058e0b181771fae081c7264bb38e120c325d7c531043d23d609785350cd905de0b188f502ed2eb605c8b99816e0c12547ca8f07fe01a480e4b89865e442a5b9c2af05cd23d610288f496e349c42134acf8c161962561c463037e2e2409748f582d63df20b1c0e700c601fc0b188f51fae3e1c809903500be098403c8acf02963ecc78e81a101c62b0a567c401159e06dc81b4acf87f6100c0678279207123d6073806300fe058c47a8fd11f06408402f825d00f20394547814b1f623c640d08ac382f6463a547c401151e06dc8124a8f87f6100c0678279204d23d602680e700f6096c47a8f7d1f42017c0e580e500e605147bb8f45034608e411191c9041a48b47d283ff07863e724b0c1a112c12a0621e811684770fec20083ff08063a2c73f8e8d036e01a411d47fb8ff606dc8574a67834227e66d686da92c31b6c8e486c9245a253e0d0894f02f606fa4a7c3fb1e6e10042018f391e7606dc11d48f5840a05aa451c32f043d212625d86588ff742c4291852121421fec859483d864a0dda3fdc2790832033a3d8c4bf05ea065a3d6c35d21be145211dc279019d05ae0b18fad02d60844719416b82d63f92002c089000a088a0b5c16b029608ea3d4c0f503421a4434991a90d9204b40de82af06160bfa11dc0e11da208ec0be81a10f5105ae03f80e702d51eae197836a8f533c5402087a7811236b434947a5808607240449215044505ae07081a104b601ec0a2814b1ea23c5402e817b231e05ac0db90070802400a3d1c64d0e1a0c3a3cfd17d0df11e7615a86ef0dc50b6e34291cf01150b4e16985f305b502c60d580b08f2b06a48ce422180ee08823c9c26523cd1e3606f8d828f171004212478980c247823c3c407236d1e162a791128437068c10d478380c62dc23c0c06911451dfe0d1927c8ef301dc42444cf8026133a3bac3b122191916305864480db016c036408d80ee0232048c0770121088e03d822282db01e40b6437780c20dda044c07701110f7603e83dc86eb01841ba437b80c20dea1bcc06106f107de02f81f6825f0174097413180ba04c2099c05d026504b602e812c87b701f41ed408b80ee022a047c077011d0ab630482ac888b181c22244498c0e1122223c607088d110e30384428c67180c31946378c0618da220c6070881144630285108de71e5437947678f2a1d9a3b7c7a50ef119ae3c6866a8ec71e343b746a78f1a1a9a387c79d24c9198e3ce86628e1b1c3c38647038e1e1c0a376c70f0dd91b0638786c08eaf1d8c3ab474b8ec61d2a3a0c7630e811c963b187248d7f1d8c35f476b8f061dd2393c7830ed51c8e3c187228e0b1ec439345a98e0a16a23b0c7050f011d7e38287608e6f1c1439b47178e0a1c5a33ac75f0ce91df63af877e8e9f1df43a746c98efa1b22333c79f0ccd1c4e3cf87128c9b1eb4326477b8f5619323bcc7a30c991d763d4864c8eb71e9c32645e18f161782395c7890bc11c9e3c285e08b531dec2d446758ef216a200ac675002919c633880148cdb19b400a466b8cd60052333c6670029198e33180148df303d402e91868dbb019c4fc46d78106446a368c0832239145e306851683f7019c0fd459d8c8e1672101c067040507fe03381fe83fb019c0fe420180ce080211ac083046908b6041822c845f020c1174231810608c2367c08321a908ce04182328c7b182c31e44598c1e11622d0c6470b410e160348384827b019409e40a380fe028a28dc60d0a351466306851888bf183c22f445b8c1e116a22bc60f08ad1176307845c8b3f191c2cf459b8c8e166a039c06300e518fe305863e8c87182c32146418c1619020b8c08102e105d60408174870f01a41c3438980d20e22004c3d900111aee31391268d730cd488146b180ce42fa357c01317f11a7e0098bf08d3b004c5f6469b80262fa234cc01317c919f60098be08ccb004c5e845b180262f322d7c0131791162e0098bc48b0b004c5de44c380262ee21f0c01317650e2e0098bc086fb004c5fa416b80c60fec06782792016100c801416382d63fcc8188163028a40fa0bbc1771fa10d4627e8034832b0bcc1274193832a195c0c9433f867e05f40bd8ea6867f3b2c0c08f0c85d305147c6416b82d63fcc8188f9520323d8412e807903963eec07082e91dc608ec0be82230dba1d7c34a808900820cb6793832b829640fa174d03f009a039c7ca81cb01ea069c03c825d00be018c11c82230db21e34357820d00e6423c0a883c3025e4234232908085171cb421140b18db21b5c3c6879f0d5e1a6c058812e844b05f47d6421f80d20e2a0bbc20b1c8502c626180b082d73fcc8188163841639a20b0ca8f0d75002604985f90bda00248bc8c0a8013024c004830124a600240b08163012620f41358309070601340db916d22d601cc10f86651b5217d42f68545114615320b1c17711ea) (ReplayFast.packedGroup 6 0x18f42f78516916f22dc270477b8e821dea45bc4b7115920be60d8791228a20bc2af88b697b3168c5ec4c158c061dba254c4c5095120be60a882e9127191c32c48838aea1452439c0a107f120be456882f096e316423b889310e611fc441836308bd224e62c8477096e20bc1ae845f112531c63c88c58982b306c3c84893910611ec449484f86c61462417c10d105e213c60a8c6b8dfa1b9c9044c5b88f6316c2214c6789e2166a60dcca31835305603c807b1829318e27a803498bf16ac2e54c5b8e821d563cc86348e7b1d5439e844298b3184c31a4c5584e20c12628c7910c69313e093845c989b13d42798034983701e403d8c1a988f0a1c6964a67895a299a543ca87061d310624484d8831304440c44c3b88f62e623aec76b0eb930ce0a78196985b13c428b485390a618c2615c28d0b9d306e4278c15905e304614b82f0980f122c8924bd980fa01ec5474b9990a618d2561d20d0c692a3e273859294cf10b425347fb84e247ea395c32f0772442a34ac7270e551a1e2d9833121e514f6020805d01aa022410d8539a3421a32044c18501110d4627b859a867f00fc1ca837706731a1c0364225835a04040b841778926137a0b1c0eb022b01448764005a39e472400240b189fe0d42055c03101fa03fc10f85390a7a1802054c339066e1802052c4b707e1024604880b11f62038c810409182ee02c40488f7701c63e82048c0b1044a058c5478091014a2e62053c24d0322308a052c14b014d024605280911dba03547db409184d6072c05480d1062a0a4c19f8ac3046e088c91a809101aa038c77540918d2a3b2c0208090814b02946f08a671cb6387c18a92331bfe462c08a40a5814a029e7db80e320c90296026807f04d6072c05280ab014e02a40688315028a01cc1498151046e088c36c86df23521d845ec80e300c63da485687fb01ea04bc23185b9215e2ff48594bd980be2f64104856f1f911fee0318f69215a03d4097846308ca1fec3c090a097b346a47868f4901e204bc7868fc5008e118c232866b1f8e3efc1918bd49733387c0718e88951f2a3c0584ac39e1a03547534a8f9f76038c8454a679bc205ec70f49f98d26022a058c225040e02c47c1822502c6390c4fc901504d603ac18a81450296299c1498f571e323b5411b81a7008206043d38fb094cf052c78c80eb1f6205ec0a28f5701ea069c031805f00fe0134039815120462a3c5618265204a2ff481349f9816240624b0c40307fe41ac82c8531129f0eec1c247b188021c3a3d2c18517b11b6e18b8658865b00e41d387a886570ec4174c06d04771a2c0dec737084902c60588177840e0892058c22502c60cac0588e1105d206f4075826b04c2072c03d805f02ee0a4c11b82230db247248d4922d04763e8c0db832d1eee3bfc17f82af043508ee2008fa0837b068c7bb4177862a3e32058c0b1016e03ac1358305062a396a058c0b102ee37fc9198e5a82ef396c135826103960c540bb8dc51c3e05f453381bc82ef0c540d3826b04c2072c03d805f02ee304491641bd93f20a4a0bbc07f04763a22058c0b104c2072c0bb81bd0f491a862788514837b05f47db4177810e09ac18a814b05260cfc11b8176816302c40de92331db906f60d9806304d609840e5807b00be01fc0a280cf07f63edc0d087b10d4206e40bc92350d9206f491d8222816309840e5805f18361b6c7578edd04d601ec18a8293046e088c36c91a90df20abc0a5833f0162301c77646db98361b6c4a78f591f6e01fc031826b04c201ec4b081b720d230543ca496184c201ec02f80cf07f646fc8d486f9055e25847db494f8db6306c13582610396017c0bc8b990f6208dc0db82230db246a44a78f5892c3033c8c982fe929f03d40978fb720d2118c0bd9067029a3c8a36dc04d00fe306c031826b04c2072c03d805f062a052c1498073046e088c36d91c912c21b24916817907f6033c0db894f016206fc7a440b18db6369407a80b102d9253e03f8063129d306e0d081a71e91253e4a78fc692c31b7c39b838d00fe018c03d89611e923f0c0d384210f6210040db8fc698230a4c8e489f9846e088a3d8c06300f601fc61180cf046e0fec8f2432b82c60cac0758e6886570cac7ca411584c2072c02f821b008e03bc35686a5239204540f2822285d30ba47a2432d82963e32195c32d0f6239a41958fbb18223c9c0208bd88f6305f47dd472984da0a4a196c32d1cd23b8c1128163065609840e5805f1f76304439489f9044608dc61187b105251ca6608804d00e60e3403d826d2122422c2018728865b39a47dd817b065930562009064982306847dd4b9982f2308c0518e1f00a605ec6f0422582c63fcc60a826b173208923d4c2db00d908960b18f7d0f5238cc6088ed11fe63eb460a81a1044a09ac0698039052608dc3d34c15862a3f92608c7a91c663df403c8fd102c603a47d681a101b63fcc135805b039208547f29009062a0a4c11b85c92016400c131840323c9302e12690ce980f06dc17f4bed849a19623d4cf7d02c62fb47d68fe51da203540be81a101d63fcc18a826b052608dc0a58151028a3c548028f5101e201045618089200e06dc3d44bed82c63df47e88fad1fca2fb47f94bfd836e2f425fcc4f70b412fd6192837497e316f40674bed862a03ac1358293046e01fc0a58151028a07245f680e32005))))) (q (q (q (ReplayFast.packedGroup 6 0x151e2a585ef0a8d3b9e77383ad072a4182773d04b0742415276ed05b1daf0e548274ed188a61262764c0770072022c348868d23521c3c0f7812c9d7b3af47ba81811d913af60c2817b1d793b2e1f78bec9d5f184c32d4ea1849a0a4a74fc06300d23a826cec81f09310f6e6ce83da9d0b030c01191589c9b03140618311060d37466d98dd31b5e05f46e84db39b6636d40c08e069b6706140bd8db29073018c03b807d1b7a0fac72d481f903e20e4742863b1c9a123c1c6806900c6009c00b8e9f1d5e396274fc38d00c6009c00b839b071e3a7a763cea71cb13b0e03480631bd20e646ef4e0580d201940318e05073237f275bc06900c638941cc8e1c9aff22ac41b8d7e9d0b207c7268e3b1d09393672688389d6b0bcc14683209d5f0e6c1d3857306d6412a74fce9f1cad37760348ddd07360e9c7944ddd80d2018c6ef838f1bb93a9e1cd83a720953a6e31482e10c7d3a1603480631d3642ac1d98e849d370e6c1cc8e9a907338ec41c4ea38856110241cc83900ce018c738ce97040e404241cd13f00d2018c7468e71103e01a40318839072e0ec4750ce3b1d093a7e2b9836a867f0c9419f485f83d6217a738c06900c639c4746c57907a93a2e034806700c638c41088fd49ce3207c4368e5380d2019c0318397076238c2728c06700c638d41088fd89c4f21b423c888a903f38ec40f4d83840a081c7284839906a1aec6c14837907207cc455481f903e0314061883705ca0b8c1838e26906f207c10380c50186019c17282e3060e3fda40fc0631c76398440f8e3b00ca01a4033907520be3d747f5839f08ca21a489286270c5222440f988369c77031c06184d29c4f018c737481f903e030c06384d30c7641ba40fc0c5018638ec17282e3060e20e40318e27103d38ee06180c709a638ec31f8627111639341b988aa9c9b125c4364e4391560dcc4454e3b80d2417a719c6290c7d389e14a861f226e1ed437982b5040e08247384e1fa26e37161868dab8e1a1ee26d4c2051ca5366617b80a104ad325e17b8c969b2b349c9044d8b9b16019c0318209042a38d26c5c06700c63a4c6c3c207201d360e0f988709aff01a4033855b06e640026bcc06900ce35d627785489adf01a403182071cb1001e344871f0736001a6b5c32507220dd26b1d1070709357e20c8384959309d45644d59817602e42e3433d867a1802082c1050279355607380728ec3088c36f87610b71354e3c887650a2135463ab84a28917122c37b4d4f8692351e27385109a5b175c2ec8d2c9a7b12e426e456b89de15aa69cc2f70142094a5fcc08501062fe2691cfcd1fca16247f747f7810a020c3fb47bf99021efa2b5c56b0a29223e41981110fc51efe3df888e9a4305947c0489d8c4e18fa3dfc7bf018202fc05e84cd06124114262889c9a1700ac0fd4cf9892a1902640c4b718d917862f08c718e821102404c4bd229d200625f83f48fef17bc2d047f38b5619723f7c76f18e11fae2dd85cc8fcf1dbc3c886368f873c1c77c817d1d411efe17288090f861fbc68e87eb100231b414d86190f7e12ec3f947bf8f7e1f9c23d87f68fcf1f9c0888c29855a22e6376879b0c69200640688009037121422b47ef8f8634743f747dd852a0ab23e1c7c30fb9203617a807f010234e23eec1e510191f0e69087dd017e00ac0fd808303ca1f0c40d8e2704223f2c18a8fce9037020c1038c29062a38fa3e1c14b19021f0a3eec81b05ca2024690808500fe020c10e8d0b062a1f745e4859f0b9216ec67c85590abe22e267cc23f1dcd1f763ee8ce7097633e2685c81b0cae02fc05e8309063930a610382051c75300630686589037348469e8c0100fe020c04083171036348c03f8081047e08e475b481b9852059440d4cf383ca079c4144c818106342c640817d03023c12640cd0b00fe020c74f817b1d85300632c8cf31852300440dc1e5103530a60f287c2980301fc0408165180230a40c28c809a7b02fc05e80850612024a69cc4b9033134be21684429a4312fc6904d2d888634ae1568d278dda1d0a691ceb504863dfa690c2f500fe02040cc480990120794419480990123476179807f0106095268bc0bd005204f2689c07f01023db477a81851d65343e3b586fe9a1701fc04180811d6a3dbc0c28ef68ebb1d742c74ceb99fa18ca673c07f0102339c6754cff8c3233fa673cce71e1206047634d0799461bc2680d1230f6933ae6758f7299e31bb46784cff856e18d467ec67f0f3533e60148019025133ce01480190c1e04a23bcc03900da488c3bc477b8ef61102678c79b0c6533ae77d81851d75339e0bd817d1d45339613781d303f9337e8be812c83b307640ed860099af017c0e38662929f0cbc4a74cd380fa101c3874ccd835e05c2664c419071133168f9878e970b434c319433986720dd215dcb8509450ace15985d90575330601c808a950301245404cbf810609c40674cbb84ea07ea65bc10722b11b8602e86e09967103428f83769963033405d81fd003a01ca0d6c1ad020204f263dc41118f532b60d191ab026532960d7827105fd327e86290c90cbd325e25f80a10339324e1358308991f431c32d4c8b896a1382641c1f31fbd31fe24a84b909b5231625a8456916f18a42b9863e905f20bc45b48ad8bf61452417c82f118a12544564c7b866a0e1263bc60b21c122de45b88ac9837) (ReplayFast.packedGroup 6 0x2d436d8292815b018c03480651bfa073c0568e1d034603bc09791a90d8e3a0407181bf02f2038c031806900ca37f40d180ef025e46a436380c3004611540df41cd830a07321a2c041039b035404540ad839e018c0348e59039a018c0348e1d00c601a425b80651bfa068c74080ef00ce38c402c83451cea11a40e380ac88d3030c0348063004605e422ac17b1c1d02b602480e3037e1b1c36686a70e6e045c2118343015a19aa1a2c0e300c601a40328dfd0346011c1a287a51b850d16071806300d201946fe81a300ce38c45ef867d00b20fac6e78e7f1c9601f41fe8dd283e314542fd845c839b018c0348e5900ca37f422a8e83071a009c00b81cd0c7618e424782e31ade0dac6bc8d7e839b018c0348e81039e01946fe84551c3a3a7c200846908de038c0d180ef00ce38c45ee88b111220d0402483a51ade18c43c781cd0f7a01641a288a90ace22ac41b82af03e219ba1a2c34508461cdc00a48918ac61c963188725076d1156231847d103e22c20e7c455039e01a403188911d923962448c1cf08aa22426f0c06900c6386c710838f1c3935be03480631ade39d474083a51d0d35be1c98e7b071e3a4a448cd6f1121377e1c78e349b83371c1c78dc09bbb39241c78e4e9ba709741454daf80ca018c6fd838f1c010e4e1cc83929123018c6ee8de29113130406380c300ca018c01380230b0a1a8c8ac846d099e2222261c4bf08b9115644883a709861154034905b029e3cba44cc2430119224603481cf0986412c22a814f1e51130e1cd81cf00d23b7422a81cf072a0e6c0a78f2a839f226422a814f039d0c4e386830c839f073c03184c30626377c2058899071a111403380651b5e0e8479f8ef31e2e06ac4488ea907de373c1058f1e9b9f031405a86db17da0a4a448c06309860e34222803901a6373c78f88910db6019c78b80c5016a016414985c9046e3d0413282209123019c78b80651de6030c02c8023097e05c478788911e01373e033820b1e2d36be0318de2839f377c1cd83990626102c0318de9039e01946e781ab00b2374c07184230e5a334c3878de100ee0fac6d74ddf862601a46f38f2f00d2018c6ef83b31e66389c0328ef10356100406f80591bee0a2a721c7370845389e03380691e2609741328f1b0b923cd26fbc06900ee01f475283eb1e59379e44c8d6f829e11525dac5e50c6d224606d88909133018c03388991bce397244cc313176a2264260839b09ba018c0328ec31bed2ed6034905b00c601a46b78e5891330c4c03484b707d23a147138bb520b222647c54e2780c63a141f484b71cb6382444cc49f11312ed600b845508a212fc011839b02523c92461c6170c69224607a88c288ab3bfc18984c11122137c22a8bb51c85115626084df071a018c7758e27073e0e5c230839110f6115473b4eeb80ce3bac7764f078c663c168a382ac912301a44488f051e620ec47974f05873e0e6c79e489180d2018c4488dde9dff0c4c26084d91dfe390c776846111153bfe0338bb5073e3bae1cd8eea976b081c5da4efb9aee3be61d38d649bab0e7c6ea4eed80ca018c7018ec388da222a721c06900ca018c7418dfd08c6222a6eac39b074242d2189c3131c76375271eccc5228938ee25b84e09c1f05c47074cf199e21f72222c027002e183c306836a8627390c2228063062620e60a78e60862711146ea8e431c76031405a806700c6135c761814f070638ac5e98e190cb220e4130825d1c7a3954723824706260a4a41cc38f00c6395c41c80e300ca37dc773c1a307fe0164145c70f05150a0e14185b09da3031c0338063004e1a8c004c0090d313b0e2228e4300c63bb271dce431c761112697c4ad1a5d390e2228067029e35bc6f3c2071fcd35be0348067073635ba45cc8b92411375e03382071ff537566ea8e431bae207c222838d1da211146ea8dd71bce018c7618ec99cae0e3c72e4ec39bae053c2224de7903e0e340348de7029e3b447734de7871a009c00b8de708a63a5e2b3836a9bcf0e6c034814f1db9375e6ea8dd707360e7c6f34dd7818e030c0318dd709a63a5a726c39b213937ae741909b074e428a6eace4d088a37ac6ea8069029e3a9c76e4e5385ee1ff2726c4451bd638ee0348063029e39626f5c0c7018601a46eb84cd214d3756222806900c637ac2298bb51bae37526f5c81f116201a4031887f08fe37ac6ea8bb49bd701a4033814f1adf35bc7f14de780ce3baa2ecc5d90559375e40f8dd7116137963c88ddb8dca1f726ebc47d111537561038e82976b01a40338fff1ca63ff21dac3b507620ecc85443b5a1460ed48524445888a01a40318ddf00ce081c7894445888a0e6c03382071e2d230e0be8ec8839f018c0338dd504ca09746f585c91bad07360e781cd0e092256382878e912337941cb8de2888b018c0338dd51bce01946e78bb71bb2130c1c68069004e005c0aa84771c76135c24a84891bc637747618399071e0dac2898659112237ac29284450a9a18ac7268dda9123018c03281551bc63774244838d1d86009c00b836b071e0e6424a84771b9e22441b98567088922462d58063176a433444a444591862204448846b08e2111477bc5e50c6138ee0318e3b1bcd002e38f91bd0a6a46fc005812e87270e4c73b4da989de145a3cccda91c711c9639287989ddb053c72e4eeb840e40322a5c5252019)) (q (ReplayFast.packedGroup 6 0x36bc1ca839b1ecd0c4625d845c841712b4216844083df196c8648634816b073c031820b03de021c05a84b71d0a12fc6d987d483eb1a341948cd6816b02d46b381ef9af2082c18b80b50726019c03181ef1b6e0e341f7806300ce111406280c31c5a1964188830483df35e41058317016a0e4c1c6844500c60dbc25b83f503de373c1028e1683df0e3418b836f039e02b46bc820b016a07d425b83f50726111403181ef06e201f403c8e11031e19621b8c0e31dcd07be05681cf1af2082c18b80b503ea01641b886b503de086a1b8c0ad01c60ffc721436f815a222c23680ad039e35e41058317016a07d41cc881f1c7a22c21a2c1bf1c861b320fac06700c601641a28e351c42010403b80ef034603540fa81cc868b0e4c1c6844500c638846e383ef068a373c72743458346018c744840500fa019c71a80ef00b2038412e837b0cde0abc73581c30616370a05ac38d062e009c06386a3088a082c6bc81cf01de02b4033806300b20fa41f584d70c7219b405a8e351c42068c0c280d5068a07d634891cf23520dc409780af06de07d205ac1cf00820e3418b844504161d546bc80d9016a3adc0d187a4816b010436d80c5018602d403180230c761964149823705ee023417381710d220abc8d4853d08a119b610580ad00ce018c02c8dc71b6a36dc1ff839901c6068c6e585c9051609946e646398db6031405a806300f601dc6dc8659048e0a4a26bc31707d6082c033806309ae01dc6db82051b75135e18b83eb041602b40e7806309ae388470b8db507fe039431c81a71d0a381a31cc04100c6019c70a825d00b2090c11044d7862e0fac10581cf01de02b4061806700c6016401181a309ae371c6db8dbb01c609741bd81bf02f205c46d944d78346073c237c04101aa1e92228c6f91c0d10360d180e10dc10e4e06280c323e2024a18bc20b015a018c206831700ee01e46e0818f1c260e3c7064317815a082c2288063062e377412e8de101c2068c0e780ef00b20dc41c9806300b239dc192804909ad1036056820b08a2018c18b8ddd04ba35e46f080e10346073c0778059072639dc1928049081a11bc1b884d7838e199a237c06300f601e43dd8e451c260b7c3fd831c881b0314061806306160c1473543718d5a0dc49164393815a082c2288063062e377412e8de101c2068c0e780ef00460e3c206830b1cca0e4c0df817902f63334706440d84ba03840d1806300b200940e186cb06f619cc03d82851c82399411b86d08727068c077806300b21b1c1bd91a900f601e410d8e411c1a0abc652437b8d8e1b0c8d4870f06e30dc4097431784161d546bc80ad039e37846b7863b06f63b4403186550cae0c5c23784550c7237021bdc0ad00c6082c0e78d791ade17243ed840d08a237840d18ed101de0dec73b8bdb01c619641c984b70f790e4e13280c50186018c02c866f055e399418a830686f702b4031820b039e35e43aa8d6f0b921f6c20684510a4a18ec1c98ed101de0e3c1928be70cb2205c26b846d08d244241bd44d7815a0e3c105875500c63a4426b866c902f018c03b807d1b8e0fb4744466d839e02b402c866d11611f6e74a838f1cf919b607783250092071c336853516e5114603380631bbe38ba105c0ad07360e540e780130eaa35e41c68c99041611443ed82071b9e39423edc3a10736019c40b87db1b0d205e1cd8067102d1f6e31d838d072a0e6c64c8013040e394432c831708aa18e611b863888a30e6c03387da8417073c0568d790eaa082c1cd806708a21f6e1038fae88a302b41cd8755039e03bc1c687db08a20fbc41684691b3920b601d80670d5a473c0e68817840e3b4a3edc0ad07420e6c1ca87551af20e3484f863b09761262105c4b709120e341ca839b0416374c6bf8dd7071a0e541cd8c990026009c00b836b1b161f3606280b50cb2159c14982f7102e20b408887cd06e61f6a416c87b06e6220240bc81706e620b26bfc0671afd374e64c801300ce1b6c6bfc2071fb132662228d6884170e6c13d820b1ca12dce2348e3c8fa31c2c3e5d20d22891d560e7810d00ca018c0aa41f5808201dc07781a3039a0354348868d235219ac38781f5025911a60d5846d025d02b6056846900d2019c1038faa88d302b42348755040e01a4031867d00ce338c86e47558eaa02b40e7810d00ca018c0aa87cb00d2019c1038ffc8f9711dc05683a707661f5424484950f961f343ef842b0c2e18c43c8873b088212b43e84755839e030c034802302f205ec3aa81711f3d22461f786588eab073c0618179004602b41d3817102f601a4031867d00ce326475e8f7b1f163e6c1f78dcf04163e12234c0ad039e01a4031867d0caa195c3aa817b1d0a3af47c58dcf08d11d5605688910cae138426e84c10eaa0bd417b80c5016a2dca3aac477091212543e587cd0fbe10ac3a5c61708e61d2c3aa48919af222440e7810d00d235fc0c98ebd0fa935fe32b8655015a01a4031867d08d21b6c2374891815a063c4488d7e9b87031406182fe9aff019c03482071d9d35e60e7810d17bb019403181529123073c0c2818f112202b401d81a301b6031405a87a70faa08dc17a8b73852611a2448c1cf00d201944488eac831f030c011818f02e12246062806900ca00940c287d505ee08b43fe823f1ea918e65b9853c88df031405a8ea088d3081c7454455818a) (ReplayFast.packedGroup 6 0xd045c24f17a1a618c278ac6030fdd3c4e27785670a293c3e04390f29e1b1ae42a34f0988fa2dda782c5a30b4a236a756c5a31d593c065ab84af12753bfe33d86329de716ac8f74b858b462e146a34b55885e2d52638c5a70edd1da61a48ac918e21da2778c42b16e93bb632b83f89da712c47694eeb897e452a773d1051a8d3b760fd854c8a0b141486c4ed3895a2522768c5ad0c36196a767c42d0ef5314614a924f18a13b262628b769d8712b451c4eb784320952758c57921e13ab62d2899e8a87178c2f385429d533a1c7094ea1896e136274fc579092e43c2695cd2b0891155e1b9855708fa3a7a693c4790856349a74fc6350f2e1c9c2934e99852a188c3824e958b4616944bb4e938c2a279a6cec4e90b5a3672748c5631649318e28d851706ce318a745c54f0ba53a262af8b5c9d0f48ac2e94e85a462174a741c42b1a4e1f7245bc2e3116d39fe23d847f165d1dee303877a9cfb18a47294e7b88fe4312732c55d1591394e171863e9ca311ec5424e4f8b56173a725c27b0ba139262b785ca867b10ac221433b86760cf2722c5730b95390e06680bb1c830a4c6d84e358222370a717c0171069370e6968dc29c4f11ec5174e1ba1a618da70cc4991fd1307e27785670a2d111e60f84469c2f18245cc4e15879a01441ea4e13882a171a708c5a30edd383e00b886c9c1b4824156829514bd381e0b289309c0b451c31b4e038c3a13143404e0181960c1a627c4bb06ca313a561c6fd0c262b0a6ffc6030c0a293a6fec47d16f537ee00b887690af005c42b4df786ca0fe26fac02f006208d406685b29b9b03240658dcc9be706bc1824df182be30426f7c02f22b137b608682ac9bd30d744394de788f62dda547c5a3151d37960868c969bc7187c32e4de1821a057c0cd402789d218540134ddf896e13726eed14522522ef26ebd209228e45126eac41504e637326e9c1db0a2d373e179828d05be0c626e6c235006616ca3e5c7cb0f69372e23f8b429b8f0d742b54dc38c6a321e3c886e50e76321a693cd270885370623d8a349b771e4431945d98ede1d6c3c886e70bb218ca6dcc63b1c311b4623c8a2e876b0ed43684441885a299c89584409b6f13145bc4c5b8856316a6dac5a3161d36ce2f186589b6310542e747558eaa056a6d7ccc50c6936761b985269b1715cc28b459589d216b42ca4d878692445a6bfc5790ba5316e0888c5a9af30d7428c4c5b8c2e316a6b7c47b1aa9359e6f290c49aab0a540888f052189354e54390c49a9f15d41ae83d0999b180c3038a2a995b1dbc654c7912289329e02e8cac9027005c4094ca582ae0f1c0a947c9802e1f2264fc01710cd32760398152993712640ab4c9983a609bc11a4c89a4321972643c443183f177c1564be984e6173a5e8c2e71a852dce30f8c9e8f4f03543d341198092046226bc0df09ad0e4e06d8392815b1544056400781be001a055c419015511d630b84748c7301fc31c489980862262564c5a31a9d232e06c808a8113010404444a9885e12a2196c0d906591e2e071878a8f13098c3c4478780c21e1a40dc4b510350dc60d88370912b06c40b8418f81d2063a0e6c041039921ce25f8872912306cc564478381ce1e0a10dc05d04351e0607587809113004c88047d580f2191c03e8c9d222a326c03d8c892452321c60f8ca90bea17b43ea488182ea00c43238173019616cc0d78092818f030c03180690cfa031c44484d50d3d14be0d88108839f14bc0e7482d809a3552367c26f0d9d205e03c807b18211f6e13980ce8fab14942a6882e8f9b105c39547bd8c2e18c23ddc2690401046621e81188f4b080413b8ca68f0b17f42a447758bfe0b623aacbe902b911d623d842b08e91b5e25a8458876b0ed43c246d1876a3a4c3ba8e988cdb285c593811112610ed66ea83b48c73018c0738bd089af0ec420f422181b2100c11044d189f600d222ac61322c2196a228c5311abd11160e986d6821304248ac4393834e0dee8bd86f886e3104c268431789fa0f942cd42438486232c0f588da848707940f388f083eb12e487041cf8bde179c2fa85fb03ae09a40fe418f849202d602a80a2815b18542728d530c65016643f847b1115009e44a8632802f019405680b5002e009c1cf839b1ed5009e03280631c060e5c700401780ca018c05a80ad002e37bc1cd80651e95005e013806500c602d42c280ad039e0e3400b803b072a0e6c02c818f0cb23a140338065062e3d4c7588f4707d201dc0e680f103ea3da20c7c18f07de0c5a0c7c38d072a01640c74017839e02d40328063048636c40c28027002e04343ea836f897e0672121c063016a01945dd80270b0a02b44488316804f02d4056802706820e546d74027802e019403180b5015a0dbc6f78dfb1c02018c05a806500ce37c46bc80ad039e0ffc0718047038e0dc46fa825d0486009c6d84243839e06141218e530fa90dc632b865500ca018c2c28dcf08aa36c417b81850fa9063e03280630b0a196202cc065088a3192013c02700ca018c02c818f1bda0fac0788dff1bde0ca40d08668804f03140328063004a01ec03b8df31b62092c116401780ca02d403183711c0235e40568317039e38141c684b7088a01940318585004e005c244836b06f637d436d87cc86f7018c0328067040a37c21b8c0ad016a0dbe03280670736081c7a9431780ca))) (q (q (ReplayFast.packedGroup 6 0x29220e0cc1f05ea0c2c416807f02f2183432c85f5018e0e0c28c83eb01260c54332858b23a63d440cb838b028206842c280f503821b1436586b70ce605b42678283046e0254127828517fa339433b42838c8e45fc1414f5187d6024c3238f27014208cc1414f27806600bc8ac918901963bc635180929c8311742fd85189c1f3c9c5c84d05a3de0c32666c47709c12d56651924f093a0bb257ec60919992b8e30e8fd88c2339541038fde859309d40fe416f84f2171a04bc16f032d009630882c90142009404b84bf07e216cc0668e408fe303a480b4611804a10de2788518859f3da44bd42c9804a3d52162cb551de22d6a012cc1f00490af6315903f0c0100960128237057a174c7439226857f00ec03642bd804a08dc416860d0a260af40748293097e0fac1b18357018a0324066826704d209ac004865903220c4c02a882d00fe126473f904305ce055415f813915c50af61f582bd0b9e16ac25c85130a9e137427084c1083611dc22a82c517921fc2162c4b9004a08dc270847709ba130481b85ab06821834164802f00660d8c21b81d90c22196c3d9873b058a2bf215ec3eb06c60af4173882d1cfe126481782111cbd0b26119904518cd0af61b182bc858b1ee43868f68857b144c02a807f0c1a0af40338357207e0b14167906704ea18040fe802f086d0b160128237057a1b3c24c8e7f206608e480d42bd9ea201fc02a80250a2608dc1ab9067097e126473f8387105a183468282c91c1e0af416281dd0c0200d487c90229a0b20b43068c5522fe341463381912031419e8aa85ce95fb2bf41058b0c9ea3126473f882d1ea1405e6ac85ce859340bc11c9016804b028401280e9052609b42e580a1004a03a41f5829304ce2f2406680c9097e09ec2a782c90627135426e42c9939e4514875879b06260b22012c0250ba541162d085bf045900961f58024a07f0a9481f4ffd80ce03147fe5019a06e1962012c0250b9d26860da815a859326844d140258142406401285130c1a12fc427835705921374815c41b0fe3171c06484d4859312fc416902b019a032c18280930cb206443f8802f093239fc21b90450402075c1649042a08b12640ee82a505ce05723f8c7f100aa20b403f80350932057481182e6a057015425f87f1105a01fc2e3827704f2024c32c8191093205540ae82e7057e2b8c811c13902a9406601280a117d32fa411840278c06009a012c5130a9e028403f860d0c8e319c2d085bd0b7e253c1168025097e213c04b8659019e064467282190b5620b468284dd09824062682c19f093239fc8118e5f20ce40bc82e8fe920da016c06e807d080a097468250198f9626544bd82972031391e8158e46a07f0a9c01a503984ee07f281bd15501253e563098f9483df184c0f750358cbe48641775031a0460572815c211040a38aa813c42f098a4502812c4bd218600d408f8458a0470b9c810c13b02a940760508800991332241774b15962a2bd423f8aec9c8f3f4c1038e46a0330bac90c86608f6b1bcc3da501589722b3a809c0fd01fe1802808c4970c79403e25e819ca01b12fc1fb500b852e0a5452e50098c1a4012803c5591155401617b90038c8e43727ffc1f322313ff603280c3060a0b4a757c09503311f2e3e58eae9ff7191c25c910e9fef12e42704fc99f9243da7facff508fe11ec4d34ff5936211f44d24ff386923b9a3f8c0170fe1164e10c85929fb3186c5c3459387b2164a7ebc0b9016e0c1a7eac9d503da294a2c6c4e70b193f4631585449f9f2e542114fcb89260f5a7e4c4130d0d3f1e6d5865c8ae3189c24885710c792d562168b549f8b2ddc23e8f9d167d3f0e5d18fbf9bce2d727ddc40304c606e2268c4f909a13ede1ad83f0938313144e04fb386aa11726d7c6131b5d1fbe2d186050fdd3ec61ec84a09f5f0f641f84fad972a107a7d5c0e50841314630c8c509f4b169c2d189ba9f0f189c2b6863e86df3e1c37142bb8c3a10bc26282bb0cbd027604e836e9e8f15e47a34fa382be065a7d0c4bf159d26862d689a09f3f139c2c7452983e614a27cec35b1e810cee20a833b0b653e6e054821e9f2b432c31a4f8d87b20d041f84f878ea2128a7a3c4971e8d3e1617186429f07186c5994f81805e00cc21b427f84fe387a77bc6171dee445a7bfc27703f53df60e4866b0db247fa61dc61718753dee14a82b69eef0d0428d4f7586823c4a7b9c5590ac62ca27b7c6190c2a29f27b5c2950c320ad27b4c27f06193d9e5248a1508fe288a7b0ca7908fe29b27acc4ad16093d5e4168152888312b42204e7f9eb239fc7ab4f59969e2d8c23e8b249eaf2d1423c8b7c9eab13cc28c47e78c061f9a7a9c08100fe066a7a8cff5040e39b2117c267045d3d2e30b861915053d2608b9175037d3d1e17290f09e8b15a43214f41897a048c246845e9bdb048c0ce45df8852177c6f6444b8be2112c31e4dc59b8a197279fc4c51d5d3cf62a485451e7710648854f399b8a378a6f6cded08b93cde0af84a69c2f186470b4f3580a6028a799c95d0b4e237a798c4b5090e1362797c54f1d0b3a142e54f2d8c52123c89e4f2b8c5613ec3004f2980a603a40514f27898a2df2791cb91095e25626fbc4bb013a37da78fc8ef095e28e2614c29518512e663018b989e3b12ec091845c90a7180c4294f1b98460fe2764cec91715310625d8c409e33) (ReplayFast.packedGroup 6 0x79c4ba5183a30611dc32984e1145d461e0f581e51399460e23b860d229e35ca8bec67f0ed945ee18e82e69ad70ffc2408d6b0e321d32129c65507861e044168252a2e31834307916f96ba45b60f58a22a2cb0eac1d88d68a2c7037c0035161822224da773c5a31dcd3d4e02887aa911f183430787aa910f043432986550c16183c7a9888f110d455e23b86530c1a157c2708b76a29f194c27048b1809222c28a6c0c10999452e3078943145e04445a74d7d88ca118c6be51478c560b72178c297043a0bc28a1c4f70b3914a63118528a27f09dc3dd85cca267183c17b9132a257404c01a506789760d8c22b4cfd8c3215648918cfd22893f7620d841306a11e663cc820704223f7271cc213040a38e27a4c0ef03463d224b4c99103d625a2778cef10662024a732ce6508fe3c5a7b8c4f720cd3ae68958f711d7144f62dd8350a27319543298196a257061475c4eb3830a05ec7595129a07a148c7ef512784e608d2892c623224707cc6dd4f0ba2724302781c4bb08bd3bd630384b10edd3b16243863c9d4b3bd47524e9d9d8a3a7277ec01f00e53bd6785817d1df93b1677a817d1e053ae6762817b1d713dc60c08f70a23b07940f38a4ea237446c4f281e51309446e0f581e712cd342e68580cea22703d4097510d896a4532883c2f5033106f60de86cca20b22041c5510388ca1202880c03900d943ee30c861714d5041625a848902ba136c0aa845905be06d408250ed896a43a624484e0a1cf05f4021808aa1c31c5c34b501585ee405286ec0e3037d435e48081f312a9435627785690a2d09be0e9826f03f5434e2088335043d19ae1cb841e8573017402f82b8899f46a43358431099d09de13b8200918704442588dc28bcb17944614c518c123142866c4c11c3d2ed6215847b176a110a865c647159d42fe25d83f88d2b1a5429350b589ee1512859cdb10b7a166a858c2fd063d1ede39387b6a15b16ac61550ab895e1dba3fec76b0ff933de1798cf6a13b11ec84e8c58a14f127c7bc4d018c3e340489b509b8356118c2675007881635aa7f8c40506520dd245cc0f1034205b20edc231045a076c2cd48b1864a0e44455c43d069914e60e68539043522a6278859c9117185c45c4883802e21a2436c1110fb921661af8882906f378c3da9118903f0a5c382405980b222c400b886d0af239f402c88b1002e21b42bc901110b20164458888b103e0314061806900ce01943138307106e3fc42368f4e90b3016445880171e8e21b202cd09b1156401c02c8859115209ec852c6151dfd22a645485cea14311b40014dbb85360ad2454d09b200e405a02cd09b200e405c02c47fd8ffa3c0202ccc2b00b11ff610c824e80b3005c43680590aea22a40f387fc80b3426c4558615200e01646dd509f851a174a43fc28d0b99016600b886d00b2427c45440599116005c436909b115618bc850887f06b60162850c01710da01a403183d090ff1cec00b886d068202b43258ea306b621fa84fc06900c6353a84dc06900c6005c84d886d0abe353c454509d8f221cec751509b80d2019c00b886d0ade405c2a350918c5615242fe82dc8ad70d7c2b5405980b222c2847c1b7061140360ec82349f6f150481c4f9f814240322c6c5a30b193c062d18f9e9da712ec7db4dd59da63c026a3c5971ba922662d18d468c7306dc31c40d781ae2262044c0d5011137fe3048dfe99f318a41718cf892c3180c907466f80ba19ba3cac3fd12c11dfe03c87948017017400543398346133a003c3a7007e01b2001c007073614d43bf801100060ce2638c60518e142360889208a117122436b4dcb9b962d82662ccc50c6d42062ce86cf0a9941d603f808507ed3d862e185d086b313cc1ac85149d9f17f42f782d695c7184c571453f8a7e1802721c4c109b5300e0db83048a9318ac2a44afd9ec22a62515c43522b1283627a8516937b32644028544932b374c11a48058b76170c11a46cb8932056a012c2f71801005600a8025097e0bdc30687430d9619623a1c25504ae146414384f509e208d2343ca23041628e2142c25504ae0a1c11a4015850a005423b8ff684db16fc13685ce850b12fc01290331cfe005660f82851806009400a90f71c861a1a2d4c1e514a911068ba811686270a5c1764015897e00948198014859f12248544015850a00948798285097e300c0128501068243dc1ec83130afa00540f28a2b1482283410587430e1a0b3a00acafd137a25ec4ea89951396201440384410c360a5c2568ecf085a05a42d485e109da13ac0f48014862741d418985cea0eb16ac8b481ee862743dc1f18f51062541ae11c830ca0d30d8c78950678b761672822c239177940ce1b183f88cf7191c60042858cf60a12220c9bd0882272a6f7cdef0459408e6ac85d08d8b0214362501b834a11ba141c6650506024a33dc67b0ba6153c33d90198b9e405e2d590ea84cf099c1184a0b94160662793c0cd1e4d19ee80b827b0cf63162136c26704da167280bcc03140a07944ce4fd984ce08b23f5c5670fd53d562ac8b409ea303248c847299ab21ca2633c5c918cd3c9e05d8292919701144654c0385ea009430684bf0cb217d428c86cb818e06640ce80811e4e03ec601805701261b1619880348cef2ac423f8abc8ce705bc13c91d6899f03bc09741c1851a095a012c025097e0702142c9cf03ca)) (q (ReplayFast.packedGroup 6 0x22fe305915716f91b4e09b85e30bd617a40a8814d05ae0de60d7810a86ef067c28e838d01da365c43c8c79055e04b435a87210d6615046c083ff06f20ddc23283251b420f1c6b846b38bc617ac2f4914705b206bc0a5810a87330a34143828f03ee172c0118029005e178c2f581fd073221e409c82dd05b231e45fe81511b4e3684231918287330e64143802f03fa0a340fb85e30bd622fc46086b30272054416c46b3851a0a1c01781fd07320a3c0fb88bf1182172c01180290bc617ac8a786b305ba2ff4463852318a633b43699182918f31a46bd8d7d2305230630582e71a6e148c66d48bf8b9600c445643998b9600c41cc88ad8832087a1ccc28f03ee22b48a78398915b006c039860d078e05440a3814d10ca34d46a28c5d1a6e14342368b7e87330a1c01781fd03ee1acc1cc820919c51ace09f8139028a040464b8c8d196a336c61a817b21ad0e661cc860b0d661b4c1048c528da711941048cec8d67157c5c343998c1a2e7a0fbc1f717cd0ce623d8b3083ef0a3400d88b502722eec157860d01da00c4305860f17860ce41c6839906d615ec2e481a3025a2f6c28e8bf70d660e3c3698bdf0a6e2f1c13281c703ed0ce65e1828d116a0abc076833901f203ec5dd8bbf034e04b435a8737115922d630582e717a522b6071842686732f0c071828d051e0ce443285c917ee100c456872f084122b65fb8bb70062179c11b91c9239e02245d882490b3a2f2c13181c90446162487f8be286732edc5e180e30ca613745f7878b0e621ccc8d486c9034a03b400d81bf02f60ce46468bd3020201cc62e815708d20f0469b43398c160b9c157813904362eec8b8815102220ce463988a188f62922447c03d01be2dc40364865804600a42f585e921fa06d40d8810a875b0a3c1c68399075a21946cb8d691aee0e842518be690eb339412a4865875a0e641c686530caa172c6b4886b04aa21941fa43ad873221d41d68d9690eb0e6443a8be690f3182c1738d4890eb0e641c6828f00e601446b483991b2e0ea46c881511a7d0e661cc83a507460e9c6d08bf310c705446a44399871a218c416839910d635c41d98bda90d701544474399a3360e641d98bde90c7172c1c686530c1a1954307828710c60fd412a859706620dac00e823490cb165c2f385e3065e223c6af801d1379218e6b883b3075e2f6c6b681511a692136313883b8b7642d2370c6e1001620ce0088374905320a47f682071cc520a610482151c55200e3dd826f1ee11fde20090a08e7b10b439e84a0820f041c0b847998f32084c10a82091c511f66323860b0fb2196425b84ca8fb3110c32b91768f7f18747c1478585c60b4a31ec0eb094701440394443892a132a05ec01d00660daa016c4950c7900160028563088602f460f802d10e9110e2ac8004817b00142af80bc87b712e44a640bd817a34746798802817b218c426882907b601fc04181e5100602f412887d904f6059455043db800a0f6c450802d0ac621aa1edc55f00090bfe215847b0885080e24284e083270d7c456881a82d712ec1b19074817b01fc041816a805b021403f835d07e5001645a8005018200b405e821e803301fc01480190102066409440bd800a0304042807f0d761cac1f94005842a0012048c42f094500860698778800b00842a78e7d012200145e480bd017e231c01581fd032608247f14193818202fc28f85230b8e3fba048c0bd000a02fc463855b10f200ac0fe8d4f00fe02040a581930fc602442918d131d3a05ec0c0c1811d8102f660f8004804300142a78203004202cc00c8dc700e500863df80c1017e02f401080b305fe342c6ba862705ce3952101c0051792030479740919d7a3a92002c0050122080c06080bf017a00840598d0b06120f6c0a582091fbd17ce2f9878487b702fc05e807f01020c240c98ce70fc5080e05980190a9e01cc89784970fee468c2e54091800a153c41986290166006403984971f09001600283db017e02f42a78091118e3a6c18280bf005607f41048e2c812300141ed8e310a9e148c2aa80bf017a00ac45f8e9b060a07f4716400587b638c47298523000a024446080bf017a0c2468b4091810a020c2cf40059076187c05f802b0406018406080bd010a01fc03a8083010216ac2e3857d0122101418487bf10ca378c7e38dbf1c1638fc3dc817d03420354130870d245a3da40024e53817e00ac10180bd061238b26fcc0850106168268bc0bf0182020c2be85c71a2e38fc2c48e729a2f021473443db817e02f41ed8d170c560c2268bc3db017e02f42a783091ca622d23c3c17d037d15c6229836a87b738c441991a51a2e147404280811cd2382c2b88df907b639ba2b8c08500fe189c01680190a9e1e1c2b88ec506d60fca3c3c0c1017a134a1edc329080a127c1ed8786a34b189c2a78e52906720cc0f588be9c63469471888b5990222d2718c54f0c4e18fc17180bf005607ec71851a5817e00ac0fe8e31841238c28d1c0c1017e1aec2e3519f86ba15d428d42a9806600c4154519d89760d8c7204f179e2e22625e4c083010a2f221b4c3690a312e3e27a884e92af255c2578b8e9f8f3f1c18741cf99ca073c2ce519b97e6466c6cb4339a30631cc19c8cc6a3370e6c6c05197873635ea8cacc6f18d2319406f833ea327194c1fc40dd81be0374692519187fe10828c6ca432317) (q (ReplayFast.packedGroup 6 0x3644639807b0f120ffc07181a32301067e0a5814f079d00862e480070ca62fdc41683cb129a1acc6d140078046182c14680210492067c17382af000e0b041618215072617241038322875b09841328d148647036c02d8cd118a60c8c6748cf500f6068c29a8fba8727085406d819f051a182c173800705860b04157802100460eb492286832342081c191c60f18a6086c37c8c2f190a062c2134215833e0a3430582e7000e0b041038caa800f32e40cf8215029231840cf8215029e30e406d8393039201ec2f585e3051a182c0cf82e7042a052416e8067055e008403f803d00b6008c30680ef04361ab429a86670d120c8c036838d075a15ec0fc8537006a01546ab8007073635921c9c5eb0bc60a34305819f05ce08540a482dd029e0abc0108249007a183462b8c31195e086c06d85350d1201b41c683ad0af614dc684839b1a05085665c802100d6182c146819f05ce135c10a81550c1e008c213818b02f20abc6308393192108560a082c70429135e146860b033e0b9c0358653021a055416381fb040e33b210ac207185d074e8cb8d90833f32d406d8021049233ec0e4805b042a081c6a48cdb0b92019c69f8d4d0806067c3419245000e0e341cd81d31a69067e131807b046e1b543878223033e06942c480971a8a104c69d41d390d634da010c03d051a074c01080df00da1a0c8d084d7181e182c1738539055e2fec3318149180a086c5ff46638ca607ec60e45e989c21b4a29cc60b05ce0abc329814f028230745ff84e10a72301226bc02101be074c26b45398da6068c09940218042074e32a82550046194c306860b071a0eb42bd85e91832081c67480670a6e074c1378d77055e0e546b483f50d8a015c6218d3f058e31bc29c8cc28bd3182c306838d075a15ec32a8255051a08dc1d8839b0bd2182c306857b040e198c29b826f1af634dc15782c7029e31a461e85391979198e3058cdb19da0b9c0a78149055e30bc629853d195517a66098537040e302226bc2370ef1008660c82370041109e029812887bb1e842c4872f1b1e0f7209bc057025104c61fe823a8203309c0448bfe812f19541478c471b1a01fc12a4023812e2284307860d09ae006c018836b0ca604dc305828d0046053c270838d05ce0abc07c809701da040492286d30d061a2c8d087370262109c63744d7812e0a34305802305ce0abc09b80fb01f2228408084d7192a319437c85350d12459492244d7851a182c01182e7055e04dc0a780f9012e03b4329810107564914341868b23421cdc27086d30262135c10a8c7889af17246378c7d0806135a080c28d0c16008c17382af026e053c07d80f9012e32844608c730f3e4912011c0970046037c69f4023812e183408080230052311c1fd80310036183c69f88c706d634d42f483a704750406065813701f2317407d8c8d012e01ac0178287020206dc6a28cb501b6056c3fb8d350bd2198c34181c72342336c37c82af0db91fde06d803100361834307836b077234dc3fb8d3e8cc7025c09b80f901f6323465a80db18ba01e401e805b01da00c42f486830d124684331815908d20c9c0be8d371a76303c10f911504923dc22f4c0071a7d05660d38dac8203178c2f582d7020104de04b803d10ca17ac2f4813702160a34305809700d6054c17382af0362067c0ac80ed0ca6183c45084dd09320e34447806d19be31ba447c097071a223a432c159012e00bc143886502720524080486581da183404b8287004600a462388a107f60de4018801b005e183c01e8865118e0dac4de83ad05d126f61fd860d0c1617242bd89bd16e21a0c9228207000e0e6c67085371ac92dc6305860d0af6153c32991a116e210441f84b718bce178c76e82af025a06ac6628b7107363be25b8c60d0c162a865a481eb143926f628e91950a6e081c62948c7812e00f41fd838d05d1219604b803d01da056414380230052311c4508031003600bc1478c6f118e1a0c8d089bd154235dc2348d9310ca104c2b78d8903fa01f41948cd719d12a8620c83bf0b9526f61fd805b0c1a182c307836b1ad208546cb85c90af6366c28e833f1aee104420b85371b12364c67481ab04ca334a463c0970062006c306860b0c1e4914103838d075a33a41b5857b0a6e35a41ca8d769143037c06d8cc282b30de404b806b051a1e0409c88a102b1230604b803100361834307838d06d635b41d38d909143081c6ad82c119d91e063058bd086f311dc195c65303f7138435941f781be0caa080c1fb040e336a04bc01b004600a40178653051e0a1c14681f700e6025c2e487810ade0f2c0fe8379188e0fec4508399027e04044a691391a8630d4369914a914303b4329860b05ce0514157894d0d6636446bd8c731b4633b4663852504ca038c0d1882f0cdd1ace35986d38da6182c45091708da71834305917108f607ac5d146b38c1a35cc51743798bc617ac30585e9026e0e64173814b06f20b721ccc60d1a9a350c62e8d3719b611942928a3306ef07ac5bf4097851e006c0fb8073051a008c014860b050e172c1cc85c1019e04dc1bb80970d660b9c1048cda812f006c03985cb026e0ddc01786530bc617ac32a85410dba1b4c8a788c105ae052c4328097118e26f46398c451b3e11b48a549bd917e11942308c74918300bc36e802300522ff41608d43117e317469b846d1a89) (ReplayFast.packedGroup 6 0x18741868dab0cbd28d61a98456945304347d14a1b8d720fc23dec60319591d2627285288e8f47d40bd8d528923377c2488a550e8e1d246e08a288e931d1c23b8c8a8e8f124452a87470b96153c3de878f218e13048a447478922295426085ab096e138423b81ee8e730f640524491898228d471d8487092228a450d87470ada172c2d58749147e1ce46c391171eea293251fc61d191d1d2671d8487145212b451f4747946a38ec2438a290856124450d847709822944310837322821d1c3a487650e761c9c5fd8e450b9629342a784e50692361c325851097f729442488a1b0b5630145fd8a4c980b13942a9852697ff156c0f9900097f715cc722841b1d091ef63de8a3486330bcc18c4bf18b46169c4d14bef834a33125edc6050c0e2c9a5e8d12704a12efe2788d7900292ee625d845696e301ec8f2457180ae15c2154c2a9015127a616b82d904ea00324dec301208524b60b291f4918f44d415a48c18c3222fe30189e8916b0a6c92748a1808a0d34870808a8fe7138c2ea87f30b3914d68908534911f00cc79e468f836e1a3a001c3ff000521e60d181be90eb168c7f942778a6609da432c35d0a351b5620986d4907b02a48854805805e00cc631836a8fef15cc6e947c385be0c6a3d8d0dd22ea2a023d7d12322fa14a22c7c58f1a1e0baa3d3c0fb02e10c5e0548386845b00cc116823304e60c5a16ed11505ba3dc23cfc4bb159d1e2651d878383ce25ca321c4970c52190a3c0c5bf17e11de62dd8e488ec3094412b86571a8e0fd2370c3f907ea1b5619885b28d5b12c449646a78cae0c6a337c5f10bfe0b5a335c2f506350c6614683188cc712c40888d95089117ae1ad8f02822f1a9c08b45e983ca288a15bc2b708c644da2a2c21d218114fe6e380148a73447c149453585ea0c7226bc0e30f610f7e1f1835083af0e3435c400d83ae07f2005c3ff03460e5c232800b001a1b82005c3970346119400543ad87fe0e3c41e4101865e04021ccc0bb22150e4e0d4849f07bd0dee29d853e8017002c1ba433587821ae2195c68b0e6e1e2a191c38f17e90b7627b85970a8906ce0d9813c843f08ec922421b8e5a1e2a104c2630ec107ee1de84a2838b31ac18941018776114204ac2f7012a067204bc0971c9a39e204bc38f072a3a3a00cceb90f85001e25f83f08003001c00080191785008e2bd85ca8033000400c81510656331a00cccb50003001c011860b0c1e0a3c1468001055e0b9c45a8019009e04fc039812918ba0e340bc81a31a7e038c86e8bb90d990066146860b00020abc1738c35046e00646078007116a194c04b8c5d028e07ec3c04097830a01040d187a680330a343058001055e0b9c00388b500c6194c147882d009a25343598781028e08246984001800e0a340008101038a22d400c815305822f5a00cc5e30bd604041468007038a22d400c814f05ae2eec5f38023043600041468007038a22d432a887503f200640338255100a172c2b7821f036e025c7ee8c988437068c071860f084e062c0bc837b177d071600c814d000200640a881010caa0b7413786dd18ba30d412a8cfb038a0174077821b008e20b403d86ad07820f1c3338d37064a34d216ec0010032054408080670ca6178c2f5828f05ae0824026825380a20fe210fc6530c16183c10ac4dd093108260a8865300e625341e083c70796172c1048d490c1a317469b8d351a8a11b43d7420997fa06dc8a641018032001c0a381328033194c27080190c160a3400082e705820cac6ad402188323edc2a08033043d000600385e30bd6182c146823700022f1c0108ced19b60b9c0a5814505ba30bc62991830a7a11942318c0919c633bc41686390786172a010c15119b50006003800100420404099c14917a50406003832b17d500860008147229e051400cc6b31a85000611b80210412000400c815118ba14f40a68151186900660a88c0e8003082400c802100460a3411b8253000208540808c1318d214f461e410181c6067c398872f2352473c08081a308ca04ca000c60f0296013c0948179181e317469b8d3f034600043d342538bc617ac3c0825302960b62104c0190042001c2f185eb051a08dc45a8bbb17be2ec416c81a301aa14f45db814f17d6119409986b50e6e2f9c0cfc3ff0cd50066010805f000e194c2f185eb0caa182c307828f051a08dc034819f05ce0b741918bbb1762068c03b80d50a7a2edc00c814f09c22f9c10485c917ee0994201828a84132fac2e58bf317fa08245f743238042067c0a58151046e0cac12942c384ca0882129cc1d18e614f462242159832310c29e8c6e8413118c45f419f800e194c2f185eb051e0a3411b82d9116a303c62e853d186a013c03983bd07f10086010819f0bd6179c12481dd000e008c10a820917e50856034807f0ca6013441683bd006a0cd41f8419f80420924003828d033e08245f98d1118f2365c6c0814b00f609840d180e307fe0b0c624419f8bc617ac16c820910f1008601085c90492001c2f185eb051a0b6445a882d0f060f2c10a83988043008412485c9075a001c1298163042a067a129c65317762f2c5f3832300f6038c201814f194e17a45f54215809a094a0cfc3ad0ca618342f385e30c1615342bd894d033e0c8c1e586b304290c8e5dd8bcb17ce2edc0d1807b01c6100c161c0ef0cdd085602f8d0d1af6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30c600b8caa8fb7005c3ed4c27802e309a60dc0171861201600b880489a3005c2684535802e14d23c0c0170f010af600b82bc97fb005c62646c5802e1b125eec0172049276600b903e9117005c6314883802e32fa43dc017188d214e00b8bfc8bc3005c89040cf802e033a01ac0170069142e00b90c28a0f1ae42a64505896224ba281c61708560a6c28385050a06142c2f045078c2e10ac42986310f221cec45a85071d4521de186821904f634e2437c2f51f4121a624a84e0906b39fc409c4771c751f2617b80a11f3e066c1ec8f368ef7028c00f90fe8d5b13dc8404645895a1ab2082c2f5018f12fc86540c38c0202c600b80b080d34584596406586aa2ee202cc1f91fa1005e034801705ca005c032805880cf0c941a6406385ea0c8200bc0c31bf6016403180c30c8a327c00b8069018e204c46187c905ea12e4600886880c7030c44180c30c2e016425a80690c1e031c03380630ef6041416f810d002e204c41a82951e0e153c4374871840a2f1a437c6db0f31019624a80648ef71224032c06500c6056a3bac4c121790c1e1ff8374818b41ac860406980d2030e62b805880d30c1c03482e3002e37ec40981eb10de1dec2b3830700d20b8c6fd80170eea21c430a88130ef6153c06280c300ce018c77f8211040a0c14716477b802e07ac437877500ce018c6538da910e21564852406980d2005c3bd8877102621ec0f5886f1836125402c487b9026005c2b9886983d621ba42fcd651ec920fe14a8cee80d30c1c034806305ce125c74645e588f61794258885e8ef7276418345058a0a1dea183c05900c60194183849302b50c1e5ee810d060e37ec00b806500c6204c0ad847710d2222c41f486789620bfa322c64508fe11f443d464590d211ec43343079ffa031406186451b6a0c1c6e0856d002e019c64188709b8336d47174dbf8c4e19026dac5790c8b191406280c3060e01a40338017208e18fc313912910e11916322805890bf11ec7514857842238da407cd651ec5080e25a82028eeb215c40780590926215c03187750aea217a6d5cdab175215845a54dab8ab615545a44da78a9e427a0f8c363097607c21dbc4e50ac20eda6d1c573091e306a6cdc297249e138c28b4d95897e0fe26c9c04f00e5363e8c3918c9b1b25242628942873320b435c839907e5345e68b8a389b1319541904d7d8806103c20490ae9aeb36a41b5439980a20ef4039832f077a0e62046c08d084535ce03b807d1d7d2e560b282ba811b2e540464d659aca11b423190849acb421c2329096821717ec0854d57889e43e2391c1370a310ede3918727076e081c2954d4f8396098411144ff89fe08ac2ce43af9e2a0ebc3de4d4d88c630e2083c1af020d34ee5368a9506e62a0a68bc4c5145d212630788489a2b43148648de29a2711fc4d54d1180c6013c89549478836173a493d1091871245625b85d307ea03a43ef47e388c2118c7af46a38362104c8ac80310d451f7e1fa80b507e11c1e17b87070fc6257a383c2f711ee0bcc49389470fbe25042158915052e182460f89630c42344413d82470e0e138c274851712ca172445447078e0a1c1c1864d1185ee467c49b8c1f12c6156c4a383730c421f7c4a0842b11ee245414b86090b9e16ac674869509c613a412589649813195c4a647df85ee1f7c604895e9a1b20f42a64c0985ee1f8e0f588f68fbf0bdc1b187df0fc6195c42785fb1811342e83385fb109d302622e8519024a3022683c48d0bd5231e463830e99f708641774cf5a3ea341c8924cf38c0a3b9a370c6570dc1092e125851907d61682677c6191e0d33b649784af1671176630185d899d31d842e74a198ab2158c50c4ce78c2a15643194ce3a05e08147f44ce18cae13824b0c6570f66390c8a442ad85360ab437186ed0dca1bbc3cd870912c126fe4df83048fa31f441874cdf83fa3394134825099a708648a14cd18062007c0944a578c263c1a1b7c16506de48224ecc62f05cd1dd603483d510ad09d633782750ee923e64ec88f90222295a662cd951a5d042e08584d08bfb17f44f4491f95ea12c448f4cbd8b02088a561cac306252a1e5438c58962736d45894cb9957e21b448745998b321802104c40f041132be0bd830e8207040c0d94473885e13142394cad83d6284a655c11d024a00d23c3c1a10f0d002e071800a833f038c0cf473d895a1cf2653c2111c71328606a90e6831312c40c4445b891a116a18bc5e7062d190e171864286470ffc191484d8ada213264ac4bb1f6532463239014991b034c8804195851a0652642c493229d31f62309006917305ec45c4c7985be42c263ac64715a130ee3038c3a8bc3181c2f045578c2e155a3cac3fb0f293186091900e83830bcc0e04c57896e2532629c2a51e550cde197833708b930f635c83f48fb7166c2d084190fb51e1e06a87869873069c8894c31835e32fa0c6c1b101f606340b847758be21dd204bcc31012e0e7c1cb83911ced30c66f58c3107560e8c7404c31a1320ec473a4c2f9d8e416a18bc5ef0bfa17d418b4c27824e047c2684a4784ea0802248c491148d122e24585f1180d15de2bb8c1d86ba14542f79010981f1584312837309ca07cc2954c09823a3132602c5731d352fee50681fc94ab159c2e54a518aea174a526c56d05ca22723e1c2f50f85116e092836108b507760fc81dc947f) (ReplayFast.packedGroup 6 0x153c00989af213e0b7c2e987c3052201bc18d86570b96137420d80170dc101be315801305be153c03785d305220a243e1862f000a0b3450780cf02760c6c76782d705a6194432a81d50606334468886ca860704ec3178c9a859b004c0378a0f05be00142a785d30bc20c0c09d82d30a8218ac16b82a5054e0c6c32a86511d9e1f0c1668cd1026e34441e842cd8a9e004c50782df000a174c2f0813b0636195c84f87c3194a3c6c0a9406f80260b7c16680b705fa04ec18d830305a619bc76786510cae15041a9812506c201cc0374361891a2b2a1a9c15302ae117424684a285ab2aa4002854f0bc2174a166c0050026153c2e585d30b821782037c54f0b9617042e9829100de0bf484f800509760b341fc91730e3a2022166c4bb0c1e18ac02b844f06aa3bc44ec86db06f60b52037c0050a9e17847b080ce802f1dec48a401386c2004c1c0848d000a153c724801703f2008416682c1079a0d4c6188156802f004c1c083611c92170c2e0848d000a153c1bf806f07aa15242f984d100e204e408e8017019d0dfe00983810c56153c16e8ed286c3004c1c0848d000a153c18185c106c204ec1bf8e15079a42441a98ef103f214ec49b436180260e0418185c10b861234002854f019e01c41ad83d680df1234037836107a50dfe1bf8021228e17fc22d89d8964f0d6c1e64b23800a153c43d85d29597183c002854f079a38541a982bc926f183c28582bc87030e040fc89370982004c18185ab0b8216ec01084d51646153c604849309c20f341f785d3050a3d421c0c937159606dc2a7801307021352565c54f00260e0449b84c1000a172c2d584d5036a451c15385f306fe27640378acb164713e40f74acb89260f6c7e5813702a928761868b0e941f17041814937802624dc50749af8b76172a49bc17709f33a242af8de680270c0c2d58a1d135e004c2ff8303126e13e45dc8ab7865e3cea009ca1d09960c0c2e085ab143a24dc315801309f226be23b89af03dd13e649b80050a9e13e42a481f9155712ec539845908ae0d546184a73897610cc539850a89f3001425d84f88027183c79d883d08660cbc327801308ad29ce618836508bd13e627d84f8907312f42fd8c2708b1004e30786b9221620f400f83370026024c8b389af107113e62fd84f91862116250ed0ed126f24dc507c3030b563e524d7c5631c0d26a66e081ee926f158c2af823c921712b45654017835e005a2a3ce9509210e062e083810a8d20d6262914886df12bc1b747f3895e2e523f7c4b118b51d7e25884ad12951b7e0fc85488cd70bf406746458962254a283cde30a0b3bcc18644c9941e12b4509406982fe01a449b8ab7167a12bc0b282bb166d01a60bf8b45021605fc5968ab7143a2cf40348813198901a60bf8b4900d212e417a810d032e313467b87fb032901a60bf806916891036323913280d3204c0bf8a1d081a0c0455b806909123574670910c80d32cb40348cc5167910360bf8b490602103408584c8881b168c2d38b4d135e10343238d3103e913260bf8ab714e61fcc59e440d9c76053c64b8c4c8673390c340417f82fe36a419c84c9081a2ac459f8cad0c0605946b285a30b4e085c67789aa881b33340bf8da90672204c20644c9999a24c40f588e6881b31643c88ca3081a13248fa816513521912264cab3156212d462c87910c1e242c638898905e6224c3f78ab4881b2dcc2608c41125d0ce641a8da902fe333419c84c90819140e2828b24899331643c88ca3218247d40b2829b0f1e1bbc30c82b516e63e542078cff035619ac30c86030a0e2c8c5cc8c710a06168c6a784c90ebe1b7a335c6e5164e21b450b440d999a05fc6d4833918b21e443728aab10da27b219ccc590f2224c47ca85ab185623442838c7084b70bcc449417f999a05fc12d83390cd62ac4497829b0c3210348fa86fd0e061bcc3dc82b7165d19ae62c8ab10f22328c8fa892f081b059459c4339902636bc2608c4084b7096c85c881304b736bc2608c4114d905fe41a817e847b0ce459341bb89823a820bfcccd0cd618646e986350f221e3c3cd8ca30e761bbc3868daf1f2a103c558829b23ea430467f82b9056a01e40d380f5039609840dd823d1aa6096c186817b02fe103417f8b24847b186431a87910c06247c5748b9918e2140c65e9213187106ee62c879b0e1a36bc7ca840f0f222c9c4988aef1dea354c1868581047a06ec5b8466b9b5e13046ef8a6c80c7018c3358c93036e377a4d4cc590f22328c50981ed177a382c4d44ccd9bf612e46d48ccd1bd5382e10c81949b5336a45374e07967213145974dfb967e1dfe0f58a1484b70a6c8628b731a2a2a1c67f87910f36103c651870d21820bb4186825b0efd37ae6e08b728333028425f81989ba736bc6e0c4c11bbd1dfe070877e9acb05942578d6497b709bc78647f38536187c5a48b2d17b610b425690d90ede456c27387b323b22d3486082190fe536d60888f069b5307ac4ed4d65a2b647648fa47c9897e1f22322ce071675141e3228929096212bc59143518a0e0d420ecc1d90465343614885ce99df0bcc4244cbf8ab22d1a557c21d151d242e48584af155d32ae0f281e7142d329e6f287dc8bbf0d042ef8c50993f07b44f64c4d989a2872641c2f72439318e2fd85ff1a1931360f689ae988f06bc0cb410b897a43a200bc0170215)) (q (ReplayFast.packedGroup 6 0x385c62885830eea3a8248bc6190c661e44372860317721f742d188e50ede12bc501481b811e341c30c86330f221b940868bb913d6206a2efc91715d1009e013896b011e42ec2ef8ac9123e246630c86310f1e1d143cb87270f221cec48c8a0113fa27fc552911692331864318878f0e8a1e5c39387910dca307c158886d15d22bc448bcb2315f10ac648b891b12320ac44914ac98bbe023c30c90bb0c621e5c3938ac9140227f41b18f1316462822564c08f0c3242ec318899d95961e422efc08f0c3242ec3188791133a281404790bb0976177c5874027a33e009a1bdc86d1235009e4b58619011e009c1bd86310f22267648f8b0f0c063842013c08f091a1bdc1e984290ade27ac0138b1092d726744cc896a954b0d041588f13141126661ed8b1292d72a944b5810d1331283e56489fc9333186404786030c661e443728a0f0fba2664503842b09ce27ac9274a0f8c321b943b887dd140e280423d8a0e954b023c552896b992e25aa552c619021a048c67889fe933b26745528b138c5e00524cecaa5011e18644ce837b0c621e3c57a8b010856371c58884e90eb62812552c99d011e18641bd86310f22180c57a8b01161e10ac27388b5154926764ce8f9d21752676554808f0c3218c43c887710eca2c3c58984e711320d042c9899c97e307ac4ee4943928612bc5b64999940226640f68b0297731f7450341938aea064a5a6c6330f221dc44f4c5a309ce27a45c249eb852a27aa40dc6330f22180c2738b85249e0d0440d4b3d811e2ca2597c1eb16c92cb66f480149653186477f82051ed5206e214881a964713a40f983730a552b2e37289cf0fb9047e093811f17f92aa68ce884f024e047c0b58bfc946b21cc362901c92d725ac50cc99f03ca281a4b5c1eb03ce25aa4f5c29b13d5267650281ed1339283e2d18a0e856310ac30c82b0941f139c78b89e98682164a23ac0e31e910ac6274802706e614ac158847493b310ac01349cf821a46724dec37320c1207e304881e93530bcc757406f80de36aa4c3c0e5240121961318cbc88e71874239476780561d9a001c0db0005016627d8058900b12e443443338666355a165c0791ae5040e16581028f9310cc64a44cf8ca2193c026804f03390ade30e82b681ef03dc26747af8c461eba1eec3fd07b91da61348bfa8ecf007440244d7834a135a3adc6091d311c1638289ce8e532a740f689868b27320c2c98f9e8bbf18dc3c886e50eca139c2ef88988e0b344c4da45d79cca175c3b4443b8c06139c5c2843b0e09175649084af160d144646784af131913e653d8ef512050dfe5788ef512350bfe301875b117e1d9c2ea86170c32144454242cd86821f22148c11105fd07c67288a7a811f023c0f8854f091a0f4a05bc48d08b2123451a8c30811f07c405b82cd10e637a405080130a9e427c1808179046e0e3431782e71a6634c48208ed903ea036404786970e6e10841ff903d077213e44de40b7859a0a4405b80bb16450a462a781f110ca26a406582cd0a9e427c39482911d1607542e5841506fd26a6797872983e2371c0f88c5713b213e42a78f950b56392c27c86130c6a1e6c38689a9061a2c4c39449d99b4e0b324dec0131379060674e8eb303023db24d4c30d123d14d630c8e928a0736dc5c642cd859a0d861b081f0859b0b340f883db0a060752166c54f0a060b3429a491594fa3bd448245358a0607c42a7886503a9140e28185351f3a07c229ac91503e20f6c2814309817202dc05d83090a6924560f88dc71c9216ac27c8f948a93152453c488b911626142d18986911716942d38a9c8e5313e478a46e197e23ab458c46cb9e0a3cca322cfa5136e16945b2450383e2371c0f885030c8a157c46d84b1136e080c4e6464583e2157c32281e511e212c45128485148519162a783d31c7619145ae450383e2140c2a381e50d9618642af88db0dc211dc6148e35021a341c4db46e19c762732281c5030d9618640f8854f173211dc71d83d309f11b2e009855f1309140e78a84771c76157c0f28a4287a70d6c1e98ed283e31b2c0f885028d971b84365888b0e523dca445c6cb14311ca62ac85630e521b2c499881311851ca62b186cb1ea91b8631780150a051b2e60f85028be71b8c37791188a9312c4480453b88fa11fc5a8417f8c5e05fa281c0130c5e158c0bf445d829e0c6a22dc3630a35113e30b8615146511264da84ad13890f4667283d087ab0d8c28a43d3a22a0f321e8c1fd04d2093a1dac4f11af10e0630685cb0ba6307c1bf8415185a3a121bfc28d21ee40dc60540138026153c2e58e3b0b5611dc4d4430385be0bf409d82d280270c0c1b0801286f72c0423d8af486c3153c4324353915a172a181c361000a004c1a9835706ce18bc0f88499060600542a7888b185a04e41bd815500e603ac811437b8c5e39fc62c87910e76457c1a084990a9e04340a583b50a0611242ac8b2886c30014009835306ae0d9c4ec83030c1a00142a78517111617ec2fa85ef027227a21a9c0130a9e146a0f8c0050a9e0d641b181f10a2a13d46184303983e004a16acc590f361c343c88ca3208a0c32166c5cb1d522452148c0050a9e172c2e9878100021ca2009c01300de315c00981d58abe07520edc2f51bd90036337800c83ab15645cf406f8abe158c65f401783b6167a009c0130a9e005c17e82d4802f) (ReplayFast.packedGroup 6 0x5943c4c1eb0f11259e0f5896695730d244cc4749985616ac3a44aa58f221e6c3728ca30e1a060a54bc1110a1e111a547c4f70579247e10c8ddc84e3032413887808e9315543a441d989f60762219c60f123d0196219806481ef017407b41978972065a125c4f104950f7619383dc94ff11fc4f54a7da15a43aa3fec5ab0ff929a630786470a45296635c86ac9323261467e899094ab11fc77b4a218df6137a4a3cdfd168517f6578879b0e1a1e4465186e50bf924e6215881e8bfb287c49c81831571130e0669152823f17ec08f84c2846317ec2fa85fc824f12f4093819c83b712f40ed41dda0261c8a0ecc2a503b904d63158445046204d40ec80cd18c5134e4a384d2941f0f1427049eb822234b4643863093bf3814436408d81b202324d1c65704ad2686517847d142925f6468897d10da25b24cecce51c8d266623f820a8187191c061435189ee0d424c1c56f0ba1238e0ff88e3141926061b98bfe92ff059467a47818f0216724b5c6170c2a2dfa4a0c941096212bc4d941e383c60fc24a0c8d3095a235a492c35b217d247e25d889291cb23946e4491b9992172a2d0c9a10ea913f60668e00845b13f411685a08f8b1f145ad84af128124668498e6d073642121c2c3851abe31ec0668016922f14cc2ce491583563e422d0c3e50b41193e3278ef107f123964728eee871706840d1838b22f216120c0c1811ba12426018836a920f15844e948fd8b7644f45ed8f708d5b16ec35648ed89ea14620c0c207030123961d8839b1dd1238e13782771151167e2cf8e2a8a4712d4887451f8a3e148429190628a3f3f8c28f8fee919b1ae43a348c59ee222a42bd459f9fc60e6c7f340b18b3a167c04280b0863b1b7465d831c90af360c42b8fda913b015c1b545418a82332243acb83098a2e5a3a3cc2f0e8e3b5c72e48678c3a36722b4c56911391f1625884ad12a11d1e753838f1cad1ca606691d68daf181443a458d9c4a36e4711455789d216b476884610a4d15262a488ed095a23a22a4c4b1095e288227cc7650ee222647c6858c89a31d7c5ac84af127910ee4aa84af17190a6626882bc83070c4c6579208804f009c0c182990876241c2488813118643b453f443b8c5e0a6429d8299004e060c24887290142377c87986d520390a660138183152d07c623f88c283070a640f881830a92009c21d864b011e184c31987910f1e431c6ef84c10f963b442d58a55122910ee309808f004e152414c87bd0b4a10ec466897f12ce1fbc4c0443b804e152414c808f0c661e4439d86e503e2060c31782e7070215d42b3843b09f2277c47e908d14b113e62ba84b70c1a11ec751834121e620b41c18659049a173c13b8e46887729d453e8a6909d216b42ab4299830626640f8c299004e279453287470c96023c54286170c661e44372854903e213e421d843f930a0b5452f443b992e04347064299804e446c30988670e8e009c04788c5046e12ac3198b850f221e3c1a0804b0dca1dc45f884b1087e0d1c21d88e30f8a482414c8faf0dad23163098b4c90cf184c047818309122e141a088c508663a8487f80a48e8f023c01385490e8e1ef42d189e5120629ec0f88e348e8f023c01381830a921d1c4f28a8514f607c46e18c3b021a325c44547478b4622fc1ed86170c0643ec43a8a748a9343b40c1c183004e1d1c284854913c607944c145498a9218bc5964747804e2a4c0f589e283071d1c0c180270c5e29e44f18a830fde10c44804747830614260b583630976390408e812517fa213a0c1c027011e2a4c2d18f4b117d009e01381830922186404786330f1e1bbc59e81e51345060e013808f0922060c30c86330f1e1bbc5944183804e124443381830a120a5430c808f11ca2492284c2950c32023c4e78f068307009c248829510ce186404789091e0e060c2848111165d14264ae82ff83d612420c1c619011e18cc3c88ca309220a54783810d0c5e180c6838917123212248458f0308520d04927806903060bfc2848b8115be11f43a34183895e060c8fa8ad09233124414a8619011e18cc3c88ca31e0e18bc0348dfd0e8e2b6248bc1eb12b9242624881eb163123966da8afa85ff023c17f48c1905a095a433c0270c32023c31987910dca329c248481b87b602848798c971c7640741988570859b34bc105810d05991dd64168e2a8a5313a42d685288e232d742568b8a8daf2f642c68a8f04c63df22efcb8b095e254a29dc3db002910c68cf801486ff20b40b1825686f718644ce86328563389c511423d8a7608f2013c619004e023c319879b0e1a1e3c863850681e7048c64b402781e6009c4b5808f0c3218cc3c886e50c5e0b9c1bf843105620dec50042b18c3218cc1bf84310f1e1d143cb87270f22180c215847b0bbe246425888e5056224242b38d9a8bbf124c2ba907688631e5c393861915e2307c8cf85de86ff122468541e3a1a60f3a079c6d712d6023c30c86330f221d9437281e301e607ac50789fe83c7281c490886d15ed03ce1c686190c661e442d18b850eea03cc50089ff08f610fc5cc40f38c322e14319879100961dc45ec84e70b461e3c3778603052a078c46082b9249e0dfc21d80f308621c423bac73b1bb62394500886713fd1b5e013896b011e206c30c86330f221d4c25a8489122e043436b845f08520d045c28b03140e2bbc58385d508fa))) (q (q (ReplayFast.packedGroup 6 0x27520b7c2fd04ce2eac4b18ae5032a275410e816f0b9e0c545cd81731a4105be6ac816f082a1f7c25b8ba484cf2eac572821914a6099c8bf8bbd0dfa1bfc61586e70ed616ac9048f01021a2be48ce8ba884cf0b7c18c826717d1203e0f28a528fc7294c0f58ba88f7f3f545d447b5851a07944ea46cf92321b3c484471f8fc6203a241c461090507de01d81f689070e4463e871f0e9e120a367c3b1073e420a2e0c58f223a07ac4bd458fa23a274a25ec82d00e602ec8b5864e87cb189c7a24281881e097c0d28281231d0df68228efe86ab187c15a87b5226d0d4639d86e51dea12c454b4105942204140f289a6820b2ab41aa8b37020a07ac59883511666339c3c886e50ab224ac6eb908d021a4674590435586aa2bac0f58b310ae6427a082c35515d607ac59880150ae6427c0f58b3106aa2bac00a8c0514d60a541a88b33134e041459a84e90b5a1694556821d0b1d0d5655683510f7e0a5c1aa865d0f661ee4651870d05820bac186892b043209ec11c8d39134d0d560f58b3106a22ccc2d585ad166a13c445482190a2e362c2a78ddd166d0d465088c1f03d62cc219dc6050c12285a188c48f0d750b0638686ed0e06060a107ce551fbe083c8234181830223840f288f6857b14640b185ce854f038c21242838e6e20ca09ac9b703ca289202ccb9900b20764315813484a7184c78c41d982fe009a09ac1350bf6076441c8c2706220d0402c84771c36226417f41d99902094a09ac135189e016425e8c6d0abe076448a82a706760d442b78093203a459c1c1828305820022153c4bd18da04d4627850100b2157c0ec860f0c020af415383550f9228d41fc8191219e363a1a8c6511e3a0fac630433b86fa05446a541d98c1e00cc62981f903b216cc88a85c10a990766049901d230a076209ac059097a183c2fb85ff1bee31b42af850b03f2089c7698134844f0cec11341359bee12f4636850b0bee183c80e813503b1094e0f5882280b301642af409b8c56296202cc4f71bf216ec89e8f7107ca016404d86cf04a615bc1a842538c1e313c129409b89ee191c27f809a80b344f41f284f70b7637e4323883b00b2026e17b809b126d0d462f883509733004c2af4b8d9cb6398424f8e089703023c3de4b7f9abe172a5a6c8530b9d2d2e3bc856711f92cf635c915f07e12cbe2988cc8965b0ff43c64833871e4642205d1a10e3211b4205883308d1217e24b8f568fc71f8c42f49099cce0e5c73545e18036242228ac4b711251136314864086d30e1c82e4333889a0ccc1e7435f802643aa130cb9515c1072e0e5826116e1047e1af811f0a290c0e2fd83690a150a465a5847916d10a262588290802f172400b41cf91ae131446a4007a1a6457c00340178512073c00b83030bc12ca64e185a517011f6e274875c882310443ed491789ee1b3c48b4a0b897e282a591c6c507e92bee4b2811116d52be65b4811112c52bd661181e2907718ac7b886cf10752bce0f581e712d92bc6265869e8e7f07ac4bc43b786e6361c1db873e8f0707ac3c1400d8c52182c00682d295c72b8c32f4ad1895a2e6a514c2f51451005e1f180169597126c8a44a8f9eb22bd252cca592279094e3238a8e824f20b412980728137026c0934a738192032c2e34a619806136a2afc17f0abe141c01389698c8e23366cc800121c5157e2af817f119a141c3478613021638ec23b863103d625a2466c68f07b6141a04ec36b113a02722aec8cd000d13e60a78c9683ab3b0c511417f89f2157428081d518ae05fa0eac4f9011e1574280817f0ef2075248ac06517b9030e28580c28ff71fec48a8f428ff7069c0d48f5c89f3141c27c80a1097e441c1468cf70ff634e252dc5ed1b6528a6090809c8f0307ac15844f989f21a3e2808d8e89f3377c34781eb09f11a3e67b868f185513e62838e3b08ee184c31887910eca377c40684bf05ea1e04248806309f2226461985ab068206c42e78acb01491e0671d90df1bbe12fc136880d05ea0c240318c33036237bc3c04789a41228a4189475ba11214947fc40b78976123453980b68a0f157c28381eb0c2618cc3c88ca31472278c477892d13e51d260888d8c8a0f141c10187890e92009c2fe862f0a02405c011447386e611f423945078c261d2401387890bfa315c28345fd8c8e16ec7b885cf0002091c86745078e9218cc4b4879b0e1a1e3c86387910e7614040bf8507157217f4217875b061a09ec2e785ab1e7d1d6e57c8a6109ca1d6a283c6330f361c343c790c70f22328c372874915a2141c52d818311fd2b465798a6310da24724b4c79b0e1a1e3c86387910e7625a45688ab913b6141c4fe4ad18f361c343c790c713fe141c4ee49698f361c343c790c713c2141c50149678b56259a3a4c55f0e9116fe61585bf19ee423c6ef474994fa1d244b491450f22328c302850115a22bc4855816523ea222a578c1eb092225cc2a289e095a345143c88ad1095e31c43de85a313252b460f3898c92cf37043e547498e9216ec61589668e93259c56881eb228a1e5c39389e30e9229124b3cad1228a1e4430289670ede07ac78f4ad18f122b442dd8c2a95a31e2428084b70c5e0a34564c5d309c2124c2bd4789a28a1e4430289670ede14044b484af0f1125a6280824292cf14042d3824312ce45143c88ca30a022b244b44acb88261782564c50123ea) (ReplayFast.packedGroup 6 0x3d61e288288007050c7a68fa71fce0534715800308da3fac1ff80e319b23f8401f9163064a0cfc3418685234203d47bc818d06e20fc207ac00308d611c402d807901ea1be4333829d09da493c37882b48237249c191406780721ea2014cfa700ce053471580291fc23f9c2c58fe11fce458c345873701b646447f186b901ad03f614a85f30fb9019e7f480671cfe132c7f5862f1fd200a47f080d109061aec7f183870712190400f80cb0c5201cc3aa402981a2015c0148fe302363fa40ac8feb08c203f20acc11b00ce3fa473f80291fc63f9c1cb810506fe11342d0411b80ce3e9c0a18f4d029a38ac24c80291fc63f9c001846d08863faa080c5731c8a1f6420d85691d0903f6082839f0b1100a602b806719b633743d58029026e457c27790130c4e39fc70c403581fe03f41978cdb19ba148a014c06700ae0cbc3d58035005600a40028d630ace3fb201ac11b00ce015c3d5832f01a200d40808073097e0c640ac87671fd2034466d8cdd0a7203344a783e50e0a07947b341599c5608447e9410180ce015c3d5831902f20b747bc87cd029a050c3fd8e2b1e9a3e9c06d81590d26036c02d84bf00f2034466d8cdd0ece328410881011d9a3f4c7f783eb0a7235f412c81b885bb019c02b87ab010203ec5fe8723097e062c61e406780ce0d3416e815a88c7118c5e08fea8b63458c3458737165a16c216ec2dd01a2364a240c0d107460ec47f08e2b00ae01ca1a6c0671fd23f9c1a683b1079f04fc715434d85ba0d347f1911102461ae47f28feb16720894853434d80ce3fa47f3839705ba041423084cb1fd50b760338fe91fce0b741ad8fe109023f8c1e7837f069912061e18e2b22c61a2c39b8b2d1fca434c2988fef08061e321a6c06706b63f8416e838d1fd23f9c21c84811fc60f0c7159163069a1a22240c35b1fc20e340338fe91fce10e46b5434d8e9e120216ec067164e019c1ad834d09761bdc2f882dd07e10d368698ed280cf12347f384531fc2162c21c814d1c5600fc8b186850e26019c1a68fe3064e16c635c8fe48b170e9c0a68e2a8b1301cc71545859c1e157c764445188a21a12296c3ff07cf03641f345238a5a0e1a228c71300cd0f9e7d6808a87c33eb446540d18df603421bfc465050704fc7a6423b85061a2a06bc7a11fc903460688ecd01ce03a472340d19fd63f9c20083e101a21a4434b91df0e6e0f9c7e980eb06fd03467f580d11c5603ac06b8fd281a33f9c20083e101a208ec1f08c8c87cf0f847d58fe687c33f9c05d838d07c23fa41d183971fc22e247f143e19fce02ec1f383e11fda0e9422843e187ce0e3459783e701763fbc1f084518e563f821f0cfe7080603441d38e2b01ce3b347d38fcf07c10f9e2cf83e71fc511260a38f4c87cf039c7668fe71f4e0f8434b873707fe034421143e1839a0534788439382f205f43d38f78871722547bc437f991a38aa19eca0d1efd0b0e6258c490cb107562d58de2839315d400a408383aa07940418dd50892099c0e487108493028414691988337066c10c8df0839307ac0ea419983d627ca049c2f7228a1e443cd8ca30e1a0664186827b02be33ec69c40838892020c4858abc810707546ea8175151d01761f183f4801317d428b864700ba326418c88810faa19442fa82370a320d741ab837f220a16bc02f808304ae0f8400480431a8e222434d86af03520b0a041c647193216bc02f808307d6026412480930d321a6c33283fd01ca097472786af08a2214c33e83930d3d01762fa8651046e095428c824f07d6058c04980090b621a641f3833d112217240e48c3f199e16142c4826300ba2dc219ec38b0b150c6630682f70142325c0cc80fb21c6282c8c480cb0c9d099e13382918ae610c213ccdcd22b109ce05081c084cf099c1468d3884cf40244ca827310fd05be0b78ae482eb325c08692090dc61b948ec870910ee2ef20b7ca5302de09ec13381751faa2ea4528801482eb05d45d2416f82de2c74186870d0c1205bc58e830d0e121b946519209177a043410c82790c9a09044ea8c8304cd09e610c826719063f545d4919d15a22da2133c16f163a294c4b182c10f722e1c57184c51735064e05081930e121b9465192091bc20c4a0c9c30d04f636620bac19302de05d48aa8267004b12e4012881a84cf099c5b4896314a62b94846833d0dc5099e0ba816f096a064c13c848914c105d60c9826706320a445b48a5315ca258c19e86e3241204345c38cc90912422c5cd8429086a12bc0b2817506263e4c7cb870108c2354219ed1d9062605945cd42918632099c4b18a5315ca04442588439211a1bac3a08b8705220cf218cc7e30aea0e02133c53b04ce0f6c18c80011b310c660fa806f1ac1099e1ed857a8327173c572816f163a09ec18687090dca328c0c9870712c612e43c48a5283272b940b78b1d04f60c343848b9b194605941898a5282df2b945298b9b0632099c3f189630c1a05940b78ba516d2064c2918415838220b4882416f8632258c0b78a9f10da1b8c8ec816506250c8600a811f8aea047a18ccba50a761f8a17ec2f3086505be0b78a5305be0bd43da832082df05bc323896315ca294c17e82f3173621245b48af9085a33141b7847709823a845d242fd8f7e05bc5728a53170e258c21b834106ba0d8c5b482910cc5099e40789d482df05bc52981e51b9e)) (q (ReplayFast.packedGroup 6 0x3f9c1d18f0300823de407880af150224a435483c30e2e3fb4286834e815f000c788817b1f4d013600180811d9a0fac7f080d11e2201047bc80f11fce01340518179015e3e9a026c0031e223fa421e80490746013471591630d0a1c4c352834f03d60462057c0031e223fa40208f7901e206843d88fe6808301047f581b1015e05e40b940af9fce3fa40408ecd07d63f840018f11087a01248bc8f4d08ea3e9a055c71501171cc40cf40419fce3fa40458fa7034a038c0df86cd0e6e01043c5408b81023b347f38fe90802000c788817907d63f841d1808b083e1cc48d4909b015308947a6408b9fce038c7d3408180063c44008c0111f4d015e0018f11002306140084053882e1354022c1b71fbd01061cb81d71fc500467f380d900063c4402080451fd2014c7f083a3087a232c45086910022045a029cfe701b2000c788804100ae014c0eb80d10152000c7888041015d014e0228fe91fce000c78880411fc60e5c2964045808a3f9c06c80031e2201040298fe307821ae402bcfe507fa3f3c04540539fce000c788804107fe014c7f0838f07cd014e02280d1078e128a022c0031e22010471580af1fce38ac1968fe101b2167c1d981d7065e3fb43ca8fcf198100fe230846d08923fa201cc0d1007207ec01c832f1fce000c7888e2b0076037c01f910b07f601147f683b305d101167f38039065e00fc35c8fe522be38ac06f90f50e5e473c0228ecd00aa3a5a022c0031e2207347d3403f9fce38ac06f80031e2200ec068838d07760ee40368fed0d121a2c00286c90e6e00fc21283fb0806228c06785c31fdd00fe26f80031e2206d40d88f4d1f4e3de40bd8878807338ec7f08fe7007238ac01a80531fc900e61e086b9014900d68b19271165900a67f08fe71c56458c2d8868b07ae1cdc5968fe50ade434a001c003008a00d40148f4d01f23f9c645813f1c56020401f40299fce035c715805700523f8c01c8fe119b633740ac840301563fba06bc05701ae03ec7bc8003006a00e401880291fc63f847f48cdb19ba3e9c7f384df01c603b41e18fed01562f547f7851d24021cc4025850d23521c543b1834f187211ec2b240ed80523f8c001803509be105c5f040d780723f8401a8fe907463f9a02bc12b008a000c02b8e2b009e43b40944057806a01ac0ad403f884e3b32014c0391fc200d47f4804500060e440148439096a115c07f803f1e9a1194881874d2342102c61c838b1fd500fe0148039006a10e47f08fe907223e9c09f8e2b007e036c228806c8053011402b8ecd01ae00a47a640d7808a000c01a8fe900723f841c88465020a3f9c08d8f7901f622540bb405780063c3c01ccfe700723f8c01a8fe907fe0e5c06b87310e5a477c02b8fe507d63b346468e2b027e3d347d3846503460a7206bc0391fc600d47f480d3833e3e9a02bc0351fd20e5c8de91df1fe20dfc7158c8d1f4e086c7664039806a3fa419780391c560ef409f8f4d08c63f9c240810480733f9c02b8ecd0072020601a8fe90762323434587370d121b240698045083e10047f5889501023de202bc0351fd23f9c02b8e2b01be0ec40c580d680af015c06883bd00e500e619780351fd2034407680f901f63d347bc81a700723b3406a8463025e1ad439b80d7094638aa06bcfe7006a3fa406f83b100cd03561de83bb105100e607d8f79065e03541de83bb1c563fb47f3803902fa3e9a06ac0f91e9a03ec7bc81a701da00d47f48463025e46a43638080806b000c06b803501aa12dc61e4035800612dc06b8035090a114c50d4035800612dc06b803507e2014e24986b8806b011402980d7065e0ee409b915f006a35d206bc14d1c563f8c7f3859f07fe037c10f40d58926000a022c0451d9a000c0c88cdb19ba433a054c1fb1c55019e1f580d6808b000c0bc80451fc202a47158fa71fce019c25c84e11a7a1f342cf403980720ecc05740a99f4e3f9c00180451fc202a40a68fe902f2137c06a8fe3072e0ffc14181a310f2119414e86c281ab0ef45e24045808a02a606a8fa6808b01147f4814d02f238ac1968fe6808b0a9c7a68045079e3de41d58c8d0d121b24040c7871f4d01161538f4d02f202047f18391008a02bc1e740819f4e02041538f4d01f201140bc8cdb19ba022c34986c9037e06947f58fdf082e06b408182d102423e6c054852f05310a9e022817913f205e436488791f4d06be1588a48815f323406982da805303e42134003815e3f840018fe91fce00a41c68fa7035e0ef409f8fe31e9a11941ff81a3053a1cb40cf429d8e3246841ba8011025d06be7f38fa7035e3fac0578fe1000600a41c68e2b04363b34033815b036a0e4a10dc0e307d63f941fe821e80cf038c03341af9f4e3f9c00180af1fc200a40d78f4d071a056c1de8fe30816086a0d7cfe700520e3409f8e2b0f160636071818b8e62477c92240af80063fa47f38029071a132c7f584011f4e02bc7a6813f1c5605668b1868b0e6e1e32057c0e3080202bc7bc86ab1a9902be07d80af02e206bc7ef40af82f2062c1f08ecc80073f9c014838d029a050c7d38e2b1e9a000c7f183b9077e3f847f6818d1fd605640578f78831b458c345873708021e320acc41703621332057d1630d0600140d1805b01c6034403c80af09ae1c3c7f584031fde214c7ef40afa2c61a2c39b80af054d000e0a680290006) (q (ReplayFast.packedGroup 6 0x2b5407c87bc822f004c56b86150c66040e3c889f301fe020c01f80d9233e2b5408183511219040e39d86e5192e21cc0868341088d0406009914481f303642d283b515b103664f980d901f20c6407640d993e603fc01f8ab101b211e456240d9921a040456d80d901da2ac486a855b15ad0366486810115b603b486a80ff007e2434088810115b603b42b980ed1eee03fc041803f01b234ac171900a820303fc041803f01da19dc1b089eb13e503fe28480ec81f70b7c75a40f983ca263a07acadb14ba07cc30c855901e333ac7b540ed83322b5206fd13f17fd036656b8ab120aa2b148af89bc81af15b42dd884d1006173206ac4f110b103462d685290f6e378a051c5a51701005e6ef8017014615cc7228e87083643542e340a38a76377c25b80170c1a307c05186590bea002428c86d501a1028e00b8ddf183e12dc06a80d101461fc43bd40d5802e307c0518ddf049a40ac2e740a39bbe005c7e4405d8012300200bc0d709e209b430684b71126191c00b824d01d214e428c83670145005e06b84f104da183425b8bc90c8e035406c82930db6307c02e8201002e1da206cc60d096e224c2788381048e17242ce405d9bbe12dc02e8bc909e209b406a80cf036a06dc879836301ae35e431e86470c1a04041698bbf169618b40ee815281af173c06b84b70ec213c428c85d30ae607242d58ddf1c761fac2a790b3098218344498bc90df6135408a8853036211dc17c831f18f2053c47184550301035e30684b7112613c412585d30ae6072428c83eb0fbe035637d8dde81a7125471d40d187ea1fc43ef40af896227aa055c36114a902a6248808b811e2e12042c1f3000502062638bf480ff392c186406d8ef223f2033c629225d016e2628b0680af10b4166404f9946012625f82f70142066c641401ba1e215e4039801b009e06cc0ab403f944607ac5ae803f116e0122029c1eb16ba0124602803e809b1ac43dd824e809345bc01f857314f243546c5851b16be44fc2f79011164a457c4c08b4e807f012401f8b5c80932d8c01d8a790bd226d430c8319009224ec319879119462af44968b568093153c04786a106ba3a4201fcb630abe00ee55e8a2300762d845b1801301061ef46ee858106bd00ee5b1803b0b560d7a01dcb63157a004c8b68b5d1152247c51140398ace427a01ac3bb22bd00a60f38970802305bc894904680073e9c02b8ecd007e000c02d8774800700a47f380e300223f9420381a500fa0a2c02b8ecd006a3f8401f80291fce038c0088fe5080e06940248f4d009a000c55b8fef04be098c7e98fcd031e05e41a240039fce3f8c001859f072e00e2001c0111fca0ca48ef91bd1fce038c0018f11060e00ec15f8e2a809b3f9c07180111fca1cc487a404980063c4407780351fc200a47f380e300223f9420381a508461cc439991a90d9204b484d846903860abc7f48fe306161cac27e8fde806b00fc02b8ecd1fce00447f280350ee900fe0148fe701c600447f2840700063c441c6803f1fc601347f08049064e00d420f8e2b0e620f0438a88ab1fd1013601f80d51fc500fe1c680571d9a00a47f380e300223f9419480531fc201347f48461060e46f401f405380223f9419480291fce038c2038035083e38ac398803b237a0c1a01fc73100cd00ee01f80288073051c7f4402980223f9401483fd1fcd00a67ef80291fd2000c7888fe7007207dc715403980ae3b340148fe91fce038c7f580031e2200e401d8fe300a63f8405588b080a700a47f48fe701a23fac02b8ecd00fe214c7f7803901c600ec7f180111fca0ca40368fed0792014a036c06d1965014e02b805280db46f4045403b81a201fc4298fef036e00447f2841700da033c441825904d63f347e989870e6a0f743be8fe10b720cbc1de8be480733fa41c683a3072e3f845e28fe280533fac01480390076015c029859e80db00440688639036e220c6914053905a3b3201dcfeb1fce00a47f180031e22014c715803b01b601b4345873700223f94202842080a7014c01c80d10945014e02984ca8073013401c804d00a70044052404d878e03d201ccfe100523f8c7f380e300720f2c71580458476458a01ccfe11fce038c7f18fed00723de40d888330e6246f41d691ad0a3d00e67f380e300063c44419817b0342038c6d68732805300447f287cd1fc23f9c0718029071a0f04715813122c500a620b910b00061f3400883f30f9200e424c911110bd00467f38fa7008a3fac20080111fc6038c014804d0d72107c1e0818d1c55011600880531fc500467d380af1ef2068403c808101523f9c0088fe1010a03440698259008a033a069c38f07fe018425940af815202040d884d481033f9c0088fe1071e0ffc7d380e31fd6107c398818d237a020471540a99fce00447f0838f07fe3e9c07180031e22104c7f580af034a06fc20f817902f61cb47bc840b015102be0088fe100521b1c8ef91631c5602bc19a8fe2815f00447f086c723be458c71591bd1fd6020601f8322809b00447f0838d071e1ae47f14041871e0ffc234846d0d6a1c845fa401180063c441f580111d9900a60018f1101023b347f483eb1fce3f840208e2b22c61a1438988b100523f8a020c0811d9a0fac7f08fe71fd2000c78880411fc622c438a873101a501060408ecd009a02840018f111fd20fac7f0843d0092) (ReplayFast.packedGroup 6 0x6160c280830956023c18c80a1031e3f141fc825316f506160478ca9030a063403380831946063c5b68b7b09360bc4040418f88fa3e74703418d810612ac23b894308fa381c1ad818b87a624942b78af4830b27044e24181840e39720bec2951c3e08141aa417b9c8e18ec3cc4173852a1e743ee415b8ae630b20acc2e10705013e8a28dd70f220434027415789e20f52098c6191ef504b613b833c823317bc08c40bf817e09c2095c4fb0dbd04a62e283de8243186c2ab41198bce08c2059c0b3061103b600b8062818b2a94574406980c6005c53640639566285c034806314de031408c8aee818b04840f281751359018e0628aef055e04840348b3f05ca018a062c12100d204a409087b30f72328c38690c1061a03140764129a26e130463f8b3e824301a4094812114dd04a667c8b3e824324c40348b3f092a1aec5a3897f1675046674d82e10ada07944d680f1851a07040ca882d133901a65a480690026375c078866d21da2cfa078c0f115de09cc65589ac81e32d243098069002618cc3cd870d0f22328c6ee830d06fa03b610c827b1a7226b203fc577183e00e407680f105ce04646d18a9501da2de431280391622019c0408609007e10ac6cd87090f66075403f411981da00e404080f105ce04643108623150504660338119123628340ff8121060204ac094855b0eb504ae30485db1b361bc489241298ab61eba090c067023234ec2ad8301211104663048a6d020a2d0431191250de2366c2158da3007d03c650681ff00060464078811b8c7e17bc6c54119985a009a076c039010215cc2b382e701da23b40ff800301e210dc01340ed8aea159c2b983410a261e9400180ed01e32a640f9816e81db213c01f831900ce435c331811115fa0ab458a4039851a427c2b3803919ee03c4076808081e3191c33985ce81db159c2b9816f1532188c0f98295056a1bc437280ed04ce2562076c2f310da212401f40d787de070201cc039213e153c07680d70c2a0204148890121ae03c207ac47f007d03b684f808101ae15d42a7861505e60024424803f015a04446788a6c81af427c06b89550aea2c4a06bc5751682153c0408a9506f602b60418a7f007d02060548a490156016404080ad02fe00e452140ad815229240558059002629f2040c0a9149202ac02c828d015a174c2ba8080815b02a45248059015602b400480818102290a056ca15148a02a452480ab00b20bcc424803f1ece28e42168a2f06e6345c3a540a980b202ac17980a9142a02b4522861b213e15cc521811b22a217b43cf40ad949a0162054c0ab00b20a346bf40578e761d4c02b4059815a291402c80a901fe292400980ad148a016407f8a4914723dc410c80ab00ce2814049914511de1e440b28ca305dd02a60568a4500b22d2c521855f01ae292202cc0f51492023c0548491015a291402c80ed20d2290c4d085a31e3e1f9a076ca15010600fc36b80ec80b3285405583191342290c02c80830bae00fa07ac0ad148a1aec24780ad148a02a450a8491010600fc60f8a430ac21b5a054c0ad148a02a4313912e815302ac517861d0922046452185a309ce1814524808f228a02a43c883410ee2164c07a4119815a371c52240ad815a1564524854f0ab6155450a8c1d148502b650280ab046e207430d80ad149245143c8878f0f36328c86386ef0e1a04644f180271bc644dc2be85b500ce0c3c18690c11b76069407081ca823302b452491450f361c3450280df8a0a0d7a056c1190ae6290c06f80ad142a186c796811b807e0d240418a2f0da20eda08cce7d01bd040e30590e281bf278c05680df015a28542b98a43145e303c3b6867f224a019a06fca15145e0dcc4f1851d1236037a056c5790a3a190c4f1913f03e60c047fc40ab815629240568573231902b60568c2d1b1d03fe2b689ae815b02b4522918b01db307c52140ad8a3a02ac524849112ea02b450a855b231a15cc033821d01da0d645bf8a2f06e6407c3fb823281db124427489750b4a020c01f86070b5a1d72056d19f1b1d02ae0768a450c2a25d407f80ab148615442d38f1f117d02ae07f80ab086e02b207fc62f01fe040c521811783921eb400a410381da0206040817e81ff25d4317810301da208c07f80130f7a020c1908d8e8207169c2d28a43177e124207fca050c5e009c07f85a7177e290a07fc1790c5e291430a881d104203fc081855f1485040e06a801481ff180c041868121ca457414087a281db363c0558f12815b25d478f80a3092102ae1a0835d06c62854041803f015628ba040c62f148a02b427280670c2a004c301881d104245143c887970f1e1cec39390c701da169c2d1897509220bcc2198a39007e10b455c83470696493c15082a30cce30ac38d85ab0f963cfc040852681db180c07680f591de42ac51c40ed84e61a3a056ca490026185405685a70c6602a44ba879105e61cec21981af0d0d02b60568a48812b02544d4810d02be0712033c0d900ce066456a80ed0ad600fa076c06701da2b6c0cc8ad51e260d0421c8083022d03b603390d501d9019e07f8ad700ce27cc07a80d903d6307456a40ff80ce27cc06c85790ade03d456b40f9822200fa033c0d901f2019c56d40f993e603e456a81ed0202040c4c740f981f203fc041803f1e260d0408bd09d158903e600980ff010627cc08b898f03da))))) (q (q (q (ReplayFast.packedGroup 6 0x32c0aa815d03420b1c09e407da06221ea004c57501ae00cc2b383870ae601742848017046623b404b82290b920a1c27a802f00560c64004860d048e30041f4807d099618b420e887b0e464082114c25704a2195c11485cf1c260fd206bc05d01ae3bb43a140d78ae601742848575002e08cc2b38cdf046e144c1ab915f012e0a1406b8657057a0fd40d0ce7f0b6643fc1fd8e711c0e140c68b88e5034207a404640978aea15cc04b867b19d2172412388c4812f195c1f48c6704ad01762ba856700ba146418b850900ba23b42ba882d0ae6159c00b82350cae0f4424c80971c0e39fc2658e70846b23b42ba882d001215cc2b38017047608cc73f8234847718345f6423590ae40e42e7405d8aea08d441685730ace00e400b836300ba09342e7823322be39fc53984d3137e425c3678e0680bb0fbc02e42358012183421b83ef04961962119c5090931035e2e48bd0807300e404c81c0807300e468e80d7033e373a06bc28d0b9e0bcc30685bd0012196406b88ed224e0652118c0170155087e14a870d0cfe4844186421b94660ddc00b8b7883f727fc01f801703d62bda0fbc4950d750776251851883af237c05789ba83ab040460a8790839b262464f8062839718340ee406d80da23d20e4c06d231d03de03680f6838701b433441b980da335a0dbc06d037106d6036922c836701b48df418980da19c2084c06d0f25040e7b88c2d00dd033e00b857a818f2d346ef409586ca142a042c48f003501f68068f81046901ee43681111a4d01de4d988d70222295a03aca8b010a2e4a024c10d009101b603a80770f22339c417806d0ef2031a03bc0770212328c03681eb036601e61b1843680ef328c03c807b05de202a036c06d00ea023c067807717b101b603688bb002e22ba036c075011e01b403bc773241a040a036c07500da0c2c0138077105e307c03e8791020101f603c807b19460bbc425407780fa01ec2ca406d812a01d403b91450a9e023c0368559105d031e03a8613020201d43198ce70a9e023c47e882e812b01dc080807480ef025406387910ee2328c03a810903662f640c4807702fd06ce4138817109504263a98ca300f201f40d981b7102e06d203bc647101210cc03a801319460bcc08481ed0b4e01dc3de41b78ea6328c42088170365031e06380170f22328c40b80808073005c01c41b594ce21120d9c07900fa205453388188313124440b885082131fb440b87e48207022c31b40959022216c00b81eb10c101de40c84af0f8101d603b8075113612bc03c82bb111901de00b8077113e07ac40c407780ea12bc03c807b00ee1d6438182ef0576210a03bc07700f201f453384a9094a1304798887c80eb01d43ab809480eb01d43e9807900fa12a43e740958e020252067c8af002e0bfc45d40c7802e019a05fc0170101025603a807900f60bbc3e340779166229403a87e100f201dc05f87590d8243b404a888480eb01d442a81c30e021d5c4528075017f01e403e84a9112d01d603a80cf018e02fc7228d8e818f16ac05f80c700f201ec0338c890c3603fc41740c78b5601e403e807b00ce1ffc45782ef0b4a343c2c840bf818e028405f82cb00ee01f403d8ed51dc62eb460d40c7814202fc03b807d019a0b2c6f98ee2817f028405f807700f6303408140bf8996028405f86290c4e0c0486981b322f2062205fc60b018e31540d98cb7021202fc32385988367028403c80771d75031e6e682f7018d062603b8ee51dc23aac236888c819f12e40678c9118ee01f403b807b0faa028460680bf182d033e06787e5002e079c41340cf99f231fc26081e500f201ec3fa87ed0fd2189481a4075836a034c03a40bf9bea09e203ac1b5039a01d44648bd90eee1c0c0e44075906201d40ea880680eb06d4534888500ea1c040e4407580ea1f8403c80770d7e02560c4883080eb075c0da81b311923fec2f38831039612e417a8075051a42cc42a81b7012a043405f8c47019d06ce41881f7117a2f643bb8703036507de00b81b483af201c41881d5836a07b40e6c0171179072e4188cf703ca201a0e4c8550387205c41841b798d6205a0dac07900fa22cc44d801b111a10bc054848f0106129c3ac8703102e019a0d9c81710a906c61908082835f07b4040419f85f619aa091c1230101066e61a8c370cb1006e172801a824304840148a30824307ac09041998b5e133c25e401b833643c42b981eb0036067c89d819915250686851854b216d067e8788573033607ac00d8dbf173d066e054801ba276137c2d088692276006a07cc0f912a906666df913b03e6000c52387bb063d006e3538a210035063e4f28111120506365c18261172d029e2bd85bb1189022e409808b014e3efc3178e7f08ee0d746e38d790aea0f342798352814f1e04045c08b031e11dc053408b831e04340458477011e251c4d085d90b460632053c6f70bee0d6c03284bb1da621241e989250b6615bc0f180a71b61063e0458477011e17ac781919d128e0d046798184824307944e1408b9026022c090418d9a16061678480628117022c7ce808282474824033408b8242020c2558477128e048c22f86130682022c04183631f8904860908477128611f4676808f0f96255c04185ad031904860418477011e06144ab89430c2611f43198e070f2e1e3c39390c7024206361e9856f0875) (ReplayFast.packedGroup 6 0x84469240218042021c00085d3013a02d406e80e318de31cc1df83c518d2011463240e3816a00042e9809d071a038c1e281491a6a351469f8cb50656458a071c001016a037404e838d010e36446a18d9f08020504622842524e20afa05ac021010e2eec0998bea813b021c00085cf0ba6194c305860f165e027410a8bea813b018c329860b0c1e08540e9408d88322eba010c0870002173c2d585d30c1a1954305808d007a14cc6728021049e17040f7846d1a3e08445ef408d8002173c2e9808d0a6600f2046c0010caa00f4672824f0c1a0482043c65308ee13643594069831e29ea025c47b230500f601e821110e100f60008bcf040e3352000c03d009601a40b580630c1a182c03780010b76023c483403d809617240b5804b011a150401e8086811b00f40b585e70bc6023404e8f3d17e6007c877409d8b92012a046c04b007a05ac306860b199215ec043cd8117e620b40ec404b807a05ac031860d0c16012c2bd806f17e603ac31e80731ae2007c1c38d810722218c6d0404b811a153c01e806902d6018c30685e70bc6182c3078001013a15341b686b9010e2fdc5f38bc717c610242e0805f04ca071c7fa8beb17a6184c0a4814f0e4a2eec5e18bb7064e012c07780e30346070a043c16b010d02760b5808d000214dc043860d007a05ac03186530c16183c5f38bdf0b820e5c5f5849909ba13046d7408d807a05ac30685e70c16150c35c859b07322fcc047817a807b05ac01e80558d72194c0818c3c807b01a40b5806300aa35dc1d98d81000217246c2809d080600f4046405582d6018c329860d0c16183c1cd839f07420e546cb8d690002015404e83f50b820cc444e8c4319862fbc237406982d601a4043c0eb024d01a611b8087013a01a40b5860d0c1617242bd85e70bc62ec45e981dd0a9a09a4913831517ad0276034816b00c6194c02a8c19073630f4609405582d6183430585c90af6194c02a8d3f039a03a40b580630c1a179c2f186550c1e35dc2a6839504d235a491380b5062a1f0c04e803306390156074816b00c618342f385e30caa183c1cd81dd1df6153405a805504d20dac91380331a6e0c543e1831c83bb05ac32981cd8d72040e43583f080d305ac03181031b2e3084416919b17e621ac034410382d6183430581dd0206023c2e04087841e08dc0e6808702d6183430585c90af6194c2f385e3187a153448b8444841f08dc0e681dd02d6018c32986550c1e03b46cb82451a920ebc04184e1199611dc0a78bef08de0b0a0eec16b0c1a179c2f1860b0a9e01bc4d7822f088a223a0ecc0630ca618343078d9717e60e3c6b885e10ece014459141cd8ca605ac04381d9187a0734031863d03ba0e6c11f8d0883bb08fc5e541d9810e464a0e6c23f1a050656372812282d7194c4a6800102d505ee00085c0824f194c093416b8c1a363a07fc1e513e903b6306860b0b8101a61d38d7080330534416801880c701a4069806281b3121c71d406380d2018c17180ed16823e1c034406380d205ac5268aed02d601a40318a6d0152182408283110105018e0b5806901b2018c2d180ff168505ae0768b40820b087c32640ed80d20174031851d01da04140f589fd00d2006c179828d032a2304672817a820b0414034805d00c607ac034830b02d6276c67c805882d701a402e833b00c6033c4f640ed81b22bcc03140d980ba01a2067c4e50536186c0f98555224a0d5437886f5116a1c9c233852a80d30774067806901da08d40ec40698efe018c034808302d62e3c181823320cd0316554808280d3077406780c50efe180c03481010f221dbc5a185a5135501a60ee80cf00c6023c00a80690c3222fc31987910dca03642d281e5092103664b6897d0fba273c4d240c583ba1dfc03180cf002204043c886e5039a002401c831908b602040ee81010f221b9406c8c1f041e4234062420f805624ca0e6c00909222ad4904810d0a36467464b83411656372c3318934819f083c03181dd0abe083c0ee82290476091c12581cd019e23420e6c20f03ba08a411d82470202092c3cd80cf12da07344cb40cf8bfa095406785ca84ab0774080878f218e16ac6e0866084a743b40fd424b83ba04043cd892f01022bb41608066839b0b040e64247841e018c16f8eb515e508ee0ee820f045208d44b489aa846b04043c790c71bbe041426086170cbd08a608087910026018c30181af0b4e07b43de822902161322114c8e72156284a107c20f002e26ac0048c2c841f005c0f28080841b0a3461241dd9542005c5a241a180ba2d420aec081015a254a0adccb911f105564a0854903da1342096c6190c2a3dbc29a890514e2046e23f80ae80af020c5c58057007d035e047854711161b2c4ef8644812f244c2d288ce80ff0a5c0f2808b03ae235446989d911b9017602e857305ca046a02ec07f00ba3c9c2b990d502b63a1203fc5730ba501f6310893880bb005c45b807e802300245068011025a1b742e8401180720b9c01380090c1a0c040088dc709de002401c82e700ba0774107405d85ce411c001828f041a40a2008c3011a66004431682a9000605bc1808011208e22b42909048805716b41af40098ace017406b88ed012e08a40b1857501ae00cc2b383870ae601742848017046623b404b82290072172427a802f00560c6411b800904aa195c1fa872300fa)) (q (ReplayFast.packedGroup 6 0x1e3c86387970e4e1e446518013055e184c027804b02f2024c054899b0ff226343e8830d06be45240d2825f01c2103c03081b516e21adc00781d102da0bb2054c0550202024c02580b5177e02a43c790c701ce06ba05ac09300aa04043cd870d009e2c2c7b489c88153271c0f28a3a81270004025809318ea07d403340938152024a030c2eb05de177415182a102da1af46d2877d021206dc2dc80610a5502a6025805502021e44372809d9bca4822049c0550026013c02580931405021e8a2879b0e1a1e3c863879119460c4c6ee87d122920c341af81a904c603842078b70810b4014025404f8002012c17a9003010a0154027817f02021e443b880130c26012c4f482fe810b1e0c027c04f022e012a027cacd1476013c0f289c6809f013c000804b00f70bd4801404f80aa012c047804e80ef45143c88ca321d601dc8604055914e012c5698055172e2efc00b80150632047c29f8b9d13962d6c041816f0b4a08742d686070fb50156000804b097e015417a865900f609244e5405595a62c340258085139605d4520404b813a005c04380e9172e33e402584950d762e4c31181f314760a54304894b00aa02a405a80fd096a231c0c3833881d3027404381eb148233e424a89e10d7628f42aa80d10922038e32380d5800203a202ac09d00aa280c00b81eb160d02a604e80a901a6021c04e89cb0b4e035205aca3b12962a2c5ac8b93022207cc07e40a9810e015405a8b0d154602a402a809d010e2c3467c8a63092a192435d8b09019e2bfa05ac087013a038c5208ad3052e03b405a8b9716ea315c0b7862109ca192403180230aa60dcc2d5869521da0b12076c087013a0354043809d0b4617f45ce40e380ba027424a8cf90c92038c4f889e114761aec51e80cf1459038e04e849519f2038c35d8a8d037605f2074cce1219d038e07480e301d903a60f58acc81c7027424a82c10c361ee40dd865e81bb0d24031408781c6021c06e80e9020203ec55280b5159a04043c88351157503ee05a80dd01db07ac4a540e982021e4439d80dd01c6015448e81fb05122bfa043c09d002e021a06ec09d01ba027428381010f1e431c073c4b701cb45a48a440e3a1da027206ec0171475035600b8b96816b005c04e40a980ba2c1a04ec081013a01740f58b8a813b01545828055010225245c8809d016a009a04ecb910102252404e80d500c6184c054863508fa2db2054c0810152252206ac9490102035404380b5820202a65528066813b00fc3f78b6c810f01540058507151501560438055138a079404e40a3802e2b32043c09d00aa005c0f28086813b01544b98081002e079c51d408783d6271a02ac0fb00a902160f28a4080f707b452040778b56334a02ac07700f60154043809d172e2e4402a8b5b010a01544a88a9105e60a3443686e90b7e173c3fe8b9c813b021c03b807b0a0e252c5ac875f0222370c23b8e3b1715021e03b80870a0e43b45c5408780ee01ec02a81eb172d02160f689ca80ef01dc02a8017172101de03d8039002e02140478a89052a0dec03b40858072467c278884f00c6005c07a8c2d0a9e021414a807783ca01da042c8ff118629da03dc0551482141c038c0bf1475015600d8495010a020c7a3806301522524544803f00f62db2025c05d1515011614d86fd0e06483437987b918b20adc5b740418afa028a010c5251db5002e157850700162c3c157800b0a0e24845818a071ade094a005c02104f6002c80c40218c323bfc005c54f0b9616ac2a7861923723712002c18d12bd000602a804b0042000400283cb0ba50016002808723050016022800500e2221c025800b0042000430686550c1636841e183c91b2235ec6b685c104ae039c0a28c7301de01046cf88531ab5021e0258653129a1b4a022c54f008901c600583790042054404e404b8042000432a88c101da001602585ab09821f2c043804b0016008400086550c160014009807110a645ea043c04b098216ac03181ef08fa460a025c00b0042021c0258151016902760a58c448097027401086530caa04340ce882d001600840a8838d013a05e40438001009603746948cc71b3e364407281a5080206f40df409d801600840a8800b013a021c2d5804b016a3e5406ec60f087a00fa05ac0dd0c1e18343058c45010207ac7e1404b8c1e02d4025803e81bb052c01040b5804200046b683c90ba50276043860f0016183403180f5016a367c04e8d6d007e02042f081370e92311205ac1510041027630780f50c1a36441d2803f06920572043c00b0042194c0a884da80170004043809d0ba600841e48d350796350c1e18d371a7e000468c86530caa183c65a8d89007e10f40cd813f18ba002c232827d1601027604e8d49016a2cbc69b40b59a7e018c05a838f1a6902d601086530c1a183c028836b066220b41fa409d810e182c031860f013a34dc1ce80b4813b021c30580630c1e027469a83a9016b12646a1409d804218343078f52810f008400086530ba6453c1e580871a6e14c45e684dc810f00042e98021229e0f2c0318d3f0ca61834307838f1a6a01441b584dd06620fd431c8d30807b0e8c03140218042132c642803c80ab00042e740458002174a01ec045007a1834305806f0af62fca01ec04500022f3c01e821317e614cc2e7404580aa011400082111a3d0116031839b0002) (ReplayFast.packedGroup 6 0x1e4405981ed0c061dbc651800f0a220a5c56582ec8167141c058c1010f1e431c3c88603001e42ac41a88ea815b1e3c8638834815705540ea40a983d60202051c0ab0152028a055c0ab21da2e8a055ca4f12be2b845b38111001e10b443a836e8153293c5708297170621d430e8a3f0cbe09ec3d987b919460b04175895f043208e469c89d281472c6c139858e813b0bd403440998c3a370432f409382220712046c4b700c90216829904d093e3e2203bca01010a01da024c0492411021600b8b0080f70014031407783d62c0a000c001018501d60008eca80e3000441e40658002443a030c001219d01560008658802b0004300400589163e74002848d124a018461187790029001602a820309760d6c83a80b711da16146ff848d08ae10a47ce83f107b2019403a80050abe01c2002c3010996003c791800521b6143c83f40758002096a032c35b09760fc4492848d08ae01942d985f7109209346d8407180162a4a036c101032a1e42034c00111250156000835b097612347a08d07023a115c09285f10bf617fc02a8df9018624941f880690b2e08ac6118f291306078a034c055124a341c092848d00ca12ec1ad8457023a3d04058806918460ccc04683d680d30154683835b09760fc41f183d9124a123422b85fb1bf217c42ff8429021a3d0468580991ee2078c0a5813f05ae09d40cf8c0302ee301c0368069024501b678f81eb0bbd01a600786e30dda1d443cd84a10202383a02ac05500c30d6c7a0848d0976062a02ac48d06b612ec22b80651a0e01541f881e30b66052c09f80cd019619bc75a830480ab00041ad848d097641d455584570bfe17ec2fb85f103f2089c769401586b612ec0f1401180c6012c00b805500c2023c3178011002a02ac05681e511b10186025843700960154031801701ea18bc00a80690a9e159c096863106820182034cc2d0095018600787910e76082c01f4055809601e402580550c5e005403084bb233a3cd48194061804e012c03085671ab23432030c45b00950156025862f002200240ab404b8abe01160228055161e011402a804b14c90156022805500c201640c28c59043e1e6a030c055008a012e005810b0095015602a8063130a279452f807105a90156022806300aa002c48189e514be2a940388c5880ab012c022840d004d012e02280630096002c48189e503e229ea025c04b03f621745328a0708fe0a5462c8d670f221e3c08781130e761bbc7b58daf19fe071c0d5800f041613141a1806c809705e4025882513ca289423f8e7b1aa636bc7ca879b034a103c386830d01c2097c0e4404b8002012c0bc802700aa11dc23f80f514f626dc55f84b900c2258444940618972328c8608239219a136a02acc590f221e3c3cd86e50dde1c3470682ab087e0c3c18680e10c3204c47b582b90346097468a8daf081e0722025c0270c8e0bdc0258c590f221e6c651870d061a09ec1278219177a087c52f404b800207d407a404580aa01140318061009603d4029404b80aa05fc03084d1001e012c0228613047a01d40348e170c6a1e443c786e51946431c0ad91f5218244dc0b28241039d01d625b800f02fe377c26086fb0fbe0f6439e8d6714f50186876806080e311f4542406182fe2a4c764818516e5015602a810b03b605fc41682f510923b245784055800212fc51482f5009601140bf80631126196404784bd001e0e0c09a911b085a12b423f914518a21f9c34e879118661d4c0af84a70b06085a029c17f1526254c6aa80528097018c025827302fe180c4a98563228a1e443c78753218e1d140c28b77001e177c76490ab1e7e409c85e857f15262e845cf807700cd012e025880d051a33dc05980c68097012c04782f3008a05fc02a90d1001e01848a2883f0f221b94651892d021a422c0ad4061800201140258055001e12dc887817f14be059420a4055811e05fc481895d052a45143c8878f218e328c3098603121e003c87591372182161c5aa404b80020bcc28a404580c605fc4f28563228a1e446518a7d12ee27d42a2849119fa01dc525401b800201ea007c00f003601140258805160901063a380628037003c02e804b05ea006c17286791d6a3e1c523878300e9006e025800f0082015443782e100360bd40ac84cf22ce0c6a02ac045001e33e458240418082003c7a38055008a07ac5014055808a003c7a38b06808b0154022807080ab0154007804513c233e4022808080ab024c0308055008a124202ac001010a0152049c093008a28f2049c00f0d763e1c02a84f900950156022805512e501862aa80d080ab003c022804b04fe130463f8d16809f1824082404583d6003c02e8b8b03ca271c02582f70972064c566404180ba003e02780550096003c0138041177e2a2c566804519fa2e4a022c0550082013c007802700962efc5458acd05363dc410c804505d5010602a855f001f018402081ed13e201540308041035e003c08087910eca004c44c83410ee21ce45574041801e018402a804b0082024c00b80c4812701840078093043a01540098ddd1475024e00780610b4a015402581d50146211c0d88acc80c3012c0308093013a0c64566409d8096018402a81010f221b9404e809300c2012c18c8a3a8127012c030800f00aa04043c887710026184c4f44061938a005c3c189c6801f0154080879b0e1a))) (q (q (ReplayFast.packedGroup 6 0xe600089fa8057000458f402780022daa011c00113ad006e0008ae6802b00044bd4013800223da008c001174e0004008849115ce003c1398965002643b457d401382ca0712008c0010b52275a005c001174d00262a980628003002400089690045000600980110002006c00581e51495002e00580130022006c67e80fe80170044005911a802700440058001003626444e840118c5e00245df802280170024011862f177e008c00484bf013a02aa004c023001613c46bc800b002a0024005801700c6158c011800b02ae45143c8873b0d420d04013803e8017005400580230c8e023400580110026006c01c862f1f86014a008c0110027002c009802305fa0052009c1010036002c011878f002600044b58039002a08dc323857d00c222fc01587d712b624f44a2890f00fa2ed40f484eb09da043c33a8188805704043c8873b0dca191c317802b011a00ea015c01b05124234563400b8016012408087910e7600e400d802b008a243c1448ac6808b040401587910dca00e400d908d008a2482024c00b0026006c000804b162e2c0c0248b0e80970404009801b000200e40228aa515ba2b1c0338049896a0004317800500c615ec59e847d06e60b3a022c0130072005411b80230afa006c3eb890f03be021a005c01b001600e45328903008a2a9452f40458002006c6738a9a8073006c05f803911e2006c518800f02021e443a9801b095e1314048816513e900e600a80230c8e02fc00d89e500d2002a00ac0010036005401c8a4b008a279467e89f4808b00e40228c571b1d011600d8039002a28c4080878f0e8a0004525806308fa409c0074039802a08c2013c999001d00560f28027002a000400d89d111b626dc2ac80af08f6270a013c023002a000400d862f000a018c037857b03ca27441168385138611f41b990a90912273200ac1e5002e008c2788d7900f218bc382803f11862362000c001183e006c01187790089000600a8001054a009c011402b803607ec51280b31279009e2fe8f710b763f642e74015983e04043c886e51946008c7b88219001e005400d808100ce3044024816512a5005660f8d8e8003008c3bc80230252191c31580710d5a008c2fe802317f213dc3158647002a10a408087910ea6307c00d862f0252009c21a8005097601c400780f30bbe00ac00080950072027c7d883f68073307c00d8ec8805708ac053812a804f04043c8801b1f7e015c08087910dca006c01f808112a6044409140238056009c0588023233a04340364027804e00ae04d8022804f00ac0f2802b0046009c01c81010f221b940588083011e18bc025919f00c61c140eb8059183e016c846807e80b7018c08087970e4e26e443389b080b3180c032876e809718bc08b402b81620202013c0b100b2008c058804b00b600ac004845b0162019c05880230096016c0138101233e018c07a802b0012146c1a0851709c6077c11b864b0f1e023c309881f00f607ec84e807680f704043c886e524122a1c6d78ac306be377424e88b902c22192015c0270202023c8cf80630a1203d403281e503ae307c03d802b11b901ee3c886e5211a2a940fd4065811e025c08d898b0b4a2b0202dc0230c5e10c2025c02703aa008c058802702021e443728083233a04340914011800a0042011c0a50046090c011805b0096003c08084af011e006c3de80ad1651016e0028023014a023c045806500b61b2c32280af0a8d016e08087910116006c047805b00f602bc0f288da80f7006c0f289b680cb022c01180a500ca020c04780d70f79019600d806480b723c477a8a248047006c0118ba10036008c02d8b65014a257404791450f221b9456f908d0921016e052802300f6006c4ae808f0922046c8768b648047023c05a80b70046023c02d89670b9d016e1268fc91bbd008e106800f011e45143c790c70f221d4c052801b0186008c49085d502ca01dc02d80908187006c3a98603121e12bc8558ac7098a42f42bf8f3e816f006c0528953011e45143cd870d0f22328c3728067016e030c031815d010212ec0c18b0f03820bcc1468055105a0b7c68d40c38036254c3728005007e423404040b7811e02d653e802681672a9455f40a5814a02c60478ddf098238f2055c02300362862052cd8f011e45143cd870d003602846cc81c104f6287204dd19f0021019662b804480c312ac032402985ee015200dc1eb0035008e080879b0e1a037a00dc09b00b200a4323801b0a0218bc25b85fd00c2008c1268ac8804718bc280801b0052157c25b85fd089e040487980a50046283c2e540a58b563704647878e813700a4323801b00d3023404040298abe04043c887650ee212442d1801b09ce004c44c83410b2602c200dc0a500d205fc28080290b4e06bc0f68491003643b40554029814a0bfc0f5806902fe02cc4b78005013601a40bf80b312de003c002806302021e3c3a2873f08e600a2059c0690a0205fc00d824302021e4477a850f0bca25c2052c00f00d205fc08087910b46140430190ab0486363c034817f002604043c8876511320d0425f907505ea015469e80a51fee3bac20986a3033e11740cb406980d202cc0f580588167157c080878f218e12e407240698a02141c080879b0d1e0be425b80b3016a01a42a340b58b46169c28080690dc21b2c16089928167141c080878f218e) (ReplayFast.packedGroup 6 0xe0008023048608dc05d81eb03be240c3eb861f052a05f4001802712b6231c41b91190b6a16b42db81a50de21bcc651870b061a03845b882eb121d000e0f5809f12a5000600a80b5011600ac00a80b7000603440068001006a001a000c4cb002a00340a180b7001600ac001808d008204e409d800107d60042000c02b002a02dc068800b0002004c02b8e61203636f2009d05f20363b6a008d1590061003600a80b700060244006804100260e1c6688152801b00ac00a80b7000603441c180910166054c03884bf00aa06440158015016e000c06880b301220e0c0a9807110020cc403b8570800700ac00a8147023202dc41680b30006032416b8cb119ca17e4152800d207202e42518073003e16742d983f28007005405b80bf018e033c1c48015016e20b401581470232128c039801d00ee02cc16482d9000600dc00f83f31b2a3bb4066810700321fec2d983f904da00442e489a31b1d0046005805f0b9e021c13d808504ca08dc00882210041001e0058bcd0d72001c007822500dd00ae045802b002a00bc0a38032806301a4007402b811600ac3d2803280570054048802b016e01dc416803080570054048802a80670294308402b80ee00f4041805b005600e4024803303d600ea024c01508ee020414a8093009100e6041801508ee00e404081eb009100ae02d808b007a043402e8003005600e4040811121ad00ae0f9802a80bb08040ff80b9003a327202dc0b7002901265498e8316ed00f605a80158136012400a807b017a017400580b3007a045401a916b00d900f602d803d00ba02cc05e904b00fa1ca481d404980f6012405e401580f602f402e80b3002a173c13b8ce2802b02f404d800b002a03ac31e807320a2007c03083688093002c00ac015012e00d4031905c802b012401e80151cad012682880491cbd025e02d80571cbd01b681e805b2085014e029806d002a016c73340539cd6420c029909280db39b402b9084804b0094842909300c241f2012c06d2106009483d406d807a016c83c40018a9e01b400a80570001025601f893e80e3334404a889c8047025c038400180460002036c06d0001034673e80008023025c00840cf812e130a066ce33000100360068000805b00b400040c98f0a0002063c0971759031689780008187112c00040c1a25a000205fc097226102f6878800081770b8c00040b7892e000205ac495000102ce31480008163189c00040af812e2c62056c09703f502ae04b885c814f025c49040a5812e0c02051c097161d028604b8a08813b025c58b4089812e2992042c097052501d631d800080bb19040004051812e267a021c097154d00ee01f893c807300fc47d4033807e23a2005c0011d3e000402e8001007212540058d8e8063365402885e1017a1b14400400b807208dc005902d00623b7c12882111cba051c0a68f5b1e4a3ee429e82af04de08140014031905a084472e400b80663b7c41680010142093401c84951a823e1c5678075001e0fb402084cb07120e1c00580cb006205c2019c001046e00e40218f87051e0a1c0198147029a18f40398f5b1e4a3ee4827801d003e03bc04481fd070e1a34001905b064a06e2019c0010072123c0c0800303fa00cc05e80848073000435d906d0072027401d8e5c813b000401c90f100fa0e1c05d8efc8073416c000809720da00e483880531cba00948278641022a18a47eb9040807700ec8af904e81373ac40004091891e0002027c00101b2020201fc03f013602744ee809d009e0244302809f144e033c4f7409f83ee0002048c00101220276027809d012e07ec022817c813b000404d805d17e229ea04dc00119f200fa027c04f095e003a027c04f03420002027c097000200fc0fd8a1f013629d402785a316a61254071409b99f2000204bc00105ca000402e80011e8e025c00080d31b1d02660f5808e812f022c07840958a26072a049c0dd1a55024602e8a24811f00040698080811b376402b8f2081173e1c0004087a0ae41cc0309062810b0e1c020402f840207fc064802f027901fe2b6800080fb00042b6838880f71aec00040798af2000203bc05d000101c60f589208097187432f8045898a003a00bc1f3106d00060008431002e012c02280670fe6003a037c08500922e32036c58d1c42016c70e406980162e3402b905f1f16127c82c4065898a086a031c0151cb1002e005906480b3032c05d80c10821002e837849f1f1d000600081eb00160162030c38f00c5016e1cb806280af0e6c0314053873e018a024c3a700c500ee1d5806280730e7403140258722018a00ac3b100c5004e2ae80628017020402480bf1bfe002c0098647004a00ec701800e802702fc6ff800b00261dbc3d9808101320122009c4ab007602040508fc909b9002e01c8013002a014c00540158b4a168c00a83190001014e323801300a600042d388cd0029014e5df80128073003c3258039172a012201dc05721da014a015c0f90101004648888f3124600445d94027920607cc4ad40239f6a18ec7e0401b81020714033401199463adc5de400b802243b40054011801e002c24880110046005c0f680008023006c013803b002200ac0ba8490804f009c0b280930921000600080a280b300042e0405780021f12029c0011e45012e0008b7c8093000451b40458002256201dc00112c9)) (q (ReplayFast.packedGroup 4 0x1fc62f400d801a001c0088a4b013a05f4032800e8023001c00c800d000e005400885a3046e07ac4fb80070b5607842e7827b1c3e082478540118c0a187c003801d03d620ac00f915b21ca1a043d190c70dde097c070840f034a06cc8d48011040a4464159829f025d007e25580a5003e0bdc0148a5b0e3a133c06284bc803f013c04a84b111e50076003801983d6028200ac00703d6079c4bc400d800e0034009ca9b013e2a4a006c007001a07ac4f3400d813e02a2003cc5f00f2317c0058015001a01ac00380a500a5003628e800d0b5a00040058012802b317c03c851d0b5a00040058015002701dc00c8012802b00340058c5f000e16ac00a85cf02c60294012401580ee002c00085ad0026002c000911b0a3a16ac27f81ff014a005200cc389062e016200ace670a4a38b2009c2ff1539000600085ad0922191c62f800701aa0202008c045226d00060f58000801b16ac060400183ca0a542d685b50b6e16ac0008fff0de61c2c682400180ee003415781f3052a182430d851d015e014427f81ff008644940b986f1194607a400090c10626077c10c8223034e167436c84e301ee493a000c2af052a077c0528043218234040088f4f00022dc47d480db1c5900460d491f50085003603b80aa80030514000400b81760002003c0750001) (q (ReplayFast.packedGroup 3 0x160018099001d000e03b80110012026404780050006001c30d800b05ee34f425c84c10cb605f43d986e519461e2452f40058016023c04c8007000a2a4a008c001007e023c088809900221b944369209001601dc52f4011800e186c3d9865c801301dc004800b2235003e03b800b011100260478007000b0a5400b40018016001400790ed00ce2a0c03b801116ee086c272800900021eba007d0ed00ce029421c84cb0122003c00a801902ca059c0b484c500963ef484a87b30dca048c023844121b900662628f98802b12ec876815f035a006c38f810d066e117c22c80c314560eec065910a8023024403d400d801a) (ReplayFast.packedGroup 2 0x1dc005808f0006003404c8001052a3ce41028836800300040094003811e07ac000809d00fe000404e80b1005a028a000c00b00120004001809900ee02240f9851d000a0f6c051400585ee01340cc88cc800301dc000800503e6188c0478003015a0264053811102e5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31814 : (runProg 6 (evenMask 217) (s31814,get4 s31814 0) p31814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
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
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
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
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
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
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h18 h20 h28 h30 h31 h48 h63 h64 h76 h80 h84 h90 h93 h102 h104 h107 h109 h120 h127 h128
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u82 := (R u18 Z864 18)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31814 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4228 u48 48),Z7616,(R u1 Z3 1)⟩,⟨(R Z968 u84 84),(R (R Z5343 u90 90) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1986 7),Z6038,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2964 121),(R Z6759 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4570,(R Z7776 u31 31),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1196,(R (R Z5473 u107 107) u109 109),Z1196,Z1196⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6234 u80 80),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3341,(R Z6864 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z424 65),(R Z4959 u48 48),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5618 u48 48) u107 107),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2560,Z6464,Z2560,Z2560⟩,⟨Z3595,(R Z7063 u104 104),Z3595,Z3595⟩⟩,⟨⟨Z657,(R Z5213 u107 107),Z657,Z657⟩,⟨Z1797,(R Z5803 u107 107),Z1797,Z1797⟩,⟨Z2723,Z6646,Z2723,Z2723⟩,⟨Z3825,(R Z7333 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4287 u48 48) u90 90),(R Z7673 u104 104),(R u65 Z24 65)⟩,⟨Z1044,(R (R Z5374 u90 90) u109 109),Z1044,Z1044⟩,⟨(R (R Z2053 u38 38) u56 56),Z6094,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z3032 57),(R (R Z6788 u80 80) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4628 u109 109),(R Z7818 u104 104),(R u102 Z293 102)⟩,⟨(R u57 Z1253 57),Z5504,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2316 u61 61),Z6278,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3388,(R Z6891 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z477 76),Z4985,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5663 u107 107),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2620,Z6508,Z2620,Z2620⟩,⟨Z3651,(R Z7130 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z707 7),Z5242,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1828,(R Z5839 u48 48),Z1828,Z1828⟩,⟨(R Z2770 u118 118),Z6694,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3873,(R Z7383 u104 104),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4383 u93 93),(R (R (R Z7736 u28 28) u31 31) u104 104),(R u1 Z40 1)⟩,⟨(R u18 Z1083 18),(R (R Z5395 u90 90) u109 109),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2157,Z6148,Z2157,Z2157⟩,⟨(R Z3120 u128 128),Z6821,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z4696,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1372,(R Z5547 u93 93),Z1372,Z1372⟩,⟨Z2401,(R Z6328 u80 80),Z2401,Z2401⟩,⟨Z3458,(R Z6933 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z575 76),Z5019,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1712,(R Z5688 u48 48),Z1712,Z1712⟩,⟨Z2658,(R (R Z6552 u28 28) u104 104),Z2658,Z2658⟩,⟨Z3713,(R Z7166 u104 104),Z3713,Z3713⟩⟩,⟨⟨(R Z782 u48 48),(R (R Z5278 u48 48) u107 107),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1853,Z5968,Z1853,Z1853⟩,⟨(R u120 Z2857 120),Z6723,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R Z4059 u90 90),(R Z7470 u80 80),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4447,(R Z7752 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),Z5433,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2194,(R Z6198 u31 31),Z2194,Z2194⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z6845 u28 28),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4935,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1427,(R Z5575 u93 93),Z1427,Z1427⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6418,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3550,(R Z7002 u31 31),Z3550,Z3550⟩⟩,⟨⟨Z605,Z5047,Z605,Z605⟩,⟨Z1753,(R Z5770 u48 48),Z1753,Z1753⟩,⟨(R u20 Z2682 20),(R Z6596 u31 31),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3757,(R Z7259 u31 31),Z3757,Z3757⟩⟩,⟨⟨(R u20 (R u18 Z868 18) 20),(R (R Z5319 u90 90) u109 109),(R u20 (R u18 Z868 18) 20),(R u20 (R u18 Z868 18) 20)⟩,⟨Z1897,Z6004,Z1897,Z1897⟩,⟨(R (R u57 Z2948 57) u61 61),Z6742,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z4115,(R Z7589 u28 28),Z4115,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4248,Z7621,(R u1 Z11 1)⟩,⟨(R u20 (R u18 Z974 18) 20),(R Z5347 u90 90),(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨(R u7 Z1993 7),Z6050,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6769 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z268,(R (R Z4590 u107 107) u109 109),(R Z7780 u31 31),Z268⟩,⟨(R u120 Z1217 120),(R (R Z5481 u48 48) u109 109),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u76 Z2281 76),Z6248,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3355,(R Z6869 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z431 65),(R Z4966 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5627 u109 109),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u18 Z2567 18),(R Z6474 u104 104),(R u18 Z2567 18),(R u18 Z2567 18)⟩,⟨Z3615,(R (R Z7073 u31 31) u80 80),Z3615,Z3615⟩⟩,⟨⟨(R Z677 u30 30),(R Z5223 u93 93),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1816 u107 107),(R Z5812 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2735,(R Z6654 u104 104),Z2735,Z2735⟩,⟨Z3839,(R Z7354 u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4292 u90 90),(R (R Z7688 u28 28) u31 31),(R u65 Z28 65)⟩,⟨Z1050,(R Z5378 u90 90),Z1050,Z1050⟩,⟨Z2083,Z6106,Z2083,Z2083⟩,⟨(R u121 Z3048 121),Z6807,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4650 u48 48),Z7828,(R u7 Z305 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5517 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2321 u61 61),Z6292,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3420,(R Z6896 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R Z491 u90 90),Z4992,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u1 Z1672 1),Z5667,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2635,Z6518,Z2635,Z2635⟩,⟨Z3666,Z7145,Z3666,Z3666⟩⟩,⟨⟨(R u7 Z720 7),(R Z5250 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1832,Z5855,Z1832,Z1832⟩,⟨(R (R Z2795 u38 38) u56 56),Z6704,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,⟨Z3877,(R (R Z7414 u31 31) u80 80),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4396 u48 48) u93 93),(R (R Z7740 u28 28) u31 31),(R u1 Z44 1)⟩,⟨Z1105,(R (R Z5401 u48 48) u90 90),Z1105,Z1105⟩,⟨Z2162,Z6162,Z2162,Z2162⟩,⟨(R u62 Z3188 62),Z6831,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4715,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1376,(R (R Z5555 u93 93) u107 107),Z1376,Z1376⟩,⟨(R Z2423 u48 48),(R Z6340 u80 80),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3472,(R Z6939 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5029 u48 48) u109 109),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1726,Z5696,Z1726,Z1726⟩,⟨Z2663,(R Z6562 u28 28),Z2663,Z2663⟩,⟨Z3721,(R Z7196 u80 80),Z3721,Z3721⟩⟩,⟨⟨(R u18 (R u1 Z817 1) 18),(R Z5288 u109 109),(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨Z1860,Z5980,Z1860,Z1860⟩,⟨(R u120 Z2911 120),Z6727,(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z4074,(R Z7477 u80 80),Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4478 u107 107),(R Z7756 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1161 71),Z5444,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2202,Z6206,Z2202,Z2202⟩,⟨Z3320,(R Z6850 u31 31),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z363 71),(R Z4942 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1464,Z5588,Z1464,Z1464⟩,⟨(R u57 Z2518 57),(R Z6430 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3568,Z7018,Z3568,Z3568⟩⟩,⟨⟨Z618,(R (R Z5194 u90 90) u93 93),Z618,Z618⟩,⟨Z1758,Z5781,Z1758,Z1758⟩,⟨Z2694,(R Z6610 u104 104),Z2694,Z2694⟩,⟨Z3782,(R Z7278 u104 104),Z3782,Z3782⟩⟩,⟨⟨(R u20 (R u18 Z878 18) 20),(R Z5323 u90 90),(R u20 (R u18 Z878 18) 20),(R u20 (R u18 Z878 18) 20)⟩,⟨(R u102 Z1955 102),(R Z6012 u104 104),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z2952 121),Z6746,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4195,(R Z7593 u28 28),Z4195,Z4195⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4263 u90 90),Z7627,(R u1 Z16 1)⟩,⟨(R u20 (R u18 Z982 18) 20),(R (R Z5354 u90 90) u107 107),(R u20 (R u18 Z982 18) 20),(R u20 (R u18 Z982 18) 20)⟩,⟨(R u71 Z2016 71),(R Z6068 u31 31),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,Z6773,Z3018,Z3018⟩⟩,⟨⟨(R Z272 u38 38),(R Z4602 u107 107),(R Z7786 u31 31),(R Z272 u38 38)⟩,⟨(R u120 Z1228 120),(R Z5486 u109 109),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2285,(R Z6258 u31 31),Z2285,Z2285⟩,⟨Z3375,(R Z6875 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z459,(R Z4974 u93 93),Z459,Z459⟩,⟨Z1633,(R Z5633 u48 48),Z1633,Z1633⟩,⟨Z2581,Z6486,Z2581,Z2581⟩,⟨Z3632,(R Z7097 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z695,(R Z5229 u93 93),Z695,Z695⟩,⟨Z1820,(R (R Z5821 u48 48) u109 109),Z1820,Z1820⟩,⟨(R Z2743 u61 61),(R Z6674 u104 104),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3859,(R Z7359 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4307 u90 90),(R Z7699 u31 31),(R u65 Z32 65)⟩,⟨(R Z1073 u93 93),(R (R Z5384 u90 90) u107 107),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u57 Z2097 57),Z6122,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3092 u64 64),Z6811,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4666 u48 48),(R Z7835 u104 104),(R u7 Z317 7)⟩,⟨Z1355,(R (R Z5525 u48 48) u93 93),Z1355,Z1355⟩,⟨(R u62 Z2367 62),(R Z6304 u80 80),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3427,(R Z6912 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R Z517 u12 12),Z4996,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u65 Z1692 65),(R Z5674 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2645,(R (R Z6534 u28 28) u31 31),Z2645,Z2645⟩,⟨Z3691,Z7154,Z3691,Z3691⟩⟩,⟨⟨(R u71 Z746 71),(R Z5268 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1836,Z5954,Z1836,Z1836⟩,⟨(R u63 Z2839 63),Z6714,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3881,(R Z7428 u80 80),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4407 u93 93),(R Z7744 u28 28),(R u65 Z65 65)⟩,⟨(R (R Z1125 u82 82) u118 118),(R Z5408 u90 90),(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨Z2173,(R Z6176 u80 80),Z2173,Z2173⟩,⟨(R u126 Z3199 126),Z6835,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z334,Z4925,Z334,Z334⟩,⟨Z1386,(R (R Z5562 u93 93) u109 109),Z1386,Z1386⟩,⟨(R (R Z2451 u109 109) u127 127),Z6402,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3503,Z6965,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z592 76),(R Z5034 u109 109),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u102 Z1739 102),(R Z5755 u107 107),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2668,(R Z6572 u31 31),Z2668,Z2668⟩,⟨Z3733,Z7221,Z3733,Z3733⟩⟩,⟨⟨(R u1 Z828 1),Z5298,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1867 u104 104),Z5988,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),Z6732,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,⟨(R Z4090 u109 109),Z7572,(R Z4090 u109 109),(R Z4090 u109 109)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4494,(R (R Z7761 u28 28) u104 104),(R u76 Z185 76)⟩,⟨(R u71 Z1169 71),Z5449,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2209,(R Z6216 u104 104),Z2209,Z2209⟩,⟨Z3325,(R Z6854 u31 31),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z392 1),(R Z4946 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5608 u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2538 121),Z6440,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3574,Z7046,Z3574,Z3574⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5199 u90 90) u107 107),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1770,(R (R Z5791 u107 107) u109 109),Z1770,Z1770⟩,⟨Z2700,Z6622,Z2700,Z2700⟩,⟨Z3803,(R (R Z7297 u28 28) u80 80),Z3803,Z3803⟩⟩,⟨⟨(R u20 Z924 20),(R (R (R Z5332 u90 90) u93 93) u109 109),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6020,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u121 Z2956 121),Z6751,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4206,(R Z7598 u31 31),Z4206,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4283 u90 90) u109 109),(R Z7654 u31 31),(R u65 Z20 65)⟩,⟨Z1023,(R Z5358 u90 90),Z1023,Z1023⟩,⟨(R u71 Z2022 71),(R Z6082 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),(R (R Z6783 u28 28) u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4622 u48 48) u109 109),(R Z7798 u104 104),(R u102 Z289 102)⟩,⟨(R u57 Z1245 57),(R Z5492 u48 48),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2289 u107 107),Z6266,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3382,Z6879,Z3382,Z3382⟩⟩,⟨⟨(R Z464 u12 12),Z4981,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1654 u128 128),Z5639,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2611 u82 82) u118 118),(R Z6494 u28 28),(R (R Z2611 u82 82) u118 118),(R (R Z2611 u82 82) u118 118)⟩,⟨Z3642,Z7112,Z3642,Z3642⟩⟩,⟨⟨(R Z702 u80 80),(R Z5238 u107 107),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1824,(R Z5828 u109 109),Z1824,Z1824⟩,⟨Z2764,(R Z6684 u104 104),Z2764,Z2764⟩,⟨Z3863,(R Z7367 u31 31),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4342 u48 48),Z7722,(R u1 Z36 1)⟩,⟨(R u18 Z1077 18),(R (R (R Z5390 u48 48) u90 90) u109 109),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z2136,(R Z6134 u31 31),Z2136,Z2136⟩,⟨Z3107,Z6816,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z321 71),Z4676,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1365 u28 28),(R (R Z5542 u93 93) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2390 126),(R (R Z6314 u31 31) u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3443,(R Z6922 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z522 76),(R Z5012 u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1701 65),(R (R Z5680 u48 48) u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,(R Z6544 u28 28),Z2651,Z2651⟩,⟨Z3707,Z7160,Z3707,Z3707⟩⟩,⟨⟨(R Z754 u80 80),Z5272,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1846,Z5960,Z1846,Z1846⟩,⟨(R Z2848 u56 56),Z6719,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3886,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z88,(R Z4442 u48 48),(R Z7748 u28 28),Z88⟩,⟨Z1129,(R (R Z5422 u93 93) u107 107),Z1129,Z1129⟩,⟨Z2185,Z6188,Z2185,Z2185⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z6841 u28 28),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4930 u48 48),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1391,(R (R Z5568 u48 48) u93 93),Z1391,Z1391⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6409 u28 28),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3521,(R (R Z6992 u28 28) u31 31),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z596 76),(R Z5040 u48 48),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1746,(R Z5762 u109 109),Z1746,Z1746⟩,⟨(R u20 Z2675 20),(R (R Z6584 u31 31) u104 104),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3741,(R Z7251 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5313 u90 90) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R Z5996 u31 31),Z1871,Z1871⟩,⟨(R u57 Z2941 57),(R Z6738 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4100,(R Z7583 u104 104),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4508,(R Z7769 u31 31),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5466 u48 48),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2244,Z6226,Z2244,Z2244⟩,⟨Z3331,Z6859,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z415 65),(R Z4952 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1547 u90 90) u93 93),Z5612,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u121 Z2547 121),Z6452,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3589,(R Z7058 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z652,(R Z5203 u90 90),Z652,Z652⟩,⟨Z1790,(R (R Z5797 u48 48) u107 107),Z1790,Z1790⟩,⟨(R u120 Z2709 120),(R Z6636 u104 104),(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3816,(R Z7322 u28 28),Z3816,Z3816⟩⟩,⟨⟨Z958,(R (R Z5336 u90 90) u93 93),Z958,Z958⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z6028,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u121 Z2960 121),(R Z6755 u31 31),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4221 u109 109),(R Z7603 u31 31),(R Z4221 u109 109),(R Z4221 u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4232,(R Z7618 u104 104),(R u1 Z5 1)⟩,⟨Z969,(R (R Z5344 u90 90) u109 109),Z969,Z969⟩,⟨(R u7 Z1987 7),Z6040,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6760,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4571,(R (R Z7777 u31 31) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z1199 20),(R (R Z5474 u48 48) u107 107),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z6236 u80 80),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3351,Z6865,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z427 65),Z4960,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5619 u107 107),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2561,Z6466,Z2561,Z2561⟩,⟨Z3596,(R Z7069 u80 80),Z3596,Z3596⟩⟩,⟨⟨Z659,(R Z5215 u48 48),Z659,Z659⟩,⟨(R Z1813 u107 107),(R Z5805 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2725,Z6648,Z2725,Z2725⟩,⟨Z3830,Z7337,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4288 u48 48) u90 90),Z7674,(R u65 Z25 65)⟩,⟨Z1046,(R (R Z5375 u48 48) u90 90),Z1046,Z1046⟩,⟨(R (R (R Z2054 u38 38) u48 48) u56 56),Z6096,(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R (R Z2054 u38 38) u48 48) u56 56)⟩,⟨(R u57 Z3033 57),(R Z6789 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z294,(R Z4636 u109 109),(R Z7823 u104 104),Z294⟩,⟨(R u57 Z1254 57),(R (R Z5513 u93 93) u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2318 u61 61),Z6280,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3390,(R Z6892 u31 31),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z479 76),Z4986,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1659,(R Z5664 u109 109),Z1659,Z1659⟩,⟨Z2623,Z6512,Z2623,Z2623⟩,⟨Z3656,(R Z7131 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u7 Z710 7),Z5243,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1829,(R Z5841 u48 48),Z1829,Z1829⟩,⟨(R u62 Z2777 62),Z6698,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3874,Z7385,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z4387 u93 93) u107 107),(R (R Z7737 u28 28) u31 31),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z1088 18),(R (R Z5397 u48 48) u90 90),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨Z2159,(R Z6150 u104 104),Z2159,Z2159⟩,⟨Z3121,Z6823,Z3121,Z3121⟩⟩,⟨⟨(R u71 Z327 71),Z4702,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1373,(R (R (R Z5551 u93 93) u107 107) u109 109),Z1373,Z1373⟩,⟨Z2412,(R (R Z6330 u80 80) u104 104),Z2412,Z2412⟩,⟨Z3469,(R Z6934 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5022 u48 48) u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1714,(R Z5689 u48 48),Z1714,Z1714⟩,⟨Z2660,(R Z6554 u28 28),Z2660,Z2660⟩,⟨Z3715,(R Z7178 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z5279 u107 107),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1854,(R Z5970 u80 80),Z1854,Z1854⟩,⟨(R u120 Z2858 120),Z6724,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨(R Z4060 u90 90),(R (R Z7474 u80 80) u104 104),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4448,(R Z7753 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5435 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2196,(R Z6200 u31 31),Z2196,Z2196⟩,⟨Z3317,(R Z6846 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z343 7),(R Z4937 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u76 Z1430 76),(R Z5577 u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2507,Z6422,Z2507,Z2507⟩,⟨Z3563,(R Z7003 u31 31),Z3563,Z3563⟩⟩,⟨⟨Z606,Z5049,Z606,Z606⟩,⟨(R u102 Z1755 102),(R Z5772 u48 48),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u20 Z2686 20),(R Z6600 u31 31),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3763,(R Z7261 u31 31),Z3763,Z3763⟩⟩,⟨⟨(R u18 Z873 18),(R (R Z5320 u48 48) u90 90),(R u18 Z873 18),(R u18 Z873 18)⟩,⟨(R u102 Z1900 102),Z6006,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z2949 121),(R Z6743 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4116,(R Z7590 u28 28),Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4259 u90 90) u93 93),Z7622,(R u1 Z12 1)⟩,⟨(R u20 Z976 20),(R Z5348 u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1995 7),Z6052,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6770 u31 31),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4594 u48 48) u107 107),(R (R Z7782 u31 31) u104 104),(R Z269 u38 38)⟩,⟨Z1222,(R Z5482 u109 109),Z1222,Z1222⟩,⟨Z2282,Z6252,Z2282,Z2282⟩,⟨Z3359,Z6871,Z3359,Z3359⟩⟩,⟨⟨Z436,(R Z4967 u93 93),Z436,Z436⟩,⟨Z1606,(R Z5628 u109 109),Z1606,Z1606⟩,⟨Z2572,(R Z6476 u104 104),Z2572,Z2572⟩,⟨Z3616,(R Z7075 u80 80),Z3616,Z3616⟩⟩,⟨⟨Z683,(R Z5225 u93 93),Z683,Z683⟩,⟨(R Z1817 u107 107),(R (R Z5817 u48 48) u109 109),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2738,(R Z6656 u104 104),Z2738,Z2738⟩,⟨Z3840,(R Z7355 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4293 u90 90),(R Z7691 u28 28),(R u65 Z29 65)⟩,⟨Z1056,(R Z5380 u90 90),Z1056,Z1056⟩,⟨(R u57 Z2086 57),Z6108,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3059 121),(R Z6808 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4654 u48 48),Z7830,(R u7 Z306 7)⟩,⟨(R u18 Z1296 18),(R Z5522 u93 93),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2348,(R Z6298 u80 80),Z2348,Z2348⟩,⟨Z3422,(R Z6908 u31 31),Z3422,Z3422⟩⟩,⟨⟨Z493,(R Z4993 u107 107),Z493,Z493⟩,⟨(R u1 Z1677 1),Z5668,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2637,Z6524,Z2637,Z2637⟩,⟨Z3668,(R Z7147 u104 104),Z3668,Z3668⟩⟩,⟨⟨(R u7 Z723 7),(R Z5251 u48 48),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1833,Z5864,Z1833,Z1833⟩,⟨Z2825,Z6708,Z2825,Z2825⟩,⟨Z3878,(R Z7416 u80 80),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4399 u93 93),(R Z7741 u28 28),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1110,(R Z5403 u90 90),Z1110,Z1110⟩,⟨Z2164,Z6164,Z2164,Z2164⟩,⟨(R u62 Z3191 62),Z6832,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4921 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1379,(R (R (R Z5559 u48 48) u93 93) u109 109),Z1379,Z1379⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z6342 u80 80),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3473,(R Z6940 u80 80),Z3473,Z3473⟩⟩,⟨⟨(R u76 Z586 76),(R Z5030 u109 109),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1732,Z5700,Z1732,Z1732⟩,⟨Z2664,(R Z6564 u28 28),Z2664,Z2664⟩,⟨Z3722,(R (R Z7197 u80 80) u104 104),Z3722,Z3722⟩⟩,⟨⟨(R u1 Z823 1),(R Z5290 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1864,Z5982,Z1864,Z1864⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z6729,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,⟨Z4082,Z7567,Z4082,Z4082⟩⟩⟩,⟨⟨⟨Z141,(R Z4484 u109 109),(R Z7758 u28 28),Z141⟩,⟨(R u71 Z1163 71),(R Z5445 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2204,Z6208,Z2204,Z2204⟩,⟨Z3321,(R (R Z6851 u31 31) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4943 u90 90) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5589 u107 107),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u57 Z2521 57),(R Z6432 u104 104),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3569,(R Z7022 u104 104),Z3569,Z3569⟩⟩,⟨⟨Z620,(R Z5195 u90 90),Z620,Z620⟩,⟨Z1762,Z5784,Z1762,Z1762⟩,⟨Z2695,(R Z6612 u104 104),Z2695,Z2695⟩,⟨Z3789,(R Z7283 u104 104),Z3789,Z3789⟩⟩,⟨⟨(R u20 (R u18 Z879 18) 20),(R (R Z5327 u90 90) u93 93),(R u20 (R u18 Z879 18) 20),(R u20 (R u18 Z879 18) 20)⟩,⟨(R u102 Z1957 102),Z6014,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2953 121),Z6747,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4196,(R Z7594 u28 28),Z4196,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4266 u90 90),Z7637,(R u1 Z17 1)⟩,⟨(R u20 (R u18 Z983 18) 20),(R (R Z5355 u90 90) u109 109),(R u20 (R u18 Z983 18) 20),(R u20 (R u18 Z983 18) 20)⟩,⟨(R u71 Z2018 71),Z6074,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6774 u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4603 u107 107),(R (R Z7787 u31 31) u104 104),(R Z273 u38 38)⟩,⟨(R Z1229 u84 84),(R Z5488 u48 48),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u76 Z2286 76),(R Z6260 u31 31),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3376,(R Z6876 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z460,(R Z4975 u93 93),Z460,Z460⟩,⟨Z1634,(R Z5634 u48 48),Z1634,Z1634⟩,⟨Z2589,Z6488,Z2589,Z2589⟩,⟨Z3633,Z7100,Z3633,Z3633⟩⟩,⟨⟨(R Z699 u80 80),(R Z5231 u93 93),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1821,(R Z5823 u109 109),Z1821,Z1821⟩,⟨(R Z2744 u61 61),(R Z6678 u104 104),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3860,(R Z7363 u31 31),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4308 u90 90),(R Z7701 u31 31),(R u65 Z33 65)⟩,⟨(R Z1074 u93 93),(R (R Z5385 u90 90) u107 107),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u121 Z2117 121),Z6124,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6812,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4667 u48 48),(R Z7836 u104 104),(R u71 Z318 71)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5526 u93 93),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6308 u80 80),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3428,Z6919,Z3428,Z3428⟩⟩,⟨⟨(R Z518 u12 12),Z4997,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1694 65),(R Z5675 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2646,(R (R Z6536 u28 28) u31 31),Z2646,Z2646⟩,⟨Z3692,Z7156,Z3692,Z3692⟩⟩,⟨⟨(R u71 Z748 71),(R Z5269 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1837,Z5956,Z1837,Z1837⟩,⟨(R u63 Z2840 63),Z6715,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3882,(R Z7438 u80 80),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4408 u93 93),(R Z7745 u28 28),(R u65 Z66 65)⟩,⟨(R Z1126 u118 118),(R Z5410 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2177,Z6182,Z2177,Z2177⟩,⟨(R u126 Z3205 126),Z6837,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4927,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1388,(R (R Z5564 u93 93) u109 109),Z1388,Z1388⟩,⟨(R (R Z2452 u107 107) u127 127),Z6404,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3505,(R Z6966 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5036 u48 48),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1740,(R Z5757 u107 107),Z1740,Z1740⟩,⟨Z2669,(R Z6576 u31 31),Z2669,Z2669⟩,⟨Z3735,(R Z7222 u104 104),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z849 65),Z5301,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1868,(R Z5990 u28 28),Z1868,Z1868⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z6733 u80 80),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,⟨(R Z4091 u109 109),(R Z7578 u28 28),(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4495,(R (R Z7762 u28 28) u104 104),(R Z190 u84 84)⟩,⟨(R u71 Z1171 71),Z5452,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2210,Z6218,Z2210,Z2210⟩,⟨Z3326,(R Z6855 u31 31),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z396 1),(R Z4947 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u126 Z1541 126),(R Z5609 u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2541 121),Z6444,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,(R Z7048 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z5200 u90 90) u109 109),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1773,(R (R Z5792 u107 107) u109 109),Z1773,Z1773⟩,⟨(R u120 Z2703 120),Z6628,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3805,(R (R Z7298 u31 31) u80 80),Z3805,Z3805⟩⟩,⟨⟨(R u20 Z926 20),(R (R (R Z5333 u48 48) u90 90) u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6022,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u121 Z2957 121),Z6752,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4216,(R Z7599 u31 31),Z4216,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4284 u90 90) u109 109),(R Z7656 u31 31),(R u65 Z21 65)⟩,⟨Z1027,(R Z5359 u90 90),Z1027,Z1027⟩,⟨(R u71 Z2023 71),(R Z6084 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6785 u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z290,(R (R Z4623 u48 48) u109 109),Z7799,Z290⟩,⟨(R u57 Z1248 57),Z5494,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2299,Z6268,Z2299,Z2299⟩,⟨Z3384,Z6881,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z467 76),(R Z4982 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5641,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2612 u82 82) u118 118),(R Z6496 u28 28),(R (R Z2612 u82 82) u118 118),(R (R Z2612 u82 82) u118 118)⟩,⟨Z3644,Z7121,Z3644,Z3644⟩⟩,⟨⟨Z703,(R Z5239 u109 109),Z703,Z703⟩,⟨Z1825,(R Z5830 u109 109),Z1825,Z1825⟩,⟨(R Z2766 u118 118),(R Z6686 u104 104),(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3864,Z7370,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4352,(R (R Z7733 u28 28) u31 31),(R u1 Z37 1)⟩,⟨Z1079,(R (R Z5391 u90 90) u109 109),Z1079,Z1079⟩,⟨Z2141,(R Z6136 u31 31),Z2141,Z2141⟩,⟨Z3117,Z6818,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z322 71),Z4679,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z5543 u93 93) u109 109),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R (R Z6316 u31 31) u80 80),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3446,(R Z6923 u31 31),Z3446,Z3446⟩⟩,⟨⟨(R u76 Z525 76),(R Z5014 u48 48),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u65 Z1703 65),(R Z5681 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,(R Z6546 u28 28),Z2652,Z2652⟩,⟨Z3708,Z7162,Z3708,Z3708⟩⟩,⟨⟨Z772,Z5273,Z772,Z772⟩,⟨Z1847,Z5962,Z1847,Z1847⟩,⟨(R u120 Z2852 120),Z6720,(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3923,(R (R Z7455 u31 31) u80 80),Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4443 u48 48),(R (R Z7749 u28 28) u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5423 u93 93) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2186,Z6192,Z2186,Z2186⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6842 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4931,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1392,(R (R Z5570 u48 48) u93 93),Z1392,Z1392⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6410 u28 28),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3522,(R Z6994 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z5042,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u102 Z1749 102),(R Z5766 u109 109),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u20 Z2676 20),(R Z6586 u31 31),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3742,(R (R Z7252 u28 28) u104 104),Z3742,Z3742⟩⟩,⟨⟨(R u65 Z856 65),(R Z5315 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1893 u38 38),Z5998,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2945 57),(R Z6739 u31 31),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4102,Z7584,Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4554 u107 107),(R (R Z7771 u31 31) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,Z5467,Z1182,Z1182⟩,⟨Z2245,Z6228,Z2245,Z2245⟩,⟨Z3333,Z6861,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z418 65),Z4956,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1584,Z5613,Z1584,Z1584⟩,⟨(R u121 Z2548 121),(R Z6454 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,(R Z7059 u31 31),Z3591,Z3591⟩⟩,⟨⟨Z653,(R Z5206 u90 90),Z653,Z653⟩,⟨Z1791,(R (R Z5798 u48 48) u107 107),Z1791,Z1791⟩,⟨(R Z2716 u84 84),Z6638,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3817,Z7325,Z3817,Z3817⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5338 u90 90) u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1977,Z6030,Z1977,Z1977⟩,⟨(R u121 Z2961 121),Z6756,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4224 u109 109),(R Z7607 u104 104),(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4245,Z7619,(R u1 Z6 1)⟩,⟨(R u20 (R u18 Z971 18) 20),(R (R Z5345 u48 48) u90 90),(R u20 (R u18 Z971 18) 20),(R u20 (R u18 Z971 18) 20)⟩,⟨(R u7 Z1990 7),(R Z6042 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6762,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4583,(R Z7778 u31 31),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1206 u56 56),(R Z5475 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2279,Z6242,Z2279,Z2279⟩,⟨Z3352,Z6866,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z428 65),Z4961,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5625 u48 48) u109 109),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2563,Z6468,Z2563,Z2563⟩,⟨Z3613,(R Z7070 u80 80),Z3613,Z3613⟩⟩,⟨⟨Z663,Z5216,Z663,Z663⟩,⟨Z1814,(R Z5807 u107 107),Z1814,Z1814⟩,⟨Z2729,Z6650,Z2729,Z2729⟩,⟨Z3833,Z7346,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4289 u90 90),Z7675,(R u65 Z26 65)⟩,⟨Z1047,(R Z5376 u90 90),Z1047,Z1047⟩,⟨(R (R Z2055 u48 48) u56 56),Z6100,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z3034 57),(R Z6791 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4643 u109 109),(R Z7825 u104 104),(R u7 Z302 7)⟩,⟨(R u121 Z1276 121),(R (R Z5514 u48 48) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2319 u61 61),Z6284,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3413,Z6894,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z481 76),Z4987,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u1 Z1663 1),(R Z5665 u48 48),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,(R Z6514 u104 104),Z2632,Z2632⟩,⟨Z3658,(R (R Z7132 u28 28) u104 104),Z3658,Z3658⟩⟩,⟨⟨(R u7 Z714 7),Z5248,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1830,(R Z5845 u48 48),Z1830,Z1830⟩,⟨(R u62 Z2781 62),Z6700,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3875,Z7386,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4391 u93 93) u109 109),(R (R Z7738 u28 28) u31 31),(R u1 Z42 1)⟩,⟨(R u18 Z1095 18),(R (R Z5398 u48 48) u90 90),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2160,Z6154,Z2160,Z2160⟩,⟨(R Z3123 u128 128),(R Z6824 u104 104),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4703,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1374,(R (R (R Z5552 u48 48) u93 93) u107 107),Z1374,Z1374⟩,⟨(R u63 Z2413 63),(R (R Z6332 u80 80) u104 104),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3470,(R (R Z6936 u28 28) u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z580 76),(R Z5023 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1715,(R Z5691 u48 48),Z1715,Z1715⟩,⟨Z2661,(R Z6558 u28 28),Z2661,Z2661⟩,⟨Z3716,Z7182,Z3716,Z3716⟩⟩,⟨⟨Z811,(R (R Z5285 u48 48) u109 109),Z811,Z811⟩,⟨Z1858,(R Z5972 u80 80),Z1858,Z1858⟩,⟨Z2863,Z6725,Z2863,Z2863⟩,⟨Z4061,(R Z7475 u80 80),Z4061,Z4061⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4452,(R (R Z7754 u28 28) u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1148 7),Z5437,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2198,Z6202,Z2198,Z2198⟩,⟨Z3318,(R Z6848 u31 31),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z344 7),(R Z4939 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u76 Z1439 76),(R Z5579 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u57 Z2509 57),Z6424,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,(R Z7006 u31 31),Z3564,Z3564⟩⟩,⟨⟨Z609,Z5052,Z609,Z609⟩,⟨(R u102 Z1756 102),Z5775,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2687 u56 56),Z6602,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3776,(R Z7262 u31 31),Z3776,Z3776⟩⟩,⟨⟨(R u20 (R u18 Z875 18) 20),(R Z5321 u90 90),(R u20 (R u18 Z875 18) 20),(R u20 (R u18 Z875 18) 20)⟩,⟨(R u102 Z1903 102),Z6008,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2950 121),Z6744,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4191 u90 90),(R Z7591 u28 28),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4260 u90 90) u93 93),(R Z7623 u104 104),(R u1 Z14 1)⟩,⟨(R u20 Z977 20),(R Z5350 u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u7 Z1996 7),Z6056,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6771,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4595 u48 48) u107 107),(R Z7783 u31 31),(R Z270 u38 38)⟩,⟨(R u120 Z1223 120),(R Z5483 u109 109),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u76 Z2283 76),(R Z6254 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3372,Z6873,Z3372,Z3372⟩⟩,⟨⟨Z440,(R (R Z4972 u48 48) u93 93),Z440,Z440⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z5630 u109 109),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u18 Z2576 18),Z6478,(R u18 Z2576 18),(R u18 Z2576 18)⟩,⟨Z3619,(R Z7076 u80 80),Z3619,Z3619⟩⟩,⟨⟨Z685,(R (R Z5227 u93 93) u109 109),Z685,Z685⟩,⟨Z1818,(R (R Z5818 u48 48) u109 109),Z1818,Z1818⟩,⟨(R Z2740 u61 61),Z6664,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3854,(R Z7356 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4294 u90 90),(R (R Z7692 u28 28) u104 104),(R u65 Z30 65)⟩,⟨(R Z1070 u93 93),(R (R (R Z5382 u90 90) u107 107) u109 109),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2089 57),(R Z6112 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6809 u31 31),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4655 u48 48),(R Z7833 u104 104),(R u7 Z310 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5523 u93 93) u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2354 62),(R Z6300 u80 80),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3424,Z6910,Z3424,Z3424⟩⟩,⟨⟨(R Z514 u12 12),(R Z4994 u109 109),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u1 Z1678 1),Z5670,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2642,Z6528,Z2642,Z2642⟩,⟨Z3689,Z7152,Z3689,Z3689⟩⟩,⟨⟨(R u71 Z742 71),Z5252,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1834,Z5886,Z1834,Z1834⟩,⟨(R u63 Z2836 63),Z6712,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3879,(R Z7417 u80 80),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4400 u93 93),(R Z7742 u28 28),(R u65 Z62 65)⟩,⟨Z1116,(R Z5404 u90 90),Z1116,Z1116⟩,⟨Z2166,Z6168,Z2166,Z2166⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z6833,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4922,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1384,(R (R Z5560 u93 93) u109 109),Z1384,Z1384⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z6344 u80 80),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3475,(R Z6961 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u76 Z587 76),(R Z5031 u109 109),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1734 u38 38),Z5703,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2665,(R Z6566 u28 28),Z2665,Z2665⟩,⟨Z3725,(R Z7217 u28 28),Z3725,Z3725⟩⟩,⟨⟨(R u1 Z825 1),(R Z5292 u48 48),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1865 u104 104),Z5984,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6730,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨(R Z4086 u107 107),(R Z7568 u28 28),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4486 u48 48),(R (R Z7759 u28 28) u104 104),(R Z163 u12 12)⟩,⟨(R u71 Z1165 71),(R Z5447 u48 48),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,Z6212,Z2207,Z2207⟩,⟨Z3323,(R Z6852 u31 31),Z3323,Z3323⟩⟩,⟨⟨Z387,(R (R Z4944 u90 90) u109 109),Z387,Z387⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5591 u48 48),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u57 Z2522 57),Z6434,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3570,Z7024,Z3570,Z3570⟩⟩,⟨⟨Z621,(R Z5196 u90 90),Z621,Z621⟩,⟨Z1765,(R (R (R Z5789 u48 48) u107 107) u109 109),Z1765,Z1765⟩,⟨(R u120 Z2697 120),Z6614,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3792,(R Z7294 u80 80),Z3792,Z3792⟩⟩,⟨⟨(R u18 Z882 18),(R (R Z5328 u90 90) u93 93),(R u18 Z882 18),(R u18 Z882 18)⟩,⟨(R u102 Z1959 102),Z6016,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z2954 121),Z6748,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4199 u93 93),(R Z7595 u28 28),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4275 u90 90),(R Z7646 u28 28),(R u1 Z18 1)⟩,⟨(R u20 (R u18 Z986 18) 20),(R (R Z5356 u48 48) u90 90),(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨(R u71 Z2019 71),Z6076,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),(R Z6780 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z287,(R Z4614 u107 107),(R (R Z7788 u31 31) u104 104),Z287⟩,⟨(R u57 Z1239 57),(R Z5489 u48 48),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2287 76),Z6262,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3378,(R Z6877 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R Z461 u12 12),(R Z4977 u93 93),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1637,(R Z5636 u48 48),Z1637,Z1637⟩,⟨(R Z2607 u118 118),Z6490,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3635,Z7101,Z3635,Z3635⟩⟩,⟨⟨(R Z700 u80 80),(R Z5233 u93 93),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1822,(R Z5824 u109 109),Z1822,Z1822⟩,⟨(R Z2745 u61 61),(R Z6680 u104 104),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3861,(R Z7364 u31 31),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4322,(R Z7718 u104 104),(R u65 Z34 65)⟩,⟨(R Z1075 u93 93),(R (R Z5386 u90 90) u107 107),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u121 Z2119 121),(R Z6130 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6813 u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4668 u48 48),(R Z7844 u104 104),(R u71 Z319 71)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5528 u93 93),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u126 Z2386 126),(R (R Z6310 u28 28) u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3430,Z6920,Z3430,Z3430⟩⟩,⟨⟨Z519,Z4998,Z519,Z519⟩,⟨(R u65 Z1698 65),(R Z5676 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2647,(R Z6538 u28 28),Z2647,Z2647⟩,⟨Z3694,Z7157,Z3694,Z3694⟩⟩,⟨⟨(R u71 Z749 71),(R Z5270 u48 48),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1838,Z5957,Z1838,Z1838⟩,⟨(R u63 Z2842 63),(R Z6716 u80 80),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3883,(R (R Z7446 u28 28) u80 80),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4415 u93 93),(R Z7746 u28 28),(R u65 Z68 65)⟩,⟨(R (R Z1127 u82 82) u118 118),(R Z5413 u90 90),(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨Z2180,Z6184,Z2180,Z2180⟩,⟨(R u126 Z3206 126),(R (R Z6839 u28 28) u31 31),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4928 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1389,(R (R Z5566 u48 48) u93 93),Z1389,Z1389⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6406,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3517,Z6976,Z3517,Z3517⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5037 u48 48),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u102 Z1743 102),(R Z5759 u107 107),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u20 Z2670 20),(R Z6580 u31 31),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3737,Z7231,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z851 65),Z5305,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1869 u104 104),(R Z5992 u28 28),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u57 Z2939 57),Z6735,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4094 u48 48),Z7581,(R Z4094 u48 48),(R Z4094 u48 48)⟩⟩⟩,⟨⟨⟨Z194,Z4496,(R Z7763 u28 28),Z194⟩,⟨(R u71 Z1172 71),(R Z5464 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2213,Z6222,Z2213,Z2213⟩,⟨Z3327,Z6856,Z3327,Z3327⟩⟩,⟨⟨(R u1 Z398 1),(R Z4948 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1542 126),(R Z5610 u48 48),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2542 121),Z6446,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3577,Z7055,Z3577,Z3577⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5201 u48 48) u90 90),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1787,(R (R Z5794 u107 107) u109 109),Z1787,Z1787⟩,⟨(R u120 Z2704 120),Z6632,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3806,(R Z7300 u80 80),Z3806,Z3806⟩⟩,⟨⟨Z928,(R (R Z5334 u90 90) u93 93),Z928,Z928⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6024,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u121 Z2958 121),Z6753,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4219 u107 107),(R Z7601 u31 31),(R Z4219 u107 107),(R Z4219 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4285 u48 48) u90 90),Z7667,(R u65 Z22 65)⟩,⟨Z1032,(R Z5361 u90 90),Z1032,Z1032⟩,⟨(R Z2024 u104 104),Z6086,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6786 u80 80),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4624 u48 48) u109 109),(R Z7808 u104 104),(R u102 Z291 102)⟩,⟨(R u57 Z1250 57),Z5495,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2308,Z6272,Z2308,Z2308⟩,⟨Z3385,Z6888,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z470 76),(R Z4983 u109 109),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5645,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2613,(R Z6500 u31 31),Z2613,Z2613⟩,⟨Z3645,Z7122,Z3645,Z3645⟩⟩,⟨⟨(R Z704 u80 80),(R Z5240 u48 48),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1826,(R Z5833 u109 109),Z1826,Z1826⟩,⟨(R Z2767 u118 118),(R Z6688 u104 104),(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3866,Z7377,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4355,(R (R Z7734 u28 28) u31 31),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1080,(R (R Z5392 u90 90) u109 109),Z1080,Z1080⟩,⟨Z2151,Z6142,Z2151,Z2151⟩,⟨(R Z3118 u128 128),(R Z6819 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z4687,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1368,(R (R Z5544 u48 48) u93 93),Z1368,Z1368⟩,⟨(R u126 Z2393 126),(R Z6322 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3447,Z6925,Z3447,Z3447⟩⟩,⟨⟨(R Z545 u107 107),Z5015,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u65 Z1704 65),(R Z5685 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,(R Z6548 u28 28),Z2656,Z2656⟩,⟨Z3710,(R Z7163 u104 104),Z3710,Z3710⟩⟩,⟨⟨(R Z779 u12 12),Z5275,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1848,Z5964,Z1848,Z1848⟩,⟨(R u120 Z2854 120),(R Z6721 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨(R Z3947 u48 48),(R (R Z7458 u31 31) u80 80),(R Z3947 u48 48),(R Z3947 u48 48)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4445,(R Z7750 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5424 u48 48) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2187,(R Z6194 u28 28),Z2187,Z2187⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z6843 u28 28) u104 104),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4932,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1393,(R Z5572 u93 93),Z1393,Z1393⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6412 u28 28),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3524,(R Z6995 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5043,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u102 Z1750 102),(R Z5768 u48 48),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2680,(R Z6588 u31 31),Z2680,Z2680⟩,⟨Z3754,(R Z7254 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R Z859 u82 82),(R Z5317 u90 90),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R Z1894 u38 38),Z6001,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2946 57),Z6740,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4108,Z7586,Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4555 u107 107),(R Z7772 u31 31),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z1187 20),Z5468,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2250,Z6230,Z2250,Z2250⟩,⟨Z3337,Z6862,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z421 65),(R Z4957 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1585,Z5615,Z1585,Z1585⟩,⟨(R u121 Z2550 121),(R Z6456 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3593,Z7061,Z3593,Z3593⟩⟩,⟨⟨Z654,Z5210,Z654,Z654⟩,⟨Z1792,(R (R Z5800 u48 48) u107 107),Z1792,Z1792⟩,⟨Z2719,Z6642,Z2719,Z2719⟩,⟨Z3823,Z7326,Z3823,Z3823⟩⟩,⟨⟨(R Z966 u84 84),(R Z5340 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1981 7),Z6032,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),Z6757,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4226 u48 48),(R Z7613 u104 104),(R Z4226 u48 48),(R Z4226 u48 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4247,Z7620,(R u1 Z7 1)⟩,⟨(R u20 (R u18 Z973 18) 20),(R Z5346 u90 90),(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨(R u7 Z1992 7),(R Z6044 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6764 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z247,Z4584,(R Z7779 u31 31),Z247⟩,⟨(R u120 Z1212 120),(R Z5477 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2280,Z6244,Z2280,Z2280⟩,⟨Z3353,Z6867,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z430 65),Z4962,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1604 u127 127),(R Z5626 u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2566,Z6472,Z2566,Z2566⟩,⟨Z3614,(R (R Z7072 u28 28) u80 80),Z3614,Z3614⟩⟩,⟨⟨Z665,Z5218,Z665,Z665⟩,⟨(R Z1815 u107 107),(R Z5809 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2732,Z6652,Z2732,Z2732⟩,⟨Z3835,Z7347,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4291 u90 90),Z7677,(R u65 Z27 65)⟩,⟨Z1049,(R Z5377 u90 90),Z1049,Z1049⟩,⟨(R (R (R Z2056 u38 38) u48 48) u56 56),Z6102,(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R (R Z2056 u38 38) u48 48) u56 56)⟩,⟨(R u121 Z3046 121),Z6806,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4644 u109 109),Z7827,(R u7 Z304 7)⟩,⟨(R u121 Z1277 121),(R Z5515 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2320 u61 61),Z6288,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3415,Z6895,Z3415,Z3415⟩⟩,⟨⟨Z484,Z4989,Z484,Z484⟩,⟨(R u1 Z1666 1),Z5666,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2634,(R Z6516 u104 104),Z2634,Z2634⟩,⟨Z3663,(R Z7139 u31 31),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z716 7),(R Z5249 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1831,(R Z5848 u48 48),Z1831,Z1831⟩,⟨(R u62 Z2790 62),Z6702,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3876,(R (R Z7413 u28 28) u80 80),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z4392 u93 93) u109 109),(R (R Z7739 u28 28) u31 31),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1104,(R (R Z5399 u48 48) u90 90),Z1104,Z1104⟩,⟨Z2161,Z6160,Z2161,Z2161⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6829 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4704,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1375,(R (R Z5553 u93 93) u107 107),Z1375,Z1375⟩,⟨(R u63 Z2415 63),(R Z6334 u80 80),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3471,(R (R Z6937 u31 31) u80 80),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z581 76),(R Z5027 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1720,Z5693,Z1720,Z1720⟩,⟨Z2662,(R Z6560 u28 28),Z2662,Z2662⟩,⟨Z3718,(R Z7183 u104 104),Z3718,Z3718⟩⟩,⟨⟨(R u18 (R u1 Z814 1) 18),(R Z5286 u109 109),(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨Z1859,Z5978,Z1859,Z1859⟩,⟨(R Z2877 u127 127),(R Z6726 u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨(R Z4067 u93 93),(R Z7476 u80 80),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4474,(R Z7755 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1158 71),Z5439,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2200,Z6204,Z2200,Z2200⟩,⟨Z3319,(R Z6849 u31 31),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z361 71),(R Z4940 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5582 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2512 57),Z6428,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3566,(R Z7007 u31 31),Z3566,Z3566⟩⟩,⟨⟨Z615,(R Z5193 u90 90),Z615,Z615⟩,⟨(R u102 Z1757 102),Z5777,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u120 Z2693 120),Z6604,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3778,(R Z7267 u104 104),Z3778,Z3778⟩⟩,⟨⟨(R u20 (R u18 Z877 18) 20),(R Z5322 u90 90),(R u20 (R u18 Z877 18) 20),(R u20 (R u18 Z877 18) 20)⟩,⟨(R Z1923 u109 109),(R Z6010 u104 104),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u121 Z2951 121),Z6745,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4192 u90 90),(R (R Z7592 u28 28) u104 104),(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4262 u90 90),(R Z7625 u104 104),(R u1 Z15 1)⟩,⟨(R u20 Z980 20),(R Z5353 u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1997 7),(R Z6062 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6772,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4596 u48 48) u107 107),(R Z7785 u31 31),(R Z271 u38 38)⟩,⟨(R u120 Z1224 120),(R Z5484 u109 109),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u76 Z2284 76),(R Z6256 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3373,(R Z6874 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z450,(R Z4973 u93 93),Z450,Z450⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5632 u48 48),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u18 Z2579 18),Z6484,(R u18 Z2579 18),(R u18 Z2579 18)⟩,⟨Z3620,(R (R Z7077 u80 80) u104 104),Z3620,Z3620⟩⟩,⟨⟨Z686,(R (R Z5228 u48 48) u93 93),Z686,Z686⟩,⟨Z1819,(R (R Z5819 u48 48) u109 109),Z1819,Z1819⟩,⟨(R Z2741 u61 61),Z6672,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3858,(R (R Z7357 u28 28) u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4295 u90 90),(R Z7693 u28 28),(R u65 Z31 65)⟩,⟨Z1072,(R (R (R Z5383 u48 48) u90 90) u107 107),Z1072,Z1072⟩,⟨(R u57 Z2095 57),Z6118,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,Z6810,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z316 7),(R Z4659 u48 48),(R Z7834 u104 104),(R u7 Z316 7)⟩,⟨Z1341,(R (R Z5524 u93 93) u109 109),Z1341,Z1341⟩,⟨(R u62 Z2358 62),(R Z6302 u80 80),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3425,Z6911,Z3425,Z3425⟩⟩,⟨⟨(R Z515 u12 12),(R Z4995 u48 48),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1689 65),(R (R Z5673 u48 48) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2643,Z6532,Z2643,Z2643⟩,⟨Z3690,(R Z7153 u104 104),Z3690,Z3690⟩⟩,⟨⟨(R u71 Z745 71),Z5256,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1835,(R Z5918 u31 31),Z1835,Z1835⟩,⟨Z2837,Z6713,Z2837,Z2837⟩,⟨Z3880,(R (R Z7418 u80 80) u104 104),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4403 u93 93),(R (R Z7743 u28 28) u104 104),(R u65 Z63 65)⟩,⟨(R (R Z1124 u82 82) u118 118),(R Z5406 u90 90),(R (R Z1124 u82 82) u118 118),(R (R Z1124 u82 82) u118 118)⟩,⟨Z2171,Z6172,Z2171,Z2171⟩,⟨(R u126 Z3198 126),(R Z6834 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4923 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1385,(R (R Z5561 u93 93) u109 109),Z1385,Z1385⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z6348 u80 80),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3501,Z6964,Z3501,Z3501⟩⟩,⟨⟨(R u76 Z588 76),(R Z5032 u109 109),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1738 u38 38),(R (R Z5754 u48 48) u107 107),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2666,(R Z6568 u28 28),Z2666,Z2666⟩,⟨Z3729,(R Z7218 u31 31),Z3729,Z3729⟩⟩,⟨⟨(R u1 Z827 1),(R Z5296 u48 48),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1866 u104 104),Z5986,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z6731,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,⟨(R Z4087 u107 107),(R Z7569 u31 31),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4490,(R (R Z7760 u28 28) u104 104),(R u76 Z182 76)⟩,⟨(R u71 Z1167 71),Z5448,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2208,(R Z6214 u104 104),Z2208,Z2208⟩,⟨Z3324,(R Z6853 u31 31),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4945 u48 48) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5592,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u121 Z2535 121),Z6438,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3572,(R Z7027 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z626,(R Z5198 u90 90),Z626,Z626⟩,⟨Z1767,(R (R Z5790 u107 107) u109 109),Z1767,Z1767⟩,⟨(R u120 Z2698 120),Z6620,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3795,(R Z7295 u80 80),Z3795,Z3795⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z5330 u90 90) u93 93),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u102 Z1968 102),Z6018,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 Z2955 121),(R Z6749 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4200 u93 93),(R Z7596 u28 28),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4278 u90 90) u107 107),(R Z7648 u28 28),(R u65 Z19 65)⟩,⟨(R u20 Z989 20),(R Z5357 u90 90),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u71 Z2021 71),Z6080,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3021 57),(R Z6782 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4615 u107 107),(R Z7791 u31 31),(R u102 Z288 102)⟩,⟨(R u57 Z1242 57),(R Z5490 u48 48),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2288 76),Z6264,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3380,Z6878,Z3380,Z3380⟩⟩,⟨⟨(R Z462 u12 12),Z4979,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1643,Z5638,Z1643,Z1643⟩,⟨(R (R Z2608 u82 82) u118 118),Z6492,(R (R Z2608 u82 82) u118 118),(R (R Z2608 u82 82) u118 118)⟩,⟨Z3641,(R Z7102 u104 104),Z3641,Z3641⟩⟩,⟨⟨(R Z701 u80 80),Z5235,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1823,(R Z5826 u109 109),Z1823,Z1823⟩,⟨Z2761,(R Z6682 u104 104),Z2761,Z2761⟩,⟨Z3862,(R Z7366 u31 31),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z35,(R Z4334 u107 107),Z7720,Z35⟩,⟨Z1076,(R (R Z5388 u90 90) u107 107),Z1076,Z1076⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z6132 u28 28),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6814,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4675,(R Z7845 u104 104),(R u71 Z320 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5530 u93 93),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R (R Z6312 u28 28) u80 80),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3441,Z6921,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z520 76),Z5000,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u65 Z1700 65),(R Z5678 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,(R Z6542 u28 28),Z2649,Z2649⟩,⟨Z3696,(R Z7158 u104 104),Z3696,Z3696⟩⟩,⟨⟨(R u71 Z751 71),Z5271,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1842,Z5958,Z1842,Z1842⟩,⟨(R u63 Z2843 63),Z6718,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3884,(R (R Z7447 u28 28) u80 80),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4422,(R Z7747 u28 28),(R u65 Z70 65)⟩,⟨(R (R Z1128 u82 82) u118 118),(R Z5421 u93 93),(R (R Z1128 u82 82) u118 118),(R (R Z1128 u82 82) u118 118)⟩,⟨Z2183,Z6186,Z2183,Z2183⟩,⟨(R u126 Z3209 126),(R Z6840 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4929 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1390,(R (R Z5567 u48 48) u93 93),Z1390,Z1390⟩,⟨Z2481,Z6408,Z2481,Z2481⟩,⟨Z3519,Z6986,Z3519,Z3519⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5038 u48 48),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u102 Z1744 102),(R (R Z5761 u48 48) u109 109),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2674,(R (R Z6582 u31 31) u104 104),Z2674,Z2674⟩,⟨Z3739,Z7232,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z853 65),Z5308,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1870 u104 104),(R Z5994 u31 31),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u57 Z2940 57),Z6737,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4097,Z7582,Z4097,Z4097⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4506,(R Z7764 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5465 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2242,Z6224,Z2242,Z2242⟩,⟨Z3328,(R Z6858 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z402 1),(R Z4950 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u126 Z1546 126),Z5611,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2544 121),Z6448,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3579,Z7056,Z3579,Z3579⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5202 u90 90),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1788,(R (R Z5796 u48 48) u107 107),Z1788,Z1788⟩,⟨Z2706,(R Z6634 u104 104),Z2706,Z2706⟩,⟨Z3809,(R Z7301 u80 80),Z3809,Z3809⟩⟩,⟨⟨Z943,(R (R Z5335 u90 90) u93 93),Z943,Z943⟩,⟨(R (R u102 Z1975 102) u118 118),Z6026,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z2959 121),(R Z6754 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4220 u107 107),(R Z7602 u31 31),(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4286 u48 48) u90 90),Z7671,(R u65 Z23 65)⟩,⟨Z1038,(R (R Z5373 u90 90) u107 107),Z1038,Z1038⟩,⟨(R (R Z2052 u38 38) u48 48),Z6092,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6787 u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4627 u109 109),(R Z7810 u104 104),(R u102 Z292 102)⟩,⟨(R u57 Z1251 57),Z5501,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2310,(R Z6276 u104 104),Z2310,Z2310⟩,⟨Z3386,Z6889,Z3386,Z3386⟩⟩,⟨⟨Z473,(R Z4984 u48 48),Z473,Z473⟩,⟨(R (R Z1657 u80 80) u128 128),Z5648,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2619,Z6506,Z2619,Z2619⟩,⟨Z3647,(R Z7123 u104 104),Z3647,Z3647⟩⟩,⟨⟨Z705,Z5241,Z705,Z705⟩,⟨Z1827,(R Z5838 u48 48),Z1827,Z1827⟩,⟨(R Z2769 u118 118),Z6690,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3868,(R Z7378 u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4374 u93 93),(R (R Z7735 u28 28) u31 31),(R u1 Z39 1)⟩,⟨(R u18 Z1082 18),(R (R Z5393 u90 90) u109 109),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2154,Z6144,Z2154,Z2154⟩,⟨(R Z3119 u128 128),(R Z6820 u31 31),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4688,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1370,(R Z5545 u93 93),Z1370,Z1370⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z6324 u80 80),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3456,Z6926,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z574 76),Z5016,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1706,(R Z5687 u48 48),Z1706,Z1706⟩,⟨Z2657,(R (R Z6550 u28 28) u104 104),Z2657,Z2657⟩,⟨Z3712,(R Z7165 u104 104),Z3712,Z3712⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R Z5277 u107 107) u109 109),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1852,Z5966,Z1852,Z1852⟩,⟨(R u120 Z2855 120),(R Z6722 u31 31),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z4056,(R Z7468 u80 80),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4446,(R Z7751 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5425 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2188,(R Z6196 u28 28),Z2188,Z2188⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z6844 u28 28),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4933,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u76 Z1426 76),(R Z5573 u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z6416 u31 31),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3525,(R (R Z6996 u28 28) u104 104),Z3525,Z3525⟩⟩,⟨⟨Z599,Z5045,Z599,Z599⟩,⟨Z1752,(R Z5769 u48 48),Z1752,Z1752⟩,⟨(R u20 Z2681 20),(R Z6592 u31 31),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3756,(R Z7258 u31 31),Z3756,Z3756⟩⟩,⟨⟨(R u20 (R u18 Z866 18) 20),(R (R Z5318 u90 90) u107 107),(R u20 (R u18 Z866 18) 20),(R u20 (R u18 Z866 18) 20)⟩,⟨(R Z1895 u38 38),Z6002,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z2947 57),Z6741,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4114,(R (R Z7588 u28 28) u31 31),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4562 u48 48),(R Z7773 u31 31),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z1193 20),Z5469,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2256,Z6232,Z2256,Z2256⟩,⟨Z3339,Z6863,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z422 65),(R Z4958 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1600 u93 93),(R (R Z5617 u107 107) u109 109),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 Z2551 121),(R Z6460 u31 31),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3594,Z7062,Z3594,Z3594⟩⟩,⟨⟨Z656,Z5212,Z656,Z656⟩,⟨Z1794,(R Z5802 u107 107),Z1794,Z1794⟩,⟨Z2722,Z6644,Z2722,Z2722⟩,⟨Z3824,Z7332,Z3824,Z3824⟩⟩,⟨⟨(R Z967 u84 84),(R Z5342 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1984 7),Z6034,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),Z6758,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4227 u48 48),Z7614,(R Z4227 u48 48),(R Z4227 u48 48)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31814 ok31814)
