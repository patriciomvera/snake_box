import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s25001 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9371981917422762115126) (lf 155653) (lf 155653)) (node (lf 105015777091763) (lf 1103489673596534846) (lf 105015777091763) (lf 105015777091763)) (lf 14832853205) (lf 3195163)) (node (node (lf 14027202705) (lf 9371972926716181774420) (lf 14027202705) (lf 14027202705)) (node (lf 5033746499) (lf 104465953177608) (lf 5033746499) (lf 5033746499)) (lf 128108474179749) (lf 3342687)) (node (node (lf 778271) (lf 138001058463756) (lf 778271) (lf 778271)) (node (lf 1679437) (lf 855785094202769428) (lf 1679437) (lf 1679437)) (lf 69826438291535) (lf 119859653066816)) (node (node (lf 1333122667527847944) (lf 137999715713060) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 14698586323) (lf 882809992917844030) (lf 14698586323) (lf 14698586323)) (lf 2056429) (lf 116558702215196))) (node (node (node (lf 1409392645) (lf 123158187999296) (lf 1409392645) (lf 1409392645)) (node (lf 16644513974) (lf 1103503967650562116) (lf 16644513974) (lf 16644513974)) (lf 12913288357382577569822) (lf 3244337)) (node (node (lf 117108525670547) (lf 126458870415456) (lf 117108525670547) (lf 117108525670547)) (node (lf 125907840311491) (lf 936859778536783880) (lf 125907840311491) (lf 125907840311491)) (lf 1108016365787996386) (lf 3391859)) (node (node (lf 1297089473536049168) (lf 1103509461987557396) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 114912724033677) (lf 8560036932408750424090) (lf 114912724033677) (lf 114912724033677)) (lf 2007219) (lf 1736788)) (node (node (lf 97318390292645) (lf 134701315047462) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510330785989) (lf 1044957171689521246) (lf 121510330785989) (lf 121510330785989)) (lf 69826438225983) (lf 7084369473998944649260))) (node (node (node (lf 86321394720901) (lf 126457259802696) (lf 86321394720901) (lf 86321394720901)) (node (lf 4228309039) (lf 1130534363252768862) (lf 4228309039) (lf 4228309039)) (lf 1843297) (lf 3309887)) (node (node (lf 6107127827) (lf 134701180551176) (lf 6107127827) (lf 6107127827)) (node (lf 12027736546106405347394) (lf 7453151215494289850380) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 8121032777) (lf 3539325)) (node (node (lf 368677) (lf 16844898326) (lf 368677) (lf 368677)) (node (lf 7449731147) (lf 936849888569327652) (lf 7449731147) (lf 7449731147)) (lf 8523817079) (lf 7527046286976412385308)) (node (node (lf 3288719403) (lf 1130514568553513002) (lf 3288719403) (lf 3288719403)) (lf 16711950549) (lf 3219847) (lf 9371900847131911159852))) (node (node (node (lf 1695889) (lf 9371954907919625748556) (lf 1695889) (lf 1695889)) (node (lf 175926223028272) (lf 84667093172232) (lf 175926223028272) (lf 175926223028272)) (lf 15369789635) (lf 3195211)) (node (node (lf 10478164980977407000588) (lf 134704133701640) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15638012101) (lf 855785093665898508) (lf 15638012101) (lf 15638012101)) (lf 1630363545496207402) (lf 136349911810076)) (node (node (lf 127005875298467) (lf 137999044624410) (lf 127005875298467) (lf 127005875298467)) (node (lf 12396644407632502259728) (lf 8560145025396877279270) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 206716307161192) (lf 8265006121918684200988)) (node (node (lf 12886352044) (lf 1130517867491098672) (lf 12886352044) (lf 12886352044)) (lf 9224371956933029675210) (lf 3244301) (lf 8486367065097252634678)))) (node (node (node (node (lf 1204357) (lf 8043699256020504772672) (lf 1204357) (lf 1204357)) (node (lf 135802102669479) (lf 1130514569895690302) (lf 135802102669479) (lf 135802102669479)) (lf 15101305037) (lf 3178785)) (node (node (lf 1812127763) (lf 9372062998708729348180) (lf 1812127763) (lf 1812127763)) (node (lf 15235375299) (lf 114361557975048) (lf 15235375299) (lf 15235375299)) (lf 9003056068993060733092) (lf 3375461)) (node (node (lf 4228112407) (lf 134699570216972) (lf 4228112407) (lf 4228112407)) (node (lf 59928551710733) (lf 999900282278887444) (lf 59928551710733) (lf 59928551710733)) (lf 16040902862) (lf 139650862661696)) (node (node (lf 11544125602) (lf 1130525563267301412) (lf 11544125602) (lf 11544125602)) (node (lf 1728707) (lf 107764488126532) (lf 1728707) (lf 1728707)) (lf 2105581) (lf 8412697168098940895260))) (node (node (node (lf 10000375941) (lf 9371981922920320254016) (lf 10000375941) (lf 10000375941)) (node (lf 21072691242) (lf 134704133701702) (lf 21072691242) (lf 21072691242)) (lf 17114603743) (lf 3424565)) (node (node (lf 116558232961156) (lf 126459138850916) (lf 116558232961156) (lf 116558232961156)) (node (lf 125907571875973) (lf 1044957166320730120) (lf 125907571875973) (lf 125907571875973)) (lf 1108016365787996326) (lf 3424633)) (node (node (lf 11208532131) (lf 137999715434518) (lf 11208532131) (lf 11208532131)) (node (lf 8117504253868195217548) (lf 936849887898239002) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2023603) (lf 136354072559706)) (node (node (lf 95119232770189) (lf 1103496269055787046) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295802005) (lf 1044942872669372484) (lf 14295802005) (lf 14295802005)) (lf 140203773386943) (lf 9371765739143089799212))) (node (node (node (lf 95118293049477) (lf 8265096220299510841420) (lf 95118293049477) (lf 95118293049477)) (node (lf 96114251527134608588390430) (lf 792710503452475400) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 123710025212113) (lf 3522881)) (node (node (lf 86871888846994) (lf 134701583253512) (lf 86871888846994) (lf 86871888846994)) (node (lf 44535120453701) (lf 8781316788803793485836) (lf 44535120453701) (lf 44535120453701)) (lf 1117020816129425608) (lf 3441023)) (node (node (lf 125905692565637) (lf 138003608223766) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027448523) (lf 828755801064947750) (lf 14027448523) (lf 14027448523)) (lf 7986798647) (lf 94568469331996)) (node (node (lf 3154468903) (lf 1130534359763107882) (lf 3154468903) (lf 3154468903)) (lf 1794139) (lf 3318163) (lf 8412724198492798189612))) (node (node (node (lf 1140957193) (lf 136353133035596) (lf 1140957193) (lf 1140957193)) (node (lf 141300197744825) (lf 792723697592205320) (lf 141300197744825) (lf 141300197744825)) (lf 1035953273856082082) (lf 3244369)) (node (node (lf 103914386137229) (lf 138004279394312) (lf 103914386137229) (lf 103914386137229)) (node (lf 50032947060803) (lf 7674539170375017906196) (lf 50032947060803) (lf 50032947060803)) (lf 893005) (lf 1409068)) (node (node (lf 15436529831) (lf 1103473179177041956) (lf 15436529831) (lf 15436529831)) (node (lf 114912724066449) (lf 8560081977201117233194) (lf 114912724066449) (lf 114912724066449)) (lf 141303956300009) (lf 9150449837458353291292)) (node (node (lf 12282388627) (lf 1103512762401538096) (lf 12282388627) (lf 12282388627)) (lf 1810525) (lf 3211535) (lf 112162400469046)))) (node (node (node (node (lf 1597587) (lf 9150539929242110165056) (lf 1597587) (lf 1597587)) (node (lf 1107989974287311026) (lf 1103509464806129726) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 14832738461) (lf 3326241)) (node (node (lf 12013756563) (lf 9150593986731289870426) (lf 12013756563) (lf 12013756563)) (node (lf 46734412161093) (lf 1044939574134423560) (lf 46734412161093) (lf 46734412161093)) (lf 57731273252903) (lf 3457383)) (node (node (lf 14966579355) (lf 1130488178797658132) (lf 14966579355) (lf 14966579355)) (node (lf 100344827939109294114897932) (lf 1044925280483049494) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 974947) (lf 125358016593996)) (node (node (lf 1417261) (lf 1130496976098770982) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 1044942878038360132) (lf 1744981) (lf 1744981)) (lf 2007261) (lf 8486511165991677591580))) (node (node (node (lf 13221666949) (lf 116561655005256) (lf 13221666949) (lf 13221666949)) (node (lf 12953559197) (lf 134706147213382) (lf 12953559197) (lf 12953559197)) (lf 14967070927) (lf 3359031)) (node (node (lf 152834129715218) (lf 139653412798566) (lf 152834129715218) (lf 152834129715218)) (node (lf 125908377182341) (lf 6051198665889813790732) (lf 125908377182341) (lf 125908377182341)) (lf 57731273498697) (lf 3539321)) (node (node (lf 11476983971) (lf 138000520839190) (lf 11476983971) (lf 11476983971)) (node (lf 8707854109071898083468) (lf 828753601907441700) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1859795) (lf 139653010145376)) (node (node (lf 130304007577765) (lf 1130531060959739942) (lf 130304007577765) (lf 130304007577765)) (node (lf 16510599378) (lf 1044946171204288582) (lf 16510599378) (lf 16510599378)) (lf 17249067257) (lf 8043699245025388494892))) (node (node (node (lf 774704907479523460) (lf 8265123241897275113548) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 140200551833759) (lf 792714901499052040) (lf 140200551833759) (lf 140200551833759)) (lf 17248821457) (lf 3227973)) (node (node (lf 119857371898002) (lf 16443179016) (lf 119857371898002) (lf 119857371898002)) (node (lf 44535120453641) (lf 8560027917512914272268) (lf 44535120453641) (lf 44535120453641)) (lf 136355080093896) (lf 105563585773596)) (node (node (lf 125355399856260) (lf 1103472078994309146) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040714443) (lf 855785095410728998) (lf 16040714443) (lf 16040714443)) (lf 16712130743) (lf 8264961085922410414108)) (node (node (lf 7449468967) (lf 1130507971886301232) (lf 7449468967) (lf 7449468967)) (lf 12765570287955625000986) (lf 3383707) (lf 9150611975841031946284))) (node (node (node (lf 139273) (lf 119860995244116) (lf 139273) (lf 139273)) (node (lf 869299194305118384) (lf 101166210138120) (lf 869299194305118384) (lf 869299194305118384)) (lf 13134568226422340206628) (lf 3424597)) (node (node (lf 990895282651873428) (lf 1130484879725854732) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 120410416455883) (lf 7231862348601457147924) (lf 120410416455883) (lf 120410416455883)) (lf 7315497005) (lf 109963377180726)) (node (node (lf 3288653833) (lf 1130500274499485732) (lf 3288653833) (lf 3288653833)) (node (lf 941365585509941392) (lf 855785096081817648) (lf 941365585509941392) (lf 941365585509941392)) (lf 17249018041) (lf 8043699236229295472668)) (node (node (lf 20669825044) (lf 16443179078) (lf 20669825044) (lf 20669825044)) (lf 6241869853) (lf 3326223) (lf 9371900852629469298742)))) (node (node (node (node (lf 872488965) (lf 9150566950839874437184) (lf 872488965) (lf 872488965)) (node (lf 136902151184567) (lf 138001863196740) (lf 136902151184567) (lf 136902151184567)) (lf 69825364451407) (lf 3457321)) (node (node (lf 5704425491) (lf 139652607492186) (lf 5704425491) (lf 5704425491)) (node (lf 97926681079912863791333380) (lf 111055641034760) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 131407277777063) (lf 3285391)) (node (node (lf 6510092317) (lf 134702523645972) (lf 6510092317) (lf 6510092317)) (node (lf 114912724082829) (lf 1044931877552914454) (lf 114912724082829) (lf 114912724082829)) (lf 2023669) (lf 119860995244116)) (node (node (lf 26941055082509) (lf 138001058676774) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531274456545771540) (lf 127555697705030) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 1810621) (lf 126454307012636))) (node (node (node (lf 1155085) (lf 9371954905720602493000) (lf 1155085) (lf 1155085)) (node (lf 4362592311) (lf 1130525566220091472) (lf 4362592311) (lf 4362592311)) (lf 140202699612319) (lf 3359035)) (node (node (lf 1946378259) (lf 137998641561608) (lf 1946378259) (lf 1946378259)) (node (lf 8412670170696942895236) (lf 828743704692031500) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7047274569) (lf 3391869)) (node (node (lf 15235113123) (lf 138001460477974) (lf 15235113123) (lf 15235113123)) (node (lf 6376005711) (lf 828759099465662500) (lf 6376005711) (lf 6376005711)) (lf 2040053) (lf 1884262)) (node (node (lf 8707709976289488486564) (lf 138001058709546) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1843401) (lf 8560226109981379395658) (lf 1843401) (lf 1843401)) (lf 17248821441) (lf 9371864818334892130348))) (node (node (node (lf 385041) (lf 9371927886321861476428) (lf 385041) (lf 385041)) (node (lf 1144019871287656606) (lf 84664140349448) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 843875) (lf 3260743)) (node (node (lf 6241361947) (lf 138001863180296) (lf 6241361947) (lf 6241361947)) (node (lf 57729259970569) (lf 828755799320117260) (lf 57729259970569) (lf 57729259970569)) (lf 7449894955) (lf 119857237147676)) (node (node (lf 3691307043) (lf 1130500273828397082) (lf 3691307043) (lf 3691307043)) (node (lf 53331750395977) (lf 936849888703545382) (lf 53331750395977) (lf 53331750395977)) (lf 2023655) (lf 9371765730346996776988)) (node (node (lf 4362477613) (lf 138000521019440) (lf 4362477613) (lf 4362477613)) (lf 122610379350171) (lf 3260681) (lf 139649520484396))) (node (node (node (lf 663569) (lf 9150593983432754987092) (lf 663569) (lf 663569)) (node (lf 1153027620231119024) (lf 101166881308680) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 128108474425541) (lf 3391835)) (node (node (lf 1302559) (lf 1130494775330652172) (lf 1302559) (lf 1302559)) (node (lf 113263389532354) (lf 8560036929110215540756) (lf 113263389532354) (lf 113263389532354)) (lf 130307430383788) (lf 136351656640566)) (node (node (lf 7046832165) (lf 1130507971080994852) (lf 7046832165) (lf 7046832165)) (node (lf 1728595) (lf 1044936280431722544) (lf 1728595) (lf 1728595)) (lf 2056411) (lf 9371864809538799108124)) (node (node (lf 65425170161703) (lf 138002669437008) (lf 65425170161703) (lf 65425170161703)) (lf 6241820749) (lf 3277079) (lf 8412724203990356328502))))) (node (node (node (node (node (lf 548869) (lf 9372062982216054931510) (lf 548869) (lf 548869)) (node (lf 101717107957927) (lf 1130511271360757822) (lf 101717107957927) (lf 101717107957927)) (lf 14832853197) (lf 3244315)) (node (node (lf 1204243) (lf 126458065109076) (lf 1204243) (lf 1204243)) (node (lf 13624713411) (lf 107764488110088) (lf 13624713411) (lf 13624713411)) (lf 130307497435301) (lf 3440993)) (node (node (lf 2080595991) (lf 1103486371706159116) (lf 2080595991) (lf 2080595991)) (node (lf 44535388921925) (lf 882806691967041556) (lf 44535388921925) (lf 44535388921925)) (lf 13503584176538181550126) (lf 123158187999296)) (node (node (lf 1400875) (lf 1103492970386636836) (lf 1400875) (lf 1400875)) (node (lf 14295916739) (lf 104465953243198) (lf 14295916739) (lf 14295916739)) (lf 2056413) (lf 9150539909450900865052))) (node (node (node (lf 2483134469) (lf 9150593972437638709312) (lf 2483134469) (lf 2483134469)) (node (lf 136352328261814) (lf 1103509465208782916) (lf 136352328261814) (lf 136352328261814)) (lf 15101321435) (lf 3309873)) (node (node (lf 117108525670533) (lf 136354475212896) (lf 117108525670533) (lf 117108525670533)) (node (lf 125908377182403) (lf 1044946171204288520) (lf 125908377182403) (lf 125908377182403)) (lf 9076870068535266394278) (lf 3252619)) (node (node (lf 1335331) (lf 1130531059751780372) (lf 1335331) (lf 1335331)) (node (lf 130306155323533) (lf 8560081968405024210970) (lf 130306155323533) (lf 130306155323533)) (lf 2056439) (lf 136353669906516)) (node (node (lf 97318390292621) (lf 137999849930790) (lf 97318390292621) (lf 97318390292621)) (node (lf 117112149942421) (lf 1071984267011932264) (lf 117112149942421) (lf 117112149942421)) (lf 1720444884563640414) (lf 8412535047308448284716))) (node (node (node (lf 95118293082253) (lf 136352864600136) (lf 95118293082253) (lf 95118293082253)) (node (lf 8523341879) (lf 1103512766159634536) (lf 8523341879) (lf 8523341879)) (lf 6510338141) (lf 3350935)) (node (node (lf 10404368998033204142098) (lf 137999715434504) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1468229558850879559) (lf 7674512144379207122956) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 136904835916005) (lf 3359103)) (node (node (lf 827429) (lf 138002265882646) (lf 827429) (lf 827429)) (node (lf 6375989319) (lf 1044936279626416164) (lf 6375989319) (lf 6375989319)) (lf 8121147495) (lf 7822194192156302082076)) (node (node (lf 3288719399) (lf 1130517867088445482) (lf 3288719399) (lf 3288719399)) (lf 16711852233) (lf 3227907) (lf 8265123224305089069100))) (node (node (node (lf 1695903) (lf 125358016593996) (lf 1695903) (lf 1695903)) (node (lf 106115691421881) (lf 936833390257324040) (lf 106115691421881) (lf 106115691421881)) (lf 15369789603) (lf 3391821)) (node (node (lf 86322065875085) (lf 138002668584968) (lf 86322065875085) (lf 86322065875085)) (node (lf 15638077641) (lf 1044936278015803404) (lf 15638077641) (lf 15638077641)) (lf 1630362445313294378) (lf 139648446742556)) (node (node (lf 12215181474) (lf 1130514567479771162) (lf 12215181474) (lf 12215181474)) (node (lf 123709085573325) (lf 1044926379994955814) (lf 123709085573325) (lf 123709085573325)) (lf 206716307161192) (lf 8412580074508629049372)) (node (node (lf 11879678096) (lf 1130525564072607792) (lf 11879678096) (lf 11879678096)) (lf 9224371956933029675162) (lf 3260685) (lf 105565330604086)))) (node (node (node (node (lf 1335429) (lf 8265060184905422045248) (lf 1335429) (lf 1335429)) (node (lf 105015642841255) (lf 1103496270666399806) (lf 105015642841255) (lf 105015642841255)) (lf 15101304989) (lf 3211553)) (node (node (lf 10403094675) (lf 8412724223781565628506) (lf 10403094675) (lf 10403094675)) (node (lf 1017928978064244931) (lf 122058139484168) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 9003074083391570215076) (lf 3391845)) (node (node (lf 6375596055) (lf 137998105100300) (lf 6375596055) (lf 6375596055)) (node (lf 51132727140421) (lf 1071957876316946452) (lf 51132727140421) (lf 51132727140421)) (lf 17047609550) (lf 1638472)) (node (node (lf 1409195) (lf 1103509463061299236) (lf 1409195) (lf 1409195)) (node (lf 1728659) (lf 909834889216999492) (lf 1728659) (lf 1728659)) (lf 2105565) (lf 119857237147676))) (node (node (node (lf 11074117765) (lf 136352327729216) (lf 11074117765) (lf 11074117765)) (node (lf 21072691226) (lf 138002668585030) (lf 21072691226) (lf 21072691226)) (lf 15101321375) (lf 3473717)) (node (node (lf 954848892909928580) (lf 136354743648356) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125908377247941) (lf 1071984262045827080) (lf 125908377247941) (lf 125908377247941)) (lf 1108016365720846502) (lf 3449251)) (node (node (lf 11476967587) (lf 137999849668630) (lf 11476967587) (lf 11476967587)) (node (lf 8707800064226900869260) (lf 1044936278955327514) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2056419) (lf 139652607492186)) (node (node (lf 130303739125925) (lf 1130517866820010022) (lf 130303739125925) (lf 130303739125925)) (node (lf 9003002017000365523092) (lf 8560199085085080240196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9445881521099734106334) (lf 8043645201829859950636))) (node (node (node (lf 112710479093893) (lf 8412670172889455689804) (lf 112710479093893) (lf 112710479093893)) (node (lf 106115691372703) (lf 1044912086343319560) (lf 106115691372703) (lf 106115691372703)) (lf 15101321425) (lf 3547567)) (node (node (lf 981871590655615122) (lf 138000118136840) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 57729259987013) (lf 828747003226963980) (lf 57729259987013) (lf 57729259987013)) (lf 136355080093924) (lf 3539327)) (node (node (lf 94569074278532) (lf 134705744510998) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966989007) (lf 828759099599880230) (lf 14966989007) (lf 14966989007)) (lf 17114800375) (lf 9150359765465805717532)) (node (node (lf 4228243499) (lf 134702523875376) (lf 4228243499) (lf 4228243499)) (lf 52233044189259) (lf 3350935) (lf 123156845821996))) (node (node (node (lf 139277) (lf 139651667968076) (lf 139277) (lf 139277)) (node (lf 141300197744817) (lf 101166075904008) (lf 141300197744817) (lf 141300197744817)) (lf 1876069) (lf 3342673)) (node (node (lf 121506572181645) (lf 134706147213320) (lf 121506572181645) (lf 121506572181645)) (node (lf 6107537483) (lf 6125057704176870785044) (lf 6107537483) (lf 6107537483)) (lf 892973) (lf 136350985551916)) (node (node (lf 3288653861) (lf 1130494776941264932) (lf 3288653861) (lf 3288653861)) (node (lf 123709085556881) (lf 8560172049193664806954) (lf 123709085556881) (lf 123709085556881)) (lf 16712130793) (lf 9371810766343270563868)) (node (node (lf 100067571941522) (lf 1130534360165761072) (lf 100067571941522) (lf 100067571941522)) (lf 6510321755) (lf 3244303) (lf 9150503894947532996662)))) (node (node (node (node (lf 1597603) (lf 9371900858127027437632) (lf 1597603) (lf 1597603)) (node (lf 1107986675685277862) (lf 1130531062570352702) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 1826911) (lf 3227943)) (node (node (lf 14161240211) (lf 9371954915616207143002) (lf 14161240211) (lf 14161240211)) (node (lf 55530505183301) (lf 107756837699592) (lf 55530505183301) (lf 55530505183301)) (lf 61029808136231) (lf 3391851)) (node (node (lf 14966841503) (lf 1103473178103300116) (lf 14966841503) (lf 14966841503)) (node (lf 114912724082885) (lf 792724797103849494) (lf 114912724082885) (lf 114912724082885)) (lf 974931) (lf 1671244)) (node (node (lf 26941055131685) (lf 1103478676869480486) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132995624981) (lf 111063023042630) (lf 51132995624981) (lf 51132995624981)) (lf 2007229) (lf 123155772080156))) (node (node (node (lf 13221798021) (lf 8265123239698251857992) (lf 13221798021) (lf 13221798021)) (node (lf 12684992669) (lf 138004682096710) (lf 12684992669) (lf 12684992669)) (lf 17114587355) (lf 3408183)) (node (node (lf 152835740385303) (lf 139654620758136) (lf 152835740385303) (lf 152835740385303)) (node (lf 8412670172896167502018) (lf 6124985642184786214924) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7047274597) (lf 3187075)) (node (node (lf 12013854883) (lf 16443179030) (lf 12013854883) (lf 12013854883)) (node (lf 1695823) (lf 8560036937906308562980) (lf 1695823) (lf 1695823)) (lf 1859763) (lf 1867876)) (node (node (lf 130304007577741) (lf 1130534359494672422) (lf 130304007577741) (lf 130304007577741)) (node (lf 1843413) (lf 1044949469739221062) (lf 1843413) (lf 1843413)) (lf 17249067233) (lf 8265060173910305767468))) (node (node (node (lf 918820095555379332) (lf 8412697194487219961932) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 105565935550622) (lf 101165002031112) (lf 105565935550622) (lf 105565935550622)) (lf 1153045214564942032) (lf 3162439)) (node (node (lf 1286173) (lf 16845832200) (lf 1286173) (lf 1286173)) (node (lf 57729259986953) (lf 6494001588452941152268) (lf 57729259986953) (lf 57729259986953)) (lf 136355080077512) (lf 109961632350236)) (node (node (lf 1026915284114751620) (lf 1130493676758532122) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040845519) (lf 882806693175001126) (lf 16040845519) (lf 16040845519)) (lf 17114783975) (lf 8412535038512355262492)) (node (node (lf 7449600047) (lf 1103489672657010736) (lf 7449600047) (lf 7449600047)) (lf 12765570287955624935450) (lf 3178761) (lf 9371972904725949218860))) (node (node (node (lf 3288473609) (lf 9150566961834990714964) (lf 3288473609) (lf 3288473609)) (node (lf 9445602264933595545776) (lf 855775192826560520) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 13134550210374361710628) (lf 3490133)) (node (node (lf 990895282651873420) (lf 1103472078054785036) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 120410282221763) (lf 8560027921910960783380) (lf 120410282221763) (lf 120410282221763)) (lf 15906676941) (lf 116560447045686)) (node (node (lf 7046832167) (lf 134702523777060) (lf 7046832167) (lf 7046832167)) (node (lf 1008921229322190992) (lf 882806693846089776) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16712016057) (lf 8265060165114212745244)) (node (node (lf 20669825044) (lf 16845832262) (lf 20669825044) (lf 20669825044)) (lf 6510321749) (lf 3227925) (lf 8412697182392592056374)))) (node (node (node (node (lf 1409359877) (lf 9371927879724791709760) (lf 1409359877) (lf 1409359877)) (node (lf 12886417590) (lf 1103492972534120516) (lf 12886417590) (lf 12886417590)) (lf 69825364451359) (lf 3391789)) (node (node (lf 5704491029) (lf 125359358771296) (lf 5704491029) (lf 5704491029)) (node (lf 117111478853827) (lf 114354578571272) (lf 117111478853827) (lf 117111478853827)) (lf 135805324288167) (lf 3309935)) (node (node (lf 1297071879068286992) (lf 138001058529300) (lf 1297071879068286992) (lf 1297071879068286992)) (node (lf 112713566560397) (lf 104465953177622) (lf 112713566560397) (lf 112713566560397)) (lf 2056437) (lf 123159530176596)) (node (node (lf 11068532859376786292772) (lf 1130507971215212582) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12544200348022960848916) (lf 936859785516154954) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 9445858999802391134396) (lf 136349911810076))) (node (node (node (lf 9887652997286160605188) (lf 8486529204579442917448) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 4362592303) (lf 1103509466014089296) (lf 4362592303) (lf 4362592303)) (lf 17114587343) (lf 3391803)) (node (node (lf 50029725442067) (lf 16441851912) (lf 50029725442067) (lf 50029725442067)) (node (lf 8412670172895966150788) (lf 7010429357724455305228) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 66527500738633) (lf 3416479)) (node (node (lf 8338730055520019054755) (lf 134703328296982) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449747535) (lf 8560081973902582349860) (lf 7449747535) (lf 7449747535)) (lf 2007269) (lf 2031736)) (node (node (lf 8707709976289488486540) (lf 1130507971483648042) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 2040033) (lf 1157564758855778496) (lf 8043735273822407524396))) (node (node (node (lf 647215) (lf 8412724216084984234060) (lf 647215) (lf 647215)) (node (lf 139650796011678) (lf 91262015422472) (lf 139650796011678) (lf 139650796011678)) (lf 6913024067) (lf 3293511)) (node (node (lf 15944730714125) (lf 16442245128) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729796874249) (lf 8560054939110678544396) (lf 57729796874249) (lf 57729796874249)) (lf 7449698347) (lf 125354795368476)) (node (node (lf 3691372583) (lf 138001058578458) (lf 3691372583) (lf 3691372583)) (node (lf 101553310987325458780586000) (lf 999900283486847014) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16577781943) (lf 7527136358968959959068)) (node (node (lf 11215908654132681342992) (lf 1103492971191943216) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 122610245066907) (lf 3326217) (lf 7822284278442500816950))) (node (node (node (lf 5436219409) (lf 9371954912317672259668) (lf 5436219409) (lf 5436219409)) (node (lf 1153027620096901296) (lf 855780690384781320) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 130307497681093) (lf 3162463)) (node (node (lf 253979) (lf 1130496974353940492) (lf 253979) (lf 253979)) (node (lf 119860593524939) (lf 828755799856988180) (lf 119860593524939) (lf 119860593524939)) (lf 1957999) (lf 139650191573046)) (node (node (lf 7046733833) (lf 1103489671851704356) (lf 7046733833) (lf 7046733833)) (node (lf 6107603027) (lf 8560145030894435418160) (lf 6107603027) (lf 6107603027)) (lf 893021) (lf 8043735265026314502172)) (node (node (lf 1396180759832092710) (lf 138003608961118) (lf 1396180759832092710) (lf 1396180759832092710)) (lf 6241820701) (lf 3293463) (lf 123157516910646))))) (node (node (node (node (node (lf 548883) (lf 8265042170506912530496) (lf 548883) (lf 548883)) (node (lf 105015777091751) (lf 134702925660222) (lf 105015777091751) (lf 105015777091751)) (lf 14832853149) (lf 3490077)) (node (node (lf 1543675923) (lf 136353669906516) (lf 1543675923) (lf 1543675923)) (node (lf 14161584323) (lf 12348604424) (lf 14161584323) (lf 14161584323)) (lf 9003074085041039229124) (lf 3490145)) (node (node (lf 4228112411) (lf 1130507969470382092) (lf 4228112411) (lf 4228112411)) (node (lf 44535388921869) (lf 101165002440724) (lf 44535388921869) (lf 44535388921869)) (lf 140203773452495) (lf 1572928)) (node (node (lf 368683) (lf 1130514568150859812) (lf 368683) (lf 368683)) (node (lf 14295916691) (lf 909831590682116158) (lf 14295916691) (lf 14295916691)) (lf 2056381) (lf 9371900838335818137628))) (node (node (node (lf 4630618117) (lf 125357211287616) (lf 4630618117) (lf 4630618117)) (node (lf 16644571321) (lf 1103512763743715396) (lf 16644571321) (lf 16644571321)) (lf 140202833862875) (lf 3375413)) (node (node (lf 85771907383428) (lf 139653010145376) (lf 85771907383428) (lf 85771907383428)) (node (lf 125907840344261) (lf 999913472794427400) (lf 125907840344261) (lf 125907840344261)) (lf 1071984270166999206) (lf 3375481)) (node (node (lf 2885984291) (lf 137999044263958) (lf 2885984291) (lf 2885984291)) (node (lf 130305886822541) (lf 882806692369694746) (lf 130305886822541) (lf 130305886822541)) (lf 2023651) (lf 139652204838996)) (node (node (lf 130304007577771) (lf 1103492970520854566) (lf 130304007577771) (lf 130304007577771)) (node (lf 14832804037) (lf 8560226103384309628990) (lf 14832804037) (lf 14832804037)) (lf 1720444884563640382) (lf 100067101294636))) (node (node (node (lf 112710479126669) (lf 139651399532616) (lf 112710479126669) (lf 112710479126669)) (node (lf 8523341871) (lf 666609712007053320) (lf 8523341871) (lf 8523341871)) (lf 6510338129) (lf 3408193)) (node (node (lf 120407194837147) (lf 134701314785288) (lf 120407194837147) (lf 120407194837147)) (node (lf 1468229558850871362) (lf 8191020978444014092300) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 128108608659657) (lf 3383707)) (node (node (lf 6778363941) (lf 134704133701654) (lf 6778363941) (lf 6778363941)) (node (lf 7449731143) (lf 8560199067492894195748) (lf 7449731143) (lf 7449731143)) (lf 8121147447) (lf 8043555121041219354652)) (node (node (lf 4228259887) (lf 1130525563669954602) (lf 4228259887) (lf 4228259887)) (lf 16711950537) (lf 3252619) (lf 8486484153190006341676))) (node (node (node (lf 13825720464) (lf 9371972922318135263308) (lf 13825720464) (lf 13825720464)) (node (lf 106115691421873) (lf 1044919782924828680) (lf 106115691421873) (lf 106115691421873)) (lf 15504007363) (lf 3457357)) (node (node (lf 103914386186389) (lf 138003608223752) (lf 103914386186389) (lf 103914386186389)) (node (lf 127557309112516) (lf 8560226075896518934540) (lf 127557309112516) (lf 127557309112516)) (lf 1941613) (lf 105564659515436)) (node (node (lf 15436406946) (lf 1130517866014703642) (lf 15436406946) (lf 15436406946)) (node (lf 123709085573321) (lf 8560226090190170095654) (lf 123709085573321) (lf 123709085573321)) (lf 25233924214) (lf 8486367050803601473564)) (node (node (lf 12886352016) (lf 1103509463866605616) (lf 12886352016) (lf 12886352016)) (lf 9224362949183415074970) (lf 3326221) (lf 9150449851752004452406)))) (node (node (node (node (lf 1597573) (lf 8265096213702441074752) (lf 1597573) (lf 1597573)) (node (lf 855785096552530086) (lf 1130517868430622782) (lf 855785096552530086) (lf 855785096552530086)) (lf 14832804045) (lf 3244321)) (node (node (lf 12013707411) (lf 8486511200076538052698) (lf 12013707411) (lf 12013707411)) (node (lf 1613893) (lf 127555697704968) (lf 1613893) (lf 1613893)) (lf 9003074085041038983332) (lf 3457381)) (node (node (lf 6375858207) (lf 1103512759985618956) (lf 6375858207) (lf 6375858207)) (node (lf 59928820162629) (lf 8560145015501272629268) (lf 59928820162629) (lf 59928820162629)) (lf 139654017630414) (lf 139651399532616)) (node (node (lf 11544125602) (lf 1103512761596231716) (lf 11544125602) (lf 11544125602)) (node (lf 14698569923) (lf 936856486981271620) (lf 14698569923) (lf 14698569923)) (lf 2105533) (lf 9150566931048665137180))) (node (node (node (lf 13221601413) (lf 139650862661696) (lf 13221601413) (lf 13221601413)) (node (lf 21072527386) (lf 138003608223814) (lf 21072527386) (lf 21072527386)) (lf 140202833862863) (lf 3506485)) (node (node (lf 116558702747780) (lf 139653278580836) (lf 116558702747780) (lf 116558702747780)) (node (lf 117111747289221) (lf 666609712141336588) (lf 117111747289221) (lf 117111747289221)) (lf 1908841) (lf 3473785)) (node (node (lf 12013838499) (lf 138000118136854) (lf 12013838499) (lf 12013838499)) (node (lf 8707854109071898132620) (lf 1044919782925189146) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2056403) (lf 1835104)) (node (node (lf 103915728511141) (lf 1130525563401519142) (lf 103915728511141) (lf 103915728511141)) (node (lf 1827027) (lf 8560226106682844512324) (lf 1827027) (lf 1827027)) (lf 9445881521099734106302) (lf 9371810775139363586092))) (node (node (node (lf 112711552835717) (lf 116561923440716) (lf 112711552835717) (lf 112711552835717)) (node (lf 140200686117047) (lf 738671705165299720) (lf 140200686117047) (lf 140200686117047)) (lf 141302345490641) (lf 3178821)) (node (node (lf 119857371906203) (lf 134701985955848) (lf 119857371906203) (lf 119857371906203)) (node (lf 40136939708425) (lf 7674539165976971395084) (lf 40136939708425) (lf 40136939708425)) (lf 128108541542600) (lf 94568469331996)) (node (node (lf 125355869642914) (lf 134706147213334) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040730831) (lf 7010555472807673069606) (lf 16040730831) (lf 16040730831)) (lf 16712130791) (lf 7084369465202851627036)) (node (node (lf 7449468971) (lf 138001058758704) (lf 7449468971) (lf 7449468971)) (lf 52232909905995) (lf 3449251) (lf 9371954890327439704108))) (node (node (node (lf 3288473613) (lf 8265123246295321624660) (lf 3288473613) (lf 3288473613)) (node (lf 106115557171377) (lf 1044925280483049480) (lf 106115557171377) (lf 106115557171377)) (lf 57731139018789) (lf 3375445)) (node (node (lf 846763051944411276) (lf 138004682096648) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 6107553867) (lf 6493992585651732906004) (lf 6107553867) (lf 6107553867)) (lf 7315693645) (lf 139649520484396)) (node (node (lf 2617548809) (lf 1130496975964553252) (lf 2617548809) (lf 2617548809)) (node (lf 1008921229322191048) (lf 1044928579018211370) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16712130745) (lf 8265042150715703230492)) (node (node (lf 2523172) (lf 138001461477438) (lf 2523172) (lf 2523172)) (lf 6241869909) (lf 3260687) (lf 8412670160794827784246)))) (node (node (node (node (lf 106663500726404) (lf 8265123235300205346880) (lf 106663500726404) (lf 106663500726404)) (node (lf 1107989974287311014) (lf 1130534361105285182) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 69825498701915) (lf 3260711)) (node (node (lf 945853788618653843) (lf 126458467762266) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 55531042054213) (lf 936856480001851400) (lf 55531042054213) (lf 55531042054213)) (lf 108203214782563847118798886) (lf 3457387)) (node (node (lf 122058542669978) (lf 1130494775867523092) (lf 122058542669978) (lf 122058542669978)) (node (lf 121510062301387) (lf 101166210138134) (lf 121510062301387) (lf 121510062301387)) (lf 811091) (lf 136353133035596)) (node (node (lf 26941055131661) (lf 1130500274633703462) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734814781461) (lf 114361557975110) (lf 46734814781461) (lf 46734814781461)) (lf 1941725) (lf 9371954881531346681884))) (node (node (node (lf 4899086345) (lf 119860189937736) (lf 4899086345) (lf 4899086345)) (node (lf 105565801250972) (lf 1130517869235929162) (lf 105565801250972) (lf 105565801250972)) (lf 14967070879) (lf 3424567)) (node (node (lf 1252030385236402194) (lf 134699569741832) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 7822338331541218279556) (lf 6272559594774731063308) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 66527500755017) (lf 3219847)) (node (node (lf 15235080355) (lf 16845832214) (lf 15235080355) (lf 15235080355)) (node (lf 5436465227) (lf 828755800930730020) (lf 5436465227) (lf 5436465227)) (lf 1728691) (lf 136354743648356)) (node (node (lf 103915460010125) (lf 1103478677137915946) (lf 103915460010125) (lf 103915460010125)) (node (lf 1745097) (lf 1044957166320730182) (lf 1745097) (lf 1745097)) (lf 17249067201) (lf 8412634126500250615852))) (node (node (node (lf 918828891648401540) (lf 8486484170782192386124) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 139650863194294) (lf 855765297221763080) (lf 139650863194294) (lf 139650863194294)) (lf 1859683) (lf 3211591)) (node (node (lf 1946378261) (lf 138001460477960) (lf 1946378261) (lf 1946378261)) (node (lf 57729796874309) (lf 828753600296828940) (lf 57729796874309) (lf 57729796874309)) (lf 7449976875) (lf 112160655638556)) (node (node (lf 125355869642884) (lf 1130494776270176282) (lf 125355869642884) (lf 125355869642884)) (node (lf 1071978771065200842) (lf 101166210400294) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 2089207) (lf 100066027552796)) (node (node (lf 1450033) (lf 1130511270421233712) (lf 1450033) (lf 1450033)) (lf 12765561280206010400794) (lf 3211529) (lf 126455380754476))) (node (node (node (lf 5435957257) (lf 8412724220483030745172) (lf 5435957257) (lf 5435957257)) (node (lf 1153027620231151800) (lf 1044926379994693640) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 13134568226422339960868) (lf 3539285)) (node (node (lf 8117414155484147122316) (lf 1130493675819008012) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 981897982156300482) (lf 6494001592850987663380) (lf 981897982156300482) (lf 981897982156300482)) (lf 15906676909) (lf 123157516910646)) (node (node (lf 7046750217) (lf 138001058660388) (lf 7046750217) (lf 7046750217)) (node (lf 1008921229322158224) (lf 101166881488944) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 9445854497302812360888) (lf 8412634117704157593628)) (node (node (lf 1499191) (lf 138002266783818) (lf 1499191) (lf 1499191)) (lf 6510321741) (lf 3162391) (lf 119858981978166)))) (node (node (node (node (lf 2483101701) (lf 8412724209487914467392) (lf 2483101701) (lf 2483101701)) (node (lf 136352328261814) (lf 1103496271069052996) (lf 136352328261814) (lf 136352328261814)) (lf 12913153249393756454942) (lf 3457325)) (node (node (lf 5704425477) (lf 9150612004428334268512) (lf 5704425477) (lf 5704425477)) (node (lf 125907571876035) (lf 122052099489800) (lf 125907571876035) (lf 125907571876035)) (lf 131407143526567) (lf 3482023)) (node (node (lf 1297089471254331408) (lf 1130507970007253012) (lf 1297089471254331408) (lf 1297089471254331408)) (node (lf 121510062301381) (lf 1044949469739221014) (lf 121510062301381) (lf 121510062301381)) (lf 2007267) (lf 125358553464916)) (node (node (lf 11068532857727317475340) (lf 1103489671985922086) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1531274456545656852) (lf 1044946176573243466) (lf 1531274456545656852) (lf 1531274456545656852)) (lf 2089087) (lf 139648446742556))) (node (node (node (lf 9887797112474236461060) (lf 125357748158536) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 8523358271) (lf 1103512764549021776) (lf 8523358271) (lf 8523358271)) (lf 17114587295) (lf 3440955)) (node (node (lf 6107144219) (lf 16844505096) (lf 6107144219) (lf 6107144219)) (node (lf 8412670172896167501956) (lf 7231790286609372577804) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 8121032805) (lf 3441021)) (node (node (lf 1351717) (lf 138001863180310) (lf 1351717) (lf 1351717)) (node (lf 5302214727) (lf 855785095276511268) (lf 5302214727) (lf 5302214727)) (lf 2007253) (lf 2080894)) (node (node (lf 8707709974640019669132) (lf 1130511270018580522) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 2040009) (lf 3187075) (lf 8412670155297269645356))) (node (node (node (lf 1216014783430770704) (lf 8486511192379956658252) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1581121) (lf 127550328324104) (lf 1581121) (lf 1581121)) (lf 6913024035) (lf 3342663)) (node (node (lf 1946329101) (lf 16844898312) (lf 1946329101) (lf 1946329101)) (node (lf 14027399365) (lf 828759097855049740) (lf 14027399365) (lf 14027399365)) (lf 6644391979) (lf 126454307012636)) (node (node (lf 6912663591) (lf 1130507970409906202) (lf 6912663591) (lf 6912663591)) (node (lf 12396576851988690042896) (lf 1044936279760633894) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2023607) (lf 7822284264148849655836)) (node (node (lf 106114751766673) (lf 1130514568956166192) (lf 106114751766673) (lf 106114751766673)) (lf 122610245001371) (lf 3178765) (lf 8043645207327418089526))) (node (node (node (lf 11879456909) (lf 125358553464916) (lf 11879456909) (lf 11879456909)) (node (lf 1597507) (lf 96761721257992) (lf 1597507) (lf 1597507)) (lf 125909316706469) (lf 3277151)) (node (node (lf 253975) (lf 1103478675124649996) (lf 253975) (lf 253975)) (node (lf 119860459299010) (lf 828759098391920660) (lf 119860459299010) (lf 119860459299010)) (lf 8523735143) (lf 112163071557696)) (node (node (lf 7046832137) (lf 1130511269615927332) (lf 7046832137) (lf 7046832137)) (node (lf 5704933395) (lf 936845484885590064) (lf 5704933395) (lf 5704933395)) (lf 25502253148) (lf 8265096193911231774748)) (node (node (lf 1396180759832092694) (lf 134705745166440) (lf 1396180759832092694) (lf 1396180759832092694)) (lf 6241755165) (lf 3326231) (lf 8486529194683838267446))))) (node (node (node (node (node (lf 1161964990027153412) (lf 109964048269376) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 135802505339063) (lf 138001460543550) (lf 135802505339063) (lf 135802505339063)) (lf 15101305045) (lf 3522845)) (node (node (lf 1812111379) (lf 139652204838996) (lf 1812111379) (lf 1812111379)) (node (lf 15235326147) (lf 111063023042568) (lf 15235326147) (lf 15235326147)) (lf 9003074085041039229092) (lf 3514795)) (node (node (lf 6375596059) (lf 1130511268005314572) (lf 6375596059) (lf 6375596059)) (node (lf 42336231399437) (lf 936849887495585812) (lf 42336231399437) (lf 42336231399437)) (lf 17047609574) (lf 136352327729216)) (node (node (lf 385067) (lf 1103496268921569316) (lf 385067) (lf 385067)) (node (lf 1794259) (lf 936853188446388286) (lf 1794259) (lf 1794259)) (lf 2105589) (lf 8265123215508996046876))) (node (node (node (lf 4630683653) (lf 126456722931776) (lf 4630683653) (lf 4630683653)) (node (lf 4228210715) (lf 138002265882694) (lf 4228210715) (lf 4228210715)) (lf 15101321423) (lf 3391797)) (node (node (lf 116558702747794) (lf 9372063005305799114848) (lf 116558702747794) (lf 116558702747794)) (node (lf 117111478853765) (lf 1044949469739221000) (lf 117111478853765) (lf 117111478853765)) (lf 1108013067185963174) (lf 3408249)) (node (node (lf 2886000675) (lf 134701180551190) (lf 2886000675) (lf 2886000675)) (node (lf 8707854109071898132676) (lf 101165405093914) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2023635) (lf 1785946)) (node (node (lf 103915460059301) (lf 1130514568285077542) (lf 103915460059301) (lf 103915460059301)) (node (lf 14832803989) (lf 936856480001867844) (lf 14832803989) (lf 14832803989)) (lf 1720444884563509310) (lf 9150404810258172526636))) (node (node (node (lf 112711552868493) (lf 8043735291414593568844) (lf 112711552868493) (lf 112711552868493)) (node (lf 8523341855) (lf 747674506507681800) (lf 8523341855) (lf 8523341855)) (lf 1585320401457348688) (lf 3440961)) (node (node (lf 120407060603027) (lf 137999849668616) (lf 120407060603027) (lf 120407060603027)) (node (lf 1646665) (lf 8559955859918876213260) (lf 1646665) (lf 1646665)) (lf 136904835899593) (lf 3408255)) (node (node (lf 125905692565667) (lf 138002668584982) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449862223) (lf 8560226089090658467876) (lf 7449862223) (lf 7449862223)) (lf 8523800631) (lf 8412490002516081475612)) (node (node (lf 7449485359) (lf 1130531061228175402) (lf 7449485359) (lf 7449485359)) (lf 136354475966664) (lf 3260675) (lf 119858310889516))) (node (node (node (lf 1187857) (lf 126457528238156) (lf 1187857) (lf 1187857)) (node (lf 106115691389105) (lf 747687700647411720) (lf 106115691389105) (lf 106115691389105)) (lf 15504007331) (lf 3178833)) (node (node (lf 121506572230797) (lf 134705744510984) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663051) (lf 828747003763834900) (lf 1663051) (lf 1663051)) (lf 893029) (lf 116559775957036)) (node (node (lf 126456052375714) (lf 1130534358689366042) (lf 126456052375714) (lf 126456052375714)) (node (lf 123709085556937) (lf 828759099868315690) (lf 123709085556937) (lf 123709085556937)) (lf 25233924200) (lf 105563585773596)) (node (node (lf 12282388643) (lf 1130531061630828592) (lf 12282388643) (lf 12282388643)) (lf 9224371956382669815962) (lf 3162383) (lf 8412634131997808754742)))) (node (node (node (node (lf 1335443) (lf 116561118134336) (lf 1335443) (lf 1335443)) (node (lf 9076653869361651925158) (lf 1130525565012131902) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14832803997) (lf 3277089)) (node (node (lf 14161191059) (lf 123159932829786) (lf 14161191059) (lf 14161191059)) (node (lf 46734143692867) (lf 130854232637448) (lf 46734143692867) (lf 46734143692867)) (lf 1892455) (lf 3539301)) (node (node (lf 12819095707) (lf 1130534357749841932) (lf 12819095707) (lf 12819095707)) (node (lf 44535388872717) (lf 8560226080294565445652) (lf 44535388872717) (lf 44535388872717)) (lf 139654017630414) (lf 123158993305676)) (node (node (lf 1400994) (lf 1130534359360454692) (lf 1400994) (lf 1400994)) (node (lf 14698569875) (lf 999906881764573252) (lf 14698569875) (lf 14698569875)) (lf 2007277) (lf 8412724189696705167388))) (node (node (node (lf 11074183301) (lf 9372062987713613070400) (lf 11074183301) (lf 11074183301)) (node (lf 12953559213) (lf 134705744511046) (lf 12953559213) (lf 12953559213)) (lf 140202833862815) (lf 3522869)) (node (node (lf 1252030385236402194) (lf 136354877866086) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 125907840311429) (lf 5682263784414951669772) (lf 125907840311429) (lf 125907840311429)) (lf 66527500755045) (lf 3506553)) (node (node (lf 15235063971) (lf 134701985955862) (lf 15235063971) (lf 15235063971)) (node (lf 8707854107422429315212) (lf 6494001601647080685604) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2056371) (lf 136354475212896)) (node (node (lf 97318390243469) (lf 1103509463195516966) (lf 97318390243469) (lf 97318390243469)) (node (lf 2023647) (lf 8781695121958818873412) (lf 2023647) (lf 2023647)) (lf 9445881521099733975230) (lf 7822338316140471222316))) (node (node (node (lf 112711552966797) (lf 9371900864724097204300) (lf 112711552966797) (lf 112711552966797)) (node (lf 140200686117023) (lf 747678904554258440) (lf 140200686117023) (lf 140200686117023)) (lf 15101305041) (lf 3195205)) (node (node (lf 119857237680274) (lf 138000520839176) (lf 119857237680274) (lf 119857237680274)) (node (lf 57729796874311) (lf 828752500785184780) (lf 57729796874311) (lf 57729796874311)) (lf 1117020816129425608) (lf 100066027552796)) (node (node (lf 1026915284114751620) (lf 138004682096662) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966972619) (lf 8560081975002093977638) (lf 14966972619) (lf 14966972619)) (lf 2040055) (lf 8043600157037493141532)) (node (node (lf 4228243495) (lf 1103486374122078256) (lf 4228243495) (lf 4228243495)) (lf 52232909840411) (lf 3547567) (lf 125355869110316))) (node (node (node (lf 5435957261) (lf 8412697198885266473044) (lf 5435957261) (lf 5435957261)) (node (lf 141300197695665) (lf 792724797103849480) (lf 141300197695665) (lf 141300197695665)) (lf 13134568226422340206660) (lf 3391829)) (node (node (lf 990878240020267148) (lf 1103463281961631756) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12175256455500821782594) (lf 828752501322055700) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 7315693613) (lf 105565330604086)) (node (node (lf 7046750245) (lf 1103478676735262756) (lf 7046750245) (lf 7046750245)) (node (lf 8265082710607389065360) (lf 8560226092389193351210) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 17249018089) (lf 7822338307344378200092)) (node (node (lf 2523156) (lf 134703329247300) (lf 2523156) (lf 2523156)) (lf 6241869901) (lf 3293455) (lf 116560447045686)))) (node (node (node (node (lf 1089541) (lf 119859653066816) (lf 1089541) (lf 1089541)) (node (lf 1107989974220161190) (lf 134703328313412) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 69825498701855) (lf 3309863)) (node (node (lf 1220629) (lf 9371981937213971415130) (lf 1220629) (lf 1220629)) (node (lf 97926090784102505085681668) (lf 1044942872669356040) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 128108608643239) (lf 3244399)) (node (node (lf 6510092319) (lf 1130496974890811412) (lf 6510092319) (lf 6510092319)) (node (lf 130306155323595) (lf 1044926379994693654) (lf 130306155323595) (lf 130306155323595)) (lf 203417570787410) (lf 139651667968076)) (node (node (lf 24741897609229) (lf 134702523793446) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531274456545771588) (lf 122058139484230) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 1941693) (lf 125354795368476))) (node (node (node (lf 1188989885118226436) (lf 8412724213885960978504) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1564735) (lf 1130534361910591562) (lf 1564735) (lf 1564735)) (lf 140202699612367) (lf 3522871)) (node (node (lf 1269787) (lf 137998104625160) (lf 1269787) (lf 1269787)) (node (lf 8412634141899923931268) (lf 6493920523659648335884) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8121032807) (lf 3375485)) (node (node (lf 12013887651) (lf 134702925594646) (lf 12013887651) (lf 12013887651)) (node (lf 5436465223) (lf 8560054952304818077732) (lf 5436465223) (lf 5436465223)) (lf 9224480056518695862450) (lf 139653278580836)) (node (node (lf 130303739076749) (lf 1130500274902138922) (lf 130303739076749) (lf 130303739076749)) (node (lf 2040021) (lf 1071984262045827142) (lf 2040021) (lf 2040021)) (lf 17249018049) (lf 112161729380396))) (node (node (node (lf 918828892453707908) (lf 119860458373196) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 139650863194270) (lf 1044916484389896200) (lf 139650863194270) (lf 139650863194270)) (lf 827491) (lf 3227975)) (node (node (lf 1946378253) (lf 134703328296968) (lf 1946378253) (lf 1946378253)) (node (lf 44535120437257) (lf 8560036924712169029644) (lf 44535120437257) (lf 44535120437257)) (lf 7315480619) (lf 116558702215196)) (node (node (lf 1368103) (lf 1130496975293464602) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 909828290939273254) (lf 1712209) (lf 1712209)) (lf 17114783927) (lf 9150404801462079504412)) (node (node (lf 4362477615) (lf 134701986136112) (lf 4362477615) (lf 4362477615)) (lf 12765570287405265141786) (lf 3227913) (lf 136350985551916))) (node (node (node (lf 401425) (lf 123159530176596) (lf 401425) (lf 401425)) (node (lf 1153027620231151792) (lf 1044928579017981960) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 130307766132963) (lf 3359067)) (node (node (lf 990895282651824268) (lf 1103473177566429196) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 981897982156300482) (lf 828753600833699860) (lf 981897982156300482) (lf 981897982156300482)) (lf 15906480301) (lf 1490998)) (node (node (lf 3288637449) (lf 1103486373316771876) (lf 3288637449) (lf 3288637449)) (node (lf 1008921229187940496) (lf 936849889374634032) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2089211) (lf 112160655638556)) (node (node (lf 34638307581975) (lf 134704134553680) (lf 34638307581975) (lf 34638307581975)) (lf 6510321693) (lf 3227927) (lf 9371927874227233570870)))) (node (node (node (node (lf 4630585349) (lf 8486511185782886891584) (lf 4630585349) (lf 4630585349)) (node (lf 136352328261814) (lf 1130517868833275972) (lf 136352328261814) (lf 136352328261814)) (lf 105785658228184424664121374) (lf 3522861)) (node (node (lf 10182981046450943836164) (lf 9371972933313251541088) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 117111747289283) (lf 127550328717320) (lf 117111747289283) (lf 117111747289283)) (lf 135805726941351) (lf 3359091)) (node (node (lf 10625756967207314882576) (lf 1130514567077117972) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 130306155323589) (lf 828753601236353050) (lf 130306155323589) (lf 130306155323589)) (lf 2007251) (lf 126458065109076)) (node (node (lf 11068532859376786243596) (lf 1130511269750145062) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295916741) (lf 1044949475108126800) (lf 14295916741) (lf 14295916741)) (lf 69826975096895) (lf 9372062967922403770396))) (node (node (node (lf 9887797121270329483268) (lf 9150611991234194735176) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 69823350956087) (lf 1130534362313244752) (lf 69823350956087) (lf 69823350956087)) (lf 9371954918371161129118) (lf 3522875)) (node (node (lf 6107160603) (lf 137999044263944) (lf 6107160603) (lf 6107160603)) (node (lf 1468216364308684866) (lf 666609715362562060) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 7047258185) (lf 3473789)) (node (node (lf 6778298403) (lf 16442245142) (lf 6778298403) (lf 6778298403)) (node (lf 6375989323) (lf 101166076182564) (lf 6375989323) (lf 6375989323)) (lf 2023543) (lf 139654620758136)) (node (node (lf 8707709976289488437388) (lf 138000118366250) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 15101239497) (lf 3195139) (lf 116559775957036))) (node (node (node (lf 1302673) (lf 123158993305676) (lf 1302673) (lf 1302673)) (node (lf 4362592305) (lf 101165404733448) (lf 4362592305) (lf 4362592305)) (lf 15504023779) (lf 3162443)) (node (node (lf 6241361941) (lf 138002265882632) (lf 6241361941) (lf 6241361941)) (node (lf 128107132035269) (lf 8560081960708442816524) (lf 128107132035269) (lf 128107132035269)) (lf 1630363545496207434) (lf 1277980)) (node (node (lf 10847144912193109418018) (lf 1130511268944838682) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12396644407632502292496) (lf 1071957877524906022) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2039929) (lf 8043645193033766928412)) (node (node (lf 105564995944592) (lf 1103496269726875696) (lf 105564995944592) (lf 105564995944592)) (lf 120410684874907) (lf 3195149) (lf 8265006136212335362102))) (node (node (node (lf 14026940557) (lf 9150611997831264501844) (lf 14026940557) (lf 14026940557)) (node (lf 4765294659) (lf 1044931877552914440) (lf 4765294659) (lf 4765294659)) (lf 130307766132933) (lf 3318163)) (node (node (lf 516127) (lf 1130500272888872972) (lf 516127) (lf 516127)) (node (lf 119860593516738) (lf 8560081965106489327636) (lf 119860593516738) (lf 119860593516738)) (lf 8523735119) (lf 116561118134336)) (node (node (lf 1333122667527847972) (lf 134701180829732) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1745107) (lf 8560226095687728234544) (lf 1745107) (lf 1745107)) (lf 2105595) (lf 8412670146501176623132)) (node (node (lf 1396180759362191382) (lf 138004682702958) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 15101305051) (lf 3162395) (lf 126456051843126))))))
set_option maxRecDepth 524288 in
private def p25001 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f44a14ca98b8a03e46538c0f001e00240a58c98994f03f407d892498cb03f449645c583aa171262ccc650a0317b430a805d0a02057a47fc44b087d17162ff8c9502e217141a288dc8b8b17fc64a817100ee071c2e08ca7119601742f585c50c2631640c2852b0a4612ac47f4c59824e071c2bb819118a2136c46f88dd18da124c62c8c1d02bd329e0c58c5103523262652c57905f632241808ca3803200f2650c1270926057a64fc6a30c2532760448c62993702bc4964c9982d605c44614c978c1a175e35185d6992b170464b892b01fa325264bc073118d32562e0892b0bfe32440e3805d0bd617142fb8c8d0161324e26d89a699230d144d14c8d810602246464c8f83da2ffc11546398d8a18e231bc07300da18dc63688b6991b30d44aa4c8b80c6096a644c57905f6242c18c8a2a990f07b4642cc070ac5320e4d38493144d177e35a85de979f255424989608ba3145c2be8bcf0d3d169e2e885a6985f11c428b8c2f0d113206015805098ff03ec06b805d007a31f62f386b30bb931b61a48c6c98f70d041a28a268b97197402e85cb0be131e62f5805c98ef017416085eb18eb1a8c32b4c738c2e19fc32d4c718246063a637c49318cd31b62bc8c2a98cf0a041624c5d801e063a62dc34513b123fe2bb88ff0fa9273639c84fd0e7923fe27e87d88b8317fc2e088ff0b0a15fc2bb89cd04f6095412b81f501f2044c0878c5a98b3316419d88e2939b17fc2e088ff139930561a4806491ff31440c585850b0615e42bb820504b6058c0318113021e004c09480f305fe30544ac88ff12e226dc4f189dd01ae0f3c0cb8744982b305426d8c5d130930562c2858301e615e447d896d12ae27044e2819901ae0f3c3a245c18b8204a462b85ff0b0a15fc2bb8c1501f2044c087827b04aa07d46334c6b98c20172634c6a30bed319e62d89cc98c317dc35185ea98b724d446981c700e6256c62d808918c131965ef80ae982b16142bf85771829318e02e8c618bd6317e2e285f7016931660e386370c4701742f781db0b931724311463780f601cc47145c18b0a15fc2bb85c10c6d27fe35985f48b83170462a85ff01f2044c08789ff039a317c0b1820518b1317e4b8892912a6262403b83471881308661085d298b727ec1a3805c98af08140b149ff82c608144dc45c18b0a160462a81b90bfe15e4005800f002630d462d805f00c603e4089805105fe034c4ff800f186a073462b85c118ba136c4ee4c5d82ee136c46f45c192e2254c4c48985011201dc2e04c5b8aee096c102897518b327340bb88d298af15dc62b825b040a24d262bc0130af2018c17f8c3989b6250a4ffc9ff125925f64be88c3059a26024ffc9b712ae27144e08077038e02242e0c3470b8117fe2c28581187217fc61189ff03723156098818e93ff308c4ff8c2d8aee099c1028254984717fc4c789b302da23b260ec25d03ea095231bc25b04ae081413d45ff8bfe30e40d789eb0c6e30744d94637825218dc0b1490f820602ba2dec5bd0bea02c22ffc90f00d617fc4e48c2d0226043c520894f12ce307c6118c3d030e0172616cc3918a215dc61682568b830f3c2e04c538d6a18022ffc90f187231440358c23032215e42bb81a1031e263c0078013004630d44b380d7007617742de85ff18a6095c031811305fe29044a78a3701120f3c0614c53987230b4628c5850b02313e0dd81bf189b04ac0c74c4b8d66194a2e0c0c30c021704624c5e900b930e661c89fe987b022461e4c478aee095c032825d0666311608d805d18421822621c579019930e62bb8c3913d6099c12b805f03bd30e60c589c911da01dc61181c11872044c0878a41129e259c60f8c41811230fe02e8c3d8bd630ee2e285f7016130e62bb825b040a30de0b889b2986b043c6074c338bf21a6430a4c318bea1acc2e94c2f8d8a1a7a616c26713fd30ae18c82fa9853172430b4c278a5a148c612c11307611a4e35d869282ab01f40f1414d829a002c0aa4c2381fa253a610c6b30bcd307e1a18a32983b05c44764c1b80be096a60cc12902c5305e0948164982b09ec12b4c13801a3046009814a8ba31b0c2e886b78d6e15f2607c57901a12f1e2a08bc68c6f08144ff45cf8b9e18da5ffcbff0c71303609981350a6d2fce118841117e5302e0228330981315042d34bf997f218e2603c6a70c4f1aec31345cd8d5217343238260980b04bc00a4c038056053a600c5470b4d18c6362863097ff1b143124bdd83de18a62be8bdd0c512ff60ae81fa8ce31aac3384bfb8aee152c2d646778d8a19da5fcc6c50d492fde2e6863503f92fd6355862897e701140794bf18462166a341c40d09e60aac1934377888e1aa4355868286db0db4030837697df16c42ba4bed8a8e08fc0fd4beb8012004415a4be9811a02925f3c0a5001e05425f2c5770b6a2f8e117859a97c319645efc6990bf12f7635586bc825f04b4097853697b723941a782fe8cf71acc33d4bd988120cc2226c34b06e9112622684490b352f5e46f83cf11c92f56141831306920bda5e9c57d04c21ae435d864497a31044119859a979f1b1435b418982620622345c6a70d761a2a20cc52d0a3e13dc204859a87af10641eb83410b452f361f782eb07a92f2e0478bc9812603c25e3c563178b16945e1c6a517831b143614bbf8982159a5dec5450ac92eee1c183850029) (q (ReplayFast.packedGroup 6 0x18c2bb8cdb024224ac0e4823b1292348c61c80f900c615e417f894104fa0a0c249893d059a0b0432b86a30bd634aa11dc12119be044c49c8925125605c40b689311252340c113892c83bf1aec350851682b708e469241598af215dc3ee8243103504860ef823b024205640ad81f519b226620adc15903be08ec0908113135a32e46468cdf12aa01c407c80630aee33fc67885f901ae1a6447c85ed1a2201744c881cd1a19056611d81df0242018c2bb89950a163252090c11300e2337c07c80630af2180c2f181210c1a183c35186990b8617dc2f687ff02e2056c0ac895913c6022402e8007067e09f468d47ff81f2000405841218bc6180c03880f902421ffc2fc86990bda044c03880f902e2056c4f1844500ba278462d8cc713d51ffe07c80710236034c0b68cdf0ffe254c0588083010a244401780a48fff03e430ac0890161178e30181f5022633644fd85e302da25d22f1ccdf12b601c407c80631a0634144dc811b187a0724307805d0d320ce419f83430bc632944fa460399be05c4301895912b6099c4cf460381f205c4038808919fe33c42fc80d301ae1a644cf85ed0c2a05b43018267120232044ba423b847614bc291821703be337c031852b0aee24742858967179e12ac3ff491d8af2022467880bd0fe908ee0ef823b123a266a4b5c0631969247648e88f919be25541138991031e34440958cb71329247666f895503be01c407c80d70236183c11386991322178c0c581910beb006401d423b99be01c407c81f712ba022411d85bd81a6338211dc1f70b79077e2bb825d03be07d412a823b03ee25ac2dec5f50b7a006400e890512f232040b88d208b7b337c4ae808900e203e401b85bd0ba517d6163891d141a17d450182cd140d24761688a068beb337c4ae808900e203e4031805f016217d435985dd0c12247408e844106de0c041908ca31209247602f80d501ae2474482802913130c84029496b99be15dc0fa825503ee2574044807101f2034c4b58c3b023925ae2c2858319be03cc2bb81f504aa07dc4ae808901f2018c02f8441016217d435985d312d60b1c50382cd05a2280c506832106dd25ae2c2858319be03cc2bb81f504aa07dc4ae8115082601c401b801d02e22624690423b84ba15dc0ef81f504aa08e44cd41df84ba01c466f80f900be08ec4cf895519fe17d42fc86b30d3217742f68d0f00ba28644b5801d02ee26544cc81df1a2606444c788f89433337c4aa825d00e2017c0eb89951902077c47c81910032263a4cfccdf00be05c44cf81e512b1267e07c817100e233fc2fc86990bda1854676816d0c05263e06b803a92fb2724681898e8c0703e4031857712e2049c0e4805d02be316c247850f13d508ee12e823b0b0a160c66f80f301f2267c67f816d02e217dc35186030112034c4be80c3079e26244b889e30306044c68449899a2233a44c4896d0226089c4bc499f99be05c40b68a1892fb03e44be86990bf202ca4bec0710bb2267c4be4a1999d625624cfc5ed0b0a160c66f80f300e203e40318579003e267c17d8c6d0636013c50c8a1f03160cdc4de81c900b9267e00e898502e2267a4bec5850b06337c07980f1006e05c40b6897d130a267e67489dc92fb00a4031857905f60bfc18d897d009e304211dc5850b06337c07980d300e203e4031857912aa022467f85f50bf217dc35986990d46174c2f68603018608ec4d382fb18da0c6c4d189ab133e0b44699c01f006d08ee07c83cf135a044c4cd823b05da0172698c1cb0382274248ac019003623e466589149a5f007c16c80369a5b074c4e44d2b80e20172694c48f02c9349e03185770932143a60fc347183d34962bc8577047a1fda691c343128134864e881f71261347e634860292e325c462689b69a3b34744b34d038256340a68ec2271391346e17f89dc8ca31a8c3284d19825606ea68bc27704493456321865c9a2701f468889910396266c13381e49a23068c0c54d0f8aee0ccc6488d0d8a1626ca63ecc7d00b9342e01581a90256052a684c9b71a0f089c4e84d0581a6035c64089009a0706840c64c578252315a680c5d70bc133fe04480ae99fb05fc30c86ac99f7303c67cc08b01ed33de2c285830af20024017802b01ee033a67ac23d04c133ce363863b8d7618ea678c07101fa046c0578c690c1933be087825699db017c0f24ce580fa33922f2c6430bc933ae4a98ce980fa06bc0ef4c8180fa06bc6404ce7859a257a672c1af03c5158e2b18ce38afa1a9c35d86b899c3046c61dcc3b0c19186634e861898430174610803699bf044466ec5230a5a0ec266dc50b129d33662bb826704a9335e2a0856299ab32544ca46798d7619e2354c6ab0d5119be35d866e99a70bfc5044cd184ce256a644cc891411333e087825a999715e46654ccd8af2006400d8905123a332e04580e3019d3326121822a998f15dc662c34d0a151b0e36286c31811330e4ab84db12c51bae0ea8cc10b821bac4cc817111a53306291852d076232fe2bb8cbd86a6142a654c34d00c926c60e081c313211bae0ea8ca9192a13ec11b8cbd040a231c0be86eb136132f665481d5192a15dc65dccad04b532e61a189a2996f05dc4b54cb58aee142a659c08b186932c6094814a995332a427d823702e205cc37588e8995f15dc28346eb8aee1bb45e385730dd532b6031850a9957) (ReplayFast.packedGroup 6 0x5c44d34929838e07444ca48fb936e05c44c840bb85da02ec62a8929137502ee1768333017215dc05f80bd1a6e341405d8d111376095c13389b881770bb466e8353142a0d3c19988fb017623e269bc2ed19ba0d4c50a834f066627044d380bb83a202ea682c01905020c1401e85e10d46195c68242ed80e20bb269ac34b14550bb611382ec9a5b0b5c1ad4d278af20bfc14182fb0b02309c032807d17b134964a08cd3820a334a691ccb5146534861a98a329a3b0b4468dc44b1469344e03081e29a1f112c51f4ce986960d4c51f42ed820a33742bc82ed069e0bfc0098ce9031e26fc1a2893d139133a62bc834f05fe004c0c78579069e0bfc13e89bf1a1e195c35185eb00ba24f44c742ed99ba32fc30182ed03a6041466e805d0bd61a8c32b8ce918aa27044df8d0d98aa0a046868d0f817215e42bb843f057e0b4466d4d0d8696270c682c2d1057d33a617681d3020a337c05d8ce919d7268c0b889d899d3074c0828985930a269c0b889dc930b31bc174899491eb112c4d542e9831e04ac65b40bb80ba340c688818b031e064409180bb144e17a435a85bf0bce1acc2ee89811216007417440bb80ba17a435a85bf0bce1acc2ee88f5003a05b44d388f9050202ea47ac5e90d6a16fc2f386b30bba261447a8281003202ee05d803a99bf074c0828cdf13210bb666e8cbf146e0bb44e48c55136608dc11d810519a6253a47fc0b90af215dc14082bf05a228fc1a588fe92fb272462a89b302da25f2673cce7144e0cd46638a2a99cf0cf419b8cc7146933860e281cf1329337e669892c99b7112c4e14cd3811227ee0fb8c62924b24944fd8ca299730bf4652c30106b9328e0b889e2924b26b449285c093f702e42bb89fb04ad325607d805c98df01742f586a30cae31ba174c69b00760ba405dc0bb000d31ee0ca8c7a991b01742f386b30cce17ac3518657191315e4168835d06020afc13e82fc98f7245c34d4c3d940e095c13389f298770a0c03e8330984f0d2460ec08100c928562ff8a148d37006401f45ef80ba17bc33f869b0a0527d60b889f504ce277250fc3350502280e16882c093f7099c4fd49e7891e141a4dec66706b9267e16882c292f3064c375496b86a2142a49ec351196924ae4e08c55031e269c095811582da261205cc07119be02e408a8960925330b44dc491d98aa26e2395c5a10e5504862f8805c822b045408980b90242180662a84ff937e089c503413f931e25e208ac4ff0242337c08a8c2d13e602e666f812118aa03e44b589290172259c4ab899f039a017205cc0b9027e24a44b5812118aa03e4495860100ba26f466e4601827e13fc09080f90bd21ad430080c30112247449c492b817204fc494896b0242315407c80c11256017449e89bd822625e64dd81cd142924f60908c5519be03e40318579022a17fc0e6892d138a0f3c05889c10bf20bfc34c827d0506196415f82cd137924ae09f80f90bd61a8c2fb892b022602c449c492b8bd61a8c2fb85e70d66182466f80f90aee0454495811b183a33fa495c9290242018c2bc8949079e250c17f892b050624f23eec2ff12560a0c50140b98172309c069813f125225ac27f812118aa03e44dd8a15039a035c02e89050bd2320435a89790b7e1f72210c5a1084104fe090896b18aa24a407c898f00ba04fc4cfc92912d6048466f80630af2287c17f892b0506257a09fc12118aa24a407c896b131e01742f586a30bee179c3598609027e089c4cf49898b42111420f496d87520f1a48bc30105f504fe11380d3027e048462a892901f225ac4c7805d0bce1acc2e984ff13860b4406b88fb190225b4483c01d006d04fe0908c55125203e44b5898f00ba17ac35185f70bce1acc3048907143e30ec4e089e7133e0a042f486b50cc216fc2f386b30c9a24a427f812118aa017c06980d51902245c4b68029003a262402989bd06020b341778299017604fc0034c3b92d6241c1138a1e9823017c0f14a1f8242315466f8a199986259a4c4c05f1311267e66f812118aa255c07c899e93cf048462a8cdf12ae03e447d80d7133f24b467f82390235263e0e58d2c920f24a44b5812118aa03e4031857905f60bfc1898c6d0602241c4e489bd03a624ac02e49079252337c09080f903960174495895f120e006463f497588263372495c5eb0d46195c13e8013059a34a4160492992d6048462a8cdf068a259c4e485ff044e2852492cc2d13f5247661689349203175c33444ff8242337c07c80630aee13fc4ac890113a2044c2e0893113c6143c6938089091e279c4ec82d3068602c4488cbe10585240666f84ff12b2048462a8227136d206e2e582c2902f09f41418ce7057d1ffe64e892c8fbb048462a89bb00c615e400e8125000e09f426d8cd289ff15fc2c2812100c615dc28585c104ee315466f857909fe07644168817030a255c4dd80c1017a090c350ccf1125913fe0908c5500c615dc28585c10b8615fc2c2827719be03e42c1858109fe097c350895d0072035c07981bb0e9113fe2bb8623105a13fc68e8a148d43018c12f8a150d420cec1a0834519111a8612f8cdf12ba048407c805d02ee17ac4bc86a3183224e42fb81f519fd180e63d8a33067a28da2f1c5e700b9170e69881c5137508ee11d81d103a6266a11dc9b3039e2852090c121125608ec496818f025605b4494423b8242))) (q (q (ReplayFast.packedGroup 6 0x198665a82ed822a0bb4616866113e524764dc81cd00ba17ac35185f719fe24d2330c2ed017215dc12d81f501f60b442f485ff12ea24941a78661039a01742f586a30cae17dc15f8005050202d44a14661822a30b448e45e98a5a148c1a983b085db0bb4503811518aa2604176c2ed020a040c49c42ed822a3154176813f017601744ba85e90d6a19845208a0f142a0d3c50482811aa1290608a8c5505da04fc02e8975044e25f662a89c5069e13fe2f586a30cae315468689c0884317b434c867d017610844be42ed822a31541a989e705da13fa4f3c105020e283a176c35106a60d5c08a8c550176160c2bf845305da01744f38445141e072c4e249e78af215dc4498187048a26ea176c57713ce17ac3518657143e280c1768a08822b02e429785230aee325408a472b8a16285208ac72b0176045465a8a07142a266c2bc852b0a46320a08ac1150e5628344cd80bb0af214ac291834d140e12ac6388a148e57045405d8c3d06661cac65a8a4119bf15e41998577017233aa520c579066615dc05c843f068a343a395ccd3183e29041a2872a99a70ccc65a4c3d820a045461e8cdf196a08ec02e85eb0d46195c69188f5134630f408a8cdf017232d411d85790aee10fc669844b128d348e2bc85770172343c21f4cdf817615e4295852306960d4c6748d351356320e2558c70987b045405c8c3d1a8e30f465a80bb0af214ac29184ab0e561a6c638c493112930f661e823b1906041402e85ed0d3219f405d852b0a4612ac6a7810500ba17ac3518613017615e42bb869b0926225c11382430b422714638815e987b041408a8351069a28d44d58a2b0502073c02e85eb0d46195c16285e58aee279a08ac81b022a266c2f280b90af215dc66f843f196a110450382d1187a197266fc0bb06a60d3c5038a151412124c1408a1f1aa2242e32a86b50cc1045608a881b86660cdc19d8d22822b045465a823b196a041402e85eb0d46195c32e8d2513451976168865c822b04142f28353069e08ec02e85eb0d46195c08a89a31a72269a08ac353069e206c113810500ba17ac351865712fa337c2498d03143e04522f2c5e51216281a19cc3391459242e48585e5017632d4395c5790aee28b43958a32921717944858a069aa3136c17789bb060a3444482490b8bca02ec4858333020a08ec02e8a330bda1a6433e8d51020a0ccc66984211291354608283331a9f26b421089b29907206c4d1490b820a0ccc1a88a271346073c02e85e70bd21acc35a85dd0cc2320c1778003044e26fc688818b121635360c8803e99070c144858d111303089c4df481b844e26fc0b68d031301179619b82d10bca32d411d8c83141e041c40d4c838bca32d411d82d1066e041440dc05d0bd61a8c32b865c8d37089c4be465d857e0b0c13e82811a96320c51b45e585a20cdc2f28a0f1336041c32e8a150476124c40d465d866e02ec2bb835114120a0432e89e7143d197632a86570d6a1a8c33085eb05de017418281c9120a34444dd45e5866e04142f2823b00ba17ac35186570bce1acc2e982d1066e350a2f2c351020a0b4419b82f500ba072c0e7892b13220a04688818b057e23e40c8865d060a179434d42f58bd61a8c32b82bf05db0a04113892a817701c417682f50af233742bb80b9017633ae21f844b145517c665a8a1485db0bb405d857701720bd46758cb5142a0cec62a85f104b607d407d89bf193b25040e68c9c99d70bd405c85f119d6346e2bb852f0a46325612b825b04ce084a2f8c2f505da281a17accdd0af215dc05c80bb087e0bb468d82f5192a32d42e085f09a9301742f385eb0d661a8c2e986571a8700dc00182be992b0bd468d80bb05da33746a18a15068a23d44948c949a8715dc05d850a8be3112c50642f59a3615e466e8577017202ec21f844105da0cdc16882f518aa32d450a85c1137607341b0866b0c8617c405f805c9a3715e466e8577017202ec21f82ed1a92349c6a18cb5142a336c26d8d1a99b731542bc857719b610fa6a1cd49017215e466e8577017610fc6938c5505da0cdc65a8a151a8628244e0825b039a07d407d8c9d128535162478d449a9302ec1768cdd017232d450a834505ea352447a8c958cae1a8c2f58c9491eb0d142bc8577017210fc47a827d0502352c6418d1d0585352e2bc82fe9a9307446a3cc1d135523d61a285790aee02e421f82c5092623d217ac2ed017632d450a83450af233742bb80b9087e11041688d4305ea351c6a481cd1929351e05d8cdd0af215dc05c843f08820bb465a8a1505a2351a6a4c5791906124c17f89910026063a6a3c3451a8b30f416142f5868a15e42f385eb0d661a8c333865706b60afc161830104fa0bd46414d4385a20bb405d8cb5142a0d142bc8cdd0aee02e421f844105020afc61ec6530d66199c1b040bb85da33741a980bb140e30f44ec85c11a7f05c44d14c3d817215dc1768c3d01770bb466e8353069602ec5068d3f13c217046a0c171135534fe05c857705da33741a580bb141a095c13389f89a7b136c50440bb99ba0d3c17680b90aee02f406080bb1412096c12b81f504ba33c44a140bb86660bb466e8353142a02ec0e680bf1a7701742f586a30cae34e61688d3785020afa05dccdd06a60bb405d8d3718aa17044dd4d3799ba0d4c05d82ed142a0d3c19988fb017e261649489849a0b) (ReplayFast.packedGroup 6 0x33a41a78965146a034426d800f031e270a19cc333198202e42bc80750be20ce408a869b18aa263c33e80d1001e020c4a0889780ba058c2f581f518bd1a6e2f88339022a330411d8896867334841a7869b0671225e03a8333017215e433e80d10106268c4fd894090370ccc40d805d0bd61a8c2fb889709b6269c3ff8942912f253c3ff89b290370ccc4c8892d03ee01746308c9a8cfb02ec4b045f1998202e42bc867d01a2003c045818f131e17c40b2848f19ba0d3c3ee82d100ea0ccc082891f003630822f8c57901720344007818f010614bc291821719ba0d3c2f887dd8212253c4a187c589b624b22f8c98f00ea0ccc3ee87c500ba17ac35185f70be2124c4a787ff83ee02ba3eec5230a5612ac03a83330aee041451b89a71256250c09381f718b220023e2c9c90926264233ec075066602ec4b381d30cfa3154661834f022a323233ec0bb12ce25543e28cc3069e19f23e2c0bb0e57340c0b689528cfb02ec4b389550926074c03a8333022a197602e85eb0d46195c4cf45e98bd2142a300cc4301a2022c032807d01ed108662585d282b702ec05c857912ba056c4dd4339817602e42bc8961137e056e62e80d0822b04240868948820b172c50f40bb80e2045405d815b020a17fc2e0815905db05c4648415b8672089c05d8105183e0bb450a815b141d0ce605d82ed022a041460f815905d20d1421042e99392315461b415b868a337a0accc5b13d5041666980bb822a041405d81590b820ce20acc57701760bb405c825b020a05640e08cc503ea251c044810318c5056608282ed198e270c62a8d40817702ec30082ed01f6041408a82e918aa170c02e85e70d6617742bc8159141a285426d8a0918da0d2463d890482b3089c05dc2e918aa26ec07d8105022a170c05d85850afe19740ad827702b1197662a81f50ffd1806176810505d215dc3008227141a0d34287849902fa284a300cc550aee270c1a6850f093205f44e345f1992626ca174c1050cfa04142f882e9132117c60b8810585da045405d89e1020a17c44ec85c1132a27ac2c285790a56148c2c08493095605b44b8818309b606144ee87c518da06ea2f8c105046e0bb408a89e109f60d342f84105822a276408a89d1020a18044f581d300ba17ac351865705da02ec32e8c551a1119764f589e1112e0d2c47a4601822a0bb466389e085db206c176433982e23352176c2ed017215dc300825b067208144f9460185da180417683399a7e04544ec42ed822a02ec295852306720bb42e08c2309561caa176c33905da0b4405d80b90af215dc32e810513ce285421f872b0882351232ec3390cba315409f82ed05a215e402e85e70d66199c3ee8a151376136c1ae891714111f7619c865d18aa04fc02e85e70d66199c05d82ed05a202e411385790aee272444c83610b42110421f89c48cbb0ce417680bb0a56148c11d84ab0cba1f7402e465d8bd61a8c32b865c912f148c29584ab0af215dc4e8899513d6278c2d08493112d0ce665a82ed822a0bb462a85e90b820ce408289e7142a26ec1a78d3c867302ec08a82ed18aa17a42e0813f05a215e42bb805d0bd61a8c32b8339044e285444c84fd05850ce62bc85771376272444c85a109fa271450f834f13810bb605d852b0a460bb425583390fbb041450a872b8af215dc44c84fd11290ce608a82ed0cc202e42bb805d067217ac35186130e56096c61181f519423352395c11505da198419c8d070cfb05c4113899a8cc308ec4948c22867304541ab82ed11f6063c009805d0bce17ac35986a30cce195c19c8355130a23fc51b433985a215e465c42ed822a0d4c1768107194626b2176c1150672060c17684ff936207244ca42ed817215dc176825706a234ec4fa89a68673045447d818f025613fc19c81c3196d0ce608a833889ff0d4402e85eb0d46195c19c8caf091e05c450f89a6867326540b6897085db0d4408a82ed13360bd60b889d085db0b4408a8ce105ea017208ac0b9022a0ccc1768339196a307c210ccdf14590ce61768333067a0d0c19c8c27196a180a19cc5790aee28e451a8d27087d0bb619985790aee0cdc19a8339087e349c513411581f60bb408a8c55017215dc210867d04b607d427f8cb50bfe19840e6805d0bd61a8c2fb8c1d0e55198605c866089ff26fc64e84fe8e5733fc4a3467d8842180408a4661983a270a27fca33069a28aa210c2ed022a02e42bb842104b607d43308cb50bfe13fc0448975124a336c0e68c628cc3108408a82ed18aa17a42ff8975124a0d2c1a7891d138513fe08a80b905da31544a3892d184e30e2210c2ed022a315405c8661196a04fc02e872b09fe045462a8661196a04fc210466185da045462a86610fba04fc02e867d141a0d2c507467d85da045462a897d0cfa0d2c1a78ce9123b136c51a47dd86a60d3451c466185da045462a80b90cc204fc210872b9376283450a8c271a79108602e8227084119861a68a0d044e270a176c0fb0cc2045405c857704b607d4616823705da315448e872a8cc3045433086008d37136c513466185da045462a80b90af215dc3308cb5027e017427f89bb142a283c26d843f1a4e282227fc11518aa02e42bc85770cfa10fc693822709fd19f611389c48cc30bb408a8c550af2198409f805d0cfa26ec50a84db0fba282233ec5ed0d3219f405d89890d35)) (q (ReplayFast.packedGroup 6 0x137605c88bd0b7a310a174c0b91196233c2c285790aee1604665808b116e06ec60781950f5604443d684d709ba0ba447245e78a5e148c10b857f0b0a017413b821a8bcb0214057405d80ba0ce22dfc1bd0a1f01f40f2434180220aea02ec05d047602e446f83410b7d0f2e08882ec868303fc62a85790aee331c2f383cb091e143c0b28063001e0342091c0b911a5017619c823b0a5e148c10b80b90af215dc46388df117a073c07f81f700ba23b41a084db1196062c6818d11031e064446188b7001e01ac01182f5181e0bac08887f70b42239202ec0b9198e238c0ac833500ba17ac35186130bca057c0918127031e232a11dc23b06f9179e2bb84990a0d174609481508b7f23b405c8c550b7d0f2e05c88cb02b2238c46e88e903960cd414082cf18ed08ee05c88d5047631541e5423b86fa08ec19c45bf89b6232a11dc23b0796063c095859f89fe02e464c88c689ff02e446742478bda017211dc0b9117e02e446a80b911be091c11d85850b0614bc29182170796340c68880f3017215e446388bd11da230c45b81f70682008c06b806b18fe0bac3a743cd817223b21e5c0b9044e232a1bec0b9117d0ce605c88d485db02041a58064848f02e446a82ed198e091c0c581911a22340c67380b911be02e446388e3118622dc0e78023060a01bc17acc7d007d0bb6176895d197e0452176ccbf13cd0ba62cf8338848f02e40ad88be830f02e446f415b817602e411388d482b302e403c88e28177232c05cc5770172056405d825704b609740fa8247030e329c0ad834f0c01061e123818705d20562123c159030e02e42bb825b040a095c2c2857f04f6091c0ac8187017215dc12d81f504ae097462a860105da056c1a985fe848f061c62a83ca830f056405c85790aee061c12380d100220bfc1a7825704b609740fa815a830f02e42bc824701a2003c0c7824702b2061c2ff82ed8176319426d8caa830f056405c857704ae096c12e81f5197a056e2bc80b901a2020c62180d3017633c40808948817705640c3807102b602ec174c93d0b8102ee0ac818700e2056c05c857704b607d412b825d18aa15e405d8c4301a20df430080d301060d4435081cd0bfd02ee05c815900e202ec0adc187017215e40ad824701a2004417f833306a21984174418780e20bb462a82f50af20f2c05c80d10106310c06981590aee096c0fa825704ba061c35043cb8aee17a434d42f582b20bb405c857704b6081412b85850afe0bd413d837d8172310c06981590c02018462342f582b20bb405c80bb8aee096c10280bb12b50bb60388159017215e429785230aee0bb412b825b04ba07d417a8c4301a2084c069800f0106099c0c784ff0d410bd60ac80b90aee095c05d8955038633444ac42ed817215e412380d1001e063c17a815b02b20df42ff82ed07950df666982f5848e0ba605c8c4301a605642bb825704ba3112123c3cd02b7056405c8d1a82b302ec05c857902b2257449c80d100e2003c008808302b6282417f82fd140e0ccc1a88349069e0c040c7813f141e042c2df805c82b702ec0ac893912ba15e405c80d10106003c0ad8071048e266c62a89bb03f2136c50a82e9112e042c65f8a0e85d30cf4503424782b60bd40acc15b02b20ba462a81f9127a03fc2bc80bb0172148c296837d048e25821bec5790172148c296824706f916fe2f385eb0d661a8c33385f70b7e02c44a345bf85a20d721bec0bb12b2259c039834500ba179c2f586b30d46199c32b837d102e352a1bec0bb12ce0d144ac8073069232244b242e982b605642bc80b90a4614b41e6824781a2004417f834f07610566660815918aa1f741238a271982056462a869b0af202e4068808300e2263c174860300b90ba662a85be82b3091c0ac8109128105660ad824702b234144ec4159998208ec0ad8247079a0df40c185d102b20d0417445d1831606442bc80b901a2020c62180d300e201742f385eb0d661a8c2ee85f70ba205c448a803b11f206a465b45d192621ffc4ca437d86fa28ca1e6c0bb12b205c44aa42479982091c62a80710fba263c1e645c384be046a1e6c69b0af202e406880830c060f3402e85bf8bd61a8c2fb80b10f8a253a1e6cc3f12850f2e4ee89b709b627aa123c0ff02b6330411d82470af202e40688083001e14bc291821700e2180c2bb83cb19ba10fc1dc844b0de20b4468e8a3f18de26aa1e5c18f1035091e291852b0956180c05d857712ce258c4aa84930796091c45843cb817625640398c6e86730f341e585d083f334c42e189b682b702ec05c8579198207e44ae8939142a0344666801102b6073426d8a0905fe281c1998349069e01c45068a0f05a2042c610415b82b607e666080b90b0615e42c0833903f2315430085f10d360d5c17d82ff187601920fcc1f9067202e4300867c86fb15e405c80d101060d0426d8991125a07dc05785f90d3217b469541f9998208ec19c80bb017215e438682fb05fe0c04009801104fa0a0c607895f12ce25545e7801f059a0d1416286530caa196c35986b50cfe19342df861705320a5c0c780bb09ce115c4ab81271942001c0ba816d03f20df4617470d867202e466086010e551bc62bb86f104861c32395c0bb12aa1cac34d46018b0a160c2bc86008d3702ec50c45f1817602e44b28967184e330a19cc33919ba02ec05c85790696) (ReplayFast.packedGroup 6 0x2626119898898cb2bb4579817d14993186202859a98bf2bfc528817515e9316e0b8816d167131662ec865905a2350a623c40501ed31162ab85ac87b70f6c0684c3b981a058a61bc389051214da476c1c902bd1af620182f111d9195e081808901aa1af226fc5450dee30dc32b8c3b0812137a61dc6b3085216cc61d834d08a530ee2d988bd085230dc12886571876137a621c23301e623ec61ec08b01a1137e35984fb0e4e137c3894c3b80ca30e61b584528caf1acc45e84290a8615141d98657186f14fc1c3842907611fd61a8828905f1195e2d9865707de0fb41f8884d0fde220c3c082510a0a2fdc1b580648caf16cc3fa889510e2094428283fb07f201943c58c3710ad137e28882eb09d2195c34684de986f0dac5fb4c2f8db6026c38e4c2d8aa616aa611c37f1843157429b4be38b722f8a237c45708dd283e2898a0e97ef102c2294a078aae09345034bef870e0ec256cc45f15b1199632b866506212fa611984f7009e06ea5f3c29d055200521a0c0090681015e016805697b729c45a982cd16a92f5e22f84a6979f16dc2ba4ae787ee24d256cc4c509092b3611b85ac93bb0fcc12189dc9483066456c4a3f84b609d251cca3517790cb6208832c946f2b9c06b8ab8946b1a9c519c62703dd28b60f7862f0d62159233fc67f0c5528ae1218bc68c5318a40f64a278d4e189c0f64a1988ae11c250ac37b0731284e1fa85c6941f0e64506c1ef141318bc33a4a078b6a16ba501c45f0a6d25060c2894109c11b265fb86c88b9f173c35849fb870e0f924fac0dd01aa2b324aac9550b8d27ce2cc827a93d704c40b249e79a5e30c405749e3805a01524eec4eb030a1adc31c8228826f04dc09c853693a325f41198052939305f45ae49c7839e043463c49c5821e03224e1c4bb1081270625a84af10791b0e36186a4937f0dec1e8468b8d1615824decce31779108621082be937700bc05449b997aa2b024dbc08501122aba4d9c32312f926c604880d0935b00cc00a49ab88ca156c29b49a7891613cc27a8056934703f463580b293370ecc1dc82b4932306cc4c7c07d00a9191e5fa8646931310444c2c04f01ed26062db859a815b022c06440a7815a002405342bd80fe0dca159c2b3001a0af24bec07f00a925d6016831b05060ad24b8c3810755259e15583aa92cb15741d849638aba08420fec23f03f925862988487090a00cc14282b492bf0aac245495d8c7a2fd40f7495b88260f8a4acc6710c79255e231801492ab19c41cc49538a8215924a7c46308c200524a4c38707c524ae1f6892a928f026c07049438aaa16ba4a0c68d0cad24f621985ae927304ac0c6493599c61592496c6a90ac9138e22b84e292570dec1ea49298012052a492cbf300c9247e20183e48f8b046c3e2803a923b00b40294917805e054234ec69d17c202d248ac02100d6243c2eec5e513fe1772487c0dd0075241629d815091ff0c1c01282f491f7102c07b48f9803e0b341608421884200da47ac34d0a1123b621888e9870e0f82472c4f7065d238e030850a91bf0e1c1ff842307c123760378025061e00fa46cc0c9019a024c1f046ab85c61aaa46ac08103c5234e2348536919f103c2cd48cb850e0ad235cc1b30d71231e1d482b8918702040f246918d22003c05248bf84da166a45ec5550b6610a42d748b980320b5c1878037116f340401e481b8b6a16b240bc40d0b351ffe08982ec800f047430780068fef09fc15f47dd823a00f43e2c5df0c1517ce2f985e08f57004c0a8474f825e0542395c0b117be001a386c57309a506d60db81b50b3509a613482248de309a42cd46c580260ada360c5e313791afe22583748d7b02c468f80c28d7709fc16046b986460152333c5550b551856081861486b7199c1ad46b580fe0c8402a4287850e0a1429b46b38b66155421485aa8d5715cc26842158aba085a106c20d0a520852351cc73058114060e885008d4301ac63f4105867a041234fc0751a591a7619f8c668d3700bc5f345e581fa179234cc0fd01611a5619b8a028d2300bc0a546878af22f6a33ec0b917ad18d635586348cc71aec33e465f8d76198a30dc6bb0c3517ce35185f28bc71acc2f1464b8d66197a324c64b0c9118fe325863e8c5f192c317461f8c96187a303c64b0c0d1a1634386848ce71a1c33946058d0e1812346c69d0d291a0634e86908ccb1a74332467f8d3a1a3228bc6c50a2d190e32186808cd7190c335460f8d32183a327c6b50c9d15f6360857c8cfb1ae42be46578d7e15f22e3c6bd0af9145e34f8516800f171c00346538112243a326c53917dd19060178be8890f14ec24345ad8aee16b22d5c5770b5516be2bb85ae87c715e41f143e58af20f921f0c57907c1121629d8484891b14ec24644898a761222245c53b09150eae29e83aa8aeb14e42ba43e78af20f9a30ec2e705d1185e05c88e48c2702e4471460381722372300c0b911b117e605c88c68bef02e446145f1817222f22f6c0b9117117ae05c88b68bd302e447445e78b66166a2dec4f30b3503be315869d0c3903b6077859901d9137627b81b884f319fc320427184f2163413842e9824601742bb826719da095a02ec05d024508ee0368199004600ea02ec0b911aa02e446f805d0bce31540fc857f0b0a09dc11d80b9119e01dc45e810904be0ba445c808509ba0444472833f187d)))) (q (q (ReplayFast.packedGroup 6 0xfcc1f5886e943331ac50c449582ba1252693c5b117f60d4c6934deb81e203cc6f4c02901512f165e285649bcf018c1b74de5869e0bea6f1c3890a6d37861a482fa9bbf19dc1e8483186b220c207ac02d01e928365068a149bbb0a341cb4ddb87d621c26ecc2a90911375e43b83f910bd37561a782f89ba70fd44264dd188be339a6e7c559094d373622f848890db0f44428c4130b5d1f16428886c882f105c3e2437786ee15923d7c4e909d61eba5e6c37b1799372e0058013056921b643683f507d6211a436c84907de21b25e1cbc31b61280e29d8a029b9313ac3df4d3b882213cc0258d3a9b8f1044279800d00960abc6c04dc58a8a07ea448c3f307da22426e1c1d904c121ce1f588729b830d3c1a888929b7f0dfc6bf4d819b020cba6dec32f00fe0dd26ddc2ab05060be26dcc541145936de27587d88a27144c1ea4db589d213ac3db4db386b220d26d8c4e910ad358e2798d629b5f04bc0a54dad828207b26cac28305f9224e2d88d9490c3289c66b485981c60eaa405c80b07d60fd442c47f38ff20fac3f9480b90c20fbc449444786b2111a404c80910160fbc40a480987d60fd4404475f8ebe0fac3b04dab80620ada42dc85b07ea0fdc3ba4da987ea0fdc3ad485b90b60ff43c74da788020e046d2c033005e0eaa6cfcd9f07d60fc43be4d9f90da0fdc3bd45cd8b9a1582345c4e91b3d11be273868b08dd1e1e1fd8786981710446054da387da0fe44294da18c5e07b23c3c3ed07e61e1a6cfc543126921461f683f907e621426cec3fb1b1d366e506839c8a2f152428b4957891a121c15789569b33115409e8486940715745014d97944e2ef26cac54b0b55364e0a281ec9b23139c27584e90f69363e04d8d8c8ee71dcc6c7876f07ea1df26c7c3f707fa21223b9c3f907e60fec3b94d8d941e28b26c5c28908d136261a482f89b0f117c6c2c5590a6d35fe2bb8d7e9b070d241ba4d8185fe0d241984d7f8aaa14da496c63d0a8224b24c0c22f130135f62d88d269af732442464d6580c635926bcc011001a02a26bbc09703dd138e27384e29aeb151c11f85a49ae7025c05b80f49ae30a2417f4d6f8b6a16aa6b6c5590955325622c8543192935ae11e8cd717f208a2603c1ef180e335a6b4c3511ac9359e1448283090904e609c812b090d35960c7801305fd358e1528ad89ac3289c2b3484189fa21026afc4fd1141357627e88829ab7026c37144a989521a9a6acc38b0a6d355e1c589649aab13f45e34d538a6202526a8c38b01291b0603d86c09a9f00340a84d478a32166a6a2c1dd037d260629c898097ff08b45ff81ec8d871b0c2b24d43854a122a6a0c2af1a7f05242454b0996022c2c2d08b089a7b1e6c04d88849a770abc1984d39847a323a69ac6630d4e335a698c6a70ac134be04d839d141328240f94d2d8956132a695c05f031e003c0644d278a9616ba692c1191055338e2a0893498b3338c2b34c438816310a01dc07700751f7603587dc984701d462c469d82161a72082c0750209292e1ab8a4a8c87008c3214a9585a62a524e1c53d184512be25789c2921f008448748b980de22e2650c1cd194133a60888ce8819704440654cb7804232da641c4111905348e11f8c0093a301fc4e846b980fe1ae2343c0b90d0d34862bc80cf0022033403182ff021e0172622c5b518890f6e08883da99c3125c6704bfb8b622fea68fc2fb05f20e0414183aa833b05140ce4c45849a311268ec00f0012054240dc5551035346e09481669a2314cc2534d0f8a6a084a686c353022616a421f48ed824e23b2684c4331291341e01780aa8ee30fb43b84a5d89d2139c431477187f60fe43b84a4b85a22e9a4e0c55b08be128241fca4b14ba245452b483b907e270441d43db81260f6a682c12b029d34061c083e299ff04440564cf180de0cec17a4ceb8a6e0a1c0d5c4670029069e2408033029e134c0d381ab0ade113c2cd831d06d933a61a783dd087d1d1e0a081430e8d339e2ac84a099c3149428e852b0a62337e606816499b709fc19b88dd0bc2335663a82be99a7104407b403b81ba00ea668c40d07550e5e1f6837b072d2f0e1f6837b19a1168e2d18bc30ac91f7601087dc997322fc11240cb87ba032a227c44f1971333607e8ccc8f8b01ac3e24cd18cde0e5a666c077187d332e2938535042d330e07e8cc1810a02c2655c10b016100ee0cc803a9753103c6554ba7974e0b5c16c8bb2974f2e9c16d8ba8997f0b6450b4cb988a2166a65bc0dd00d600f23eec0dd0fb9027e010806b013d32d629883aa995f1034655c37f07552a561678a948c87066401f441d883a190c2fe48bf84de22fa653c5310a4a0ec2651c5350a520ec2136c26d1185321664281ee92f325e405d4a1587da285264ec16d1681326e16384d2992b158428b86a4952b0b2c54a4c9388ae139c2384c6788be121a53acc6714e9324626984d108be122a254c62703e512962548525094932361668b8c813f037404f496786fe10344b34c8983ee073c4d14c8389ee013c19845cb8b960b12604c23d18110bbe14082ee9883040c6204a35828607b22f9ca350acd11d60a284ef08e9027e01e85f3013d31fe5c48a848c9b152c3264b8985a20b5c5c44c7d8ba6312c15f4c7b89ea2f925e7c55104322f3a639c54f0ae931c627a859a91f309fc47c4c6b8cfe07b2633c16b14fd) (q (ReplayFast.packedGroup 6 0x292406e86dc949f317c5278a5702e22be2534cadf122a2c62533c915162d024604880c8949f2bd40b98a4e8ae315c45378a7d14ce15c45378a7d14d13b963f88239102529be2b8817902f605bc5374a6782e6299a54bc2d105922a5a0a9c2b90026054a771c00b00260ae26c2c37f1b093b0e04d8ec295eb05d40be8af497a3093445e4ba789ee2f42597c4ad05a62e9a53ec17502fa05ec597449194fa12445374d118a523442770c0d702393abe68a8eae92af13cc4ab4edf802600440f54e8f89e6121265ac40d055632d44af4a1989d20ff4331491f89ce28621c6c011071a247c74783e08ebb20341fb875c9dbb15ec5a7c4bd169d3b461198ed08bcf15dc2f3475f8ebe0fdc1f888149a7f13d41588d3e9db706f4029c07d00a53b66231814712bd199e21986669477239c76c8a3a8de71bcc04d86ce9db30b445174ed780ea01cc4ef47ab80661eac15c4ed5828605043e44ed38a7614e42694ed19cd209da767c31900fe0d241b84e0f89de383a766c31b05753b2e190891c8d3301d434c4ec98ab6085a763c18504593b160a18860892b152424a4ec387f62f72467c53d0466233a2f9c0970be53b0648f8ebf99fe0f82566c4fb1599383e0a284708d8b002c3624b4f828611c2599c4f5090d29d6707801494db155421e85ae8b9f090c2a284b717fa173c66b45718ae229d453645718ae205c40b68b3a8ae32ccc0bb8b4e84d315c4134411f888a047a75ec0730382091a75dc5950b2e03ca75cc129122d1ffe44987ff17f53ade015897c9c5338a4141805c9d6b090c1144eb389e61232758c08b011e0f8a565c40f075520a606e8aca8fc320a412187e09d5f03fc03c81209d5b141c28483530b5d3aae7558b4316f205ac5ae4eab9d5605e40b78b4a9d572ce40b98b309d5316d472f85ae9d4b0fec3314acb81aa2b2a259cea509653a9e0a181410f453a9625b84bd115112ce45584b3115d3a8e25f88aa9d4305a40b2820918191e2e1f7878a9d3f02340524e9d846203ca64bc0fd192d3a6e24081529d33157c2694e979a420df274ac019006d3a4e02f806306e13a460648e8d80123a32747c11101913a3600882b69c1b004c0088e0c9d1713d42424e8988be130c2434e878262058a742c17b149d1cc6384873102321b8a670cce1182e122a741c2831ba93a062008d0888e3321c288847082a700cc0a94e7f88ca129a144c53107c60f941448dd485ef0d3c17b4e7d87e2198a73dc63904550af618c82bc9c0f10cc70346c98a8e1b246004d37867a34da05ac10b016917762ee8cb69cf301fc1a4831900a6003417b4d018802340273bc24d0441214611b88509ceb08e41154c9780e2046c64b80369ce702dc6644e71859a2eb2737c40f17e139b62aa838708660ec2735c5330a4a084a723c4f5196a122a71fc137031d00ee010803a98470cdc6114e09809e382222bc4e708ad367e2dc8bf68f0f1e1c6cf4d4189ee35024afc4f312bd190e0368642921f01ac4874d3387fe38fa195c4f51c8d069e16f81a686530cac2ca83288d330b5c699442198460b445ef8699000a00042104e6983ba0192733c5b30852114a732c3ef0b8d39762d983ff1cb9398e04d81ee9cc30bc41f04e5f849e019272ec42508a5396e27488689cb3063c0de4e57882a30026a2c0431a89395619f83cf05dd383e5b08e0e9ca714d44b14e518a4e14a404a4e4f891a121c23082b4893f127c29b48fb846223ea5e1c6a717861eba726c11304ad392e2ad84a6870b0e041c280d09c930bf402e4e4788c6051c24341398272063a722c0f701e6022c4dd4e439c420052712ce25105d390603182fb00b9378e2ae8de2833706140cd4e3f88462522375c4ff0dd617aa71ec2a307060eaa0c1c183045135662ac8d5896cf163407b4a4196ce290459a4e378af238da71dc23d045525e627f805d12f217da71cc225041d38de5b08c21870e308267dc59b19f603ca71ac1850451379e02f8de68dd7062c3758195017538ce08780d09253003c4944e3181e603dc715808b196600c402e8e2f85060052716c2fd08c20a0c2454979831625e2715c013001e15e40688c3500c638a66a5805c9c4f151c0fe4e258472200a710c405071e031c7108e239baa0f92710c40507c6031c00a4e1f818a0f8a70ec55b1c372d8429b47e5847a1f9262dc01b006d2dee5bd8a6b18b62cc270bc2cf05b62a12707c55d1ab12d860f38b608d6b00b435a4e07870e381a5bdce171c1d2d860f4801495232dec548817116c12f162a08bc48b4715042d14e19844a048a3f2c2430fc919961ac86649c2f05dc0b58a709c2b2a345bc817116b9384e5f38d0d8aba0e2c0f48536842b343410a432d809e0cb2708c23d0451383e5a58c5b14f138360f582869c1700c4054408d811a023c29b4dff9bfe2d2c0ba8a789c1310444724e07880a0f826ebc3890515374e6eb83f31ba5381602180f29c070194700c043188537fe0b9817d14e10c5e18b859a9bfb0d4403244b1896222ba6fdc5411131128e2ad84a286d721c41f7884c86c70dac1b1806498d737941d8447198d611c26fcc5590a6e06ae23281aa9bef0a7c1d546c38a821b0a6fac2e713f5339e2998ce69be714141aa4ddf9bbe1892025c04b19a5357e6af88a49be302dc0784def89d6139c3e7445788ae138250cc1431431376e1f98dda9bdb) (ReplayFast.packedGroup 6 0x291407c803511e223bc0ba817b15662ac455c8065183204a41048333040601c44d68abd11f22afa136ca4502ea05ec5598c17156109666198ac0848f0cdc16486ba82cf32847778aae80072ae40fa8205155a000c55d4103948a059c08141cb806a01920b3cac7069a23c4477808105c60dc40908ab90102230c45f84f703c504861b8840906e9042e01a82ed148a040e55b81710a022aca07cc011157e040c55780f906660d0c19e8ac515820f7417f40f982062abc55681cb0106042c56280f915860f2c6668ab681f3042c5628121157e03e45564121806a019c13c806506962b0a085c00f02422acc77b812115662ab408581cb0106318c0078d29048d0486556812103ee059c55d4121957e04845648493155a042c0e580830d39059e0b38ab70242104c01a81f51572099c32e82588243241c0904167856a048655681cb0216020c61f410382ce09b45648aad157e072c01a8907020601940408ac3066e3102081c26d15922ab40818abf03960ccc1a8834d02422b045618d150502389415f4167956e059c4cfca37156509b655f81671566124c5568035133e09b415a8247156e07dc55d89b9157109b60b38ab304da28dc55b426d955a059c559826d157207dc55d899f006a26e24dbca1f158109b61368abe933f2afc1a281671566124c55681030396020c0fa869d98c6091e55f8aad010600d4033827900ca2b0c1a58349158a1a745604167816e091c00789a302cd091e4cf8247158e12644db8abf159209b61a28aad0206020c0e58c62848f2afc01a824706660cdc1368064848f02dc25689e7120e2ab408181cb048e2f7c4db865293cf39446738d53094126e61338252936f003c77b49a383d235424cfc0711489241e01a806704f201941a68ac284db2b0c0408ab702fa29120e5c907001e058c48381cb1592074c13641cb920e003c0c78ab503962aec0b28ef31de1127e24e849e920f2acc0e48c5d15691a560e88ac9006a0d34774465d9126088a2fec4cb09662b1a2fdc06503ca0d4c5034501956e05f456384990833305c77c40038212000c618838f84f202be01b82d1157d000e0848003000200740578ab10bfa305c68a848f0d2a2afa162c0ff157502d608082d104f20d140e6824702422f7c68a82c5071e124c559816903ea2ab452d80b4871f07341a282790cb90b1613c81211a2a267a098c1e303ca0d3c56082c5045e068409881a51cb10b1626d8ab48587123c1618ab302d207940f1822f14de13d4265821915710b0e247849315920d4c284427980ea291201acabf006a2ab2124c2c90fed00d601a8ac300f20cdc07cc421148900d65228abf01f22aec0878aaf00e2044c5628aad006a2acc1a1817118822adc0e48ab502da0b0c55840f9955a00d455981f701f202cc01a8ab303ee073c07c80630bf62f7c13c8c2902da05c45588ab711aa230c0d0825d156a0924038812711da1674280848f0a1a2b22161c1a111a90b061898370856b01cc522426d9c2a2aea01ac03502d22ab455c820504d900d655682b5158e12645648abf068a291401a8a4500be058c0948ab102ee2adc0f28a45157205dc55b826704d900d655f8ac9091e03e40fa80b30bfa345416182c5006a001463181d3039a387c55d42b5948a05ec5588ab9183208141608aac84db0b045638a4500e22aec07c806300be23c4477838f03ea30640b18e8702d22ae4558800b002604d40998ab5091e126c24c81770a6e2afc5648ab7068a3bac47c85d7157a241c16382d115860e7c461826d056a09bc0f1841906e90e3e1608ac7148a01c455d89a315920e3c55f49a380c6225e24c8508871f074c1a289a2858329140388abb01f223c44778897159205ec5588ab90252306460b8209040607d4247849d157e14dc1698d03158a044455789b70ca6279c2fe8bdf157a34542ec89ad006e0e3c001869505822b0c19e89b89df305dc5584897948a01c444b8aaf02222b1455d817b15622afc681c07101f2017c16983431a9207140e58ab7156a06840f148979a06291455f8345112e05ec0948ab0912f022407c88969a0729140e681c7156a2adc681817b15613bde0fa81629c3f387c55a4ef5838a074c55b8ac919530204654499f891e267a619c34f1589057e0af8c330ca53bce522849902f62b1a618cc3101653bc655c8c5715613bbe06980c89ddb03fc0e285e29dd7072c63c4ee98386307455b49ad850e26b2773c26715713b360648227155d38961688a448d2f28dc559869718ea38942478c169c4b0b441a282c29c3f3a1c70ac205157128de0b88a4492bb25741154829835e1ad2400c4ef09da1ee23f0c829146d1eb63f0823910011ea611e87e08f431ea43d082430f591ea611e82390f5120fe37d82390e111bee41f86fa9ab71f947124ca180e2046a62fc81101361da258ccd5b0e492c5e5b089628dcf1b9c366c09b0d992c4e2028e1e95eb31a466145d18a76174256bc033057529f6016853b0a7a29f2569c031015529f61418ecc8d470d1465084930d4529be4f58c17037929a629c822511a1299e14182b894b7001415f4a4994922d0c5ae816d15192926524817502de29aa524cb3102f629c2523cdff1c2920fe11e86ee8923293c248883f148e05c45344a4794ce2b5a248c49102ea05f4589891515a51246248817314b6245452344918922))) (q (q (ReplayFast.packedGroup 6 0x1906119822f070e164c2c28597091a12140d686410a4a117c11288ef1a36291a628c72d0e0a046436f4c41914634943cd4c399a7e3ac40524c33827a34e2618c23d0d8530ae74980c89843108c2294c058f2e21f46c788aa92b702dc4ad4bfd8a52148429785351c7d0f9632e83e48cf703ec33d4a97859e2a5a5ecc53d1b090e36179838c833713ac0cd4b69897a3b125b3c0fd19412b0e0078ac2968b08c46a2494787f6251a4e4c17113910bbe19e82ee967702044d641a5881206920cec5770339092619b8248966f10346fb46eb98a21baa588c0691d292b7e2ac8e7e857b0d2415e4abd88122af234ec5b30d392b6e2bb85230a56129c2834ad180fe3b2a0d3c12b034d2b261648cda958f07a41094ac5845e3962561c0091c412b062c28e30957f15e46104abd8b7230e220ec41d19812aee0178c048cf701ac77045f5832a17d2304c02d05060c6c15b426584ca09ac2cd441f883e19ec30445ef8a4e343a2d0c10d0b4217ba55ccc7f17292ade152832688d711ac2654ab58a922ff2559c165182e118c2434ab18a9a2f5c60c8c66955f117c65e84a0955b058409d4a6f8812179a52dc0971be1291622f895e946f08cc02789e79c8a06fa4e3c53b18e126e627e88ae936f100c27982f305420cba4d6c34d06e9204e409809b0ed5267e21a8b1292b3119c0c749078752194a463c031118d23c64948d06815300c41d48beb015123be66f82128d9311fc26646c78a8a158a1aec33706b918ce11e863319c5195e11e863388861b0a2d3c6c90d8e189c31d865703dd07f62a3823f0cc615f42d38bdd0c6618fc20a81fd0caf195c71d4891944e254a43cc0b71d8d17765798ad116222d145a383050bb921ce4ac822a888f0fd4223483f85c60db241dc3370841200e07e811c8e3f16a465e46fb8a76350471b46bb893205a234ec553085a16ae28285aa8d2f0a9475946958b6a09d215ac34f0569197606480cf02220f82329c0311af20ae22fec039032a29022fdc6dd01361c7a2e5c3fb1a5d140e198840305fe0ca2280c5530b5d12c612985ae895f03cc01480f088e712142308d8088333afc4fd438f8fca200a196cdb310ad00d601a84c1096222aa0d2c5190a460692160c143058207ca176c94f09110b7e0a18c86855b0ab466842c588be13146ec42c3846603c2160c67f08e509e613c8dfa856b0a0c17f427989be223a139c011001a0292136c349185502be0578adf15a2064c56d425f8b12165c139425986ce2f62104c11101a107de2dc823104e9067665e85fe81b7139c0a28ec7030a067406d81f0839f0fec04d8d9a839713d424541c9830a3ad20d0c89110e621e20ccc07f00a1059e27b832c826314cc292820e82070c6c6ca40f98df6090c41f40b5846209da057c0af16d2065c59d40af8332065459b405b8b162d9a01ac83b095e210a001c02d1c5d00060008a4500062acc0e181cf039205b455b8abb156a2ac455c82670261000e000805b148a00d40578abb038a3bd455b8ac30006072a057c00100b602ba000c001157e0cdc1a283431586040c564400181f2000455980af9c2a2ab405a8067148a30645588177156e02045618421157d000655680b500ce29140b88ab701022b0c07e85e30ba602bc0008c3e815f02d403380af148903e655680b500ce291455d810902ce2adc0408ac301f22acc0fb81a081f3059c55b80f91576072e5228c191562007405a8aad01022b0c08480671d0e2ad477585d7071d059e07c8a4502ee05c40b38ab102522aca0b3ca4502e2058c55940f99576072c55981f5155a042405a80670bc631e43048c6904122ab408480b5148a03e401a8ac301022adc329825f02cd08260018a44839707d45568abb021202d40338a4502e22adc0408ac30343178c63185d3000202ba098c1a103c1042e1a481308207042c56240b5816a267c05a82b5148a00d40e58ac3182a2b0455f833d050205f40bb810315622ae45648c1718ae071c2478abb155a04242e541cb816a29140e5817d158d072e05a8a45006a2afc19b81cb091e126456481c702ee2ac455c869718ae140c55d8aad0b420424562810515820d3c03241cb816a106452240b5816a2ada090c37102420dd40d2c4f717c504c616f82c0816b072c55f81a503ca078c199826d041229140988ab300e20b0c56180b515920d4c13c8ac518ea271c7738aba816b29140e8816d15622ae40d08267156a0b1405a810504b10b0e5228071066600d408182ed06921a545648ac5158204046374279948a040c1a889b7158504c60f185990b2a08241368333158e29bc24c8ac902622b0c13c8e87183206f213cca4500e216642ca816111f22af416f831d06da101c15984811cb104c65228131158a02d455a80031d0d06960f180f9006a09e42cb81e5034a2ad455c826701ee3b3455d427983ca23c447788bf157109b60f28abf0cba08241368ab30a02123c563849305862b2456282790bf617f213ccac3066e0b1c13c8209158e29140b68ab109022af413f8ee7157633544e3465d841209b4559848f158e134455f849305862b242fdcee71afa141a280c1031592124c55f426d891e08245638c1713d609b456188c303c608bc0de84f505c61332136c48f04122b1c4f58ab5006a09b45648abf148a02d41618ac484db05a42fd850684130824247826c8413) (ReplayFast.packedGroup 6 0x1a10fc78d1a7a28343c1412581f2037c1dd83b3012208cc0928d3d01360ebc05e8718824b04946dc8722824b0fec6c68729142a02f433686391c7503e61d983bb0122163405f872107f6026c6c6873f0aaa10a42d782370e52285405e8872817f08cc36f4007845608a405f8125000d037e1d983bb012208cc11780df0da20ecc07c8d9d0dfd0876209894281f30ecc1dd858d1032204469e882f142a155421485af017a19b411b8e7a81bf08bc11981910e0e1b442a087010dfe0fb405e837b01360e644aa866d0cea2f0433b86390c0e18bc1ea83d107ae08ac4a381f108360914184802301b301ac17a4091846608bc048854701b2037c36883b3043a1c2407c83fb0dfd03e62e38bf519c61b0a06fc0d9076634cc05b822f0466087406f80f9075e2c6207cc233045e087406c80df012203e42118db9145a151420e875883fb0ebc37140f9876634cc05b8bdd07f60ebc39240df8466151c06c83b3084608bc10e8091070e1adc4b280a704aa087c3f28d3d1601036611782330a8e02441c7855d01f21b2c06c863301b21b2c11782330122151c1c7855d01f214fc2108ae70e990366365822f046602442a3838f0aba03e42ac853f104211b411e893501be07bc31280d91cf503e610e863d0e5e1c1c1e4811901f207f43ab446d8f22173c3a8438f8d960e3c23640f981f21d5a236c22f0466151c620438f845e08cc0488597096211bc1c785c717ea19c469a84ad101e1d9c04d839d03e20a3409e846d091a2092237c657096216641c3846f13f608bc119821d012236e404b83ab05061b846718da9055a168a370c54101222b9a2d1c599070e0f8c209859308421d345b08e370b4602540d54657845e2084258c599070e11bc1f18413186111be36584b117de104c0488233016e33fc671822f0466166423783f70cae1c0a237c46f0ec2195e6048cf31c7511be2a0838707ea195c3ad838f076a0eac4b386d3051a1d8c25d846e8d9708cc117821d0e6112c61198547045e0874258863d8f3e229c08c882e896308cc05b8547045e024431e88230ed20fdc258463d847a08ac31e863f17ea15f40f780df0dc11b0e62f81ee8d6f1e7c761888889631adc31c8e3b0e0d110e1fa83fd0f2507f622181fc843b16642c684331a1215542d7821d0961169e36b83f70e35151e1dd8233045e3142281c53311dd10d60238064871f1d741fd83f30ec1027e44383f31149024604f83bd01220e3627487128123027c1c7855d070e08bc2c985850b2e1b0c04884cb054a0e3424585330b4d0e3604f82a50b0a164c2cc8233071a151c218858d0b2e06d417185028123164c1178233071e151c21a809f0d8616641c385850b2e1b2c04889fb062604cc24285330aba169e11285a68123157411280908d97027c09985990b2616142c68597054a1a5c0da83308d87358c0994091812223ba2d2c2331809027e09985470846027c2d283c68b471dac2d187648c6b1de46ce884e8b4f280c47745a58b3208cc27485a5071a1c4a2d2c233013e029c2a38599071e157427483870b2616142c685970b4a2d8471b894f140623bc04a857307ba169c0da847d065e1c4a2d3c597091a0a3411986df039e1c822d2c5990466151c1c7855d070e164c2c28597001205241f28e890b4a14cc4778dd50ae60abc75945a5871e13a437d87128a8f0e3c20ec38712c90ebe4968e3a843b0e1c10e438f845e16642c6838f08661c5c684438f813e15ec119822f075e107411c823d0eb23b9404d8d8d071e0eec398441d845e08cc274809f075e09542cc858d083a110469988df08460eec22980b7043e029c1158b1b160218f458c80fd0fba1aa457089530a8e0c643f5441d845e08cc39883af04660e1c1e48599083a04642d2822b016e0f8c20980f90d9d169611983af0d9e151e31d86450c7a18d45fa81ed17da05ac130441d87921bd407c84130202252405b8e750c7a18fc5fa86350d9607bc7138d75068e1072210c54704861664361856508261a9c4a4863b1ce50ebe1178233013e15ec1c3859908420ebc3a68d8f0fb5108611786ef045e1c3c2d283bb105e1f9421045a58b321c3c4a480b70466027c11782550e6208cc11782430a8e332431f86cb0b4a13ec053821b0b4e2c22387c233013e029c11782550846086c39882431602169e37f809b0da11086117809f0466317c2cc8949016e25721d7c5450aca28b435386a5102618ec5e082431992256c60040f98472169c691409f876e0e1c04f80f9043b10cc4b240f9845e027c10e85850b261664119870f071a1c441c380f9055a00545b08b1719de025207cc097075e03e210ec22f044904ce273873281f3139c39a8db90e6d027e117821d0e1e13a41d78599045e08cc2c68c390842095407c809f0d362cf4540858502da2d440b48163026604d45ec409f87220e1c668831b013d108612a8391070e3b0466880f9013e2e1458d8b8315020c8419e807108422e1a61cc4331d021c5e2aa85af0963043c258409f84aa03e45808b1b15c2021404f47118aba0e1c0f38c0d04251c3e1d784e9076e39b4388871716d21c5237ec3b709a5168e27e85a2875f08bc11983b3075e0aac320c4e90dfa1b5408c870e875f0e1c11985990756190429283af187119062cc83b5076e0e1c1d5864118de08cc2c985851a7e3a7a637c45f09a1)) (q (ReplayFast.packedGroup 6 0x203620585b917e1201e27a8be28fb713ac37444a387f2215a1b2c7df0e461304251870b095a1f6c4e083650a15023e0478e0a8947128c3ef480588fa10723f5c5330a4a085a3c6c011001a304c27a878c8fcb150c45847df896e1ce23eec4eb0fa91bc6274886a89471c8c25186f10fb7156c2568bd702c20b945f38aaf1aad1bc639187d7095a0dfc2ad8aaf12c9098e13186f08faf157c1e3479f8f8a18a239ac45f05621cd2251c7230abe12b43cf84a30fae12b422f84f5090a0db415583c6894712b4391879f09461f5e6b1837311c627023cfc34d1381128e256836d09e6319c22f8e8f0066052c251879591c626b2375c6eb00b91e46089843e8f1b12b45f3894f09091e1e1cf85368f072d844e1477d8a66149455982128ef72d8400a841d0716348404a476d8aae094421785ae8ed704dc0dc476987fe166a0a7c013001a053a3b2c3fd10951d8e7298cde8ec30dfc1d8475f9a020d3c20c475d895e015474e475b870e267a3abc61f1d22340220cc381080210623a8c231188d1d3629e8579070214da375c2e90dd51cd629e8bbb1c391cc600381bc8e4b06e41d781ba882b2864732877a86ef15041f5841506ed1c8e25e87328e37281c1a98c4481830fc4060471987f60fb43c4464783da191c67a471782c2392a388c23d17891c3e12580648e13157c602470782ce320c0198a668e070e246fc470180920ada37fc2330df7013c20880f28deb090c5e086391802104c11580b71a011bbe2dc80b48dc314f473746dd8aaa24f222bc18508ad1b6e75685ac8db310345f246d78876019207cc3cf01f116ae2aa843b0b551b5605a8e7704f51b4e71980b48da3034474e46cf83de025c4c446cb9c1a0ada345c2330d1516fe2df81b88d87367c65486708d833a4c5fb450189ee2f92212c4250a011ade2198a068d1f13dc4c0468b89ee013c0de46898d2a093c734827a8cef08bc13d45018aaa2fba114c501046e08a233ac2051d0d128e0b084a2852f09fc14b46718b7208c413d465782d6231231ec22104e118d600e8c968c6713cc55b461f880225c2303c337057d181627a88ce8b9f108c5f745a58466013c27b81be8b470ea470540f5806203d206dc6890d1e18e430f862f01b5166672f86948a7f14fc5538e711765151e29985290a5e14d461d84a68a7f292c54b8a9e8a27285409e8a0889af118c09484868003035c06a800089772b9448a8b0e896b12d425e84c1107912d675188428327064c56744b184a635bc12d4473859210821e9c3d3016511be3ec81d9105911b60ec87d688872eec1d5442184fe106a20ecde314e9106e1a28c7687af13a43bb43d586760d821e9c345122106760ce805c87a3341c569848a875f00ac0a8438f8752029a184c0fb01fa296217ac44b06d90bbe221877707ee217a173c35105f10a3e02f806306e909e629e881684c32ebc5b584db1755091604d86de84830cec360421f81da03dc2028e32843b07845bb41fb838231e208cc08106e904364dc88b281f30bbc4858d3681c304441a78c0f0022352a05fc13d03d902460678093076101ae08880cc800f08bc0038547105607ec05f400781f207bc31786b1177e08cc03580e1000e04641da86d2800f03e403580e10122001c11987871b1a04643c040e181f2001c0488233045e1d7c6c68807076a203a035c0f9000e0244119822f0322091410e875f100a20543b083b5017a20341bd821f0fbe07bc312862d0cee18e4302867312560f4411580e107360cfc086824100d623fa10fc22f000e03e410f881f0a8612dc642421d81f2024410e8261017a09e4516426181f2001c04882330eda0ed43c38d8d0ef9087607c81ef0c4a18e433b8007012208cc2c6822b1cea38ec11b8261043a1db43a88795076a15742d787870efa104c4df4261800e0244447421d81f207bc3128639045608dc71d822d0c5a181433b8245000e16341f88bdd01c200e414783b504c20c2449583d3043a21ea147c8390aaa16bc20984d707a5098607c81ef0c4a18e411582371c7619dc0038091046616341da8261109218d41bd855510d909862cc8597054a11cc47284ad05ce144c642424581f2001c0488233045e1634122881d0f1e20dc44583f1017a07bc31286770c7208ac73a8e3b046e1fe444f855d0b5e104c1e8837b076a21d2122c4e701f2001c048823317ba1e1c1da876d07e220ca07cc22f01f21c12092c4c518cd03e607c809b024a0ed4390423989d2213207cc233024a0ed43c0800701f208e210fc4c5043d08e6119879281f3049407c809104660e441f986d90d9e09142fd82390d4e159c25684bd043e1b6a11cc3910abe189c33781ed072e050c1468238848b0dec25b8c948473165c56c85a4843f164c2c2859706562b6422f8e12824b08cc0fd812501f2025c04885990b0a1b6436786d307d6087c36d82390dae09142fd845f177e13043538d610cde04f41cb828d039509161bd84b5192908e61bf83ab1c7a259c15886d516c2280c34586dc843f08cc36984bb03fb050c6b041fb82320496003872c81f308bc382854504722ef435286b10c6219240fd826102d6365a06fc5331aa5030605e8ddf03dd001e220809104660eec1dc83b301be03e42ce8125043e15042b286a70d621b6436b86d303fa18ec3378649141a0e5c04e823d112233d4060828f00ee) (ReplayFast.packedGroup 6 0x158435386271cc60f5a55ecab70f5226f255cc7bf1cc61d2255bc3b30a220e34177c2ef18b12ac62628dcc815b09cc05647af8ff61bd445241d183a233c2388c1411ac116fe4f585be89d31c4440743fd87fa13ac3d7839709d21ec2244c4d109111da62dc8768955f0b9438543df91860f7c0b3482b8f960fcc3df47878f0e187a09dc53702762eea394cdef18b10a2614483e50192018c17c42eb8e520bac38a446d88da20aa555c2a11065234e09788d2954710f475448df8056237a54fcdb50a221f142b14a9b8aee38fa458c097082b22c420a478f80c603221fbc3f70f1d24b65cc892d172125c621e83b0850f1b14143846890cb033408781110b5d200621c8b128ee30e5c426419992e21c2a028cd8100520664028832700c235c21fec5630ac21dc435386a907f91eee6da8c588e8b1dcc62c474390022192388c88714ea1c421f8c74307f60fc43dd47438e860fb43a24a979bb6223c1f68876952b13b42be486590ca13c43e94a939b060cba3abcd951d061d5c68f4a8381ee015402f80d094ef29d41f98d5e94eb35744434a6f8af23182455c8ab09da21a2533cedb03711da62bc876894b3322c3c883b08e07329c3814a4b8b163a7243cc5830af2160402e8e2910f1270626989c0945b344c08c496789a6259a50cc559035612aa504c9fb0aee1bbc27f8cbb0b8927ee07e85f0938312d42f449bf879e2a8a3fec6b3069a1ff2381cd590e0600524dcc011057126b602d821f04ed267e1b682d492e325c4396495b92b629c24c7c033056d25c61ac871292cf0b54385495b96aa0b445ac495786da14fa4aac0310571254e159885490f72cfc1688b4082a712040a9487986620bea12dc28f04b514fe43d853e90e72a8c53b84db155521be5db8bb109b62db23bfc6130c020b2430142d58efe21bc16d82d5150521be54682d717212116439884490ab2ae442a8c8d151109e62798278908b2a345cf82d117312106420884490bb0d64434485597120b24541482f96822a240b68b588eff2e7c54482d917191dbe13d82751822096a251c579080a271a1b5c4a306d51d064a787828d070ac4051861e882b105465a444390f221541f5885c882b0aac20684f31c7a360401584431db20144030807f05fe1a0a1fec415105e1dba1f7c74107fa0fbc3a247418e820fc43d847198e3221bc1f8877e929326ac0d58e1c8fe338fc34547e79c7603540f747598eaa36743f745158fe20fec3ac44e789ce13a43f3439b8a2a0e6a4a3ca2b09aa3ad23d6c4c50f59125622c84fd09291056274841491170fd42b1487590ea37b41f6888a8f1f222c1f8878e9287157c26848b18556187a419c4f319223aca367c3811c4634022f3c4e91cc908fe37b823f128614442a285610d4e189c36f8a190e26179c73187208bcf20cc0f7813d012e32d22e6c45f17b108fe4a185110a8a15843538627047e36b4374423f8e0a14ec2a285610d4a18c43538627046613d4367840b0bce1cf411f854503da17340b58dc48d9f1cb4367871309d222c24a1c7330a22151416f494185c6134a49ec4e7169d24d60998b4f0e6524c605180a1129d1b5e0b88b70848b0914390443d887a1b5a496c2cd151924ae1178e0487ab01ec1ea45f580d217d208fc079023d20ee038883a917b207c4ab43a3898a22f2047c3a3011d24560088ac29223160c560476d8b661db240fc461103d0e0e1c18b36921703f449848ff87e6158a120c1c7048123a62618ab08bfb07542fe475f80ee3bb208fc101023d1066006804d00623602056c41905f2018c056875e913f14443e28c588eaf018c3ab45998a0a1662446c7fb07e61fba416c5791059220644083f3113d0ad602e82b507611e260228cd287ef0fac1fb87888ff31fb41f987f890eb37b443a484b8a223162423c81b0876397a40ac40b11f6022c74e47df8b2a160429b808d179116362c4858d0371128e1f684a28a2320541da85108f73044c12d4723818e34ca288c72306ca205425687df1ac6212c6e987b9108e24d41b284ad0a2215143d2888d1ba1237e0d7898e90db139413c8a5c90a721b41fe8852908f358c3dc8db4905f0fc442347a9905e1ea2427c3fd0f2d12c61a5834d0961169e2d383f307f61e4a425c3b910291ff628486b28f9b36743aa47b986561eb60b188bc8f5321341fe87808a8715142a187fc8f0b1ea43d645478a42151a3b2cda310960fbc43745a18b421d943bf47798f720fd43e647758eea1e141fc87788eeb0fec1fe884e8b430fec1fc8774868f0d1c2d048bd8ab22f5a446c4fb128121e61f783f511191e2e27b82788eef21e43c5877690f30ff41f888568acb28b42b280970d4e03c431d887891630fd44de487b965e2a5454982d5153521ce70b8a8905a62e52436c78907de1dd2429c3f110a5212629d84f314dd20f601688fa907322f42148abd1cbd20de09e88339b2e1bda417c3fb07f21dda416c3871bf107265fc81c88f0f14ec23e8786904708cc4e3481f85423a3a40ec4b711052066734822f04ed1e7e015802f01ed1e362ab86da86cb20541da87df102a0d942ab85770e4614ec256845f1ac60ee46868bd702c22f9c6e68ad905ca04f43c684e50b2a3624409879e902f13a443342ed8142028c17647f590261fd4333473585461cd240ac4c10e15204e21988e8902314ec55f84631c85))))) (q (q (q (ReplayFast.packedGroup 6 0x15c1da80618a22018411c8d9d0dbd105e0e582e116650f5e11c83d101360f5a12fc1cb08c6063a09dc2b105461d0202bc13b00ae0254288855f04be103c24684f51af60ac4151865f1c5a2d8420b83a10b99105e29d84d10bd222fc20b465f89ea35ec15182b10a7615e448a838111fe38743ac448d8abe04ec12f8057091a02522b2c40f014603da246c48d0aca01f44f1805501462ea22b2cc11081e08c474e80f7095f0284068448d8d0612341518d7b132212341c082a3122a1a0c4a7840f1bae12242ad8e9d07ba0ec2246c68308572d8440843a180ba099c091425f8abe097c09d84f51af62fac1d083c687a3283c11c43a189ea08c429d840b101a1da4488810300ba30d46f5425f9b6a144412f8dd318b1097e02b813b11aa367c211842b02aa0fba107c40b04621d7209dc057012a097c22f813b03ba072c48e83d109ea08bc0de845f0396156c29d8d3f05462d845628c550e9a38b417481370742083a1e8c13b09ea08bc12f845f0396015c0ee891d07fa06f21c2c08d07a104ee6da851105de0ecc09d425f80ae157c1c284f5045e07746bd84d1123a097a1c2c3850a221bc21c2c3b30abe04ec27a822f0d0a134412fc1390379092e245848d19c204c209dcdb50a2201863d48c5880af025402b845f00c208c409d84f5037206fc0e5804907fa0a8c62a8b610b3e270a09dc0610462157c09d824b1af6162413d424b812a015c184825e8277018404a805704be157c1848d7b0b0216240c5840f0462156c22f853b04ee0804125820502750c2615882a30ab6117c5b0874d1b2a25e439a818b07fd04ee09d8a03070a12ba12fc0610abe025402b825f1af60f1c2ca85810462117c29d86710dde08041258a03179637ac55f80d084bf018429d809500ae156c3eb8beb0462102c33886ef1bd608047058c35135a00b44654061812a015c22f853b04be13d411781b9037e072c48e802d00c20ff41518dbb16c234ac6df88e317b202e427f805d061217121fecdcb031d097e288825f0de102b6056861e84bf0ecc04a80570aca0ff41268c4504be319c2f3c49904190ff66da85110e8a15942dc83fd0b2f165c13d4565812a157c2b28bd1078d15966da85650ee6212a2b2c09500ae16e41fe85810b2a165c13b8201040a025450185b90ab6117c2b28cc5095515961d6845287ff079c55643fd8b72015c22f8db50a22122c1468beb07fe0ff43ba884a80af157c32f823100ae13d42f34057812a1bd402b44439016355422140578cbe157c04a80570da208c46da840f0a22159c26886a70d52198c17682b10ee2121c4a7891510160c442a085648ee3160415182b108f61e0a368c231081e16e433886ef0402081c102818b09a21b8436882ed891214c41768aca8da3160429d82b108f604ea32fc55f0cbe1b423acc4d116651bd62da824d0f191b4628886d10de336d417746e18a76121c295859a8da30ecc02b46af9c5a0172342c4d11af600b4727465f89ea08bc2f3c1b909a20cac0c744178efa121a02bc0570fad0fbe20588150da1015e2af809500ae165c26885b904ee09ec144c2050ae1015e02b89430919015e04a853b17d6015c118840b0ce21bbc6f58201040e382c61a883d1195015e6e5805709ea08bc0c781b880af015c5f58dcb0b721444144859508fe105c0c680af07de1eea1ffc3ff082d0a2604a8bd117d6157c268848712c2393c006828900ae372c1468511031a0ff405787d885130ffc14443fd8a82335c353866f07f9083e13288bf041d111e1268694882f34cc6158c2087d716d4370432d87ea34d204ac0950ded0c4618883f507d61ec204ac65f065a1d6411f8095081e144429d841709ea2f9428885450ac21a945e086a9081e179c2238857157a21aa33cc40f039624c472345e7911e179c42f465f812a1d64196823f081e144429d841709ea2f942a285610d4a103c3d784470dea21aa223c5450ac21a9c31d83f50de1105e2a285610d521c441bbcdb50f96284c3db432d87660252188c7c31cca1eca075c5550db5039e2d58aa2812b1d6411f867909ea14ec3e38e2d0a2215142b086a50c622b0440686a70cde0974069831117ca0cb414681cb0a6214cc2318ac501ce03ac04a88fe865b2b0c44f43118a2215142b086a709ea0644188828d0396115422f837703bd0c4628885450ac21a9c337831106590dde28885450ac21ab4340841706f6221c1bb884c882f226424a8894865b1dc442b43118a2215142b086a70cde2a7c56187c50d5e1a1435686810cbe0ddc1ce8397013a223c24a8895024a20d41968447082e0c421bbc5110a8a1584356868110ee21c424a8377110604944184ac384720e5c6d84ac180ba08dc6e281231932336427f4a9f91320e5c44348ff89ea118c4a7804915891f1e3ac8679080a1f1c29d84f5047e2f946e985110a8a1584353863b0de3151464289bd012e0b0c05b8cc90de11f1e3ac84050af213d429d8be3047d19e63e386790a8a2a7a33cc7c70eb219e411f47c78a221c443e38db50a8a14443df88ff0f951f1e2af8759047e2b0c11f85b90462157c3b7c2210edd19e620582310a8a14442b087110d4e19bc33c87b70f7e2b043e34ac39cba2354110867095832f3452d8a14957b090c72b4ab78136283e5078c848eb32adc3ac8ab70f52144455e82390d8d2af62a28511157a) (q (ReplayFast.packedGroup 6 0x2e9a349c3810af214f46d38dae8d1311e411c46859c5637aa341c41109e633ea2dec4110b7919fe15082af16c10ac6158839f0546386a338c8a307e62212223c22f088d199e41083f3101d1906549836c8b9f154429c8763041909ce13983828b2f16242cb45cd8872281a07ac40f014603d456545a1914e0fcc444459d91460fd443440db828a036a2b2c8a310ba210a2adc95918aa392a29ac0490ac9107629a841c883f189c31d841e897b013c1198411131212f40794505937603da1b4c3691815140e2aa837f12e113c621b8e6089db0c7c190891110190c96208832510b113a65f48c4d0b491386110827a89bf10dc2828c2c897b022c70544a388462aea246ccad195225ac0b3448985c20b8c64144758a46351a221c22113f910ae2dc82310edd108e0098d4e883f07bc52d822a882f06d472243ff82221b021fec14d00850fae1a3836b827a358206dc0db19250d1e1f5834707660dac02b885b10950fae1b580570b421c221ebc00704690dae5a7834780ae2972188c36518b10b7e20086ce841f15dc1f541e588ce0ffa08fc1d3068d010e0f28043023e015c28882df041e077421e8a06841f14442bb81e309f2304403e83eb0d6e0fbc3e2832c823f07942da8043049a144405a82de808707942bb85b500ae144416f8231041e0c441b5855f0086047c20b82670b52093c36183fc823f099c0ee85a9049e08c4069859d04ba0f2472f8ca90b320ccc2658ba1173e0404222841f023d0dae0f28043041e144416f82310b6a157c1b5850504421a221b5c0570abe132c0b48eab0abe0882021c1e50a220b7c107831106d6010c1eb8e5e882f103c46781b307a203ca1feca5d113d0f5e2aa843b1add010e1188b450086165475d83d181ee022c719431183ca14441df82de858b08840fb420f80ae079428882df0aee3644162831109f20fac1df824f0b52227c1f7820f1b3d0efe118855f072b088434a43119cda0792162c05703ca144416f836b062215dc27c83eb0f8a364428882c486ef15546b7420f80fe25f410780091c650dae0f285b50ccd0b7e02b82df14ba2d3a16fc1e505be015c5e8836a85bf0b7c0fe805706d7216c196ca5d18b10b7e0f2832d09be0b7a196c0570766168452e86c70ea63b0c3f643118d660792184c69309c10bbe0a087ce858b1b1c753862883cb144416281e5169e13b443542c583ca015c45641e580ae07945b48a5d11360cb443141e5858a335c353863b0c4e079402b855f05de102c2dc822f03de025c47d80f1016e08ac11b86ef0366233c1df89c085df2da402b8a5d10c634d41fc887c858b015c52e8b4f10c6213c2a08a5d0ac5079628881e4849712f445641e580ae092c0f282c50e86050c70787790c510b1602b824b1d8a07961628cd70d4e189c0f28dad0f69079666b86a70c4e15040f284f111163b540f641e58f920fd40f242ed8cfe11d2162c7110fa5092e1258057055322b470787d884970ecc02b824b053b335c35386271b59092e66b86a70c4e28d43de87b507f207966c88d34824b3b7c61b4095846229ba02bc55f012a015c030824b024a117c69f81cb05462d8470c85cc824b018422f824b039613d40928057000e372c72c802d07fa0794533425f8466128a125c24b0a2236d412f829d049614442b386a70c4e0aa214ec0610496015c04a81e10611097e2b386a70c4e1aa41d982c48497018412584c500ae157c28881e1044a2d0c5bc855f044a13140bb8a8c8497144403080950f7614ec22f836b0fae2afc2118ca283cb06e402181e480c3015c04a853b0abe092c030841704bd092e292824a84bf01841da825e84df050459c425f84be1444215406180ae02542af826f00c2155c29d84d104962cca030c55f09a20a7412f80611b6a025413785570a22159c35386a905da189c15882a316c20b1448a894f0e990a7614e825f1b6a157c1378d7b091216242ca87f5113d0a7602b81e10abe134412f80611b960634146826f0a22159c14e86a906ee02bc4ba8e06858b31646d68310853b159c5e1889e84df097c03080570abe16ec137829d00ae097c28887bb058a110c404823d10150b162888061012a09bc48a85790ace1a9c313813b055335dc30f429d881e13d411984d10dc109be2af825f00ae144403085bb085608cc25187c50ace1a9c33784f518b22b0c1468d7a84bf0184205825f0ffa399a12fc3b30772018402b85110abe097c27a8d7b09ea08cc2058beb1c161a1407b425f89d236d43418c5880c31444030825f07660bba12fc0610766015c320424b844a140a09cc55d0b9d023e2bd83d680af025402b848d0272117c55884c5058a049459985950b020a742ad845f046214ec70e8b61011e1f7c078882d150504e602b83b5027108e62988931159504e624686710496015c09c825f046209ac25185110471097e27a853b101a14ac20b4139891a19c427a823100ae06e412f82e10271092e02b80950da219c427a8511091a1bc4137824b055208e2137c23104de128c11cc5670d4e19bc6e98c590472205c1e88ac3072a3252378c2310a7620343b486ae8da3015c246867109ea08c40dc81bf009227ac04a855d0fd6072c14e8b61042d1a0e1fc87128ce3015c28883b90857374c3dd42a985520a74215425f89ea08bc12f81b88a0714c429585028cbf158466b87e4891b) (ReplayFast.packedGroup 6 0x3b740e5413f8b4e1dbc04f80d9018a04fc45084b7053904fe2d3876f013e29dc06280d90af60fcc40e888319ae1a9c0c284590611036606c86710b4e2a5c2bc853b046216dc2de8dd281b3072c0628185152e05141f480d917fe18ac05b868d1bea138a06ccd93018b0a2c06281a1039a169c6e9882b01b207e2062c82b1ba607342d383e903ee169c0e68dd3105604fc28f84e90462077437d80c507960bc4032413f87d2169c0e881cd0af2374c415804f09ee03641188a6f027e14c429985250fe204bc0c78be914960f2c063879f1292362a09fcdd30d7a0fa42d381cd1056374c27b804f03a215e415081bd01b20a2c2ae875b1cd22fa462a8d6d1a5a29dc09f42a1917e1c220e8c1d1039a169c6e9882b01b20a2c0d081f9927a21d20e8cdd3105607342d383e903a207de280851f09e2200473484e883a307342d38dd31056036414581d1110224f42d041d1851607dc0e685a71ba620ac06c828b03f21fe428885410ac21a9c31d823103a23322145c82b1ba607343678a96839b374c0e6882b051607de0fb891e8517169c0d281ca83f321fc1f9889c83ef144433841d1816e1bea0e6c82b0b4e374c35b85a704660fa433381cd07e608ac45241cd846608ac44341cb90fa0fcc44d41bd891a13a20b5c2af1c6d056e1278a6c820f06943a98245020d05665798a5702da2be2083c4f518ce3acc0d28753014e0a34083870b0972220c0e78798820f13d46338af314ae05b45598af8804714ac27a8023103e121415281070642051e30985e90e160b3c30141078af214ac29185770bd21bac18982ff0c06184c1a882cf094221041e6402382b2008c0a3818e8047056462a81a50b0a15e4297852b0a4614b418084f503221a141508e970bee17e40ad81bf0bd60ba401183131ad21a1c30983cd020e07420adcc550bf2068c0b584fe82b314ac6a085850af2069427a8159037a269c26e810305d105662c2858309ea12040ac815b03762394613833082b7069427a8159008e072c0e6815b1d2d07362c18481064e32046fe85ff0b8219840e689d913c2242c4ea8995092601e423941cd8bfe27ec24083010efe090430941cb98da072a0acc4f50b0612042bc806302b2004417f83270397331c05d818709b60f320acc481034a1614291852d093e072c64081cd02b2309413b41cd8a5614b4636828a82b3120464081590902320466e80630af215dc3c881f90c06180419c8613066e3abc12441598b0615dc180844108a6393430184ff06721dfc3098159066e1d7c1ad41cb8902160c0d2830109ea0cc466383cd0bd6180c3008e9701760d1401281cd0d41069629d8233009e03644c486fb011606945d3825f0d0638cc715806310f2063c39a41a5931208cc37d808b01b2013c0d281cb0afe262411986fb0116013c29d81f7093e0a844db8e09186e35944d841f7931208cc37d808b01b216941e085a504661bec0e5857f01b214ec1ef8e3e839715fc4c482330df6022c29d85270a5214946a081f7117a072c2b482a51bf213421e5c41102ce0f2c1f043c199da03420fbc1f7131208cc37d808b009e127c15089b71c12359406841f7931208cc37d808b01b2013c0d2c68b17d2127c67689b701a1036620983c10902320c7048349028e104429d8501009e08cc27a89890df6022c24f89b709120344719805f022233143208121034a07dc29784ab0c2e036410b44138cf208cc02784bd0de10f0640f82330dc2262404586fa845708f402783c10c8a189c31d81ef1ae608aa1e0ccf503aa1bec2d280b718650e6e339839a827f12cc5d1410b86260db41e082b281b3102c20982050b7208c410c86ef1b3e020446a84d30322271c12f805d183e27ec0c7813f1bc2042c76783010c0217ac01280d88d0b14ec24585810a6d105e68e879f082e1a140a84417882e05323c1cc2f127a34f21cfc48105650bde1ee82f685730e7c15c477d829a1aac4c547798f3e052a3bac8550e151aae0a186aa8ee7304413b46ab82821f42255c1230aee12ac65d8cad11c637f402e44ab8ee61c2c006852b0a460044009877505d238bc30184ab0efe180416586aa8eeb1dcc1e6870b002613fc3ba8187031e136c05d47758bf214ac291800d0022004c71784ab0efe05cc355c6ab0bd11dce00981628ee3157c55580568edf08c429d85770b6a16f23b1c40b1c891d0e1fd8ab68a9b15343a1474184862ad20cdc1d901df05040cd80ef1b5919463a088248a8f1a743b68064893f05240a3801488d72a44235817d02ea2d32235ca7b02e629ca164cea1093e1264101854685330c3c13fc2c90bc2194463a827f048e0a64247846a8d3f130c599444982821ef21aec033005a396219aca8715160f3c52f425389e6350a0dbc02b13a23adc0db844883f7017c129406d80da07ea181c33506061a7a18bc2c906b90c5618a83168dcb1d8c37281d90dd11d8e0ec87048ebb00244dc475996761ffa3a9c2ab1d65018665a80608e9b162c4f9434396aa0d0c5ad474586ca2f1a3a1c4c30ae91d060ec87ce8e6b230c5f447098466279a378c6d10de11bd62848892800300044fa8ae88de313d472c46e1865600540a488bc897712ec58e46d189ea118c0a3848a8d9f15e4201868e8d87157456342b18aae15dc29d847905611ade29c86b68cf30aac33c46c1897a320a35bc5770b62))) (q (q (ReplayFast.packedGroup 6 0x8403c844515aa00945a9801906022474069811d0006183200cc0191629000e00d8b5512b6000c5ab828118ea006c3038b588033006457b800500362d64222807900062d5c19f835f15ea19a2012c01b000a2d64222800316ae0094538401b80522c5400c8af7198629c45ef85d900b2006457b801b16a6009c01e401b800a040400c8af700362c546618c690c1a00a402c811b04ba00fa014c005162a006457b808500062d5c19f8101005230fa01fc1d711862d2a00dc01915ee034c06e8ad115a90016002895b16b6006c01d834b0d7d008600c8af701ba0082014c07114e100165aa800316ae00640028af680372d540018b5700322bdc16380059a6e00fc58a4003800a2b5400c8af701ba00840018b53004e006c1808a7117b6053a002c0290632001201fcbe1198500a600d8005800a2d6200fc3c905fd00160018b53000a174c00f400580062d4c625824916a9000e001800515a900865ac801915ee0084538802916ae0c144ad814e805300145ac8b53117229c2001c31b005a0a0c4cd80031d9e05aa001cb55005a0c6c01d89e305060b1c16e82e1076a29c45ac82bb00ea0cac07c80030cd2020c01f4005800a2d64189801a800b29c4037802916aa0cdc00c8af700420a0c01b85d30bb6312c33582bf000a00fe58a8c2317be0cdc30a8cab163e2d6c65282f680530d5c4ad401b94e200a45aa801915ee01c400d85d30bb2312c307803f01a6037456a8e7915a20f745a98bdb033500fe1a4803b06e61104225811d02022d6a00dc07100322bdc00d8349007600dc16383708053006457b8b1f010e035407d8a71003601c401f860d0c16175c6298037018600a45ed403f94e201c400c8af700362c7c07d80d5069200ec08e844106de0b1c01b85d313fe185458a402987922f52012c69912020c0a00cc0250032032a00fc69914e100660148b5300322b540718b1f01f60094069844114e2007c038811d0c1a175c01ecbdb006d00a600c8ad501c62c7c07d80e90052034c012803d14e211044cb899900e20474307803f166205dc5a586b9089d00fe35a8321132e266441481a9036e2d2c5a483431d7900f600c8ad501c62c7c07d80d3004a11045ac8079023a18443358b55066e256c1b04019807e2d4c00c8b1f0116168a00cca71003201a401f8b53004a034c220867b0c1a182c2eb85df162200f41638301015100fe01f806914e100fe0128b15051a034c2208a71100618342eb8bdb1621009601f8067058e0364069813f0602042c18c8ad5032a2d4c0128a71029f2c4403488b6827f019c0a7810b80ce00fc1718b1516ae00fc1638a7116aa042c69b8ad50cb2291c5248bdf027e32020cac06705ba00fa09fc0e3027d03e653885d716222b545238ce5149100fe01f80d981b2029a01fc0f916a606545ac803f0e15065601d8a7100e2069c58f81a1032a174c325844d06da0af45ad8b5716aa0c0472a419581f22d4c538801f032a00da0d0c0f916a629c400f80d30341069e07c8b5314e2007c06980e303432b540d0803d0bc2175c0ca8b10834300ec18083071bce30545ab419b86861fda0cac0f917b505ae0cc8b5881f303e406c875d078e265c4cc854f011a11e423e8a4881f3382c06cc0f916b205ac07c8b5907522d4c01f839114e2007c06c869882d70ea45a9809706160c345ee40f981f20ed41b6414f80760d241b9413f8c2a2c7a07cc30107220ea45a980f914e1042e140833d18fa2c4207ccbdb00e2007c01b80d996aa1754327829681970ecc05340b1860a03e2036c2db0e1500ee01d806796b22d54538883b162900fe16b8a708077019c4cb8999010201fc5a58ad514e2006401d8177006e2cc4163816b13922d545ed80d90902069c2ef84d31692042c0e08b57067a312201dca7100fe2b540408b4b00ce174c2ea85d70bbe02c40b5803b15ee00fc1638a7100322d545ed834305a60ea4018875f00da2d745a88b4901962cc4321823b0602034c06b8beb138a2c7a065c39f09020c046a68d04807f29c400c844b16aa2f6c169803116ba20fc1808643007e2cc40c88195090234145a440b182d602c201dc5d50bbe037401d890f0bea2cc40c88939169102c65aa85d90c1e174c4ff813f16be02045a58067029e0cf41a18b5708962c5430a80b1163e020c67480cb0b52034c2e18b50829f174c62582bf0fee34dc13e8b5316ae0c4c173413f94e201fc56a801900ce04fc5ed80370ba602045a581c700ce053c0b585e2829f0d145aa40d9806600644e4848101b2053c0c8803f121e0c0457b83a9073d04fe09f816b81fa2c5209fcb55068a02045a581c709f6019c62485df05ba29c403f8ad501022d2c4e48b7b090200cc06c80111432133206cc2b7118e0c0465b8af6818f135c0b140c5924624842cd409f813e03140cd8666813f374c09f80d9013e0d9406381bd19ae1a9c31381a0827f027c09f845f07d2169c54b853b046203140c8816b18261e7c71b416b952e04fc22f8d6309e614ec04f80d909161dc40b5409f81b2144406380c501b2027c44681c919ad072e29d85bc818f04fc2d38a97018a03643b785b509be1444063893d0ff215140c28d310b6a137c31d8229045a10e405b8924818f16d42e6824d188a281c0328bf3008a02d406383dd0ea232a47058328837b3b7444041a19b5a031209fc13f01b2) (ReplayFast.packedGroup 6 0x1574003837f0a7a022420684f7070602444e1878b08d204dc09a81b9014a22fc1358130814b0894524409180620edc01a85e881130ecc01883b7006a0db42f4870b006200042ae853d13860a1c29f408586da0652009c01309ee1604018800106fe14f404289ab1b560ecc1b68079032902160188013076e13dc264870b0766241c4ab4013800e00c41db80010aba0dfc29e83a90112270c0098091181a11a424b83a7096a02144b1818f197206e2042c205010902462ae8001042e02244e18e6b000e14f41d382690b35004e00080891386001c29e801308ca0e9c2cd80a51cd615740008090814b022400089c308ca004c0b2408980620edc4e04085925a1c2a03cc6fd0063001c000803113860214231837f00f2157404483a5138e02460b28269042d02261da808909ea0edc6bd4089800200c44e1847d08c20294044861f093e157404889a2814b11f411c4089810a0edc112800100620dfc03c84f50aba14f41d38263182e085a042c00100620dfc03c855d0a7a23ba03bc813009b0bac5cd4031824601341d98001010a0174102857703ea00c42f885f905d232cc27f837d13f601dc0e1808918c61714199850c810b01341da80230af213d41db82fd09a2359a026c3b3076a008c2bc83b7000215741bf848f18d6048c0fa805d030e081430e85f10bf213fc0e1803112da32cc368837d031e057c09380ba8063048c02e82050bf2061c30e84ff038617c42bc81f50bda02144fd807718c6171419f82150c2d00061db83b5006201341d9836d000208943ba4001853e00c429984f509161214256813d009a0ecc1bf80011596025c0528e5b0b3a2f72052c4a90acd000614f80310a6613d424583b5090a34fc256813d009a0ecc0f4800706fe02b405280cf075600042c580dd0e9900060298d6106da000214fc3b7076a013401883b303d214bc2ae837f0a7a0a7c56584a3054e010c16b42a7809a0a7c1bf8031159607a429e852f0aba128c06983b3054e0894651825d05ea134c25a85650a7e2d1c553863516390a7e15e829f03ce0544015869b076607d40c884d3096a0db42b284ba853f00c41d9870b0276080c11284d3053712d4089413b89a6267a026c03103d2079c299837f009a32bc00a80a51bae1bfc17982b8806307a40f3852f006238bc00a813b053e0a6c1d982db076e108c021836d09a60a9c2b284b5040608045538bb9174a2ecc58e8b6500e20cf464442db876e00c40f381e9002a14bc09d83b305360a7c16bc225054f0db42698046806307a40f38533000e0dfc69f83b3009a00c401982a7005a0d742ca83b7045a03dc3ab83470cba00062b280010f350136003837f09ee0134156802f1cb10b0626982d4857f09c42dd42bd86ca0faa15cc1e904122592150c36d0ee90a661288a6c832b14fc3854113808615941b68b47154e05b45b240af876e0ecc68e81e9044a258c0918d57015e036e1a38c40815f044c68e800705321e2c21d85ba804f0e3c4d1811100d610fc2ae81e9042e31541ec8ce9076e34844e1853d004e0e2c06d8c1d032a1a4c057807919bd02be5688c55096a02bc37440db804e07a44b1855d042e0e3c1db89a31a42270c29e81f501b622fc734806500fa11ec34984b50541036e013838f1346315469081e913860edc2ae81950d260a7415584b50e7601bc43080da853b010c39d41958012001c14e82ab032a11ec533429d801e3a3427b872480d70e3c4d1811108620332023c8450e15009e170829d004e15741c583b1076a0a741c7834100d6268c21883b902220194023809f00de07b43178def0af9011e007800709ee011c72c406b8aba0e2c1d8838f00d6268a14ec009001e05441c780110012003c29d829c854301bc2ee429d88fa1dea14cc4f7086a06fa14bc53b0cfe2012148ce331c0e0322145c7db18b10a161b285668503246448d859a84f30a6446e427382520eba0b7c16f1d0909be05389bb125234740118ba684930bb46c9423b82d20162116c31f06d9036e37186ed01b61cda0fec2f907c90146139805083f305dc59f41f7993a2a220ebc7a3127a1e9a0e8c81f084507366e082f88393086409141c1828607cc160839b0c59060e5e986290afa075409e863f030606e20dec22f004609e20dbc40b104506b63a98a45076a1342063c6bb018d06a614282b8834f08cc29a406380c612c202fc5b900bd068623387168337117c34f408b8a3634842c085850b0615fc7158779035e33ec087857919ee05440458e40832b15e43c3409180d602420a9c03302a5017e02f88188183026c1bd80bd018221444ae416b85221c2a0a7c57909563922011c57f004504fe10c8446823b21ec535411b8a7631ea085c457159a38d2080c573160d03ee53c857314fd03e6243803a81d3239c51782cd1445037e4af805681bb08841008d1681b300bc34840cb84861be2061c71107e1022e0d68023138d021e36b8a808107157471c40798a76361a037c14305dd01a65368ed080cf14ec403405982ba000a01fc4d5007b08f43a2403b829a00ec3e78225007900ee01f81fd007500fe288803a807b0784328826e80770784236814d0d56089459c402982ea2a12013c3bd0d2e015c39d402595de2bf40bb8a52804313d419580071cb1006e0f185968033211c1bb40058222037c00a400380760014080801b16b2)) (q (ReplayFast.packedGroup 6 0x33e41044035806a0ee4065405f8d4e01361228a32806b02c402685770b6a08bc3c5893d00be157c01a87970e8621f2026ce6d01b6311449e85770b6a02c4117804d00be157c01a8347027a02b206dc05f0abe02c41178e990b6a036c284871b09c216d4385884504ce03aa06dc05f11e902c638584c100de358202fc0cb17a2144402f8def019616d405880db0afa18fc0c284290451036e2af86c703ad02c6736893d0d3a20e4429405f81961a74058824d0eda017c032404d809a214a058c22f01961a742a9855f0b6a138473481dd0161032e736893d07ee032a067c5110e51032e28885670d4e189c2af81ef18b21e0c2728a5d1bde14f436c40ad815a3162058c42f1d5102be11885b50da902b66cb84e6814b13ac55c402d88020e046098929005a1e3c16f4077813e051403b40238812008c03340a3846220340788e2b0ef1024629d8384811303bc3a5408588a2113c0da89b2810313d401186ae80f315342c48e8880ef13bc314406b821e04446be405399521ffa026c78b0e3100be52085fd032e2ce2016cc13125207f2015c25300ad009e20585b91d3a0ffc1f74019809e23ea007cc55031e2ff40078e33042d00362af803a80030004006840f058500061d483b500320edc00980010a7a009c12a8c1b191600ac09084f50059009e1d483b3076a0edc0008027005613dc27a836d005b1c2c11082c080570064006840f12560ea41d98007076a0dfc07a80a1076e000429e802b06da00bc0d58bd9005a07ac45f86d112cd00be1da870b076a0ecc20783a9001a24ac015836d076e134429f402d8002001c1bf853d0ab22f640f5812d0ed500ae02786411905009e1d483b5076e004c0008223047e356c5c08a810e160b345c14019801a004c000837f076615e42918a5900ba1bfc635400d876e003407180a101460ed4000837f0a7a006401385590356048c5ec81eb025a04dc3f8873109ea1c2c365802b0581009e013802b076a00b4385402b8766006400680e30142103c00983b50002001c147836d0056303c3c58ccf057d00b61da802709a2006416a402b81020db427b8640804f0ea4006401980020882006c37f159600641518383001a00441da80010a7a009c2ac87610222303c3654027876a0ecc00c838306fe2b2c15183b7000200d41b68199004d006600c83b70002004c4c4802b199e18f2015c37f1596103c1db83b300260ed400080070a7a00ac15b86c509a612d46d28163022500ae110812306da13d413280f7035e066402b8b8701961cfa00cc001076a001c00c8001047e103c1db82230026001c12a8d5b13da00b44c2802a805b0edc1d980130b761812015c40f06fe0ed4003809101ed006620783b7047e0ecc1bf8acb051a0e0c15188ab01ee00e438587150e5e0fd43324013876e004a00ac8a102ba1fea009ce6d00020dfc2aa8577000e004c11f85b50f16005463583470a220ecc1da802b02920884432836d04f6077402980190b3210f42688ba117322e7c5ce884515c602c4595402b8002004c11f8577000e16d43c58015068e14f42aa837f025e05441da870b002615dc0038001047e16d43c58015068e0ecc0198221027500562bb80070002004c11f85b50f16010c0008013047e39b410781b10029004e736801300560ecc1da828f06da262425786fe8057004c015840f07660ed4000837f005a15942aa8c6b044601da016c9890752320a015c013081e0ecc1da80010a7a046c280836d0aca12d4013c4d304422e7a00ac53d081e140408d85b50aaa15dc1da800106fe069c3658acb01421b4c495850280270ecc2bb83b5000e004c2da878b06da00041bf85550aee001c00985b50f160ed47368c6b076608842b2804c80270ecc62040059a3206fa000c3b50a7a0dfc2ae80010062001400983b7002a00d426785e8802b108c4694013800a00c41db80010aba001c1bf80131386005401383b3006600bc6d2802b055a1654016836d09a61c2c16a821704ce313a016c2251cd5009e1bf853d002600c42ae874f000900561bf80010a7a004c4d5800500620054206898f002600044e18497002a10342038084802b004c29e855d000a0dfc09780311b4a0542009c005076e00c41bf80130af214ac2ae8123002a081415a401589a6129a009c5830a5615741bf83ab02463ae438684a6800b0ed41db837f002600145658caf068e1cea002c005076e0a74044806b02c201e400280070002004c1d98031076e0dfc29e840d09ee0ab41c18501002a029401682050c12013c02e80270e05029627b840d0002001c29e812312c61e2c132818f0b1901ae0448079000a00c41db800100260ecc2ae837f0a7a0a6c20682ad00d6048c3618cea80d713dc2ae89c104c6085a016c1bf138222fa002c07900620edc00983b306fe00142ca84f7075608b411284b503322e7a002c3b700260ecc1bf8005159632bc06d4005874a001c044800100620edc2ae837f0a7a00140df802d00d615fc4d58ceb056e1694057406b9c32166a002c007006214f40568609000a0ba42cd40058112068c0f280310c1200b403e80790002004c1db855d06fe14f42bf89c3135633ac15b8321009e029403580cf000a0192067c0010afe329c4e1406b80d60d52052c49d014902b603c80890ab61cc2048c7011595022601883b7099e004c01883b70002) (ReplayFast.packedGroup 6 0x27944eb849913d2277c06188fd00e625bc29d853900761aac0218301018a274c53e89db0312136c4da40c580ea091c63a8669062d030e00e89e513be01cc4b782d10e16164429d85930a72163c01c81bf00761aac02182e1066101ce00e853b0a7202242e88273029a274c00b88fd032209e2038c065003a164429d85930b1e01cc4ef80c302520224139814d13a60cc447e80710e49030e00e8073119a05ec4b740b194fa276a044c0330ba101ce0be806511c200742c8853b0b26163c0bc88c102521744139814d00660cc445a872511ae01c6743830f06ca01c2032c073003a164c2c7808900ca02c40dc851f12ca3a1a058c0c3069a142c0588073003a14ec29c853d001a1aac4b7817d1181030e05884ad0a76147428c85390185019605884ad0a76147428c853900ca030e25084b2811302c4256853b0a3a146429c808880cb1c7c1a5858700ca29b465640658a7200742c9858704ee02c425680730a3a163c032807f037e03e2058c073003a02c417188e713ca02ce0bb898a816301cc29d85390166134c05840b38a7614e426988e68163262c00e817713c901ce0618072815b00740ba8173119901ce05980730a72088429c80b080e702b416385910b26161c2c780cf01ae036c062807312950376392814c81b700744f2853b1d7203660b889ae80e700744f2807318b6174c4ff80d903ea179206cc0d901b6346c4d740db803a05c44f240d98a3a146460c84a681af0b8c05640cf815a0b8c47340ad8e163b4c05640c38066007429d85930a7a163c0a68423120a0aec1908004816714ec29c88d1016625044fe40b3803a05f44e540ad81d202b465f88da815b0b2c16988d68113129c25940718a7221a201bcac91205007600e8089018602b428c85210426099c764401d815a033c24c808903ea123c29d8539003a22ec47588db01fa00da00ec089019e12b40ab81d50a72007439d8cfd050900de26982c707a5007605680cf0932030c29d853900e20074499893f129a099c1a2893701fe074c26982c71a910076038801d019e02240fa853b0a7203f40598bdf0bb2326c01b40cf8112055c0fa80c304ba075429d85390a7a033c13380d71422252c07f873b01660a1463486ad0c1a18640bf818102862d9c6ce871c81af14e40588088819f022429c89fd01630d9439d40898a7602240a68539044201bc4b94089811214e439d4089818602b429d8539127a022402180cf0162134c22140b181ae030c0448043127a14e411084890161035e05680c3127a022402180cf0a72110a067c539019e3a1c34582210161022604480ad027a306443080cf8a3a12b46e740898186022405681dd01ae033c49e853b1159035e28c858701cd033e29c88b28113030c29d8539029a033c355897304ce22cc29d814d0a721aac60881d50b2214642c985870dba078c03e88f301b6219404480d712a1033e29d853d001a092c15440c3918614e41128a6913ee27c441d8932815b14ec29c84cb015902c62c8853b0b26161c29e858f185e029c14040ad8a7614e425980cf13fa099c0568587016229b406140b1819e02b406c89fd04ce14642c38e690162030a06cc53b0a721df2067c53b0a7212cc11289fc818714e4283810d148502b629e800d0a22141c52180ad0a7624f445440ad8a7a003429d84fd127a22b2052c48f047501660ae80590ae62be2050c09f1379020601185b904be06dc37788df0101017e119822a801b003401a8c5100a2003402f8069813e0d94145405f801a027c02f806186ca0694034405f850a1a9c0998662801b0ee4028870b00be00341638577081616cc411806104661d741598e0b13090186163857700be102c2d9800d1046157c212876d1c02151c26487fd0a7d0036028800d011e017c3b685b308520182047c36500d30dac02b406186c62fda006c0350019017e01a805f0abe018411a884900750186065834680bf109402882850d521a9c1b285b30aee001c0308347027a01a44e383e900bd01a652e866308e21d92030c4290eda16cc204836308a5017e04785c680a300d411f402f948200bc0c98adc806b032c02880350b6a015c3b781bd0a22017c2b340519cda00d4034876f00c2105406c805080c3144406185110ace1a9c31380a518b101462798a4501be103403082ab00a102163df87430e9101a601a80cb00ad00d62da815b015a0ff47368035010a02b4208823101b601a407880d10126033c192820e80d339b401a82310822036c050809700d224f404280351cda144411885b50aee37a44368c5914721fca050c035010a02b405080cf813e033a06dc0f3187a03da056c0ad00d20efc01a40b18b5e0d4c2d640ad846e01a449e8035046216d405680b10a2216ac2a18561083e1a9a058c0350162013c1f48511065902c601a8e6d0162104402180cb827a14446b040b184620f4474e40ad9cd200d42af80ae810b01a401a8e6d0abe02b405880851b3e10b470140858abe00d403480ad016239b42da844b1c0202142d780631d5102160348035015a157c0588e6d18860124027840b046215dc28c8085008502c612782c4815b157c01a806907fa02c405686b2816316d41278c11016902b611883631b3e16a41ca4069815a00d4126871b0b6a01a2056ca07006a093438d8e6d0b6a0ff405a8411046230440f18925008a)))) (q (q (ReplayFast.packedGroup 6 0x158c11f8cd70d4e3a943b38c07007a35ac1c984d903bd00fe01f893500a3015c09e8890807f0ee449a80d3034a00d439383b30a22335c353866f0c4e24d42af88611b5a04f43df8ddd106500ee1da807a806b24d42bc851119ae1a9c31384f3027208fc0778dad0e9100c61da803100f5004e01f8e10801b0034028855f006a004c01d4051801a014406580678abe06b41a3405180a2003402ec05d0156015a02ec13d0085005e0f6813d002e015a027c0950e4d009e1f0872680330fb4188400f96422c8c0b88a64800b00142c08231001e06e462a859e801f0014118800f009e006466e400f8b06160472c8e2b01e5001609185790462097400780270672017404080670e16001413686090efd001604082310b061604002891701ed02062c18231035e022c07940678af2064427f81c50c6e019c17d8de50666045431140678b060ed40278be918ba1412013c26713f613fc2e2871f0aee14b44b28cba801f04f42bb81a5001e009c02e826718ae27ec27f85c50a0e131456d4027858e15e42c08de105f6365417e83510c060b9456c827d079a313460b84c7044202ec2fc81f50d45003e000836d0c2607b431786b1001e053c10c82850ac9003e2bc87270aee08dc1338c8f13f613fc2e2871f12d619f2000c40b0b720004033811b034a097c1dc8027010227ec00781af09fe171438f8cc51b3d003e205800100ce14ac27a848b034a0ee42dc825f004e020411884750246099c50481b9001e02a407840198af237941d0400180020eec00c8231081616e407f829c8223125c24d80b281472e3c5c583cf1649002e00580a2821b002c0924105801609ba081c00b059103fe005841681fb002c18a40958016025207cc00b153503d6005826281df002c40640eb80161402074c00b1c39039e0058ba681c7002c68640df8016232a06ec00b157d036e0058e36811b002c04640d9801635fa06bc00b117d033e0058c0c818b002c61d40c3801604ba05ec00b0b3502ce00585368163080c68840ad801614c420e40898286112203dc837126a015c03d80890157037c3448752811324d402b807b034a1444044809f051502866e486628113002c11f823100a2015c279880d0ed214b4291852b0a5e1a1448884ed0206367c3dc805c80f724d402b807b148a250c3a9408580a21d0c3aa87990f3a13f4515407b80f61f3449a807b0a22021402885670d4e18ec0508743128e1e72042c0570a22159c3538627047e008c6d6808480f71fbc49a851100a2015c2a285610d4e18ec313823f110e36b43df8023128e028203ac4030e4d01ce05e895c8033002c20585b9045e13dc00c8ba7009e1bfc3b484191c56054472c402980522e62038c23d0305019605f80568087289c14240379b422a5200ec2950e15005e28885f31969002e00b8043006e019403880730016238446288d11192070c03d853b029a0644247853914d2088412e81f511da327c31081da8017163c00e85930a760534392800b0376108c68e85391dae05f40b889a9135e134c163848f00ea267434c85d31896091c4d040758a7614f453e8ad7134226940278a1f0156345403a891280e7005c00e853b006e010c032853913be26d44c989cb015a2794269807305c2274a03ac5db18b501ce247801d0a72275c123865b185208840fa88ec802f00dc032801d0a7614e4039814d0256342c0c88905002e00cc03a89df132623f44e980ad11ba0c3c4f2827f13ad01d6039812b120a00cc00b853b029a0644685803700ca14e403a817d02e226a447b899d135e2374187827f134101d603280731a1604ac4828033002e14ec0a68191006e14e447088c5116a235c05688dd061e239c13f88da80e700dc038c07100e623040b8896880e705dc32b4071803a23344b7816d1325010e01b801d0a7614e426584b311ce03644f24037803a14ec29c8037099612cc4f588e713ca02cc00e853b0b26163c09480dc806f14ec01b814d008601bc460404380e2022401b804300ea01ca044c0650a7614e416384d3147501d629d814d00ea126405940758e16147428c82e1094101ce29c853b006e05340218071091e019403a849909a601cc16380b1145101d651d8aae80e700740328ed7091e01d419d817712fe23e44bd40378322010c038848f00ca14ec29c803711ce126426988eb05c223840e382c711b601ec46b82470842196c63a85c90cd2076c08b83d4806f010c03880650a7614e401b8a29145e12642698a31058e05dc4f8897f011209cc62b8a171212281449f830f0212090201bc04300e2019401b849914761c2c1728089016500de0c88043091e019429d851d0a3214e425084d3058e01cc0588037144a091c32a85df11ba05dc4868273131900de19b801d00ca3b5c021848f02ee00dc47c89ee806f064429c8221066e081401b88f9127500de29d80c312ee280413980368187071c084811f0482106c210810514420c0413e8dd5143502c600e8ed70a7228f450e81c7084227dc1108205141604244a24073803a164c2c78089037e06e453e807302ee261a039c07300eb05dc4c64073838e05dc4c18973020a19d44bb8109124d010e038848f00ca00742c9858f13ca277c466849900ea275c4f482d100e6030c47e80430372272c33a89cf125e074c0848421020a02c44e94043803a01942478071119a) (q (ReplayFast.packedGroup 6 0x14c05b802d0101014e00c8053045e16dc09f8695049e01cc03e87e90cee39a40528dc100ca37cc4334073845e1a5411b807301522832039c0a900720044426807300f902a60088001048902060548019045e004401c809b0d2a093c09f87ef00a600042db86771cd202946e088831be603540328081165102a600c80530022193400080a70201014e00c822f0d2a093c2db80530ced00e600086de804f00641dd80010f260064054822f0776004443b809f0a9616dc04d80c11cc601f4316867304ea0e6411b824d06f2257401c8026815300641dd87cb031600641dd8011000221dc0c287930136050457d88f11669015603d838b0761000600c82310b6e09ec02a80b70002237c070836d0151008e06580db015a008a06dc0db1539038611880110ec502a600c85b700aa000405b801118e60e7c3ba4001803202dc02a8011015200041b680e10566372c0cd8165000606640fb40e18152000405b8055054102a600c85b7046209d413d8055016e055400880e117d602a410f40e1803208c42db827b016e23543ba405580320ef400c85b701ae08c4002827b03c628b4091805503960376483877481b72a641e78a6081af0eec00c4005803216dc00280e6809f006400885b7073a0e5c027824481a7294c0508b0481a3056401dc16f007503360088244818f00441228019010a035c5e78011014e260406380f5103603340688019179e1bdc121873c81a32c340be8a54819b293c57f8a5102f6306457640c7949e031c0a6806f18c9021600c83bd0bd2033400281470c06021430086b51221033600880a7048a17b2062c7590031028e6de836c8047008c53140438086028a05dc04101762e6205fcb6501422d8a05dc06d172900a60018029148e230c0204043866a02ac02140b7877a006205ac4551d15009e0188026815f05ac1cb407d80ea03aa033c1110416031202ac2310f11011619a80a100872e5c59383cf172501060208095015a2a22020c0bf1519002e0058b02804f02dc033402395420f3c552401b971a2a240558b9480230edc00c400d8aae2d84059400b94a602ac5824009876600241dd80228013025c00680010b72102c11880f1008623ec22986b500fe0ee41dd8ecf001603bc19180550012009a005c001081616044e0800b1af500361dd82310b72025c47d801b00fa09ec1108001012e102c11880f10b7223ec00d807d016a09ec057818b017603bc0228041040e08041ed80b311c6033400882f70772266c00640cd929e13e200dc097081608c407888fb01a20eec0008231081616e405d80d30035003600680cc81a70884213870e8177062c070819d0176136c0c340d1800216e411881e304ed033627c847710de21cc0558260804f01ec013401b84f602f403e81b30035032e55489bf14c9003604784b508be003205fc0a1173d009e02e802680d301740188068815b0b3c38540ab859a1c2a050c2d10e150256169870a811f12e4385408b897e1c2a042c2cb0e15020e16c870a81030f24066407b87920342034c3e30e4d019e1f3872680cb10dc393406187ba1c9a02fc4050e4d01761c3872680af104402f4051821e0a42026c52d0159010e0878772807f0a4c385403d829a1c2c037811c807729340ba8aea8073152c2bb810d039900d60a281ed0c5618943468639021500c62198726805b0d64385402b92a61c2a006c00d115d008e0068d3c8033003439d40178faa0764413401383b21f8a006c013126a003402e8013050a1a9c313800d126a02fc03340138076003649a8017001a01ec22f802b0f5a04a41d1400d8026027c288800d00321f7462c4019805a005c00c8934801b00b40068017002624d40188019834a008c00c40318a22197c352863100621e943a087d88063144404f8030805b00340168934806313ac62c402d8a22197c353862700c9008e288808480331444006865f0d5a1a042838a75002e0034288855f014e088458585fb163212543794017850a1a9c0268013126a01840344013806200b4006855f002610ac11f4013926a008c2798017054a096401c840900620da41b38633005a004c00682850d4e186c00c81d508de1bbc6cf834f0e1d00666db87d90282067a00bc023126a00c4279855f002e371c1578579106603bc09e8043047d005e011893500620ecc0068013005a157c03d82850d4e189c337801910661dc414680170e4e0e5c6d687c0802f1c8c00b4019850a1ac43248023126a00c41d9800d002600b46db84f30abe304c494814b129e2d8409480db0e4e00d40418019046e1f046e1880e806b10242dc8105001500c61d9800d002600b46db884b0a2200c435382850ac2151428a40319b6e1e747528886805b008c49a8031001a004c0d285110f3a1d0c44340238046023c49a4023877201ea00bcb61129e0372009c013007e144466b86a70c4e24d40118dad002e301c36680a0804700fc009851119ae1a9c3138935004600b4393803507f636b40f788b10f7d00b62bd851119ae1a9c31383ed1cfa0202011c57b126a015c3d4802d0079004e49a80130046014201ec057027a1ddc3144013807e00f4045823f0a22335c353863b0c4e398c0098766811724d401f851119ae1a9c31d8627011500f649a803f0a22335c353863b0c4e00f4045c081002e1f9c4074081802e1e0201ec5410a22) (ReplayFast.packedGroup 6 0x4003801900ca19fc1094019800601cc00880070566035c2bb802b0009002e00c807a800f004400380970eea002c00180d7002a0dd403f828f06da01cc2bb800100ca0eb402e805501da010c04680fc801700040018775002a002c00e820b00ee15dc03280cf0222059200ec00300ee225c03a400b8002083400180d700021b0c00e8775002a0dd403f8007012e002c02880ed0489002e00180d7002a0dd403f828f06da01cc2bb800100ca03f404680ed00f601841d840078016000c06b807700e615dc0538d790eea009c1b68015000e10440e580a301ca007c0344027814e000c06b80730aee009c015c0e70059005621d834d0101000e06b8005016e00ac00a8003024600f401a8049005a039c02f8026807b00040328ce7042100ae01580b70f2900ae0018001002a179c05b8046802b02dc01580470012000c0248059002a1dd40d4803d033208cc025401d8bde000200ac00300920004091806500ce00440048199002a007202cc00300920372015c28f00b500765bd80990082002436081988007000c28389cd151d001e23f84f30541000e01580b7001202840088775008e1b2400e8b3f00d605b40208007000500ae05c80b700020a3c02d80908053008c050806d17622ed41e78b2c804f0db40154001800202d406b80b7002203042088027013200a401684f7146d00a602480791832291a013c0c1004e01240d280290082291a013c027005b0104037402980f2069469d8cb0804f26240b38c830506255200ac7070299000605b80d700020db4004801502d2000a000c027016a05a4091800101ce00d401440018006016402080871bfe291c5bd8089010a1334240815d000202cc5ba80ab16e5009e05a80d700ee02ec0b480a500822dec240877500e6018c013837501521b6a00ac01510ce05743f44015805a0052037c14d00de02bc59c405f80be03061b68199001102ee2668076816b035c002406b83f22dd2009c07d04020362000c001002500a60008028802f000400b401980d60062059c0fb003101e603c8018815f000437240ad8002143a054c00103f5029635b8018813b1bd400c40998002230a049c54d003102462e78018811b00041eb408980021e12042c0010f41020e6e080188103224c00c407d9afa006203bc64d003101d65fd801880e716c400c40658aa20062031c54b0031017e1e1801880b7000412b405980020952027c0010e0901262618018808300040f0403f8002086a01dc573003100d62b78018804b08cc07380f7017a01244c8401d89021eaa003c007000216fa004c019077a002200dc3c500310026004801d019a2c1a004c0190036004400e89f9004a016c639800901ce0acc1cf8034804b2a2400d80bb0032004400e89f90ade009400480e7056600d66e584c302ca20ba012c39f090226247718c02803b27e45ca80410eea168c48380190ad611e4046400980021b9410e400598a2000600c83bd00a60064004822f000a00042b98085002216dc122801d138e0094032851300e9009600c8001003a15cc00484f5004a00440028245014e0864031816901a204f42e5816b0fd2219c0478058803b009401a81cf02d600744314035803200440028001048a00242b980850d1e283403a4025800a1b7a004c0050012014c0e786de801300443908011000a0024122802503e618b43398a1502d61c4c00284f300e5009600c828d001200042b98011027a050475987bf02d61eda004c06f004a05340088005014e002412280831499002600c8001029a004400280a70ae62bcc0048c2f00ee1b9a012c019000205340088005014e15cc01280351dc600ec5798c2f04921b9a01dc0190002004400280a7043209140b1803a806b004400280a7048a2bc2012c00500fa073c3a3400580320eec00c8231000215cc04280110b6e027c01281cb000a37bc01a807d0c5100d600c8025000a00042b980850b6e08c40e582190ada1cb437b87330dd200d44ee873c804b0064389872d004a00fc39940258022027c01286250c5a19cc02786e91b6a0504314404f8032000410c86f700221c842b980850b6e208c27a805f00c6013c1bd8739051a02d428b40258032000410c86f700221c843898573010a16dc6d686e9104613d402f80630e72009433683bd015d00962a4815d06f613d431880250a2e2ad40ff8099013a116c22e81090e5500fe1de8019000215cc008836d007e022c01682b3175901ce03a807280fb00440444073803200042b980c680cb006400085730d2e041a031c019000208644744025803200042b981f11b32145a000c0190b6e153c2ba83bd0152000400880a700c6009408040638002004405380d2807300740e0402580320eec00c80250b6e0a3c01c8a3f04b608bc5168270807300641b68039045a0c74190828f000215445e781c90d1e01cc08c806308f219fc059818b00ca024c0644063800200443ae8ee3019206340314073803200041b68039063a07243478bcf0aa20c4c190822d051e0d2c0c588d9145a0196000801100c6120423c802f01221f843a44063800200443ae8ee315a63a6c3f0802f0e9100e60008011014e091400540278032152c0318d26804b006432680b70072009c1dd80010022029c1228b07145a00940a9800a80730d5c01c805380221c8201cc039039e0a343ba4027804e))) (q (q (ReplayFast.packedGroup 4 0x117c04e8031003e0cbc20880b4801b008401280b701ae01cc2bb847d0906038c2d1801300f600341b68321063a03b404680bc801b0004010847d002600cc015857701c6009401380b7007601ec007808f002e0364006820315be1ce200bc001016e023c01d8389075a013424f80230052068404a801716f9003e0008577004211f40718025002601ec019802b004e02dc01d800f075a01f40118029040a02fc0b88b7e801f00042bb802108fa038c012801300f600cc01380b70076035c03280c301b203e41008203052e11ac0078199044e2dba009c00100620174009402b8aee020c141801f00ba0032013c001004200ec2bb804102920cac0268009004e2b7c22f80e8804f000401d8041065600840a480b701ae031400880730aee019436d820100060a5c06f4021800200ec0138041015a0082013c0010076009c03e83ad001215c2013c00100760a22012c0730531007600080d700e615dc1028571008200940024019815a03b2004c0010aee08140818074800f00fc0004003800200ec0ca4001816e000c000801900e6024c00e81650aee019406783ad000e002400a809c800f000c00380730032024c2bb800100ca007403b8165019e0ac41d681e712c6094402e80551b9627ac23f8481008a0c6c3988041005e1ba200ec0d70182) (ReplayFast.packedGroup 3 0x194c00c8570801f00040018011016e00343d58653056600ec66580b508220072001c001016e004401d80d700e615dc03281f5000600541b6809906ea01fc007801f01c6004c0058023075a01f410284a7002e04140104023800202dc06b8003003e004c2bb80e3001600ec007801506ea01fc04c81f501b200240f380b1002e245c010c14d01da0644248401f80ca14c42998009042e00040048003001e035c00a80b706ea01fc04c836d007601cc008806503ea0ec42d484a5002e04140a68191014a124200bc0010076000c04c8570800702dc001400f8002003401080b70076035c00a836d06ea01fc74781d109e6)) (q (ReplayFast.packedGroup 2 0x694119838d00e1000e00887210e66050c001871307f200da001c73300021cf40a1804f000602bc32340038002000c39e8057009d000e02986df07f6026c39980530006006c0024003811600e2000c0070002000c1028009075a01f2001c065001e0ec405a80010076004400180b7001a1d74018800b0f56) (ReplayFast.packedGroup 1 0xd7009e000439e80030dd202bc0a086468007004400184f500021cf404f804f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25001 : (runProg 6 (evenMask 217) (s25001,get4 s25001 0) p25001).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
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
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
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
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h12 h16 h26 h28 h30 h56 h64 h68 h75 h76 h80 h84 h87 h90 h93 h99 h107 h108 h117 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4037 u12 12) u56 56) u76 76) u120 120)
  have u67 := (R (R (R (R Z4038 u12 12) u56 56) u76 76) u120 120)
  have u5 := (R (R (R (R Z4039 u12 12) u56 56) u76 76) u120 120)
  have u69 := (R (R (R (R Z4040 u12 12) u56 56) u76 76) u120 120)
  have u20 := (R (R (R (R (R Z4765 u12 12) u56 56) u76 76) u84 84) u120 120)
  have u29 := (R (R (R (R (R Z4823 u12 12) u56 56) u76 76) u93 93) u120 120)
  have u53 := (R (R (R (R (R Z4898 u12 12) u56 56) u76 76) u117 117) u120 120)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s25001 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5502,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1368,Z6570,Z1368,Z1368⟩,(R u126 Z2380 126),Z3443⟩,⟨⟨(R u71 Z370 71),Z5778,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u1 Z1672 1),(R (R Z6839 u28 28) u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2602,Z3757⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z6064 u28 28),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1924,(R Z7128 u28 28),Z1924,Z1924⟩,Z2842,(R (R Z4830 u12 12) u76 76)⟩,⟨⟨(R (R u20 Z995 20) u28 28),(R Z6376 u99 99),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u121 Z2115 121),(R Z7733 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3197 126),(R (R Z5018 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5635 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6618,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R Z2427 u43 43),Z3547⟩,⟨⟨Z473,(R (R Z5844 u56 56) u120 120),Z473,Z473⟩,⟨Z1744,(R Z6869 u68 68),Z1744,Z1744⟩,(R Z2660 u99 99),Z3835⟩,⟨⟨(R u16 (R Z783 u12 12) 16),Z6162,(R u16 (R Z783 u12 12) 16),(R u16 (R Z783 u12 12) 16)⟩,⟨Z1963,Z7330,Z1963,Z1963⟩,(R u121 Z2953 121),(R (R (R (R Z4865 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z1103,(R Z6422 u99 99),Z1103,Z1103⟩,⟨Z2167,(R Z7766 u28 28),Z2167,Z2167⟩,Z3231,Z5209⟩⟩,⟨⟨⟨Z284,(R (R Z5699 u56 56) u120 120),Z284,Z284⟩,⟨(R u29 Z1564 29),Z6708,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2454,Z3611⟩,⟨⟨(R u29 Z618 29),(R Z5974 u68 68),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R Z1788 u3 3),Z6895,(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u20 Z2686 20),Z3879⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R Z6208 u75 75) u99 99),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u7 Z1993 7),(R Z7526 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3019 57),Z4926⟩,⟨⟨(R u7 Z1132 7),Z6472,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u108 Z2280 108),Z3320,Z5276⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5737,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z6772 u68 68) u99 99),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z2541 121),Z3663⟩,⟨⟨(R Z677 u30 30),(R Z6010 u68 68),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u108 Z1858 108),(R Z6992 u28 28),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R (R u53 Z2741 53) u61 61),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨Z958,(R Z6268 u99 99),Z958,Z958⟩,⟨(R Z2055 u56 56),Z7603,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),Z4984⟩,⟨⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z6516,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,Z2342,Z3375,Z5438⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5600,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1376,Z6580,Z1376,Z1376⟩,(R u126 Z2388 126),Z3469⟩,⟨⟨(R u1 Z398 1),Z5788,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1704 65),(R (R Z6843 u28 28) u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2610,Z3775⟩,⟨⟨(R u7 Z722 7),(R Z6074 u99 99),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1934,(R Z7134 u28 28),Z1934,Z1934⟩,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R Z4837 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z6392,(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z7741 u28 28) u99 99),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u126 Z3201 126),Z5030⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5646,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R Z6634 u99 99),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,(R u107 Z2433 107),Z3566⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5854 u56 56) u120 120),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1754,(R Z6881 u68 68),Z1754,Z1754⟩,(R Z2664 u99 99),Z3860⟩,⟨⟨(R u65 Z840 65),(R Z6180 u75 75),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1972,(R Z7357 u28 28),Z1972,Z1972⟩,(R u121 Z2957 121),(R (R Z4881 u12 12) u76 76)⟩,⟨⟨Z1108,Z6430,Z1108,Z1108⟩,⟨(R u108 Z2177 108),(R Z7801 u99 99),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3257,Z5221⟩⟩,⟨⟨⟨Z290,Z5710,Z290,Z290⟩,⟨Z1578,(R Z6720 u68 68),Z1578,Z1578⟩,Z2482,Z3619⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z5982 u68 68),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1819,Z6900,Z1819,Z1819⟩,(R Z2713 u120 120),Z3883⟩,⟨⟨Z909,(R Z6224 u75 75),Z909,Z909⟩,⟨(R u71 Z2007 71),(R Z7568 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3033 57),(R (R Z4934 u56 56) u120 120)⟩,⟨⟨(R u7 Z1141 7),Z6492,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2295,Z3326,Z5292⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5750 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1639,(R Z6795 u68 68),Z1639,Z1639⟩,(R Z2556 u117 117),Z3691⟩,⟨⟨Z695,(R Z6024 u68 68),Z695,Z695⟩,⟨Z1876,Z7063,Z1876,Z1876⟩,(R u62 (R u53 Z2780 53) 62),(R (R (R (R Z4781 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z6350,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z2069,Z7641,Z2069,Z2069⟩,Z3102,Z4989⟩,⟨⟨(R u121 Z1277 121),Z6530,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2348,Z3384,(R (R Z5461 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5615,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1390 u75 75),Z6594,(R Z1390 u75 75),(R Z1390 u75 75)⟩,(R u126 Z2394 126),Z3475⟩,⟨⟨(R u65 Z430 65),Z5821,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1723,(R Z6854 u68 68),Z1723,Z1723⟩,Z2623,Z3789⟩,⟨⟨(R u71 Z746 71),Z6108,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1950,(R Z7213 u75 75),Z1950,Z1950⟩,(R u57 Z2939 57),(R (R Z4853 u12 12) u76 76)⟩,⟨⟨Z1076,Z6404,Z1076,Z1076⟩,⟨Z2136,(R Z7746 u28 28),Z2136,Z2136⟩,(R u126 Z3205 126),Z5037⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5669 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u126 Z1542 126),(R Z6650 u99 99),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u107 Z2438 107),Z3572⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u43 43),(R (R Z5867 u56 56) u120 120),(R (R (R Z515 u3 3) u12 12) u43 43),(R (R (R Z515 u3 3) u12 12) u43 43)⟩,⟨Z1758,Z6887,Z1758,Z1758⟩,Z2669,Z3864⟩,⟨⟨(R u65 Z849 65),(R Z6192 u75 75),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1976,(R Z7491 u28 28),Z1976,Z1976⟩,(R u121 Z2961 121),(R (R Z4888 u12 12) u76 76)⟩,⟨⟨Z1115,Z6444,Z1115,Z1115⟩,⟨(R u107 (R (R Z2241 u75 75) u99 99) 107),(R Z7821 u99 99),(R u107 (R (R Z2241 u75 75) u99 99) 107),(R u107 (R (R Z2241 u75 75) u99 99) 107)⟩,(R u126 Z3291 126),Z5260⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5725,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1598,(R Z6737 u68 68),Z1598,Z1598⟩,(R u108 Z2497 108),Z3635⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R (R Z5990 u28 28) u68 68),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1825,Z6957,Z1825,Z1825⟩,(R (R Z2717 u84 84) u120 120),(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6238,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),(R Z7588 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3048 121),Z4959⟩,⟨⟨(R u7 Z1148 7),Z6500,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2318 u61 61),Z3341,Z5301⟩⟩,⟨⟨⟨(R u16 (R u7 Z339 7) 16),(R (R Z5765 u56 56) u120 120),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R Z1653 u80 80),(R (R Z6808 u28 28) u68 68),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R Z2582 u58 58),Z3710⟩,⟨⟨(R Z701 u80 80),Z6032,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1899,Z7087,Z1899,Z1899⟩,(R u62 Z2792 62),(R (R Z4801 u12 12) u76 76)⟩,⟨⟨(R u20 Z976 20),Z6360,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z2079 u120 120),(R Z7688 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u108 Z3116 108),Z5004⟩,⟨⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R Z6542 u28 28) u99 99),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,(R u62 Z2358 62),Z3390,Z5472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5630,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1427,(R Z6604 u99 99),Z1427,Z1427⟩,Z2415,Z3512⟩,⟨⟨(R u26 Z450 26),(R (R Z5836 u56 56) u120 120),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1735,(R (R Z6863 u68 68) u99 99),Z1735,Z1735⟩,Z2646,Z3823⟩,⟨⟨(R u16 Z774 16),(R Z6130 u28 28),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1954,(R Z7246 u75 75),Z1954,Z1954⟩,(R u121 Z2949 121),(R (R Z4860 u12 12) u76 76)⟩,⟨⟨Z1088,(R Z6412 u28 28),Z1088,Z1088⟩,⟨(R (R Z2159 u44 44) u58 58),(R (R Z7752 u28 28) u99 99),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,(R u126 Z3209 126),(R (R Z5048 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,Z5692,Z247,Z247⟩,⟨(R u29 Z1554 29),Z6680,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2443,Z3589⟩,⟨⟨(R u29 Z605 29),(R Z5960 u68 68),(R u29 Z605 29),(R u29 Z605 29)⟩,⟨Z1762,(R Z6891 u28 28),Z1762,Z1762⟩,(R u20 Z2676 20),Z3874⟩,⟨⟨(R u65 Z856 65),(R Z6200 u75 75),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1986 7),(R Z7512 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z2992 121) 126),(R (R (R (R Z4895 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z1124,(R Z6456 u28 28),Z1124,Z1124⟩,⟨(R u108 (R u107 Z2273 107) 108),Z7835,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,(R u126 Z3306 126),Z5267⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5731,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1604 u87 87),(R (R Z6748 u68 68) u75 75),(R Z1604 u87 87),(R Z1604 u87 87)⟩,(R u57 (R u53 Z2518 53) 57),Z3647⟩,⟨⟨(R u16 Z656 16),(R Z6000 u68 68),(R u16 Z656 16),(R u16 Z656 16)⟩,⟨Z1834,(R Z6972 u28 28),Z1834,Z1834⟩,(R u53 Z2732 53),(R (R Z4743 u12 12) u76 76)⟩,⟨⟨(R u20 Z919 20),Z6252,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z2041,(R Z7592 u28 28),Z2041,Z2041⟩,(R u121 (R u107 Z3058 107) 121),Z4965⟩,⟨⟨(R u20 Z1193 20),(R Z6508 u99 99),(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2325,Z3355,(R (R Z5311 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u16 (R u7 Z343 7) 16),Z5772,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R Z1657 u80 80),(R (R Z6829 u28 28) u68 68),(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2589,Z3735⟩,⟨⟨Z705,Z6052,Z705,Z705⟩,⟨(R (R Z1920 u69 69) u117 117),Z7105,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R (R Z2821 u117 117) u120 120),(R (R Z4811 u12 12) u76 76)⟩,⟨⟨(R u20 Z983 20),Z6368,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2083,(R Z7695 u28 28),Z2083,Z2083⟩,(R u126 (R u121 Z3156 121) 126),Z5011⟩,⟨⟨Z1359,(R Z6552 u28 28),Z1359,Z1359⟩,(R u62 Z2365 62),Z3427,Z5488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5508,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1369,Z6572,Z1369,Z1369⟩,(R u126 Z2382 126),Z3445⟩,⟨⟨Z387,(R (R Z5780 u56 56) u120 120),Z387,Z387⟩,⟨(R u65 Z1692 65),(R (R Z6840 u28 28) u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2605,Z3760⟩,⟨⟨(R u7 Z716 7),Z6066,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1925,(R Z7129 u28 28),Z1925,Z1925⟩,(R Z2850 u56 56),(R (R Z4831 u12 12) u76 76)⟩,⟨⟨Z1023,Z6378,Z1023,Z1023⟩,⟨(R u121 Z2117 121),(R (R Z7734 u28 28) u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3198 126),Z5019⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5636,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6622,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u107 Z2428 107),Z3550⟩,⟨⟨Z484,(R (R Z5850 u56 56) u120 120),Z484,Z484⟩,⟨Z1746,(R Z6872 u68 68),Z1746,Z1746⟩,Z2661,Z3854⟩,⟨⟨Z811,Z6164,Z811,Z811⟩,⟨Z1966,Z7351,Z1966,Z1966⟩,(R u121 Z2954 121),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨Z1105,(R Z6424 u99 99),Z1105,Z1105⟩,⟨Z2171,(R Z7768 u28 28),Z2171,Z2171⟩,(R (R Z3232 u61 61) u64 64),Z5216⟩⟩,⟨⟨⟨Z287,(R (R Z5705 u56 56) u120 120),Z287,Z287⟩,⟨(R u29 Z1566 29),Z6710,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u16 Z2458 16),Z3613⟩,⟨⟨(R Z621 u5 5),(R Z5976 u68 68),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R (R Z1790 u3 3) u43 43),Z6896,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,Z2694,Z3880⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z6212 u75 75),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u7 Z1995 7),(R Z7529 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3020 57),Z4927⟩,⟨⟨(R u7 Z1135 7),Z6476,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u108 Z2282 108),Z3321,Z5285⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5740 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1633,(R Z6774 u68 68),Z1633,Z1633⟩,(R u121 Z2542 121),Z3672⟩,⟨⟨Z683,(R Z6012 u68 68),Z683,Z683⟩,⟨(R u108 Z1861 108),(R Z6999 u28 28),(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R (R u53 Z2744 53) u61 61),(R (R Z4750 u12 12) u76 76)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z6272,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z2058,(R Z7616 u99 99),Z2058,Z2058⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4985⟩,⟨⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z6524,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,Z2344,Z3376,(R (R Z5440 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5601,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1378,Z6582,Z1378,Z1378⟩,(R u126 Z2390 126),Z3470⟩,⟨⟨(R u65 Z418 65),Z5817,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1706 u99 99),(R (R Z6845 u28 28) u68 68),(R Z1706 u99 99),(R Z1706 u99 99)⟩,Z2611,Z3776⟩,⟨⟨(R u7 Z723 7),(R Z6076 u99 99),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1935,(R Z7136 u28 28),Z1935,Z1935⟩,(R (R (R Z2875 u87 87) u117 117) u120 120),(R (R (R (R Z4846 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z6394,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7742 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u126 Z3202 126),(R (R Z5033 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5650 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z6636 u99 99),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,(R u107 Z2434 107),Z3568⟩,⟨⟨(R Z491 u90 90),(R (R Z5860 u56 56) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1755,(R Z6883 u68 68),Z1755,Z1755⟩,(R Z2665 u99 99),Z3861⟩,⟨⟨(R u65 Z843 65),(R Z6184 u75 75),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1973,(R Z7360 u28 28),Z1973,Z1973⟩,(R u121 Z2958 121),(R (R Z4882 u12 12) u76 76)⟩,⟨⟨Z1109,Z6432,Z1109,Z1109⟩,⟨Z2187,Z7806,Z2187,Z2187⟩,Z3258,Z5239⟩⟩,⟨⟨⟨Z291,Z5711,Z291,Z291⟩,⟨Z1585,(R Z6729 u68 68),Z1585,Z1585⟩,(R u108 Z2485 108),Z3620⟩,⟨⟨(R Z647 u69 69),(R Z5984 u68 68),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1821,(R Z6922 u28 28),Z1821,Z1821⟩,(R (R Z2714 u84 84) u120 120),Z3886⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6226 u75 75),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2012 71),(R Z7578 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3045 121),Z4935⟩,⟨⟨(R u7 Z1143 7),(R Z6494 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2297,Z3328,(R (R Z5295 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z5751 u56 56) u120 120),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1641,(R (R Z6796 u28 28) u68 68),Z1641,Z1641⟩,Z2560,Z3696⟩,⟨⟨Z696,(R Z6026 u68 68),Z696,Z696⟩,⟨(R u53 Z1879 53),Z7082,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u62 (R u53 Z2781 53) 62),(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R u20 Z971 20),Z6352,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2071,Z7665,Z2071,Z2071⟩,(R u108 Z3105 108),Z4990⟩,⟨⟨(R (R Z1282 u90 90) u93 93),Z6532,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R u62 Z2351 62),Z3385,Z5462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5616,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1391 u75 75),Z6596,(R Z1391 u75 75),(R Z1391 u75 75)⟩,Z2401,Z3501⟩,⟨⟨(R u65 Z431 65),Z5822,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1724,(R (R Z6856 u68 68) u99 99),Z1724,Z1724⟩,Z2632,Z3803⟩,⟨⟨(R u71 Z751 71),Z6118,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1951,(R Z7216 u75 75),Z1951,Z1951⟩,(R u57 Z2940 57),(R (R (R (R Z4856 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z1077,Z6406,Z1077,Z1077⟩,⟨Z2143,(R (R Z7748 u28 28) u99 99),Z2143,Z2143⟩,(R u126 Z3206 126),(R (R Z5039 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5680,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u126 Z1546 126),(R Z6652 u99 99),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u107 Z2439 107),Z3574⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u43 43),(R (R Z5872 u56 56) u120 120),(R (R (R Z518 u3 3) u12 12) u43 43),(R (R (R Z518 u3 3) u12 12) u43 43)⟩,⟨Z1759,Z6888,Z1759,Z1759⟩,(R u20 Z2670 20),Z3866⟩,⟨⟨(R u65 Z851 65),(R (R Z6194 u28 28) u75 75),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1977,Z7499,Z1977,Z1977⟩,(R u121 Z2962 121),(R (R (R (R Z4891 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z1118,Z6448,Z1118,Z1118⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z7825 u99 99),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,(R u126 Z3293 126),Z5261⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5726,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R Z6738 u28 28) u68 68),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,(R Z2504 u80 80),Z3642⟩,⟨⟨Z652,(R (R Z5992 u28 28) u68 68),Z652,Z652⟩,⟨Z1828,Z6960,Z1828,Z1828⟩,(R (R Z2718 u84 84) u120 120),(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R Z915 u90 90),Z6240,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2023 71),(R Z7589 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3055 121),Z4960⟩,⟨⟨(R u7 Z1149 7),Z6502,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2319 u61 61),Z3351,Z5302⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5766,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1654,(R Z6809 u68 68),Z1654,Z1654⟩,(R Z2584 u58 58),Z3713⟩,⟨⟨(R Z702 u80 80),Z6046,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1902,Z7093,Z1902,Z1902⟩,(R u126 Z2815 126),(R (R Z4803 u12 12) u76 76)⟩,⟨⟨(R u20 Z977 20),(R Z6362 u28 28),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z2080 u120 120),(R Z7689 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u108 Z3117 108),Z5005⟩,⟨⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z6544 u28 28) u99 99),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R u62 Z2360 62),Z3415,Z5482⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5631,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6606,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2417,Z3528⟩,⟨⟨(R u26 Z459 26),(R (R Z5840 u56 56) u120 120),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1740,(R (R Z6864 u68 68) u99 99),Z1740,Z1740⟩,Z2648,Z3824⟩,⟨⟨(R u16 (R Z779 u12 12) 16),(R Z6132 u28 28),(R u16 (R Z779 u12 12) 16),(R u16 (R Z779 u12 12) 16)⟩,⟨Z1957,(R (R Z7248 u28 28) u75 75),Z1957,Z1957⟩,(R u121 Z2950 121),(R (R Z4861 u12 12) u76 76)⟩,⟨⟨(R Z1098 u30 30),Z6416,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2161 u58 58),(R Z7754 u28 28),(R Z2161 u58 58),(R Z2161 u58 58)⟩,(R u126 Z3210 126),(R (R Z5054 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5693,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u29 Z1555 29),Z6682,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u107 Z2444 107),Z3591⟩,⟨⟨Z606,(R (R Z5962 u68 68) u75 75),Z606,Z606⟩,⟨Z1763,Z6892,Z1763,Z1763⟩,Z2680,Z3875⟩,⟨⟨Z859,(R Z6202 u75 75),Z859,Z859⟩,⟨(R u7 Z1987 7),Z7520,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z2996 121) 126),(R (R (R (R Z4901 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z1126,Z6460,Z1126,Z1126⟩,(R u108 (R u107 Z2274 107) 108),(R Z3315 u120 120),Z5269⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5732,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1605 u87 87) u93 93),(R (R Z6751 u68 68) u75 75),(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,(R u57 Z2521 57),Z3649⟩,⟨⟨Z657,(R (R Z6002 u68 68) u99 99),Z657,Z657⟩,⟨Z1837,Z6980,Z1837,Z1837⟩,(R u53 Z2735 53),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R u20 Z922 20),(R Z6256 u28 28),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2052,(R Z7594 u28 28),Z2052,Z2052⟩,(R u121 Z3059 121),Z4980⟩,⟨⟨(R Z1206 u56 56),Z6510,(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2334,Z3359,Z5433⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5773,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1658 u80 80),(R Z6830 u68 68),(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2592,Z3750⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z6056,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z7108 u28 28),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,Z2825,(R (R Z4812 u12 12) u76 76)⟩,⟨⟨(R u20 Z986 20),Z6370,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u57 Z2089 57),Z7703,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 Z3191 62),Z5013⟩,⟨⟨(R (R Z1363 u25 25) u28 28),(R Z6560 u28 28),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,(R u62 Z2367 62),Z3428,(R (R Z5491 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5591,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1372,(R Z6574 u99 99),Z1372,Z1372⟩,(R u126 Z2384 126),Z3456⟩,⟨⟨(R u1 Z389 1),(R (R Z5786 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1694 65),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2607,Z3762⟩,⟨⟨(R u7 Z719 7),Z6068,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1928,(R (R Z7130 u28 28) u99 99),Z1928,Z1928⟩,Z2868,(R (R (R (R Z4835 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u53 (R u29 Z1032 29) 53),Z6380,(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨(R u121 Z2119 121),(R Z7735 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3199 126),Z5020⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5640 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6626,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2430,Z3563⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5851 u56 56) u120 120),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1750,(R Z6875 u68 68),Z1750,Z1750⟩,(R Z2662 u99 99),Z3858⟩,⟨⟨(R u1 Z817 1),(R Z6172 u75 75),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1969,(R Z7354 u28 28),Z1969,Z1969⟩,(R u121 Z2955 121),(R (R Z4867 u12 12) u76 76)⟩,⟨⟨Z1106,Z6426,Z1106,Z1106⟩,⟨(R u108 Z2173 108),Z7789,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R (R Z3233 u61 61) u64 64),(R (R Z5219 u56 56) u120 120)⟩⟩,⟨⟨⟨Z288,(R (R Z5706 u56 56) u120 120),Z288,Z288⟩,⟨(R u29 Z1568 29),(R Z6713 u68 68),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u16 Z2463 16),Z3615⟩,⟨⟨Z629,(R Z5978 u68 68),Z629,Z629⟩,⟨(R (R Z1791 u3 3) u43 43),Z6898,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,Z2695,Z3881⟩,⟨⟨(R u26 Z882 26),(R Z6214 u75 75),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u7 Z1996 7),Z7555,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3022 57),Z4929⟩,⟨⟨(R u7 Z1137 7),Z6484,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u108 Z2285 108),Z3322,Z5287⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),Z5742,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,⟨Z1634,(R Z6777 u68 68),Z1634,Z1634⟩,(R u121 Z2547 121),Z3675⟩,⟨⟨Z684,(R Z6020 u68 68),Z684,Z684⟩,⟨(R (R Z1867 u68 68) u99 99),Z7029,(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,Z2772,(R (R Z4771 u12 12) u76 76)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z6276,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z2061,Z7625,Z2061,Z2061⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4986⟩,⟨⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z6526,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,Z2346,Z3380,Z5441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5610,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1388 u75 75),Z6584,(R Z1388 u75 75),(R Z1388 u75 75)⟩,(R u126 Z2391 126),Z3471⟩,⟨⟨(R u65 Z421 65),Z5818,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1712,(R (R Z6846 u28 28) u68 68),Z1712,Z1712⟩,Z2612,Z3780⟩,⟨⟨(R u7 Z725 7),Z6098,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1936,Z7143,Z1936,Z1936⟩,(R (R Z2876 u87 87) u120 120),(R (R Z4848 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z6398,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u121 Z2126 121),(R Z7743 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3203 126),Z5034⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5651 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z6644 u99 99),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,Z2435,Z3569⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5861 u56 56) u120 120),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1756,(R Z6884 u75 75),Z1756,Z1756⟩,Z2666,Z3862⟩,⟨⟨(R u65 Z845 65),(R Z6188 u75 75),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1974,(R Z7381 u99 99),Z1974,Z1974⟩,(R u121 Z2959 121),(R (R (R (R Z4886 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z1113,Z6440,Z1113,Z1113⟩,⟨(R u108 (R u107 Z2216 107) 108),Z7810,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3259,Z5246⟩⟩,⟨⟨⟨Z292,(R (R Z5714 u56 56) u120 120),Z292,Z292⟩,⟨Z1586,(R Z6734 u68 68),Z1586,Z1586⟩,Z2488,Z3632⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R Z5986 u68 68),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨Z1822,Z6927,Z1822,Z1822⟩,(R (R Z2715 u84 84) u120 120),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6230 u75 75),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),Z7579,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z3046 121),Z4953⟩,⟨⟨(R u7 Z1145 7),(R Z6496 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2306,Z3333,Z5297⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5761,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1643,(R Z6804 u68 68),Z1643,Z1643⟩,Z2576,Z3707⟩,⟨⟨(R Z699 u80 80),(R Z6028 u68 68),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u53 Z1885 53),Z7084,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u62 Z2789 62),(R (R Z4783 u12 12) u76 76)⟩,⟨⟨(R u20 Z973 20),Z6356,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2077 u120 120),(R Z7671 u99 99),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u108 Z3107 108),Z4995⟩,⟨⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z6536 u28 28),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,(R u62 Z2354 62),Z3386,Z5467⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5625,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1392 u75 75),Z6600,(R Z1392 u75 75),(R Z1392 u75 75)⟩,Z2404,Z3503⟩,⟨⟨(R Z436 u75 75),(R (R Z5829 u56 56) u120 120),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1726,(R Z6858 u68 68),Z1726,Z1726⟩,Z2635,Z3806⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z6120,(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1952,(R (R Z7217 u28 28) u75 75),Z1952,Z1952⟩,(R u57 Z2945 57),(R (R Z4857 u12 12) u76 76)⟩,⟨⟨Z1079,Z6408,Z1079,Z1079⟩,⟨Z2145,(R (R Z7749 u28 28) u99 99),Z2145,Z2145⟩,(R u126 Z3207 126),Z5041⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5684 u56 56) u120 120),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R (R Z1547 u90 90) u93 93),Z6656,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,(R u107 Z2440 107),Z3575⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R Z5954 u68 68),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨Z1760,Z6889,Z1760,Z1760⟩,Z2674,Z3868⟩,⟨⟨(R u65 Z853 65),(R (R Z6196 u28 28) u75 75),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1981 7),(R Z7502 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2963 121),(R (R Z4892 u12 12) u76 76)⟩,⟨⟨Z1119,Z6450,Z1119,Z1119⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z7830 u99 99),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,(R u126 Z3294 126),Z5262⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5727,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1601 u87 87) u93 93),(R Z6739 u68 68),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,Z2507,Z3644⟩,⟨⟨(R u16 Z653 16),(R Z5996 u68 68),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1830,(R Z6961 u28 28),Z1830,Z1830⟩,(R u53 Z2723 53),(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6244,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2024 u99 99),(R (R Z7590 u28 28) u99 99),(R Z2024 u99 99),(R Z2024 u99 99)⟩,(R u121 (R u107 Z3056 107) 121),(R (R Z4963 u56 56) u120 120)⟩,⟨⟨Z1182,Z6504,Z1182,Z1182⟩,(R Z2320 u61 61),Z3352,(R (R Z5304 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5768,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1655 u80 80),(R Z6816 u68 68),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R Z2586 u58 58),Z3715⟩,⟨⟨Z703,Z6048,Z703,Z703⟩,⟨(R Z1918 u117 117),Z7096,(R Z1918 u117 117),(R Z1918 u117 117)⟩,(R u126 Z2816 126),(R (R Z4806 u12 12) u76 76)⟩,⟨⟨(R u20 Z980 20),(R Z6364 u28 28),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2081 u120 120),(R (R Z7690 u28 28) u99 99),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3119,Z5006⟩,⟨⟨Z1341,(R Z6548 u28 28),Z1341,Z1341⟩,(R u62 Z2362 62),Z3422,(R (R Z5485 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5632,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6610,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R Z2423 u43 43),Z3531⟩,⟨⟨(R u26 Z460 26),Z5841,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1741,(R (R Z6866 u68 68) u99 99),Z1741,Z1741⟩,Z2652,Z3830⟩,⟨⟨(R u16 (R Z780 u12 12) 16),Z6136,(R u16 (R Z780 u12 12) 16),(R u16 (R Z780 u12 12) 16)⟩,⟨Z1961,(R Z7285 u75 75),Z1961,Z1961⟩,(R u121 Z2951 121),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨(R Z1101 u30 30),Z6418,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2162 u44 44) u58 58),(R Z7757 u28 28),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,Z3211,(R (R Z5055 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z5695 u56 56) u120 120),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u29 Z1557 29),Z6686,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u107 Z2446 107),Z3593⟩,⟨⟨(R u29 Z609 29),(R (R Z5964 u68 68) u75 75),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1764,Z6893,Z1764,Z1764⟩,(R u20 Z2681 20),Z3876⟩,⟨⟨Z864,(R Z6204 u75 75),Z864,Z864⟩,⟨(R u7 Z1990 7),(R Z7522 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2997 121) 126),(R (R (R (R Z4902 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z1127,Z6464,Z1127,Z1127⟩,(R u108 (R u107 Z2276 107) 108),Z3318,Z5271⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5733,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1606,(R (R Z6762 u68 68) u75 75),Z1606,Z1606⟩,(R u57 Z2522 57),Z3651⟩,⟨⟨(R u16 Z663 16),(R (R Z6004 u68 68) u99 99),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u108 Z1855 108),(R Z6982 u28 28),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u53 Z2738 53),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R u20 Z926 20),Z6260,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z2053 u56 56),(R Z7595 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u121 (R u107 Z3060 107) 121),Z4981⟩,⟨⟨Z1222,Z6512,Z1222,Z1222⟩,Z2336,Z3372,Z5435⟩⟩,⟨⟨⟨(R u71 Z363 71),(R (R Z5776 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1659,(R (R Z6832 u68 68) u99 99),Z1659,Z1659⟩,Z2596,Z3754⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z6058,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z7118 u28 28),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u53 Z2836 53),(R (R Z4827 u12 12) u76 76)⟩,⟨⟨(R u20 Z989 20),Z6372,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u57 Z2093 57),(R Z7713 u99 99),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z5014⟩,⟨⟨(R (R Z1364 u25 25) u28 28),(R Z6562 u28 28),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,(R u62 Z2368 62),Z3430,Z5494⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5595 u56 56) u120 120),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1374,(R Z6576 u99 99),Z1374,Z1374⟩,(R u126 Z2386 126),Z3458⟩,⟨⟨(R u1 Z392 1),(R (R Z5787 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1695 65),(R (R Z6842 u28 28) u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2608,Z3763⟩,⟨⟨(R u7 Z720 7),Z6072,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1931,(R Z7132 u28 28),Z1931,Z1931⟩,(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R Z4836 u12 12) u76 76)⟩,⟨⟨(R u53 (R u29 Z1038 29) 53),Z6382,(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7736 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 Z3200 126),Z5029⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5644 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1461 29),(R Z6632 u99 99),(R u29 Z1461 29),(R u29 Z1461 29)⟩,(R u107 Z2432 107),Z3564⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5852,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1753,(R Z6876 u68 68),Z1753,Z1753⟩,(R Z2663 u99 99),Z3859⟩,⟨⟨(R u1 Z823 1),(R Z6178 u75 75),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1971,(R (R Z7355 u28 28) u99 99),Z1971,Z1971⟩,(R u121 Z2956 121),(R (R (R (R Z4880 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z1107,Z6428,Z1107,Z1107⟩,⟨(R u108 Z2175 108),(R Z7798 u99 99),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R (R Z3234 u61 61) u64 64),Z5220⟩⟩,⟨⟨⟨Z289,Z5709,Z289,Z289⟩,⟨(R u29 Z1569 29),(R Z6718 u68 68),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R (R Z2475 u44 44) u64 64),Z3616⟩,⟨⟨Z632,(R Z5980 u68 68),Z632,Z632⟩,⟨Z1818,Z6899,Z1818,Z1818⟩,Z2706,Z3882⟩,⟨⟨Z897,(R Z6216 u75 75),Z897,Z897⟩,⟨(R u7 Z1997 7),Z7559,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3031 57),Z4931⟩,⟨⟨(R u7 Z1139 7),Z6488,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u108 (R Z2294 u76 76) 108),Z3323,(R (R Z5289 u56 56) u120 120)⟩⟩,⟨⟨⟨Z334,(R (R Z5744 u56 56) u120 120),Z334,Z334⟩,⟨Z1637,(R Z6793 u68 68),Z1637,Z1637⟩,(R u121 Z2548 121),Z3689⟩,⟨⟨Z687,(R Z6022 u68 68),Z687,Z687⟩,⟨Z1871,(R Z7058 u28 28),Z1871,Z1871⟩,(R u62 (R u53 Z2777 53) 62),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6292,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2067,(R Z7633 u28 28),Z2067,Z2067⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z4988 u56 56) u120 120)⟩,⟨⟨(R u121 Z1276 121),Z6528,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2347,Z3382,Z5458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5614 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1389,Z6592,Z1389,Z1389⟩,(R u126 Z2393 126),Z3472⟩,⟨⟨(R u65 Z422 65),(R (R Z5820 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1714,(R (R Z6847 u28 28) u68 68),Z1714,Z1714⟩,Z2613,Z3783⟩,⟨⟨(R u71 Z745 71),Z6100,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1937,Z7165,Z1937,Z1937⟩,(R (R Z2877 u87 87) u117 117),(R (R Z4852 u12 12) u76 76)⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),Z6400,(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2128 121),(R Z7745 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3204 126),Z5036⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5652,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u126 Z1541 126),(R Z6646 u99 99),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2437,Z3570⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z5866 u56 56) u120 120),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1757,Z6885,Z1757,Z1757⟩,Z2668,Z3863⟩,⟨⟨(R u65 Z847 65),(R Z6190 u75 75),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1975,Z7490,Z1975,Z1975⟩,(R u121 Z2960 121),(R (R Z4887 u12 12) u76 76)⟩,⟨⟨Z1114,Z6442,Z1114,Z1114⟩,⟨(R u108 (R u107 Z2221 107) 108),Z7817,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3260,Z5258⟩⟩,⟨⟨⟨Z293,Z5716,Z293,Z293⟩,⟨Z1589,(R Z6735 u68 68),Z1589,Z1589⟩,(R u108 Z2491 108),Z3633⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5988 u68 68),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1824,(R Z6949 u28 28),Z1824,Z1824⟩,(R Z2716 u84 84),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨(R Z913 u84 84),(R Z6232 u75 75),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2018 71),Z7586,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 (R u107 Z3047 107) 121),Z4958⟩,⟨⟨(R u7 Z1146 7),Z6498,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2310,Z3339,(R (R Z5300 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5762,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1650,(R Z6807 u68 68),Z1650,Z1650⟩,(R Z2581 u58 58),Z3708⟩,⟨⟨(R Z700 u80 80),Z6030,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1893 u5 5),(R Z7085 u28 28),(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R u62 Z2790 62),(R (R Z4800 u12 12) u76 76)⟩,⟨⟨(R u20 Z974 20),Z6358,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2078,Z7680,Z2078,Z2078⟩,(R u108 Z3114 108),Z5002⟩,⟨⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z6538 u28 28),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,(R u62 Z2356 62),Z3388,(R (R Z5470 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5629 u56 56) u120 120),Z35,Z35⟩,⟨(R Z1393 u75 75),(R Z6602 u99 99),(R Z1393 u75 75),(R Z1393 u75 75)⟩,Z2411,Z3505⟩,⟨⟨Z440,Z5831,Z440,Z440⟩,⟨Z1734,(R Z6861 u68 68),Z1734,Z1734⟩,Z2643,Z3821⟩,⟨⟨(R u16 Z768 16),Z6124,(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1953,(R Z7225 u75 75),Z1953,Z1953⟩,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R Z4858 u12 12) u76 76)⟩,⟨⟨Z1082,(R Z6410 u28 28),Z1082,Z1082⟩,⟨(R (R Z2157 u44 44) u58 58),(R (R Z7751 u28 28) u99 99),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,(R u126 Z3208 126),(R (R Z5044 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z5687,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1553,Z6672,Z1553,Z1553⟩,Z2441,Z3579⟩,⟨⟨Z599,(R Z5956 u68 68),Z599,Z599⟩,⟨Z1761,Z6890,Z1761,Z1761⟩,(R u20 Z2675 20),Z3873⟩,⟨⟨(R u65 Z854 65),(R Z6198 u75 75),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1984 7),Z7510,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2964 121),(R (R Z4893 u12 12) u76 76)⟩,⟨⟨Z1121,Z6452,Z1121,Z1121⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z7832 u99 99),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,(R u126 Z3303 126),(R (R Z5265 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5729 u56 56) u120 120),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1603 u87 87) u93 93),(R Z6746 u68 68),(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,(R u57 (R u53 Z2512 53) 57),Z3645⟩,⟨⟨(R u16 Z654 16),(R Z5998 u68 68),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1831,Z6969,Z1831,Z1831⟩,(R u53 Z2729 53),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨Z917,Z6248,Z917,Z917⟩,⟨Z2030,(R Z7591 u28 28),Z2030,Z2030⟩,(R u121 Z3057 121),Z4964⟩,⟨⟨(R u20 Z1187 20),(R Z6506 u99 99),(R u20 Z1187 20),(R u20 Z1187 20)⟩,(R Z2321 u61 61),Z3353,(R (R Z5310 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z5771 u56 56) u120 120),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R Z1656 u80 80),(R Z6827 u68 68),(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2587,Z3733⟩,⟨⟨(R Z704 u80 80),Z6050,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1919 u69 69),(R Z7097 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u126 Z2818 126),(R (R (R (R Z4810 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u20 Z982 20),Z6366,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z2082 u120 120),(R Z7692 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u126 (R u121 Z3151 121) 126),(R (R Z5009 u56 56) u120 120)⟩,⟨⟨Z1358,(R Z6550 u28 28),Z1358,Z1358⟩,(R u62 Z2364 62),Z3425,Z5487⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5633,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6612,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,Z2425,Z3534⟩,⟨⟨(R Z462 u12 12),Z5842,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1743,(R (R Z6867 u68 68) u99 99),Z1743,Z1743⟩,Z2657,Z3833⟩,⟨⟨(R u16 Z782 16),Z6148,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1962,(R Z7322 u28 28),Z1962,Z1962⟩,(R u121 Z2952 121),(R (R Z4863 u12 12) u76 76)⟩,⟨⟨(R Z1102 u30 30),Z6420,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u108 Z2164 108),(R Z7761 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3230,Z5056⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5696,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1560,Z6688,Z1560,Z1560⟩,Z2451,Z3596⟩,⟨⟨(R u29 Z615 29),(R Z5968 u68 68),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z6894 u99 99),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,(R u20 Z2682 20),Z3877⟩,⟨⟨(R u20 Z868 20),(R (R Z6206 u75 75) u99 99),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u7 Z1992 7),(R (R Z7524 u28 28) u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3018,(R (R Z4903 u12 12) u76 76)⟩,⟨⟨Z1128,(R Z6468 u99 99),Z1128,Z1128⟩,(R u108 Z2279 108),Z3319,(R (R Z5274 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5735 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u16 Z1614 16),(R (R Z6769 u28 28) u68 68),(R u16 Z1614 16),(R u16 Z1614 16)⟩,(R u121 Z2535 121),Z3661⟩,⟨⟨(R u16 Z665 16),(R Z6008 u68 68),(R u16 Z665 16),(R u16 Z665 16)⟩,⟨Z1856,Z6990,Z1856,Z1856⟩,(R (R u53 Z2740 53) u61 61),(R (R (R (R Z4748 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R Z943 u3 3),Z6264,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R Z2054 u56 56),(R Z7596 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3071,Z4983⟩,⟨⟨(R (R Z1229 u84 84) u87 87),Z6514,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,Z2339,Z3373,Z5436⟩⟩,⟨⟨⟨(R u71 Z364 71),Z5777,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u1 Z1663 1),(R Z6837 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2598,Z3756⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z6060,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R (R Z1923 u69 69) u117 117),Z7126,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u53 Z2839 53),(R (R Z4828 u12 12) u76 76)⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z6374 u99 99),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7725,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z3195 126),Z5015⟩,⟨⟨(R (R Z1365 u25 25) u28 28),(R Z6568 u28 28),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,(R u126 Z2377 126),Z3441,(R (R Z5500 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25001 ok25001)
