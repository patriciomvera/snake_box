import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s38014 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440955) (lf 7231799291609604079624) (lf 155653)) (node (lf 3288653833) (lf 981894675969933323) (lf 101166210220070) (lf 3288653833)) (node (lf 119311039013001) (lf 1008900881242652716) (lf 119311039013001) (lf 119311039013001)) (node (lf 1071984270166999206) (lf 1103509461182251016) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 221195) (lf 3440993) (lf 7969903241739952013320) (lf 221195)) (node (lf 7449468967) (lf 1053968765970890854) (lf 909834889216999492) (lf 7449468967)) (node (lf 5436465227) (lf 15435874356) (lf 5436465227) (lf 5436465227)) (node (lf 7449960551) (lf 137998776008726) (lf 7449960551) (lf 7449960551))) (node (node (lf 46732801187861) (lf 116553869885451) (lf 909817289648668692) (lf 46732801187861)) (node (lf 136352328261814) (lf 954875276826345496) (lf 136352328261814) (lf 136352328261814)) (node (lf 135254830153938) (lf 9150485886046581620800) (lf 135254830153938) (lf 135254830153938)) (node (lf 16577781943) (lf 137999849930790) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375596055) (lf 1116987273641295883) (lf 972878684648833046) (lf 6375596055)) (node (lf 5570617411) (lf 9150593952646429409308) (lf 5570617411) (lf 5570617411)) (node (lf 1576312652513787934) (lf 1117009263874310228) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3326217) (lf 1130517868430622782) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335431) (lf 3547567) (lf 7453223270889304653832) (lf 1335431)) (node (lf 90068884532267570048622602) (lf 1053954472319729740) (lf 7969876236634862157862) (lf 90068884532267570048622602)) (node (lf 129206509478091) (lf 981884780365135924) (lf 129206509478091) (lf 129206509478091)) (node (lf 8121032805) (lf 1130496974353940492) (lf 8121032805) (lf 8121032805))) (node (node (lf 95118293049477) (lf 3506539) (lf 909804095509004300) (lf 95118293049477)) (node (lf 401425) (lf 918820090991050776) (lf 1071984267011932264) (lf 401425)) (node (lf 1712209) (lf 8633995060882726027318) (lf 1712209) (lf 1712209)) (node (lf 7449747505) (lf 1130496975293464602) (lf 7449747505) (lf 7449747505))) (node (node (lf 13745439023113) (lf 774704900767711243) (lf 972870983906312212) (lf 13745439023113)) (node (lf 9224227824150619963546) (lf 15033171992) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526426767385) (lf 128655746220096) (lf 66526426767385) (lf 66526426767385)) (node (lf 9445854497302812229816) (lf 1130511270018580522) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12886196380) (lf 6711312395) (lf 936833390257504282) (lf 12886196380)) (node (lf 97926090784102505085681668) (lf 1053936877918650412) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025212113) (lf 1053965465221365856) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162391) (lf 138003608223814) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630618117) (lf 3260747) (lf 101164196954120) (lf 4630618117)) (node (lf 1417261) (lf 14227767307) (lf 972878685991010346) (lf 1417261)) (node (lf 44535388921869) (lf 1116998268757737524) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076604459) (lf 134700240912404) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302667) (lf 3506553) (lf 8560027917512914272268) (lf 1302667)) (node (lf 11363716796102272647188) (lf 1035922479140667416) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123159329751244) (lf 12214632502) (lf 123159329751244) (lf 123159329751244)) (node (lf 811059) (lf 1103475378200330276) (lf 811059) (lf 811059))) (node (node (lf 120407194837147) (lf 981870490002604060) (lf 909834881834975252) (lf 120407194837147)) (node (lf 11732417495893667069982) (lf 900805692213329948) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 50033349713947) (lf 9150593976835685220424) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105589) (lf 16442245168) (lf 2105589) (lf 2105589))) (node (node (lf 15235080355) (lf 1008906378532012043) (lf 7674593222366639472676) (lf 15235080355)) (node (lf 954875284611965060) (lf 8633913990591875072044) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 6778806307) (lf 74774642589704) (lf 6778806307) (lf 6778806307)) (node (lf 3473693) (lf 1103512765085892696) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122439) (lf 3490133) (lf 1071957875511640072) (lf 1122439)) (node (lf 130303739076749) (lf 1035951068658057312) (lf 111055641034800) (lf 130303739076749)) (node (lf 121509793849485) (lf 1035944469373550644) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941613) (lf 138002265882644) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 112159246352395) (lf 738672804676943892) (lf 1204243)) (node (lf 101717107859607) (lf 1053942375476805656) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972254741) (lf 954865382295502906) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859763) (lf 1103509463061299236) (lf 1859763) (lf 1859763))) (node (node (lf 156132597514252) (lf 837764098019508268) (lf 7453178242589612261398) (lf 156132597514252)) (node (lf 21475369022) (lf 105563585773596) (lf 21475369022) (lf 21475369022)) (node (lf 9224362949183415074970) (lf 8486511192379956658252) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195139) (lf 114361558278224) (lf 3195139) (lf 3195139))) (node (node (lf 1368103) (lf 1008908580441292858) (lf 999889283538354212) (lf 1368103)) (node (lf 57729259986953) (lf 8265060173910305767468) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029942616135) (lf 134702523547656) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440941) (lf 101164196724744) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548875) (lf 3162431) (lf 7969669054559328321544) (lf 548875)) (node (lf 7046832165) (lf 1035937874518523976) (lf 999890383049981990) (lf 7046832165)) (node (lf 972891882211803272) (lf 1035922479141126188) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1908841) (lf 76973665845260) (lf 1908841) (lf 1908841))) (node (node (lf 1269899) (lf 3375461) (lf 8560262102494514708488) (lf 1269899)) (node (lf 16040452267) (lf 15435874315) (lf 114361557975110) (lf 16040452267)) (node (lf 5302214727) (lf 7379535399074901999670) (lf 5302214727) (lf 5302214727)) (node (lf 61030076833839) (lf 1130507970141470742) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1237015) (lf 119856096296984) (lf 1071946878649925652) (lf 1237015)) (node (lf 16644571321) (lf 1117004865827602456) (lf 16644571321) (lf 16644571321)) (node (lf 135254830153878) (lf 9150503900445091135552) (lf 135254830153878) (lf 135254830153878)) (node (lf 1693419988264583272) (lf 1130517866820010022) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1564831) (lf 100064886702132) (lf 8781623039076013375510) (lf 1564831)) (node (lf 15235326147) (lf 126454307012636) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195679) (lf 128657088397396) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293453) (lf 134703328313412) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3342661) (lf 8781388844198808289288) (lf 1597579)) (node (lf 102815948431523) (lf 981901276328181844) (lf 8560199068592405823526) (lf 102815948431523)) (node (lf 120410416439491) (lf 918836583665713204) (lf 120410416439491) (lf 120410416439491)) (node (lf 860233) (lf 138001058463756) (lf 860233) (lf 860233))) (node (node (lf 774704907278172292) (lf 3441009) (lf 1044912086343385100) (lf 774704907278172292)) (node (lf 3557187619) (lf 1053928081825431576) (lf 7969930296323065118788) (lf 3557187619)) (node (lf 53331750395977) (lf 8486457137089800208438) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657385143260479568) (lf 1130507970409906202) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1261021641035644936) (lf 85771235524636) (lf 118753161773076) (lf 1261021641035644936)) (node (lf 12685107373) (lf 819224) (lf 12685107373) (lf 12685107373)) (node (lf 15101272277) (lf 918844281857867848) (lf 15101272277) (lf 15101272277)) (node (lf 1007723) (lf 1103500667370799146) (lf 1007723) (lf 1007723))) (node (node (lf 15033958556) (lf 136347495333899) (lf 936849887898239002) (lf 15033958556)) (node (lf 112713432342723) (lf 7084369473998944649260) (lf 112713432342723) (lf 112713432342723)) (node (lf 141302345490641) (lf 136354475212896) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293463) (lf 1130517869235929162) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9463472261) (lf 3440973) (lf 909801896485978120) (lf 9463472261)) (node (lf 59926403964965) (lf 119853479051275) (lf 107764488110128) (lf 59926403964965)) (node (lf 12249124497688531386436) (lf 1008916274136809524) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 131407546245347) (lf 137999715434516) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1433735) (lf 3375485) (lf 7969759128750899150860) (lf 1433735)) (node (lf 30239992635415) (lf 109955995041816) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107603027) (lf 7822284280641524072506) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 137999715532836) (lf 2056437) (lf 2056437))) (node (node (lf 120407194820755) (lf 85771235917852) (lf 114354578571284) (lf 120407194820755)) (node (lf 106115691405471) (lf 1035913683047710748) (lf 106115691405471) (lf 106115691405471)) (node (lf 12765696388194831515674) (lf 9150620998433449492552) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2007277) (lf 134704133701680) (lf 2007277) (lf 2007277))) (node (node (lf 1351717) (lf 1035927979182309430) (lf 7231889378995314442276) (lf 1351717)) (node (lf 12027736546106405347334) (lf 8043645201829859950636) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15504007331) (lf 1103464381204840456) (lf 15504007331) (lf 15504007331)) (node (lf 3260711) (lf 630578715964833800) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1677795333) (lf 3359067) (lf 7969849198544423469064) (lf 1677795333)) (node (lf 1062952877763674252) (lf 1117015861950873696) (lf 972888576092618800) (lf 1062952877763674252)) (node (lf 114912724033677) (lf 1053962166686400564) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742765) (lf 138003608223764) (lf 7315742765) (lf 7315742765))) (node (node (lf 10403111059) (lf 85763786211339) (lf 101165136265236) (lf 10403111059)) (node (lf 105015642742935) (lf 1053944574500093976) (lf 105015642742935) (lf 105015642742935)) (node (lf 12544308436063486509076) (lf 8486484160886587736122) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 958565) (lf 1130496976098770982) (lf 958565) (lf 958565))) (node (node (lf 12684861595) (lf 918828891312324652) (lf 747680004737122326) (lf 12684861595)) (node (lf 12953575613) (lf 918820092602056732) (lf 12953575613) (lf 12953575613)) (node (lf 14832853149) (lf 1053954470105088076) (lf 14832853149) (lf 14832853149)) (node (lf 3260675) (lf 134704671424600) (lf 3260675) (lf 3260675))) (node (node (lf 88859811120685952352403462) (lf 1035930178205564986) (lf 972878685588357156) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 9150503889449974857772) (lf 48933166948361) (lf 48933166948361)) (node (lf 61029808136231) (lf 1103489669972656136) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375413) (lf 909801896485748744) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309887) (lf 828747002958528520) (lf 77978150488493595035746308)) (node (lf 1333122666856742920) (lf 13422911560) (lf 101166210400294) (lf 1333122666856742920)) (node (lf 1663051) (lf 8634112148975479734316) (lf 1663051) (lf 1663051)) (node (lf 8121032807) (lf 693631316683603980) (lf 8121032807) (lf 8121032807))) (node (node (lf 24740957921293) (lf 3506533) (lf 738667307118788620) (lf 24740957921293)) (node (lf 1071961176664260774) (lf 16644104312) (lf 936859785516154954) (lf 1071961176664260774)) (node (lf 7449731143) (lf 7527136373262611120182) (lf 7449731143) (lf 7449731143)) (node (lf 131407344877742) (lf 1130517865746268182) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10256524826167014998022) (lf 9060515864) (lf 91264163037204) (lf 10256524826167014998022)) (node (lf 11585104751532957909034) (lf 1117009263874179096) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 66526963769429) (lf 8634058116775067467840) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775456441) (lf 1130525563401519142) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14966579355) (lf 112155286732811) (lf 7453223280784909303834) (lf 14966579355)) (node (lf 1613893) (lf 837764092583641132) (lf 1613893) (lf 1613893)) (node (lf 14967070879) (lf 1117012562409193562) (lf 14967070879) (lf 14967070879)) (node (lf 3260687) (lf 1130517868833275972) (lf 3260687) (lf 3260687)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 7453232278088559411208) (lf 7158066364012550996100)) (node (lf 129204361715875) (lf 116554944118795) (lf 8781623047872106397734) (lf 129204361715875)) (node (lf 8634058124478226456770) (lf 1053944574500094004) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16644907238) (lf 137998105100300) (lf 16644907238) (lf 16644907238))) (node (node (lf 7527046286980775231620) (lf 3359091) (lf 675616913140924428) (lf 7527046286980775231620)) (node (lf 12550856883) (lf 819749693805658136) (lf 8781695128555888640080) (lf 12550856883)) (node (lf 6510223377) (lf 119858981978166) (lf 6510223377) (lf 6510223377)) (node (lf 1007735) (lf 1130514567479771162) (lf 1007735) (lf 1007735))) (node (node (lf 50031738740763) (lf 837755301926486044) (lf 12348604436) (lf 50031738740763)) (node (lf 12684992669) (lf 16643981336) (lf 12684992669) (lf 12684992669)) (node (lf 16711950553) (lf 954873078876897352) (lf 16711950553) (lf 16711950553)) (node (lf 2056411) (lf 1130534359763107882) (lf 2056411) (lf 2056411))) (node (node (lf 3422855203) (lf 900819990092513334) (lf 8560226083593100328986) (lf 3422855203)) (node (lf 112713432342661) (lf 8264961094718503436332) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101305041) (lf 1117021358502264932) (lf 15101305041) (lf 15101305041)) (node (lf 3162395) (lf 1103500669920936016) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221601413) (lf 3178833) (lf 855785093397463048) (lf 13221601413)) (node (lf 11068532859376786292772) (lf 1117012562409111563) (lf 118759604551728) (lf 11068532859376786292772)) (node (lf 12249124497688531337228) (lf 954875276826345524) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 131407411962027) (lf 138000118136852) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695919) (lf 3473789) (lf 972854491231944716) (lf 1695919)) (node (lf 11437512784544503578662) (lf 123151745187864) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916739) (lf 9150485882748046737466) (lf 14295916739) (lf 14295916739)) (node (lf 2056439) (lf 1103489671851704356) (lf 2056439) (lf 2056439))) (node (node (lf 8043492070650799079562) (lf 1116978478555529244) (lf 936859778536783892) (lf 8043492070650799079562)) (node (lf 7084410014100092207262) (lf 819740900799725596) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 121510733373595) (lf 136352864600136) (lf 121510733373595) (lf 121510733373595)) (node (lf 1941693) (lf 138003608223792) (lf 1941693) (lf 1941693))) (node (node (lf 6778429477) (lf 864793387331960843) (lf 8560054952304818077732) (lf 6778429477)) (node (lf 48933166964805) (lf 9150449846254446313516) (lf 48933166964805) (lf 48933166964805)) (node (lf 59930430972003) (lf 1103472077786349576) (lf 59930430972003) (lf 59930430972003)) (node (lf 3457321) (lf 828739306377019400) (lf 3457321) (lf 3457321)))) (node (node (node (lf 79791760533807327459983364) (lf 3490139) (lf 7969876220142187741192) (lf 79791760533807327459983364)) (node (lf 3288719403) (lf 126452897726564) (lf 972891874627551280) (lf 3288719403)) (node (lf 130305886822541) (lf 1053965465221333044) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693645) (lf 138004682096660) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161240211) (lf 9328558104) (lf 747682203089190932) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 981890277923356696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098997070630109380) (lf 123157785346106) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2007253) (lf 134702523793446) (lf 2007253) (lf 2007253))) (node (node (lf 12684861581) (lf 981879286095626284) (lf 8781397859094644441110) (lf 12684861581)) (node (lf 12953559225) (lf 954848889621086236) (lf 12953559225) (lf 12953559225)) (node (lf 14832804045) (lf 9150621000632472748108) (lf 14832804045) (lf 14832804045)) (node (lf 3482023) (lf 127555697860712) (lf 3482023) (lf 3482023))) (node (node (lf 819750800901554310) (lf 12483354682) (lf 7674728330355460833316) (lf 819750800901554310)) (node (lf 99135754527527676485861384) (lf 8486457131592242069548) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108608643239) (lf 1103492968507588616) (lf 128108608643239) (lf 128108608643239)) (node (lf 3506485) (lf 1044909887320129544) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 6272631650169745866760) (lf 1335429)) (node (lf 58827026571307) (lf 981896878281670732) (lf 999900283486847014) (lf 58827026571307)) (node (lf 99739700883462732043010058) (lf 136350985551916) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121032805) (lf 1130493675819008012) (lf 8121032805) (lf 8121032805))) (node (node (lf 81000833945388945089052676) (lf 3359083) (lf 101164465160204) (lf 81000833945388945089052676)) (node (lf 401453) (lf 819740897712504856) (lf 1044949475108126800) (lf 401453)) (node (lf 16040730831) (lf 109963377180726) (lf 16040730831) (lf 16040730831)) (node (lf 1076488969238724782) (lf 1130493676758532122) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10671546515) (lf 136348502523928) (lf 1044926379994693652) (lf 10671546515)) (node (lf 105015911211163) (lf 1117012562409111576) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426865689) (lf 1116998268758032448) (lf 66526426865689) (lf 66526426865689)) (node (lf 141303956054201) (lf 138000118186026) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12953313437) (lf 119852807651339) (lf 7453250302382673575962) (lf 12953313437)) (node (lf 55530505183301) (lf 981879282806980652) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457315920) (lf 9150639022727563657306) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195157) (lf 1130534361507938372) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483101701) (lf 3457353) (lf 765686706665242632) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 1117009264881107028) (lf 972870983906361386) (lf 8633859947400709554314)) (node (lf 8634058123378647646346) (lf 954868679756480564) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16644907208) (lf 1130522263121756172) (lf 16644907208) (lf 16644907208))) (node (node (lf 647179) (lf 3408249) (lf 828747003226963980) (lf 647179)) (node (lf 12550824083) (lf 954857684640038936) (lf 12550824083) (lf 12550824083)) (node (lf 123709085573321) (lf 123157516910646) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007715) (lf 1130531060154433562) (lf 1007715) (lf 1007715))) (node (node (lf 85232590957989897477251082) (lf 954848891969896476) (lf 127555697704980) (lf 85232590957989897477251082)) (node (lf 34638576148527) (lf 7822194192156302082076) (lf 34638576148527) (lf 34638576148527)) (node (lf 136904298930377) (lf 8634058121173113978952) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105595) (lf 134702925594672) (lf 2105595) (lf 2105595))) (node (node (lf 12013838499) (lf 954863185889493046) (lf 828753601907441700) (lf 12013838499)) (node (lf 7822338331541218279556) (lf 7379535393577343860780) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9445746397716005191888) (lf 136355146301546) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3293467) (lf 1044949471014486096) (lf 3293467) (lf 3293467)))) (node (node (node (lf 73735) (lf 3375445) (lf 936849886690279432) (lf 73735)) (node (lf 103915460059301) (lf 14630871130) (lf 1044939574134423600) (lf 103915460059301)) (node (lf 114912724082829) (lf 13690830900) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023324234498218) (lf 16443179028) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 5435957261) (lf 9059893259) (lf 936849886958714892) (lf 5435957261)) (node (lf 101717107957911) (lf 426008) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728659) (lf 8486421110491804434490) (lf 1728659) (lf 1728659)) (node (lf 2056419) (lf 1103496268921569316) (lf 2056419) (lf 2056419))) (node (node (lf 1286173) (lf 94567328546860) (lf 1044953867785797652) (lf 1286173)) (node (lf 864796144030826654) (lf 8043618171436002656284) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 120410684874907) (lf 9150539935839179931724) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018049) (lf 134703329247300) (lf 17249018049) (lf 17249018049))) (node (node (lf 94569074278532) (lf 954865381221548043) (lf 90164651491364) (lf 94569074278532)) (node (lf 57729796874311) (lf 8265042159511796252716) (lf 57729796874311) (lf 57729796874311)) (node (lf 107598678058756990325784612) (lf 1103475376321282056) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3244331) (lf 693629111150739464) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13422895238) (lf 3277151) (lf 972852292208869384) (lf 13422895238)) (node (lf 3154468903) (lf 136347495727115) (lf 1071975465952673840) (lf 3154468903)) (node (lf 8707854109071898132620) (lf 128649974808628) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726061) (lf 1103473178237517846) (lf 15906726061) (lf 15906726061))) (node (node (lf 46731190542357) (lf 109960223064088) (lf 90163174998036) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 954873077803057176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564352151) (lf 8634112156672061128762) (lf 14564352151) (lf 14564352151)) (node (lf 16712130791) (lf 1130507971215212582) (lf 16712130791) (lf 16712130791))) (node (node (lf 2080595991) (lf 94564711235595) (lf 909809593067372566) (lf 2080595991)) (node (lf 4765294659) (lf 116558702215196) (lf 4765294659) (lf 4765294659)) (node (lf 1826911) (lf 119860995244116) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 1130511271360757822) (lf 3178761) (lf 3178761))) (node (node (lf 8486322024707295297670) (lf 12885426187) (lf 8560226089090658467876) (lf 8486322024707295297670)) (node (lf 128107668906181) (lf 8486484153190006341676) (lf 128107668906181) (lf 128107668906181)) (node (lf 131407143526567) (lf 1103500665089097736) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473719) (lf 6272568599774962565128) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 548869) (lf 3473723) (lf 675614715594063880) (lf 548869)) (node (lf 7046832167) (lf 1008916276754251848) (lf 91264163119142) (lf 7046832167)) (node (lf 128107132035209) (lf 8634085127377715462188) (lf 128107132035209) (lf 128107132035209)) (node (lf 1108013067185963174) (lf 1130531058946473992) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 352267) (lf 3473761) (lf 8191264170624869285896) (lf 352267)) (node (lf 7449600047) (lf 1117019160485757030) (lf 936856486981271620) (lf 7449600047)) (node (lf 5436465223) (lf 15704342580) (lf 5436465223) (lf 5436465223)) (node (lf 7449960495) (lf 134702523662358) (lf 7449960495) (lf 7449960495))) (node (node (lf 83417800140907063963435012) (lf 116557561364504) (lf 936838887815544852) (lf 83417800140907063963435012)) (node (lf 136352328261814) (lf 1008918473160097816) (lf 136352328261814) (lf 136352328261814)) (node (lf 122060287918230) (lf 109964048269376) (lf 122060287918230) (lf 122060287918230)) (node (lf 2023607) (lf 1103492970520854566) (lf 2023607) (lf 2023607))) (node (node (lf 6375858207) (lf 1116987274916986924) (lf 7969903249436533407766) (lf 6375858207)) (node (lf 6644359235) (lf 1035913683048103964) (lf 6644359235) (lf 6644359235)) (node (lf 1576312102422429726) (lf 14227898452) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3178765) (lf 1130525565012131902) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597575) (lf 3178821) (lf 7674584199774221926408) (lf 1597575)) (node (lf 90068884532267569981440010) (lf 13690830859) (lf 7674755353052736733222) (lf 90068884532267569981440010)) (node (lf 120410282221763) (lf 1008906378532012084) (lf 120410282221763) (lf 120410282221763)) (node (lf 7047258185) (lf 134699570036748) (lf 7047258185) (lf 7047258185))) (node (node (lf 112710479093893) (lf 3539307) (lf 936825693675880460) (lf 112710479093893)) (node (lf 1466419) (lf 981870486713761816) (lf 936856480001867844) (lf 1466419)) (node (lf 5436465229) (lf 112162400469046) (lf 5436465229) (lf 5436465229)) (node (lf 7315726385) (lf 137999044444186) (lf 7315726385) (lf 7315726385))) (node (node (lf 48929945346069) (lf 774704907143184412) (lf 12348424212) (lf 48929945346069)) (node (lf 9224218816401005428890) (lf 126450683117592) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12691792317210304249880) (lf 136352327729216) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 9187586568371679461560) (lf 138000118366250) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 15033680028) (lf 9328951348) (lf 972862187813339162) (lf 15033680028)) (node (lf 97926681079912863791333380) (lf 1116987273641361452) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321437) (lf 1117015860944076896) (lf 15101321437) (lf 15101321437)) (node (lf 3211543) (lf 134705744511046) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483200005) (lf 3342667) (lf 855758700152225800) (lf 2483200005)) (node (lf 26941055131685) (lf 14228217940) (lf 1044936280029069354) (lf 26941055131685)) (node (lf 42336231399437) (lf 12885426228) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133265261609034) (lf 137998775795732) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1433739) (lf 3539321) (lf 828753600296828940) (lf 1433739)) (node (lf 1387172460461588500) (lf 1053936877918584856) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123159329751240) (lf 126456051843126) (lf 123159329751240) (lf 123159329751240)) (node (lf 679987) (lf 1130496975964553252) (lf 679987) (lf 679987))) (node (node (lf 102814874558611) (lf 1008892084880637963) (lf 936856480001851412) (lf 102814874558611)) (node (lf 11732412989545260630046) (lf 954848888547082268) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12765696389844703002698) (lf 123158724870216) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2105581) (lf 16844898352) (lf 2105581) (lf 2105581))) (node (node (lf 12013887651) (lf 1008906381418037302) (lf 7969741127546529169444) (lf 12013887651)) (node (lf 12027628456416746422278) (lf 9150422824656682041388) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7181492323) (lf 134699301371912) (lf 7181492323) (lf 7181492323)) (node (lf 3490077) (lf 1130534362850115672) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1237127) (lf 3539285) (lf 855758700689211400) (lf 1237127)) (node (lf 846771849111306380) (lf 1053965467167572064) (lf 118753161953328) (lf 846771849111306380)) (node (lf 130305886871693) (lf 1053958868151468084) (lf 130305886871693) (lf 130305886871693)) (node (lf 893035) (lf 138002668584980) (lf 893035) (lf 893035))) (node (node (lf 1543675923) (lf 123154362793995) (lf 747680004065902612) (lf 1543675923)) (node (lf 105015642841255) (lf 1116992771199516696) (lf 105015642841255) (lf 105015642841255)) (node (lf 12544308436063486623812) (lf 8634031091878768312378) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1728691) (lf 1103512761596231716) (lf 1728691) (lf 1728691))) (node (node (lf 1279038238836817932) (lf 864785690750451723) (lf 6272631657866327261206) (lf 1279038238836817932)) (node (lf 175926223028272) (lf 7822320292945868685340) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305051) (lf 9150593979034708475980) (lf 15101305051) (lf 15101305051)) (node (lf 3219847) (lf 134704134553680) (lf 3219847) (lf 3219847))) (node (node (lf 3691307043) (lf 102261292744711) (lf 1044925280483147812) (lf 3691307043)) (node (lf 48933703852101) (lf 918828888695078956) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029942616103) (lf 138001058430984) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457325) (lf 855758700151996424) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286739) (lf 3211583) (lf 8559964864919107715080) (lf 286739)) (node (lf 7046733833) (lf 1035937874786959432) (lf 1044926379994775590) (lf 7046733833)) (node (lf 1044949476249731208) (lf 1053936877919043628) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7047274597) (lf 134699569807372) (lf 7047274597) (lf 7047274597))) (node (node (lf 1400971) (lf 3391845) (lf 8781623031379431981064) (lf 1400971)) (node (lf 12819226791) (lf 1117021358502264843) (lf 118759604551750) (lf 12819226791)) (node (lf 6375989323) (lf 7527109351664846848054) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994831) (lf 137998776188950) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 30238247673875) (lf 123154362794008) (lf 91262686642196) (lf 30238247673875)) (node (lf 1531963) (lf 13690830872) (lf 1531963) (lf 1531963)) (node (lf 135254830104726) (lf 112163071557696) (lf 135254830104726) (lf 135254830104726)) (node (lf 1693419988264583256) (lf 1103500667102363686) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1826975) (lf 102263909990452) (lf 6272631660065350516762) (lf 1826975)) (node (lf 14161633475) (lf 128653330300956) (lf 14161633475) (lf 14161633475)) (node (lf 15101321423) (lf 136353669906516) (lf 15101321423) (lf 15101321423)) (node (lf 3162383) (lf 138001863196740) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 3162439) (lf 747672308155727880) (lf 1335443)) (node (lf 129204227498147) (lf 1008922873824018516) (lf 7969930279830390702118) (lf 129204227498147)) (node (lf 129206509461699) (lf 954865381221548084) (lf 129206509461699) (lf 129206509461699)) (node (lf 8121032777) (lf 1130507969470382092) (lf 8121032777) (lf 8121032777))) (node (node (lf 918820095354028164) (lf 3457393) (lf 1071933684510261260) (lf 918820095354028164)) (node (lf 3959873587) (lf 1116978477548142616) (lf 8560226106682844512324) (lf 3959873587)) (node (lf 5436448841) (lf 8634031089679745056822) (lf 5436448841) (lf 5436448841)) (node (lf 1657385143260479536) (lf 1130511268944838682) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1261056275853246472) (lf 819740903148535836) (lf 127550328537108) (lf 1261056275853246472)) (node (lf 12685107357) (lf 1053968763756265496) (lf 12685107357) (lf 12685107357)) (node (lf 14564368585) (lf 9150503904843137646664) (lf 14564368585) (lf 14564368585)) (node (lf 1007707) (lf 1130522265135022122) (lf 1007707) (lf 1007707))) (node (node (lf 1335331) (lf 1105972) (lf 972878684917268506) (lf 1335331)) (node (lf 117111478853827) (lf 7527091331768779194412) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101321425) (lf 1053968763756265572) (lf 15101321425) (lf 15101321425)) (node (lf 3326231) (lf 1130522267282505802) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074084997) (lf 3457357) (lf 972852292208689160) (lf 11074084997)) (node (lf 59926403964941) (lf 119856096378970) (lf 12348604464) (lf 59926403964941)) (node (lf 12248998395249496195084) (lf 1053952271081603124) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 131407546245291) (lf 134701314785300) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1695879) (lf 3391869) (lf 8560054939110678544396) (lf 1695879)) (node (lf 34638307581975) (lf 112155286732824) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107586579) (lf 8043645209526441345082) (lf 6107586579) (lf 6107586579)) (node (lf 2007267) (lf 134702523777060) (lf 2007267) (lf 2007267))) (node (node (lf 120409073901723) (lf 1053928083772227612) (lf 118753161953300) (lf 120409073901723)) (node (lf 106115691372719) (lf 1053928081825628188) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610379350219) (lf 126457259802696) (lf 122610379350219) (lf 122610379350219)) (node (lf 2007261) (lf 138002668585008) (lf 2007261) (lf 2007261))) (node (node (lf 29140078338083) (lf 1053942377691824182) (lf 7453250307880231714852) (lf 29140078338083)) (node (lf 12027736546106338197510) (lf 8265006130714777223212) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772442819) (lf 1130485978969063432) (lf 15772442819) (lf 15772442819)) (node (lf 3309863) (lf 6051162634893771505672) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1677860873) (lf 3391835) (lf 8560145008904202862600) (lf 1677860873)) (node (lf 8707709974640019669132) (lf 1117015860944044043) (lf 999910174259494960) (lf 8707709974640019669132)) (node (lf 121510062301325) (lf 1117012562409111604) (lf 121510062301325) (lf 121510062301325)) (node (lf 893029) (lf 134705744510996) (lf 893029) (lf 893029))) (node (node (lf 12013723795) (lf 85771235328024) (lf 855766396733407252) (lf 12013723795)) (node (lf 135802505322663) (lf 12482723864) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510599237829) (lf 8634058113476532584506) (lf 121510599237829) (lf 121510599237829)) (node (lf 958549) (lf 134701314867238) (lf 958549) (lf 958549))) (node (node (lf 14832345243) (lf 954857684640038923) (lf 828753600967917590) (lf 14832345243)) (node (lf 12953575609) (lf 8486421093999130017820) (lf 12953575609) (lf 12953575609)) (node (lf 15101305045) (lf 1117004865827799116) (lf 15101305045) (lf 15101305045)) (node (lf 3285391) (lf 118759604838488) (lf 3285391) (lf 3285391))) (node (node (lf 127005338427555) (lf 1053944574500093963) (lf 1044936279626416164) (lf 127005338427555)) (node (lf 57729259970569) (lf 112161729380396) (lf 57729259970569) (lf 57729259970569)) (node (lf 108203214782563847118798886) (lf 1130511267736879112) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391797) (lf 936823494652624904) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 693629114103578632) (lf 1106053)) (node (lf 1333122667527847944) (lf 954875276826345483) (lf 909828290939273254) (lf 1333122667527847944)) (node (lf 58829979623499) (lf 9150620983040286703660) (lf 58829979623499) (lf 58829979623499)) (node (lf 7047274569) (lf 1130488178260787212) (lf 7047274569) (lf 7047274569))) (node (node (lf 24740957888517) (lf 3539301) (lf 747674506507747340) (lf 24740957888517)) (node (lf 3288719405) (lf 16643981323) (lf 1044946176573243466) (lf 3288719405)) (node (lf 7449862223) (lf 105565330604086) (lf 7449862223) (lf 7449862223)) (node (lf 1076488969238724782) (lf 1130525562327777302) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10256632912558071889926) (lf 6711083019) (lf 909818389160312852) (lf 10256632912558071889926)) (node (lf 11585104751532957909018) (lf 14227767320) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332287332377) (lf 9150566950839874437184) (lf 53332287332377) (lf 53332287332377)) (node (lf 136905775325369) (lf 1103509463195516966) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12819095703) (lf 116557292929076) (lf 828753601236353050) (lf 12819095703)) (node (lf 55530505150531) (lf 864785690750517292) (lf 55530505150531) (lf 55530505150531)) (node (lf 1008928926708908190) (lf 14630551642) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293455) (lf 1130522266879852612) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1089541) (lf 3293511) (lf 7674593206973476683784) (lf 1089541)) (node (lf 129205167055019) (lf 116557561495636) (lf 882798990016774186) (lf 129205167055019)) (node (lf 8043708269824413548682) (lf 1116994970222805044) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15638249672) (lf 909804098797781004) (lf 15638249672) (lf 15638249672))) (node (node (lf 253969) (lf 3506547) (lf 6051225687487578062860) (lf 253969)) (node (lf 12282388643) (lf 864785690750451736) (lf 12282388643) (lf 12282388643)) (node (lf 101553310987325458780586000) (lf 1008906378800791606) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974947) (lf 1130517866014703642) (lf 974947) (lf 974947))) (node (node (lf 50031738707987) (lf 900805692213133323) (lf 111063023042580) (lf 50031738707987)) (node (lf 864795044787617948) (lf 774704901304713244) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16711885001) (lf 8634031099575349706824) (lf 16711885001) (lf 16711885001)) (node (lf 2056379) (lf 16443179056) (lf 2056379) (lf 2056379))) (node (node (lf 2886000675) (lf 918834388870463542) (lf 8781587012478017601562) (lf 2886000675)) (node (lf 117111478853765) (lf 819749696892747820) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101272273) (lf 15704342628) (lf 15101272273) (lf 15101272273)) (node (lf 3195163) (lf 1130525566220091472) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221798021) (lf 3211601) (lf 882806691161735176) (lf 13221798021)) (node (lf 11068532859376786292748) (lf 14630469639) (lf 127555697705008) (lf 11068532859376786292748)) (node (lf 114912724082885) (lf 112156897542196) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411765419) (lf 16442064916) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 927837191354269830) (lf 3506557) (lf 1044912086343614476) (lf 927837191354269830)) (node (lf 11437512784544503578646) (lf 6711312408) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295916691) (lf 109963645616186) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 134701180829732) (lf 2023651) (lf 2023651))) (node (node (lf 8043618172539944263818) (lf 1116978477548142603) (lf 972888576092618772) (lf 8043618172539944263818)) (node (lf 864796144299327662) (lf 8486322014807327686684) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 122610245066955) (lf 8265096220299510841420) (lf 122610245066955) (lf 122610245066955)) (node (lf 1810621) (lf 134705744511024) (lf 1810621) (lf 1810621))) (node (node (lf 55528894341157) (lf 900822189115768890) (lf 101166076002340) (lf 55528894341157)) (node (lf 57729259987013) (lf 105564659515436) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731139018789) (lf 1130493675550572552) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522857) (lf 630578719320277000) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9195012228) (lf 3539291) (lf 8191237149027105013768) (lf 9195012228)) (node (lf 3288719399) (lf 126453166162020) (lf 1044949469739221040) (lf 3288719399)) (node (lf 8707854109071898132676) (lf 1117015860944044084) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693613) (lf 1130488178931875862) (lf 7315693613) (lf 7315693613))) (node (node (lf 945853788618670227) (lf 100064886702104) (lf 84665616777236) (lf 945853788618670227)) (node (lf 9076653869361651925158) (lf 1053947873035026456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364932) (lf 1053944574500438074) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121147495) (lf 101166210834470) (lf 8121147495) (lf 8121147495))) (node (node (lf 14832345229) (lf 1008900880973791243) (lf 765694403246637078) (lf 14832345229)) (node (lf 17248559289) (lf 8486457122796149047324) (lf 17248559289) (lf 17248559289)) (node (lf 14832803997) (lf 9150639015030982262860) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 138004280049768) (lf 3514795) (lf 3514795))) (node (node (lf 1035923583015338118) (lf 12482723851) (lf 8560172045895129923620) (lf 1035923583015338118)) (node (lf 119311039013061) (lf 8634031084182186917932) (lf 119311039013061) (lf 119311039013061)) (node (lf 135805726957799) (lf 1130514566271811592) (lf 135805726957799) (lf 135805726957799)) (node (lf 3522869) (lf 1071931485487005704) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 738665108900970504) (lf 1597573)) (node (lf 58827831877675) (lf 1008918476045942860) (lf 1044936279760633894) (lf 58827831877675)) (node (lf 99740291179273090748661770) (lf 837769590141796404) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047258185) (lf 1103473177566429196) (lf 7047258185) (lf 7047258185))) (node (node (lf 81000834017446539126980612) (lf 3391851) (lf 855760899175251980) (lf 81000834017446539126980612)) (node (lf 4362477613) (lf 837755296490422296) (lf 1071971072872398928) (lf 4362477613)) (node (lf 14966972619) (lf 7822338321638029361206) (lf 14966972619) (lf 14966972619)) (node (lf 7449976881) (lf 1130494776270176282) (lf 7449976881) (lf 7449976881))) (node (node (lf 12282159251) (lf 196615) (lf 1071947978161569812) (lf 12282159251)) (node (lf 102816351084699) (lf 14630469656) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769417) (lf 12885721152) (lf 66526963769417) (lf 66526963769417)) (node (lf 136904835801273) (lf 101166479269930) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15100797085) (lf 119856096297012) (lf 7674611231267590848538) (lf 15100797085)) (node (lf 55531042054213) (lf 1008900880973856812) (lf 55531042054213) (lf 55531042054213)) (node (lf 193520556818520) (lf 128657491050586) (lf 193520556818520) (lf 193520556818520)) (node (lf 3227925) (lf 138002265882694) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 765686708141637640) (lf 4630585349)) (node (lf 8633913991695816810634) (lf 1117009263874179083) (lf 1044928579018031146) (lf 8633913991695816810634)) (node (lf 8634058124478159274122) (lf 981890277923356724) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925227) (lf 1130525561656688652) (lf 1925227) (lf 1925227))) (node (node (lf 647199) (lf 3424633) (lf 7453178237092054122508) (lf 647199)) (node (lf 837769598262853778) (lf 981879282806915096) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085556937) (lf 1035927976699265078) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007699) (lf 1130534358689366042) (lf 1007699) (lf 1007699))) (node (node (lf 85232590957988797898440714) (lf 954848888546885643) (lf 909831583300042772) (lf 85232590957988797898440714)) (node (lf 96111964126363120197550110) (lf 774704904525938716) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1117015867454554312) (lf 9150566955237920948296) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2056429) (lf 138001460478000) (lf 2056429) (lf 2056429))) (node (node (lf 15235063971) (lf 981884780365135883) (lf 7010510435711887654948) (lf 15235063971)) (node (lf 918844288368394372) (lf 7527109346167288709164) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859683) (lf 138002266234954) (lf 1859683) (lf 1859683)) (node (lf 3375389) (lf 1103512764549021776) (lf 3375389) (lf 3375389)))) (node (node (node (lf 188423) (lf 3391829) (lf 972878683709308936) (lf 188423)) (node (lf 95119232770189) (lf 123154362826848) (lf 107756837699632) (lf 95119232770189)) (node (lf 121509793849541) (lf 981901273039798324) (lf 121509793849541) (lf 121509793849541)) (node (lf 9224444023324234301610) (lf 16845832212) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3288473609) (lf 100064886702087) (lf 7453340366678639755276) (lf 3288473609)) (node (lf 105015777091751) (lf 954863182198259736) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569923) (lf 9150503897146556252218) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 1130517866685792292) (lf 2056403) (lf 2056403))) (node (node (lf 15944730714125) (lf 819749699509993516) (lf 1071975465952673812) (lf 15944730714125)) (node (lf 860289795624386718) (lf 9150422815860589019164) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9224371956933029675210) (lf 116561923440716) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17248821441) (lf 16443179078) (lf 17248821441) (lf 17248821441))) (node (node (lf 11074289796) (lf 954865384912748602) (lf 909817289648767012) (lf 11074289796)) (node (lf 44535120453641) (lf 8633977040986658373676) (lf 44535120453641) (lf 44535120453641)) (node (lf 107598678076771388835266596) (lf 1130496974085505032) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260715) (lf 738665108095533064) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13422895236) (lf 3318163) (lf 999873890375745544) (lf 13422895236)) (node (lf 4228243499) (lf 136348770959460) (lf 104465953243198) (lf 4228243499)) (node (lf 8707854107422429315212) (lf 136347495727156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906480301) (lf 1130494776001740822) (lf 15906480301) (lf 15906480301))) (node (node (lf 29138736029701) (lf 112155286503435) (lf 101166075904020) (lf 29138736029701)) (node (lf 9076653868811560468630) (lf 1008916274136809496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577716441) (lf 126456320278586) (lf 16577716441) (lf 16577716441)) (node (lf 2040055) (lf 1103489671985922086) (lf 2040055) (lf 2040055))) (node (node (lf 4228112411) (lf 1053936877918584843) (lf 972859988790083606) (lf 4228112411)) (node (lf 5033730115) (lf 9150566931048665137180) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034767) (lf 1008922871475208276) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211529) (lf 138001460543550) (lf 3211529) (lf 3211529))) (node (node (lf 3288653861) (lf 954873081225707592) (lf 8781623046772594769956) (lf 3288653861)) (node (lf 119310502109321) (lf 8634058105779951190060) (lf 119310502109321) (lf 119310502109321)) (node (lf 135805726941351) (lf 1130522262853320712) (lf 135805726941351) (lf 135805726941351)) (node (lf 3522871) (lf 675614714117668872) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 548871) (lf 3506491) (lf 7453160220494521352200) (lf 548871)) (node (lf 7046750217) (lf 109960223293512) (lf 909818389160394790) (lf 7046750217)) (node (lf 128107668906121) (lf 9150593961442522431532) (lf 128107668906121) (lf 128107668906121)) (node (lf 1108016365787996326) (lf 1103512759717183496) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 614411) (lf 3490145) (lf 7969930263337716285448) (lf 614411)) (node (lf 11745452199) (lf 1117019160754192486) (lf 972885284000301124) (lf 11745452199)) (node (lf 6376005711) (lf 16643981364) (lf 6376005711) (lf 6376005711)) (node (lf 7449927759) (lf 101165137092630) (lf 7449927759) (lf 7449927759))) (node (node (lf 83418980732527781374738436) (lf 119855827861528) (lf 972867685371379732) (lf 83418980732527781374738436)) (node (lf 16644513974) (lf 112156897542168) (lf 16644513974) (lf 16644513974)) (node (lf 1108007568621060246) (lf 8265060184905422045248) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2039929) (lf 1130514568285077542) (lf 2039929) (lf 2039929))) (node (node (lf 1302683) (lf 11543085067) (lf 7969930271034297679894) (lf 1302683)) (node (lf 13624713411) (lf 1116978477548732444) (lf 13624713411) (lf 13624713411)) (node (lf 15101321435) (lf 9150621005030519259220) (lf 15101321435) (lf 15101321435)) (node (lf 3195149) (lf 1130531062570352702) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3195205) (lf 7969732104954111623176) (lf 1204363)) (node (lf 102816082665643) (lf 981901276059746388) (lf 7969903258232626429990) (lf 102816082665643)) (node (lf 129206375243971) (lf 100062269456436) (lf 129206375243971) (lf 129206375243971)) (node (lf 8121032777) (lf 137998104920076) (lf 8121032777) (lf 8121032777))) (node (node (lf 112711552835717) (lf 3285391) (lf 972854491231715340) (lf 112711552835717)) (node (lf 3691421747) (lf 1008892084880637976) (lf 972885277557702724) (lf 3691421747)) (node (lf 5436465225) (lf 8265096208204882935862) (lf 5436465225) (lf 5436465225)) (node (lf 7315529777) (lf 101165405528090) (lf 7315529777) (lf 7315529777))) (node (node (lf 48929945346057) (lf 85770967089180) (lf 111055640854548) (lf 48929945346057)) (node (lf 9224227823600260169882) (lf 128649974808600) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12691900403601361141784) (lf 7822338331533634011208) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 9445854496202495295672) (lf 1130514568553513002) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 123158188507292) (lf 126452897726516) (lf 882806692369694746) (lf 123158188507292)) (node (lf 97926681115941660810297348) (lf 11543150636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025179345) (lf 15033204832) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227927) (lf 134706147213382) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630683653) (lf 3375437) (lf 882780298319101960) (lf 4630683653)) (node (lf 26941055131661) (lf 1008926169741606923) (lf 7453340383171314171946) (lf 26941055131661)) (node (lf 44535388872717) (lf 918844280247222324) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133265261609002) (lf 137999044263956) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1695883) (lf 3187075) (lf 7453232280287582666764) (lf 1695883)) (node (lf 1499191) (lf 1116987273641295896) (lf 1499191) (lf 1499191)) (node (lf 123159329734856) (lf 128655075131446) (lf 123159329734856) (lf 123159329734856)) (node (lf 111830139851395718072385586) (lf 134701180649508) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120407060603027) (lf 1008892087766876188) (lf 972885277557686292) (lf 120407060603027)) (node (lf 106115691405495) (lf 981870486713958428) (lf 106115691405495) (lf 106115691405495)) (node (lf 12765696389844703002650) (lf 1117002666804543560) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2105565) (lf 134703730999344) (lf 2105565) (lf 2105565))) (node (node (lf 15235113123) (lf 100064618643510) (lf 8560036937906308562980) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 102266124582956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772475619) (lf 74775045242888) (lf 15772475619) (lf 15772475619)) (node (lf 3522845) (lf 1130534363252768862) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1368199) (lf 3277145) (lf 7453340364479616499720) (lf 1368199)) (node (lf 1062952877763674276) (lf 1053965465221333003) (lf 127550328717360) (lf 1062952877763674276)) (node (lf 121510062301381) (lf 1117009263874179124) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315742821) (lf 134704670638100) (lf 7315742821) (lf 7315742821))) (node (node (lf 1812111379) (lf 1105931) (lf 765694402843820052) (lf 1812111379)) (node (lf 105015642841239) (lf 12214255640) (lf 105015642841239) (lf 105015642841239)) (node (lf 12544308436063486623764) (lf 9150539925943575281722) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9224480056518695862450) (lf 1130534359360454692) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 156132597465100) (lf 900814492802809900) (lf 738672805482364950) (lf 156132597465100)) (node (lf 21475369008) (lf 9150485866255372320796) (lf 21475369008) (lf 21475369008)) (node (lf 14832853205) (lf 123158993305676) (lf 14832853205) (lf 14832853205)) (node (lf 3227907) (lf 114361558327376) (lf 3227907) (lf 3227907))) (node (node (lf 3691372583) (lf 102261292744715) (lf 909828290805055524) (lf 3691372583)) (node (lf 57729796874309) (lf 8486421102795223040044) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273252903) (lf 1103486371437723656) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506477) (lf 882780298318872584) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 548883) (lf 3244351) (lf 8781325793804024987656) (lf 548883)) (node (lf 7046832137) (lf 1053952271081603083) (lf 855785095410728998) (lf 7046832137)) (node (lf 1044953874296242312) (lf 1116987273641754668) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 66527500755045) (lf 76974068498444) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1663115) (lf 3424613) (lf 675616911396077580) (lf 1663115)) (node (lf 16040452263) (lf 15704580202) (lf 127555697705030) (lf 16040452263)) (node (lf 7449731147) (lf 837769592960401462) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994799) (lf 1130514567211335702) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 30238650343447) (lf 123151744958475) (lf 101166210138132) (lf 30238650343447)) (node (lf 34638576115739) (lf 116554944118808) (lf 34638576115739) (lf 34638576115739)) (node (lf 1777753) (lf 8634031095177303195712) (lf 1777753) (lf 1777753)) (node (lf 1693419988130267224) (lf 1130522264866586662) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10671579287) (lf 109960223064116) (lf 738675004505620506) (lf 10671579287)) (node (lf 15235375299) (lf 136349911810076) (lf 15235375299) (lf 15235375299)) (node (lf 15101321375) (lf 8634085152666482901082) (lf 15101321375) (lf 15101321375)) (node (lf 3211535) (lf 1103496271069052996) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597587) (lf 3211591) (lf 828753600028393480) (lf 1597587)) (node (lf 129205167038635) (lf 1008922871206674443) (lf 8560226090190170095654) (lf 129205167038635)) (node (lf 129207314800843) (lf 981886979388424244) (lf 129207314800843) (lf 129207314800843)) (node (lf 136904835915977) (lf 882782501033508876) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 918828891447050372) (lf 3482023) (lf 6051207673089068548108) (lf 918828891447050372)) (node (lf 3959840803) (lf 10469212184) (lf 972891874627551302) (lf 3959840803)) (node (lf 6510223437) (lf 9150539923744552026166) (lf 6510223437) (lf 6510223437)) (node (lf 1657385143260282928) (lf 137999044624410) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1269787) (lf 819740903416971292) (lf 104465953177620) (lf 1269787)) (node (lf 12953559213) (lf 1117019159478976536) (lf 12953559213) (lf 12953559213)) (node (lf 16711885013) (lf 112163608428616) (lf 16711885013) (lf 16711885013)) (node (lf 1007675) (lf 1130525563669954602) (lf 1007675) (lf 1007675))) (node (node (lf 2617548835) (lf 425995) (lf 7453340374375221149722) (lf 2617548835)) (node (lf 117111747289283) (lf 7822239236948668891180) (lf 117111747289283) (lf 117111747289283)) (node (lf 17248821471) (lf 1117019159478976612) (lf 17248821471) (lf 17248821471)) (node (lf 3408153) (lf 1130525565817438282) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221568645) (lf 3490125) (lf 999873890375565320) (lf 13221568645)) (node (lf 26941055082509) (lf 1053962166686400523) (lf 111063023042608) (lf 26941055082509)) (node (lf 12249124497688531386380) (lf 1117002666804314164) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 130307900334251) (lf 137999849668628) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 1433759) (lf 3416479) (lf 101164465389580) (lf 1433759)) (node (lf 65425170161703) (lf 116553870114840) (lf 65425170161703) (lf 65425170161703)) (node (lf 1745107) (lf 8633941019886220738618) (lf 1745107) (lf 1745107)) (node (lf 2007251) (lf 138001058660388) (lf 2007251) (lf 2007251))) (node (node (lf 120409073868947) (lf 1053928081825431563) (lf 122052099489812) (lf 120409073868947)) (node (lf 105015911309487) (lf 1116978477548339228) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610379350171) (lf 9150639012831959007304) (lf 122610379350171) (lf 122610379350171)) (node (lf 2007229) (lf 134704670638128) (lf 2007229) (lf 2007229))) (node (node (lf 3557138469) (lf 1116992772475125814) (lf 7674611236765148987428) (lf 3557138469)) (node (lf 1646665) (lf 864785693166534700) (lf 1646665) (lf 1646665)) (node (lf 15772442787) (lf 1103466580228128776) (lf 15772442787) (lf 15772442787)) (node (lf 3326247) (lf 6272523563778688778248) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4899086345) (lf 3440987) (lf 882780298453483528) (lf 4899086345)) (node (lf 1062952877763625100) (lf 15033491552) (lf 1044946171204288560) (lf 1062952877763625100)) (node (lf 130306155323533) (lf 14630469684) (lf 130306155323533) (lf 130306155323533)) (node (lf 893005) (lf 127551604064276) (lf 893005) (lf 893005))) (node (node (lf 14161207443) (lf 94567328481304) (lf 909809593067159572) (lf 14161207443)) (node (lf 135802505322647) (lf 918839882200645656) (lf 135802505322647) (lf 135802505322647)) (node (lf 9003002018649834406084) (lf 9150566947541339553850) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 958517) (lf 137999849750566) (lf 958517) (lf 958517))) (node (node (lf 103914386186381) (lf 954857688331354156) (lf 7453232285785140805654) (lf 103914386186381)) (node (lf 141300197744825) (lf 9150503880653881835548) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101305037) (lf 13691027532) (lf 15101305037) (lf 15101305037)) (node (lf 3318163) (lf 138003608961118) (lf 3318163) (lf 3318163))) (node (node (lf 127005875298467) (lf 1116994970222805003) (lf 7453340379872779288612) (lf 127005875298467)) (node (lf 48933703852041) (lf 8265096202707324796972) (lf 48933703852041) (lf 48933703852041)) (node (lf 108203214755541699262988326) (lf 134699301781512) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3424565) (lf 972852292208459784) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 7453178234893030866952) (lf 1138821)) (node (lf 1333122667527831560) (lf 954875280517398604) (lf 936849888703545382) (lf 1333122667527831560)) (node (lf 58829979639883) (lf 9150638997438796218412) (lf 58829979639883) (lf 58829979639883)) (node (lf 860263) (lf 1103472078054785036) (lf 860263) (lf 860263))) (node (node (lf 42334217805837) (lf 3359079) (lf 765688905285664780) (lf 42334217805837)) (node (lf 4362477613) (lf 16644137080) (lf 972891881070067792) (lf 4362477613)) (node (lf 14027448523) (lf 8043681236124437119030) (lf 14027448523) (lf 14027448523)) (node (lf 131407344681134) (lf 1103509462121775126) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 10256632915856673923078) (lf 128649974185995) (lf 936839987327189012) (lf 10256632915856673923078)) (node (lf 11585104749883086422042) (lf 119853479051288) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 66526426865737) (lf 119859653066816) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303956185305) (lf 1130534359494672422) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14966579351) (lf 116553870114827) (lf 7453232287984164061210) (lf 14966579351)) (node (lf 55531042021443) (lf 918828887084269612) (lf 55531042021443) (lf 55531042021443)) (node (lf 1843297) (lf 8634112174264247173210) (lf 1843297) (lf 1843297)) (node (lf 3326223) (lf 1103509465208782916) (lf 3326223) (lf 3326223)))) (node (node (node (lf 872488965) (lf 3342663) (lf 7969741112153366380552) (lf 872488965)) (node (lf 129205167022243) (lf 1035944471588290644) (lf 909820588183650346) (lf 129205167022243)) (node (lf 8634004080183119200394) (lf 12482723892) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136355080093896) (lf 1130514566540247052) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 647185) (lf 3252619) (lf 6272586616372495335436) (lf 647185)) (node (lf 12282388627) (lf 900814488306286616) (lf 12282388627) (lf 12282388627)) (node (lf 114912858317001) (lf 8634085132875273601078) (lf 114912858317001) (lf 114912858317001)) (node (lf 974931) (lf 1130522264061280282) (lf 974931) (lf 974931))) (node (node (lf 85231410240267290920763402) (lf 900805696709787676) (lf 114361557975060) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 6862963500321660567580) (lf 1564735) (lf 1564735)) (node (lf 123709622493385) (lf 9150539933640156676168) (lf 123709622493385) (lf 123709622493385)) (node (lf 1007725) (lf 12349038640) (lf 1007725) (lf 1007725))) (node (node (lf 11208532131) (lf 954863185621057590) (lf 6272640672762163413028) (lf 11208532131)) (node (lf 117111747289221) (lf 8633895976193365557292) (lf 117111747289221) (lf 117111747289221)) (node (lf 17248821465) (lf 16643981412) (lf 17248821465) (lf 17248821465)) (node (lf 3244315) (lf 1044949470611832912) (lf 3244315) (lf 3244315)))) (node (node (node (lf 882795696314450053) (lf 3244369) (lf 101164197134344) (lf 882795696314450053)) (node (lf 11068532857727317475340) (lf 14630838362) (lf 130854232637488) (lf 11068532857727317475340)) (node (lf 121510062301387) (lf 1035940071326974004) (lf 121510062301387) (lf 121510062301387)) (node (lf 129207851638955) (lf 8254783508) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1140957193) (lf 3539325) (lf 882806691430170636) (lf 1140957193)) (node (lf 11437512780695877238806) (lf 128649974415384) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794259) (lf 8043699252721969889338) (lf 1794259) (lf 1794259)) (node (lf 2023635) (lf 137999715713060) (lf 2023635) (lf 2023635))) (node (node (lf 8043618171440365453450) (lf 10469212171) (lf 972891874627551252) (lf 8043618171440365453450)) (node (lf 864796144299327646) (lf 100066027552796) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 122610245066907) (lf 954875277900152908) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445858999802391134396) (lf 134706147213360) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 94569074278532) (lf 900822189384204346) (lf 855774093315014692) (lf 94569074278532)) (node (lf 40136939708425) (lf 7527172396562072010796) (lf 40136939708425) (lf 40136939708425)) (node (lf 107598678076773038304280644) (lf 1103473177297993736) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162411) (lf 7453115184498247565320) (lf 3162411) (lf 3162411)))) (node (node (node (lf 109960357789828) (lf 3162463) (lf 8560172030501967134728) (lf 109960357789828)) (node (lf 4228259887) (lf 128649974808587) (lf 999917870841004080) (lf 4228259887)) (node (lf 8117504253868195217548) (lf 15033172020) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315497005) (lf 1103472078725873686) (lf 7315497005) (lf 7315497005))) (node (node (lf 46730922074131) (lf 102258473893899) (lf 747687700647411732) (lf 46730922074131)) (node (lf 9076653869361651925142) (lf 12885426200) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269854716100) (lf 1116994970223149114) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 8121147447) (lf 138001058676774) (lf 8121147447) (lf 8121147447))) (node (node (lf 990895282651873420) (lf 1008900883859898412) (lf 7969759134248457289750) (lf 990895282651873420)) (node (lf 1153027620231151800) (lf 8634031075386093895708) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 14832738461) (lf 128656551526476) (lf 14832738461) (lf 14832738461)) (node (lf 3547567) (lf 134706147819630) (lf 3547567) (lf 3547567))) (node (node (lf 1035927981061849222) (lf 105559827677195) (lf 7674755351953225105444) (lf 1035927981061849222)) (node (lf 128107132035269) (lf 9150539918246993887276) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407277777063) (lf 1103496267042521096) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359031) (lf 6051207670890045292552) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 828752500516749320) (lf 1138823)) (node (lf 90067113590792198824411146) (lf 112159514984524) (lf 1071957877524906022) (lf 90067113590792198824411146)) (node (lf 99740291233317385788735498) (lf 918834384642424884) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 860261) (lf 1130494775330652172) (lf 860261) (lf 860261))) (node (node (lf 81000834017453136398098442) (lf 3441003) (lf 882782497342128140) (lf 81000834017453136398098442)) (node (lf 4362477585) (lf 864776894657298456) (lf 1044953873154637912) (lf 4362477585)) (node (lf 16040714443) (lf 918834386253217846) (lf 16040714443) (lf 16040714443)) (node (lf 7449944145) (lf 765696606900404250) (lf 7449944145) (lf 7449944145))) (node (node (lf 12282224791) (lf 1105944) (lf 93461709930516) (lf 12282224791)) (node (lf 9224227824150620029098) (lf 123152013983768) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332287234073) (lf 126456722931776) (lf 53332287234073) (lf 53332287234073)) (node (lf 9445854497302812360920) (lf 138001058709546) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 15101075615) (lf 123154631229492) (lf 84667093352474) (lf 15101075615)) (node (lf 55531042086981) (lf 94564711301164) (lf 55531042086981) (lf 55531042086981)) (node (lf 193520556818512) (lf 136354072559706) (lf 193520556818512) (lf 193520556818512)) (node (lf 3277077) (lf 134704133701702) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 7453250292487068925960) (lf 1409392645)) (node (lf 8633913990596238000266) (lf 14227767303) (lf 909828291207708714) (lf 8633913990596238000266)) (node (lf 1679437) (lf 105559827677236) (lf 1679437) (lf 1679437)) (node (lf 61030211084363) (lf 1103512759985618956) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 647215) (lf 3449251) (lf 7453223273088327909388) (lf 647215)) (node (lf 1387172460461703204) (lf 1008900880973791256) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1008921229322191048) (lf 1053942375477182518) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1007667) (lf 1103473179177041956) (lf 1007667) (lf 1007667))) (node (node (lf 85232590957989897410068490) (lf 954848892238331932) (lf 972881979022753812) (lf 85232590957989897410068490)) (node (lf 11732417495893935570990) (lf 9150359765465805717532) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1794139) (lf 119860189937736) (lf 1794139) (lf 1794139)) (node (lf 2056413) (lf 134703328297008) (lf 2056413) (lf 2056413))) (node (node (lf 11476983971) (lf 981884783653765174) (lf 747687702794911780) (lf 11476983971)) (node (lf 954873085387358340) (lf 8043618180232095678508) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6913040483) (lf 1103458883646619656) (lf 6913040483) (lf 6913040483)) (node (lf 3391773) (lf 1130534362313244752) (lf 3391773) (lf 3391773)))) (node (node (node (lf 319495) (lf 3424597) (lf 999900281473581064) (lf 319495)) (node (lf 130303739125901) (lf 123152013983755) (lf 909834881834975280) (lf 130303739125901)) (node (lf 130305886871749) (lf 1008922871206674484) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224435015574619766954) (lf 138001460477972) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 5435957257) (lf 100064618266635) (lf 8560199054298754662412) (lf 5435957257)) (node (lf 105015777091735) (lf 100062269456408) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698569875) (lf 112162668904506) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 1103500666968145956) (lf 2056371) (lf 2056371))) (node (node (lf 1279038238836817932) (lf 837764092583575559) (lf 6272586621870053474326) (lf 1279038238836817932)) (node (lf 1581121) (lf 102265050841116) (lf 1581121) (lf 1581121)) (node (lf 9224371956933029675162) (lf 8486484170782192386124) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303889002688) (lf 16845832262) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 94569074278532) (lf 981886979388424203) (lf 936838887815643172) (lf 94569074278532)) (node (lf 57730333745223) (lf 109962706092076) (lf 57730333745223) (lf 57730333745223)) (node (lf 107598678076773038304034852) (lf 134699301601288) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3309867) (lf 747672307484491784) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1138699) (lf 3342687) (lf 1044909887320539144) (lf 1138699)) (node (lf 7449468971) (lf 1106020) (lf 936853188446388286) (lf 7449468971)) (node (lf 8707854109071898083468) (lf 819252) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307833036972) (lf 1130496975025029142) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 46730922074117) (lf 112159514787864) (lf 855774093314916372) (lf 46730922074117)) (node (lf 136902151184567) (lf 109957874253848) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967054487) (lf 128655343566906) (lf 14967054487) (lf 14967054487)) (node (lf 16712130743) (lf 1130511269750145062) (lf 16712130743) (lf 16712130743))) (node (node (lf 6375596059) (lf 1053936880133685292) (lf 882806692101259286) (lf 6375596059)) (node (lf 6644342851) (lf 1008892085149630492) (lf 6644342851) (lf 6644342851)) (node (lf 1576312652513886286) (lf 123159530176596) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3227913) (lf 1130514569895690302) (lf 3227913) (lf 3227913))) (node (node (lf 2617548809) (lf 954873077803057163) (lf 828755801064947750) (lf 2617548809)) (node (lf 128106595131529) (lf 9150566939844758159404) (lf 128106595131529) (lf 128106595131529)) (node (lf 1108016365787996386) (lf 1103503963624030216) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3359035) (lf 828744803935240200) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155659) (lf 3522875) (lf 7674521149379438624776) (lf 155659)) (node (lf 3288637449) (lf 109957874253835) (lf 972868784883105830) (lf 3288637449)) (node (lf 1044953874766045380) (lf 123156845821996) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1108016365720846502) (lf 1130534357481406472) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1155211) (lf 3514795) (lf 8560226073697495678984) (lf 1155211)) (node (lf 12819226795) (lf 15436144742) (lf 999906881764573252) (lf 12819226795)) (node (lf 7449747535) (lf 7084387493895012302902) (lf 7449747535) (lf 7449747535)) (node (lf 7449927727) (lf 138001058545686) (lf 7449927727) (lf 7449927727))) (node (node (lf 83418980840614172431630340) (lf 119852807421963) (lf 1044925280483049492) (lf 83418980840614172431630340)) (node (lf 136352328261814) (lf 1035940071326973976) (lf 136352328261814) (lf 136352328261814)) (node (lf 135254427451542) (lf 918839883811356736) (lf 135254427451542) (lf 135254427451542)) (node (lf 13872496543863466164312) (lf 1103496269055787046) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1302679) (lf 11543863340) (lf 8560226081394077073430) (lf 1302679)) (node (lf 14161584323) (lf 10469802012) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195727) (lf 126458065109076) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244301) (lf 1130534361105285182) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3227973) (lf 8560027915313891016712) (lf 1335435)) (node (lf 129204361732267) (lf 981901273039798283) (lf 8191264187117543702566) (lf 129204361732267)) (node (lf 129207314784459) (lf 12214255668) (lf 129207314784459) (lf 129207314784459)) (node (lf 991337) (lf 134702523580428) (lf 991337) (lf 991337))) (node (node (lf 112711552966797) (lf 3408241) (lf 999876089398591500) (lf 112711552966797)) (node (lf 3959857203) (lf 85768618082328) (lf 1044942872669372484) (lf 3959857203)) (node (lf 6510223439) (lf 954863183272247350) (lf 6510223439) (lf 6510223439)) (node (lf 7047094321) (lf 138001058578458) (lf 7047094321) (lf 7047094321))) (node (node (lf 48929945329673) (lf 85765396856843) (lf 114354578391060) (lf 48929945329673)) (node (lf 12953559227) (lf 136347495727128) (lf 12953559227) (lf 12953559227)) (node (lf 12691900407449987383320) (lf 8265060189303468556360) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2056315) (lf 1130517867088445482) (lf 2056315) (lf 2056315))) (node (node (lf 15033958558) (lf 136348502523956) (lf 909828290133966874) (lf 15033958558)) (node (lf 97926681115943860034904068) (lf 6863008545114027376684) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15101321433) (lf 128657893703776) (lf 15101321433) (lf 15101321433)) (node (lf 3277079) (lf 138004682096710) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 74771488702472) (lf 4630814725)) (node (lf 24741897609229) (lf 1008926172627337306) (lf 104465953177648) (lf 24741897609229)) (node (lf 59928551661581) (lf 954873077803057204) (lf 59928551661581) (lf 59928551661581)) (node (lf 109412288167125515646877738) (lf 134701180551188) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1302663) (lf 3219847) (lf 828755799320117260) (lf 1302663)) (node (lf 34638307680295) (lf 11543085080) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728595) (lf 136351656640566) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 90168208261156) (lf 2023669) (lf 2023669))) (node (node (lf 120409073885339) (lf 85770967482396) (lf 999906875724562452) (lf 120409073885339)) (node (lf 106115691405487) (lf 85768618278940) (lf 106115691405487) (lf 106115691405487)) (node (lf 12765696389844702937114) (lf 13422592072) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2105533) (lf 138002265882672) (lf 2105533) (lf 2105533))) (node (node (lf 8338730055520019054755) (lf 100064887078966) (lf 7010528450110397169700) (lf 8338730055520019054755)) (node (lf 12027736542807803314182) (lf 7822284272944942678060) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15504007363) (lf 137997836255240) (lf 15504007363) (lf 15504007363)) (node (lf 3227943) (lf 1103512766159634536) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3342681) (lf 7674701293364533772296) (lf 1122313)) (node (lf 1062944631225090188) (lf 1053965467436007520) (lf 936859778536783920) (lf 1062944631225090188)) (node (lf 130306155323589) (lf 14227767348) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742797) (lf 118755510910996) (lf 7315742797) (lf 7315742797))) (node (node (lf 1812127763) (lf 85770966892568) (lf 82466593488916) (lf 1812127763)) (node (lf 100617327796375) (lf 954865381221548056) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544308434414017740820) (lf 116560715481146) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 991349) (lf 1103475378334548006) (lf 991349) (lf 991349))) (node (node (lf 10537361549) (lf 918828887084204043) (lf 7453223278585886048278) (lf 10537361549)) (node (lf 106115691421881) (lf 109961632350236) (lf 106115691421881) (lf 106115691421881)) (node (lf 14832853197) (lf 1035940071327170636) (lf 14832853197) (lf 14832853197)) (node (lf 3252619) (lf 138002669437008) (lf 3252619) (lf 3252619))) (node (node (lf 6912663591) (lf 102263910334522) (lf 936849888569327652) (lf 6912663591)) (node (lf 44535120437257) (lf 8633995055385167888428) (lf 44535120437257) (lf 44535120437257)) (node (lf 65428391780423) (lf 1130507969201946632) (lf 65428391780423) (lf 65428391780423)) (node (lf 3522861) (lf 74771488473096) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548899) (lf 3277119) (lf 693629112627183624) (lf 548899)) (node (lf 1333122667527847972) (lf 13422878792) (lf 882806693175001126) (lf 1333122667527847972)) (node (lf 1044953874766045320) (lf 11543543852) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 7047274597) (lf 137998104690700) (lf 7047274597) (lf 7047274597))) (node (node (lf 1155085) (lf 3457381) (lf 693631310173995020) (lf 1155085)) (node (lf 16040583343) (lf 15704342539) (lf 130854232637510) (lf 16040583343)) (node (lf 6375989319) (lf 102266795671606) (lf 6375989319) (lf 6375989319)) (node (lf 131407344877774) (lf 1103496267982045206) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 84022336846697872777953286) (lf 123154631229464) (lf 882796790993436692) (lf 84022336846697872777953286)) (node (lf 34638576050203) (lf 1053958868151468056) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332425) (lf 116561118134336) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905775456473) (lf 1103503965637296166) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12819095707) (lf 109955995041803) (lf 828752501724708890) (lf 12819095707)) (node (lf 1017928978064244931) (lf 819749693805723692) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 14967070927) (lf 1053962166686482522) (lf 14967070927) (lf 14967070927)) (node (lf 3244303) (lf 936856482887630916) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597603) (lf 3227975) (lf 747672309632122888) (lf 1597603)) (node (lf 102816082649251) (lf 1008922874092453972) (lf 8560262118987189125158) (lf 102816082649251)) (node (lf 129207314768067) (lf 1035930175722176564) (lf 129207314768067) (lf 129207314768067)) (node (lf 136355080093896) (lf 134699570216972) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 918828892453707914) (lf 3539313) (lf 6272568601973985820684) (lf 918828892453707914)) (node (lf 3959840787) (lf 94561490010136) (lf 1044949469739221062) (lf 3959840787)) (node (lf 6510223433) (lf 116560447045686) (lf 6510223433) (lf 6510223433)) (node (lf 1657384043480219696) (lf 909811795379175450) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 50031738724379) (lf 837755301658050588) (lf 107764488110100) (lf 50031738724379)) (node (lf 12953559197) (lf 15704342552) (lf 12953559197) (lf 12953559197)) (node (lf 15101272265) (lf 8265096218100487585864) (lf 15101272265) (lf 15101272265)) (node (lf 2056427) (lf 1130531061228175402) (lf 2056427) (lf 2056427))) (node (node (lf 2885984291) (lf 837769595577647158) (lf 7674755346455666966554) (lf 2885984291)) (node (lf 117111747322053) (lf 8043600165833586163756) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101305049) (lf 15435874404) (lf 15101305049) (lf 15101305049)) (node (lf 3490073) (lf 1130534361910591562) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074117765) (lf 3539277) (lf 1044909887320358920) (lf 11074117765)) (node (lf 59926403915789) (lf 1053962168901124186) (lf 114361557975088) (lf 59926403915789)) (node (lf 12249124496039062568972) (lf 13422362676) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 130307900137643) (lf 134701583253524) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1695903) (lf 3441021) (lf 909804095509233676) (lf 1695903)) (node (lf 65424633159703) (lf 119852807651352) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698586323) (lf 105565599039546) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 1130507971080994852) (lf 2007219) (lf 2007219))) (node (node (lf 6862900449933387776138) (lf 1053928084040663068) (lf 127550328717332) (lf 6862900449933387776138)) (node (lf 105015911309471) (lf 10469408796) (lf 105015911309471) (lf 105015911309471)) (node (lf 121510733439131) (lf 128656283091016) (lf 121510733439131) (lf 121510733439131)) (node (lf 1941725) (lf 138003205521456) (lf 1941725) (lf 1941725))) (node (node (lf 6778363941) (lf 12214919222) (lf 7969759141945038684196) (lf 6778363941)) (node (lf 44535120453701) (lf 8486367059599694495788) (lf 44535120453701) (lf 44535120453701)) (node (lf 1053968771877191842) (lf 1130488177992351752) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3408169) (lf 630578717843881992) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4899151881) (lf 3473755) (lf 7674728314962298044424) (lf 4899151881)) (node (lf 1433647) (lf 15033171979) (lf 1071967769371164720) (lf 1433647)) (node (lf 121509793800333) (lf 123152013983796) (lf 121509793800333) (lf 121509793800333)) (node (lf 892973) (lf 138004279394324) (lf 892973) (lf 892973))) (node (node (lf 12013756563) (lf 9060122648) (lf 1071939182068416532) (lf 12013756563)) (node (lf 135801968320663) (lf 954868679756480536) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269854716114) (lf 119859250413626) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2040053) (lf 101166210785318) (lf 2040053) (lf 2040053))) (node (node (lf 121506572230797) (lf 981879282806915083) (lf 7969741119849947774998) (lf 121506572230797)) (node (lf 17248559295) (lf 112160655638556) (lf 17248559295) (lf 17248559295)) (node (lf 15101304989) (lf 8634112166567665778764) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 134705745166440) (lf 3350935) (lf 3350935))) (node (node (lf 127005875364007) (lf 1116994971498381370) (lf 8560145024297365651492) (lf 127005875364007)) (node (lf 57729796874249) (lf 954857685714108460) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407277777123) (lf 137997836664840) (lf 131407277777123) (lf 131407277777123)) (node (lf 3473717) (lf 999873890375335944) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 6125057697579801018376) (lf 1204357)) (node (lf 1400875) (lf 981896874993221643) (lf 972878685722574886) (lf 1400875)) (node (lf 58829979607107) (lf 128654404042796) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121032807) (lf 738667312957390860) (lf 8121032807) (lf 8121032807))) (node (node (lf 80999653353768227677749252) (lf 3457383) (lf 76969035333644) (lf 80999653353768227677749252)) (node (lf 3288702993) (lf 774704900767711256) (lf 999913478834339920) (lf 3288702993)) (node (lf 14966989007) (lf 8633977046484216512566) (lf 14966989007) (lf 14966989007)) (node (lf 131407076245678) (lf 1130534358420930582) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10256632915856606773254) (lf 128652189450264) (lf 972868784883023892) (lf 10256632915856606773254)) (node (lf 105016045559963) (lf 1035947767908483096) (lf 105016045559963) (lf 105016045559963)) (node (lf 48933972287513) (lf 8634085138372831739968) (lf 48933972287513) (lf 48933972287513)) (node (lf 141303956185273) (lf 134701583302698) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14966841503) (lf 116557561364532) (lf 828755800259641370) (lf 14966841503)) (node (lf 46734412161093) (lf 954857684640104492) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690018385) (lf 126458467762266) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178773) (lf 1103512763743715396) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3408201) (lf 8560036922513145774088) (lf 1409359877)) (node (lf 6862972516324592599178) (lf 1053958868151468043) (lf 936842186350526506) (lf 6862972516324592599178)) (node (lf 8634058124478226456714) (lf 918839882200645684) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 136355080093896) (lf 1130517865075179532) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 385035) (lf 3375481) (lf 693631311650439180) (lf 385035)) (node (lf 12550824099) (lf 918828887084204056) (lf 12550824099) (lf 12550824099)) (node (lf 123709085573325) (lf 9150593966940080570422) (lf 123709085573325) (lf 123709085573325)) (node (lf 974899) (lf 1130525562596212762) (lf 974899) (lf 974899))) (node (node (lf 85232590831888008332066826) (lf 918820090991050763) (lf 118759604551700) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 7527046286976412385308) (lf 35738356244535) (lf 35738356244535)) (node (lf 136904298930389) (lf 116561655005256) (lf 136904298930389) (lf 136904298930389)) (node (lf 208915397509228) (lf 16845832240) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 11476967587) (lf 954863182198259723) (lf 747687701318516772) (lf 11476967587)) (node (lf 954875284611965122) (lf 100067101294636) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 17248821457) (lf 136354877866086) (lf 17248821457) (lf 17248821457)) (node (lf 3277083) (lf 1103509466014089296) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1105927) (lf 3342673) (lf 909828288926007304) (lf 1105927)) (node (lf 11068532859376786243596) (lf 14630469643) (lf 909831583300042800) (lf 11068532859376786243596)) (node (lf 130306155323595) (lf 1117004865827602484) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224444023324234498250) (lf 16844718100) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 3288473613) (lf 3383707) (lf 909828289194442764) (lf 3288473613)) (node (lf 101717107957927) (lf 136347495333912) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728707) (lf 918836585276473402) (lf 1728707) (lf 1728707)) (node (lf 2023603) (lf 1130514568150859812) (lf 2023603) (lf 2023603))) (node (node (lf 8043618172539877081226) (lf 94567060111404) (lf 1044949469739221012) (lf 8043618172539877081226)) (node (lf 864796144299262110) (lf 7822257242551085383708) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 122610245001371) (lf 8486457149184428113996) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249018081) (lf 138004682096688) (lf 17249018081) (lf 17249018081))) (node (node (lf 11544076450) (lf 954865384644313146) (lf 882795691481890852) (lf 11544076450)) (node (lf 48933703852103) (lf 7822320301741961707564) (lf 48933703852103) (lf 48933703852103)) (node (lf 107598678076773038304280612) (lf 1130494775062216712) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195179) (lf 675614712372822024) (lf 3195179) (lf 3195179)))) (node (node (node (lf 109960357789828) (lf 3211615) (lf 936823494653034504) (lf 109960357789828)) (node (lf 7449485359) (lf 136348502524004) (lf 1044953867785797680) (lf 7449485359)) (node (lf 8707800064226900869260) (lf 126450683117620) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726093) (lf 1130493676490096662) (lf 15906726093) (lf 15906726093))) (node (node (lf 29139004497941) (lf 102263909990424) (lf 765702099425329172) (lf 29139004497941)) (node (lf 9076626847213796245654) (lf 918844280247222296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967054547) (lf 12483067962) (lf 14967054547) (lf 14967054547)) (node (lf 7986798647) (lf 1103486373450989606) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302559) (lf 94567060504620) (lf 101165136478230) (lf 1302559)) (node (lf 1597507) (lf 9150539909450900865052) (lf 1597507) (lf 1597507)) (node (lf 8265136760400524181660) (lf 136353133035596) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3383707) (lf 138004682702958) (lf 3383707) (lf 3383707))) (node (node (lf 1035927981531652230) (lf 1053947873035026443) (lf 7969930278730879074340) (lf 1035927981531652230)) (node (lf 114912455598217) (lf 116559775957036) (lf 114912455598217) (lf 114912455598217)) (node (lf 135805324288167) (lf 1130517864806744072) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408183) (lf 6124994647185017716744) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 7010501413119470108680) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 1053954470104891403) (lf 7453340380972290916390) (lf 90068884478223274941366282)) (node (lf 120410416455883) (lf 954863182198259764) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500738633) (lf 1103475376589717516) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000834017453136196747268) (lf 3457387) (lf 76970511728652) (lf 81000834017453136196747268)) (node (lf 532529) (lf 900805692213133336) (lf 1071975470918910040) (lf 532529)) (node (lf 16040845519) (lf 8486421108292781178934) (lf 16040845519) (lf 16040845519)) (node (lf 7449944113) (lf 765696607303057434) (lf 7449944113) (lf 7449944113))) (node (node (lf 819742003734659206) (lf 774704906874748956) (lf 101166478606356) (lf 819742003734659206)) (node (lf 9224227824150620029082) (lf 1035951066443415576) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526963769369) (lf 9150639008433912496192) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445854497302812360888) (lf 1130507971483648042) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15101075613) (lf 9060515892) (lf 909811792090628122) (lf 15101075613)) (node (lf 55531042021381) (lf 1035922479140732972) (lf 55531042021381) (lf 55531042021381)) (node (lf 193520556769360) (lf 1035951066443448416) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326229) (lf 138002668585030) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 7969759126551875895304) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 14228185172) (lf 936849888971980842) (lf 8633913991695749628042)) (node (lf 44535388921925) (lf 1053947873035026484) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030211084331) (lf 1130534357749841932) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 81605370723245044590002182) (lf 3473785) (lf 7969732107153134878732) (lf 81605370723245044590002182)) (node (lf 1387172460461703188) (lf 94564711235608) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 114912791199944) (lf 1116992771199893558) (lf 114912791199944) (lf 114912791199944)) (node (lf 811091) (lf 1130494776941264932) (lf 811091) (lf 811091))) (node (node (lf 102815008792731) (lf 981870486713761803) (lf 107756837699604) (lf 102815008792731)) (node (lf 11732417495893935505438) (lf 94568469331996) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 52232909840411) (lf 1008916274405441608) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056381) (lf 138001863180336) (lf 2056381) (lf 2056381))) (node (node (lf 12013854883) (lf 1008906381149601846) (lf 7453232293481722200100) (lf 12013854883)) (node (lf 954875284410613892) (lf 837764095402262572) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7181475939) (lf 1130480481410842632) (lf 7181475939) (lf 7181475939)) (node (lf 3440925) (lf 1103509466550960216) (lf 3440925) (lf 3440925)))) (node (node (node (lf 581639) (lf 3473749) (lf 1044936277747367944) (lf 581639)) (node (lf 103915460010125) (lf 123154631262304) (lf 972885277557686320) (lf 103915460010125)) (node (lf 112713566560397) (lf 116554944118836) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444022773874507946) (lf 134703730999316) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 5436219409) (lf 109960223064075) (lf 693636807732150292) (lf 5436219409)) (node (lf 135802505339063) (lf 1035927976698888216) (lf 135802505339063) (lf 135802505339063)) (node (lf 1744981) (lf 8043735281518988918842) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 1130525563267301412) (lf 1859795) (lf 1859795))) (node (node (lf 156132597514260) (lf 837764092583575563) (lf 828747003898052630) (lf 156132597514260)) (node (lf 175926223028272) (lf 7822284264148849655836) (lf 175926223028272) (lf 175926223028272)) (node (lf 9224371956933029609626) (lf 1008918473428697164) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3187075) (lf 138002266783818) (lf 3187075) (lf 3187075))) (node (node (lf 11544076420) (lf 981886982677020730) (lf 972867685371478052) (lf 11544076420)) (node (lf 48933166964745) (lf 8043699245025388494892) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 137997836484616) (lf 1892455) (lf 1892455)) (node (lf 3375405) (lf 74770012078088) (lf 3375405) (lf 3375405)))) (node (node (node (lf 106507) (lf 3408225) (lf 7674755336560062316552) (lf 106507)) (node (lf 4228243495) (lf 819211) (lf 107764488126532) (lf 4228243495)) (node (lf 1695823) (lf 1117019159478976564) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 134700241125398) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 116557292929048) (lf 90164651393044) (lf 46732801155093)) (node (lf 12886417590) (lf 13422362648) (lf 12886417590) (lf 12886417590)) (node (lf 16577667223) (lf 136351925076026) (lf 16577667223) (lf 16577667223)) (node (lf 2023655) (lf 134701315047462) (lf 2023655) (lf 2023655))) (node (node (lf 4228112407) (lf 1116987274648551468) (lf 936849887629803542) (lf 4228112407)) (node (lf 5033746499) (lf 8634085118581622439964) (lf 5033746499) (lf 5033746499)) (node (lf 12913153249393756454942) (lf 1035944469373681748) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260681) (lf 1103496270666399806) (lf 3260681) (lf 3260681))) (node (node (lf 7046750245) (lf 954873081494143048) (lf 7453250308979743342630) (lf 7046750245)) (node (lf 128107668971721) (lf 119858310889516) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076870068535266394278) (lf 1130525561388253192) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391803) (lf 7010438362724686807048) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p38014 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x184a0053f79c5239ec9fb9373280609dc399836b06a6502616293b4a80f016c08854058c823c12a01c4911e014ed602d93b4a803036c06b8dd726ea38729fbc0e101ce4fda9ffc0df017d4ff646b87fca7f716cc0d353f981b6035c9d3931b1b7d4fde9bd8e9aa7eb1cc4397808d086e38c422c8f9ea7e71bb415e93590e114e9604293a527694fc69b780df01b6035c7938ddb1c4206241b58061009201d404380ad0976069a9f7c2431c314fb63978cc4a7d71ccc36e86d103124e0417b835aa7d33c142f48f9aa7cf231c3c253e59e124c6c70e52d98d8a1cdc96c88b0a7c7013c05453e1918e1f5a9efc0bf01324f763c588c50f054f6e043804901514f663998cfaa7af1cfc39e93d5809205d298dc49526354f4e24684911f351dbe41a80bf0ede1e529e8c767279f1e3c05f53cd8d423c9a9e5c0bf078a1e3c9e4c8b5105d4f162f493c2a637021c398872f26354f0e1bf83caa77b4d7c143939f805608fa9b3c4911e853c7604493669c534e7c9c7936f277a38a478e539d81c2039c9bd8ea09c534f0c9b9939f277a4e3c145873303120d6c16282e9273a38a2980c04b26014e767438065273a05e4073805b01ae091413e8083278a034c23f93b4a78f1a847b353c58e5e02344be86411ebd4e760328ea726be005c015807303aa4e729e1d3bd1e6d4f0604693bf892a034a9dec28b27014ede9db80bea77722d43d253b98f4a22d43c753b78f224cac087539fa72e4e7a9dac0bf0f1e4ece3b387a5022d4ec63508df6a75f1a8474853ad8d423aca9d5c17902fa3a4a9d4c08101063a829d3c0df01b637da9cfc189273d4e9675081791cf91e8646287a0a73f0a2c399835b05b64e7c024939ca7470a2c03282db03e14e8645287b6a73f0a2c032873306b60b6c039939d9d9a3cdc1038de2a6ef0b6c1a95373a6e64ddc39f873b04ca0a1c9c08f76a6e706249b9539b82f2043a9c9c28b05ed4dce7ab93931c0e1ccc9b983570516080478a539982ce4e0a9c9d393009e4c2a9cbc04f036a076a9cac75f0f4204429c9d38f26ed4e4646387b2a71f1cfc39d87330e5e09a4136808b050e4e2a9c6c26d271706dc11f52f5887a1cc422f84591f4e3e647de805f09060de41e793891f8a126c2c9859525e920ae462882aa713120c02f817d270f02fc3c78767270b20bc1e148418f661dae463878c800b04dc3d987b70ec61dac3c68841017e001420c53838e661cc40a9c08902a54d8e36e86d100c6019417b9362a7031ccc0c4836b06ad4dfe05f937d8f1e1d9c3d28110a6f7063c9af47c98f4e22943e45379918e1e629bbcf771eae062439981d71dca07ec78a937705b60d6a9bbc28b1e2a3d5c0fd81d71dc94dbe399872f01164dba98dc459086d1f2e046931a8edb1db43e55375809201ca44dc8cd11354dce1b58f76a6e30b7408f53678e661cc49b3536f850e08ea0efd2ef1f89075e0eb801903bd4db639982dd26d70dac1a9536981124d9e0748156a6cb123c7d353638e66031c064835a91571aac3b8c77111554d8602692ec9193232439b535f8e661cc41aac08902ad0d4e1aa80cd06a51fee37883af0ae213b23bac7750ff54d5e9ab87fc8ee71bc42968720837f06fc0e086e48e171394430870b0ee623029aec12f02bd4d6645c87eb919a1faa2cec7370b3a4d64465535b8dfa1bbc3ac82fd0e41205602781d88eef1ddc40a83608feb235c3fa5359919a21fa9abc8d70fd14c7e15f87ed8e6e4c7c3f653558dce1c2a9a9c7bf10bb22f442e486990d2235c3dd47af8ee61eba9a8c859269f235c434534d90d2235c45b534b8f7e4d2645e87eca68f00ac01685cea68b0cbc3aa5343850a08e29a0c6770ace109c239533f8b324cf645d88bd11014cee0dc81b7266d4ce618f9337011606dc14382389acf359c6b8c60b0c3235c26b3cd6b0c22359a191c73306520c8a99bc73306454cd637d8722901323144045333865a1d52998c0cf03454cbe0308074a65b20c4995c8a50f4d4ca60c58592a64f03140658030a64b19ac991c6e90bba4c8639b888d263f22f4467531d837206ec372531b893610ea98cc6fb0e394c5e030840100e94c560c381a0a627127c06953118ada11e2392c7590e494c3e37c8722a61b061c0d1530b80c201ca984c06107f601d2983c53d25de4bca43ac8c510e94c162b6847ca607031c0d2530180c2100c03b52ff8b564bf624b84c2a5f703340d252f98e5e1ccc67e52f780c20ff403b52f587861426259882b118a2142281c5090daa140a2d4c5b70b621d522d0c5a90b421d52979cdf30a7e37fa978c18b0342068c3ad85a30ea94bae046838525d54bbe0c585ab092e164a976c06107ee01d2975c453092a10ca974c73706be232c4668816a5cf1bd428f870aa5cb19ec36d86cd25c715d41988754a5c31b6c366832f25bf15d43aa52dd8e56104c33392db8a861cdc43492d991ae232296bc1bd046d4b5637387090bae4b4e45c888b919a222a968c251259f1cdc3f188ad11a14b3636d86cd0cf64b2e2b68754a5931b8c36a818d031e0bd2963c72b0826152225cc4b901a54b160788150a5871b7c36a86030bfa0a340f852c18dce1bd438544d389a2134c01852bf8cde0a6c35752bd8e5a0aac19b8310a57706f414281f8a57319b422452b7853619bc12852b583ce083a383c6e70e0d4ace25584af1ac5) (ReplayFast.packedGroup 6 0xcdc67754818e623452a3fc30f06754e5602c8071272a1de2a3ec5df0d3151ee36886db0a1551e613d82711e7551de01b8e4ca8eb0a0c798547387aa0f12a38c5df03e54d962499364a8df1cc4658546d914a203a97ccf3b05963a02666d2f919991dae00880bf0ed61d823c9c793043a51ae43d87dca7171cbc3998ec91e32022c9c554699d760c3c798546382f60204a314827916a209aa33c1db28cb06dc1344835902620d2a31c33b026a5186408887b0f714f769ee80bea8bf013c12d945d836e0752a2dc78d017d210618780bf108204d2a2ccf19061e3cea9bbc73326ed51560458c62a74706d49d1545180b20354a2854538242396aa28c09700e250fe3be87869cef0c3c10e4e4981060872587c7fd161e392478e80890e7e1b74368873b030a4e649c794529c932c3c78e945128aa39dc7248121287d515658787fd28aa075478e86dd0da200ac0da937b05f5515e14a8364a8ab02243988733002e06140ab545385f6318c1345451961e1cbc0e481852732513c64181cd182d513e39f873b04d9318e397873318c51ffe46687fe9c8b22943ed4b0f961e3912a26c71b0611512e10f8097288b1f7443d878896eb22ec40c4b0f961e2dd275cc0611d6b4f5c0394b758e5e320a587cb751b9e018475387fd288a2c3c74c8ea303f6082474d8eb905c239cc0918eb5080a01e2587cb75161e373aa22cb751b9e51145878e98a88b1cbc0e88b2498c706f4142823e961f2c3c9854b758ffa3a9c3978b2f024239cc1708b4b9d3608047514b0f8e7e1cf4364872f0db6014c02784f302ea2aa456a8c6301f22d2a554caa901ee03fc5ba4aa9961e0404554543787aa3aaa9f6c7091c871cdc45c88cd11952a363f787d1915a1f423fed3ed0ffa2a3439f873b288a391478e818526be4e64721802b1c1e0b2c72681f1050a395ca1b8e50a88b1ff454694451e3a06149af93990056005c039943f0e7e1ceca258dcb1d0208041038e7b1cee07c4142826903b1512e39f873b02420b2c6df8ddf1bae07c41428ddb286f09a41229436a88b1cf4364872f0db63a9ca258d89288a13baa25d43f0e5e03fc64154458a5a0c12546c72f151950fe3978b2e9e6f061c08f4ae981fe2ba2385c6e7099214643854ecda67a166a3fec7fd1d9a3aa4397873318621cfc39d8f3b288a06149cc8ecf04da07345e04ecd8e660d4ca1f818f06b60a2ca26944b1dea3cdc0fd8ecca89b1ccc9b547fd8ffa4fb2a25cea7289306249bd93990056005c9c781d4a88f00ac00b81daa88b022439f87310e761cbc399818502ae4e64015801f002e075403982691bce08fc10082851df14ef69de8eec90d7233443547fd85561cbc64186ed0e4e0c4c3fe88d70fd21cbc64182bd03a236caa21c6f50e120b44101835ea8830a7c1af47778eee1ff2a1fc36b1d4d50f609281231b8d22ee45e88baa8771e4c05f4e899d523c747444e879d0e3c74753485b919a216aa1ac6ed054e0afa97cc35d286a4be2a1cd2ef275950de3978c16a86b1cbc9f683371a4150ce2ef868ea8630a9c15e542d81121cbc399942ca85f063c1ad542d847a08ec01580cd26bd50ae0c293989e3b063478e54278e5e0a3c9e3c4990d291e663cc88c70ef53dce75086411d611d9ea138e2926e61d9c77a81fb0402080c7668de31ee64c049e354278ece509c77a81fb04023b346f1942980964c2a979d2f31b9d509e399828f03120d6c17486d10db6509628594238e5e508624f8694a83f1264069541d84e209cc774541b893e164aa0cc37f00214fbe9f7835aa82f123c78054158e66064c16e835aa60f081c75f47678ece4c1c9de5401851e4fde3978694a6e3018c0c99370a7e31cbc34853ef819e1a529d3c47f0d291d9e3b39307851e4e023b3c0b502ee1d9c030930726be4db600b8072a60f05dc98593d71d870dac0d04767816a05dc398872f0e661d9c5fd8bc1040250340988dcf26be1f56015801703b11d9e05a937326de4db49c080c301a21d9c1008dda8ecf190410081770e621cbc6e58df302f210ec6e7802d26bd1d8e46287d48ebf3b0c9f78e208173169428340b5a77a4dcca00936d04ee1ccc398872f03124e041b580c301a20a1c1a981a1058a056405a8763271e029c9cc843701721d7c06d93a71bb6373c9838641053a34423afd3a927e102e69d48eb11d1a37cc07380db276902d639880b50172121c2468493092237bc9fb875f0f061d9c9d2cfa925de3eb23b3c7310e5e10dc9fa843d006a02623b1c73306d60d4c1629381050e0344061805d04ee1cc4397876308764fe4016937b275202fc3c787670f8e08046ed8def273b06cc2f481e88ec71d8c1008df28ec71ccc1b58353058a4e04143818926da017413b80850ec64e649ce8641274a4fc61008dcb1b9e039c9da53a58e621cbc06d93a71b9e4c1c14b8bfaa73b39f49ce93f127491d8e042805d04ee503c05f878d0f1e1d8c3b387d70f4a505473e939d28255056042827703661904100821f048a36faa09ce7d1ca2376ca08c121021d503e06d80d71b7d50360fd82011ba53b0e12682451d855006030818906d6068403993d7002e4d7a3bec8b50ef94fde02e82770f1602fc24882011bdd4ef69b68e29277a50049b987311cf64fdc0c08f1125de502e3508f08a77b1ccc397807d0102020c74d8ee9031e4ef2a00c0db1bae)) (q (ReplayFast.packedGroup 6 0x2741a182c5023e142a04ec08100b202fc3c588c50f061cbc0468731086e10f4097809d1c3a08047124b898e7a1cec397873308fa029ca70872f171152ce78a82011ead526e76f808d0e621cbc97a80d108760ddc13781331e463cc4a5b94b301aa52aa97acedf011a04cc9b2817d01020164398872f29964bd403294551e4651d405f94e525d61254790949b08755396a2a8f2729c73cc43508f18a9970234a48872f0e66036c06a80dd295608fc01080d3092a3d2a97ac133066a521c368872f0e623b7c36c8607011a4d940be808100b21ccc05f878b118a1e0c97a94b3047608fc01781b70872532ca70c12f29bf33f43408cfaa9bb00d404d54cb887a090402c80bf0f1623143c186d10db2181c397809d1c32029c5c4cb8b0d022e2270cce1d03fa3862a59c13326ca02040be8335290e016405f878f116a20bc3c588c50f061b4439787311dbe1b64303808d0e663c8c77485e919f604bca658f272956125401a94a101314bd6046808129221cc439787331e6208ec11f8241005e06dc21c8ee5087a4bd401c809b1c7d3b7e29f8edf29be14fca598f251dbe09bc099936502fa0204a488059061e3d1c06d80bf0f2222944078879067e0d740d385950b0152ce76f853f1e8e030c63193889dbf04cc29f8faf29663c9413e936502fa020402c8edf017e036c7a34edf826614fca598f2529ba5244a708f7d1dbe38a478254e18f2222944078faf04fa05f436886db061e0cfc1ae81a70b661402a59c53f2965537609994dca9bf3df41459418a9bb14fc7d48faf29b31a847a354b38e5e1ccc0458c6329653b7e1008f46826704cc76f94d929b712749fb4edf82665364a6681331dbe536614694d59ea253261008f109dbf1cbc76f8694a82b120402c837f2829529e02c941587b60f1276fc1331f5a3ecc0628fa129923e0c76f8f2d294e50549d554a787b604cc7d6837f0902016439794a71f5a120406e808100b220bc45a878f017e09c47a854c982663e841ed837f018a120406e808100b21cbc0bd8edf1e5a09ec05f878f116a20bca53c3c50bbe1a4276fc72f0e66318c11f8f11036e07f476f4133a94e04cc146826f01a2030c29f817d01021cc439794c9086e4c6c229843b06ee535c397868f0bbe525c9e8c059091e4f44a6a54d781b6035471254d580b220bc1e283d51dfa080479f54d39e3253461008ee8a9930a34a0c54a782660a3413780d1018614fc398872f283210ec1bb94a7298b3c241008f4aa94f52dca4bcf0128e308047a154199e8e4e261008f0482671cbc34a81330a7e1b4436d849d298a142a099c72f278e1cbca64938904f6525c29f817d0266020402c872f294e3ea407380dd090a02fc3c6878f118e22d43d987d7105e04d4a688fa9090a03140658f9b07b651c4a0c821ca71314fc398872f297e4e24046849d004610eaa4bc72f278e018c099872f271209eca64853f02fa020402c872f1f52037424280bf0f1e22d4417949729a31a642ef8f9b299f1214a65c059296b0f6c1e45497810214fc7d480dd02fa016424280bf0f1e22d4417878d118e1f5c3d98063018a3e6c1ed9471043a506409a9489801a0f0aa38c0590356003c0d983c528e23c12a0cc1590e7a1cec1209419015202bc0288472a8331cf439d873308f238d404a8cdca71314fca5f94c3296a3c8a099c13102664e24a44828f28323e0aa44d4191f064e047b65389825e04c40408059292e4e2425094cb04de0a3c144948d1e3e522479d80d5006a09149ee8096a99b12649fb54c18046034a9c4d49701021cf4398873b0e5e5304046849d086e10ec1bb838508fa023ca65826f051e52349c48f7aa9971cbca6494c1a92e14fc7be828f27023d7aa4bc53f0e621cbc399830f2982008400e80230192032c11f9496a82b50547b6541981021cbc399830f1e5a022c6318289298608fc7888fad035606dc13f8edf007250649e38fb2a833016406e8481017e1e34463876128323e82a64c49d0d2953167be828f2989531e1478694a98b50547af54c18a7e0c3ca608f231f36530e399808b0e5e0a2411f802f0e62127421d54c1861e14fc09781310102524402c87310e5e123ca5a84a1093252f479294ab011a10dc06a803501a610f404c826f27b952d629f94910e621cbca5f808d093a10ec1bb94b5296e034c1448f26a97f1cbc3998f250116318c14494b2a97b1264a5dc72f29730a2434a54b781024e2606e83db271152d613780d2a96708fc78281b703fa3b5aa58c5b3098552be71d931b1f6552b671f931b1f7952367c18f811c5614fca4654ab9e5a3884793853f26363c92745ce8b1e463dec073830f02791e563ca80bea9530c3c39787330c8233f2a53ce930a7e3a32a52c8b50ec9528ea3a8f1f04fa3e1aa50c43d086d527e09081109cd33a4c7348e3b01ce056c09a4f73961e3dcc75d549d8c821072a3ac27b28e9526e3c788b5105e0ddc017805907aa51c41e25499858a07c2a4bc43b1e4952563be8854a92709ec187800d001e04f420b8222a9231b4436d81870316142a7ccc3c307aa3e62a1bc377070a50dc1e153d3a7a63e9c2448faea91f1e2c05f548da6363df2a45d47904ea3c7aa44c48f1ef5521ea43828105063be2a43cf1504fe3e1aa42c7311e4a14fc6cb54738bd251caa41c0cd0d290426084857928f551be398873328de) (q (ReplayFast.packedGroup 6 0xf547c985a51f210a4604e82910c7e3e6c04e82910c7e12047e1c731296d18fe39884890906532a148cedf052218fca548f9a8c7f0a4404e863f1f4e525c6ddc72f28e504ce0bd8081026518fe24f8fa685233b7c13d808102f6016405f878f116a20bc3c688c7061e02742bc94910e621c9c14894a91b763f0c2c98fab0c7e0f0a7d5c3df07b63eac2d28fa88c7f1f5c040800f0702088c31f92da9f873b7c14894a9013a125ca6c8fa88523027439782911f863ebc24f94729f873b7c13d808102f6016405f878f116a20bc3c688c70fae1ecc04e94910e62524ca6080d1051a164c1e183df07b63f0a148d4191dbe09ec040817b00b202fc3c788b5105e1e3446387d70f66085c19a809d0e5e524c7cc93c5296a0a44a1983caa9833b7c13d808102f6016405f878f116a20bc3c688c70fae1ecc04e94931f3252d6a4880590e621cbc9e2859307860f2c1ef85df0d323f0e7de85a51f854f1624b849f1f793e6602c94b49dbf05ec04e80811f32023476f8efd18c6530c9e294c11f4d4f1624894b29dfb1cc4791848325de3c9a76fc73109360234397843b070a0ddc19a80591dbe318ca619487017e1e3c45a882f2966530402c83c307960f542f48efc9dbf1cc424d808d0e5e10ec1bb80591e463b7c41788b50f1e02fc13794db28e93e6604e87311f324f14243848d29974bbc7d453c59f320a0c0bd809d0102016405f878f116a20bc9e294551e4a3c8ca2a805906fe532c76fd49100b21cc42c983c307be0f6c76f54cb892e3c9ca5ac3db07854f167cc809d278a52d404e94c19e861cc435094b7a5de3e7aa5ac28302f65064a57c08100b202fc3c788b5105e5244398837f17125284068859307860f7c1ed8f0d9e1a169478454a181161e344638761010201643978733047e06ac0db8ebf007200440728e4c97130dfc02c80bf0f1e22d44178b88a78b0a0c040817b00b202fc3c788b5105e3c947748f2300b24f127ccc09d1f321cc47d794a1090252b69778fbca9433cc40458c63066a521c0bd808100b202fc3c788b5105e3e9ca48873106fe52841ef83db1f863ef424b85a50b25528602c83c29f331cbc24f8f9928e70a3434a4f99a7ca3e64a398f9b1e461204a5e8f9ea8e712242418f25297a3ea29f2c27504fe3bb27ccc17b0102016405f878f116a20bca4b87312922127c2c980590e5e52fc1bf83cb0786177c1ef83db0d320a2476fcf270b4a3caa099c0e705964ed204ec133013a3e64a39948d1f063b7c9f2548da94202040bd948ca943035406e94aea91b3f1413e872f0e623e84248808d00b202fc3c588c50f063d443508fb32636125467d8e3aa8e702747cc8f2d011a318ca6a53d18bd233e27ccc133013a3eb47cc8f8327a24f967148f10a7a3027476f4f99826602747e28f9928aa52a47964f99813a535276fc2011ea12e262f483ca813b04cc76f809d17124f447cc80d501ba38a4a464f99813a04cc76f8b8927a23e1c13e808d26ca05f404080590e621cbc05f878b118a1e0c7148f3b0d423e047cc948c99f7091467d53d182fa020418794e1011a1cc439794a101a210ec1c28377005e09ec10b936500b21cfc39d8733017e4f443c78791116a2294417880f27ca0d0c19f9473263609a45e294b5295a0a6c7a154b5858a01942ef81f4a95b01641e2829b07aa3cfaa50d4a10e6601ac57554a184f6019404693652922016405f878f0f2222d4452882f101e4f4419f93e5277e51ce14f8f4aa7cb1cbc3998cfd26ca016434086a1296a3d0a9e8d36504f6016405f8791114a203c7ab829f067d3e66122849519f75284a6e4b899dbe53840998edf013a2e2467d8f87011a1cc439780d108760e141bb826f26ca05f40408059017e1e3c45a882f1f32525c9e885e927793e660998f8700b23dec77c94731ef133ee04687310e5e034421d838506ee09bc36886d90c0e4d940be808100b21ccc1878f99017e035406e93f5295a33ec2f493e49f331b4436c86070e5e1ccca6f878f116a20bc9b280591f323e9a5c4cedf29c202740998b891f0e09f439787311dbe02349b2817d0102524402c80bf0f1e22d43e39497299652dca6054cba6ca02040be8f8704fa016405f878f116a20bca6585e9299d532e77c93bda77a3bd2a60c27d292201643998f091f0206cc2f4835b058a07a25c4c1330da21cbc76f86d90c0e02740be80810e660c3ca6f8b8901aa0374a564b899e2a09ec36886d90c0e4d9402c80bf0f2222944078b88a96f1254a60843a97131ccc67d81e706850276a4886d10e661b6c04e8b8928aa3c7c14594ab86b60ba42854b89813a534c5c4828729373be497ac2011e752e26a698133013a3e1c76f94cb1712386613b82811dd92e26398872f011a1ccc11f802f087210f421d8495036e08ec12086d10db2181c9b2817d0102016405f878b118a1e0ca6e8e1908be2e227c3d3731f0d027676f808d02664d940be808100b21cfc398873b0e5e4bd4068826f086e10ec21e802f00360ddc1c2809d28aa3c8c7908f19296e00ec06d94ab017e023c3c58269118a1e0c04d81d90ebd027676f808d0e621cbc97a80d1087600bc13780c90e66526c11e809d29c3036c06e94d726363d2a04ec24102661b4439787311dbe1b64303808d08760e14016843726ca05f4040949100b21b6c05f8791114a203ca598b892636) (ReplayFast.packedGroup 6 0x27439892ef0b063eb26cbc1310f8e020402c843102725154a4580bf0f1a231c3d9872f051a365c70c8f8109321a642fa820d1f0938661468131013a0204187813d01ca53347314d97851a51543978f2709321a642fa820d1e5d3656a028f1497f30274a574139a92e10c409c93d9013a1cc43998cee82730274098813917f21f1c0408059290e02fc3c888a510f21e3c45a882f1b2a3c547748d971e1a3b7a6cbc0d1092a52841bf8f049b2b04e436886d90c0e02743988d97296533a6100843097f31b4436c86070e623c246cb8fbc827304c409c87c782f64f34a4441398f8e51e4218809d010201643988733017e1e3446387b30fae080477c830f13be04f409c800b02b208741208245048638749f18ebe8f8f10c43e394bd29a11f1e2188131296910c6098809d1e961f1c2188f431c523bb47ab873f0e621b64368873b0e5e1ccc2f486071b2a33a40fe8e19042e190410d8f4717f24c6c1344e199e320a1c9c544318f8e0cd40988f4b0cfe126421847c79e860a4404e87c728aa4b6a148c1311e96126404e87310e6652ec70c4131826211fc2418f991e86120c148463f84024ef2098cf5d0c7e04c43508fa69ebb04c47a1463f82625244399863f051e0d6ca4b82db1eb918fe098809d0e621ccc31f9455294d18fe0989496852308047804131813a1cc436c86d102620a4471493730c0e1a846cb8eec852304c404e829128aa4b6c9d581310522515404e93f0852304c4148808100b2521c31f80bf02f651cc7c3463f8f1e22d4417863e8f8f1b4436c86070e623bb46cb8f5682630a4439794c7052236ec098817b293504c61ed808100b204c4a3c80bf0f1a231c3d987d70f8e4e749ecc30f04023be23e3c08100b251e405f878f116a20bc3c688c70f66085c04e945927b104c63e3813127ca09cc77c41318f8e0a4404080590e5e02fca6894c3051251f409847c79e763c64a6194be852302743e39455052238a496d941d275705ec9d5541d813a1f1ca2a82911c524fc696d94a30102016405f878d118e1ecc3eb94e3273a0c3c9d5c6a11f0d4e7604e8081027a002c14c821ca5b71cc43998e19a8b233ba148c7c701a25244399849f052252247d593aa8523127c3e380d129221b4439986db2956127404080591c3251e405f878f116a20bc1ed805905224b6c7be4e19893a1f1ca2a83db29811f1e04e87310db21b4439793f10c0e1f1c0bd817d1f0e1a847768f5129b217a424d8d950c8250623e3d3f11c320344040949100b21ccc05f941d0f1e22d43e394cf06b64dcc162939d2779533ea0e809d299e0804a578ef8a99f52bc79d4e19a90e38649b9541d81a24fc4a6786a129654fc624f93f102fa53529f8d3f1042e536ca0e82791dd9536e24e9419010201649fa53f18e66034406280810e5e534c11f81b727e253641399306a7e3034424e8059017e1e3c45a882f29b24fc42ef8201282a3c12a6cc0d1299f3bb40fe938aa97f0f6c040805927ca52faa60c08100b23c6478f8275297f0a4405f54b79ef652be39887331f5d523636886db295d3eb604e80811f8a3cb4a468fad293b0dfca4e54af893e142aa53cf7b1f5e3c8aa44c17b02fa3e0a098c78f116a20bc3c688c70f665054a5381311ef9365e2f48d96a86720b49f4c8c7107910de04684368c7f01641ed863ea7b3522409e4faf861e33ba76fc5831e2118fe1e183c906ee0dfca6593e91f5d0a4602c878d0f1e231c45a87b3105e0f0c098c17b013a0204006837f027a0c3ca5f409d813a18fc14881310e6252dc04e4431a8023e1a148c131052210c4a608f8688630a4476f813128023dea098c09d1dbe0a4421881311b7638a49e6413188623b7c148809d0102016439894331f0e12447868e19105e22d43c780bf02624bbc36886d90c0e3c242f493d8a79b1cc49e6543388623b7c148809d0e624fdc14793cda5de3e02218cedf052210c46dd94af1f0d10c61ed84830e620274a488edf0b261654148808100b2526c7c38e19279a04c405f943308614f3636886d90c0e4f32a4dd3f7051e526a7d5c2e906b53c3624887312922164c02c8f0d06ee0dfca6593e91f560f22a65c7310e5e5316046843a9f374d8c0694f0d89221cc4a48859300b20f0c1e583df0bd23c32218c4910e621cbc3c5878f118a22d4428882f09660f0c1e4843d06ee10c49f44edf8522027424f8f871f363b7ca60c6a11e853e6e148809d093e125c7cd8f811e9638a4a5ac2011e113e6e148809d093e3e1c7cd94af9c5251ce3508f3a9f37027424f82911f0e3e6c13e849b08fe020402c872f0e6650643209433017e04c467e54338f1e22d441783db00b24b6a9fac0bf0f1e22d441783db25b70dfc1e14f9b813a127c1488f9b28aa38a478f4f9b813a127c24b82911f0e126c23f86d90da2181c7cd92db02624f369ec85e90d423bb296dce19295e53627cdd3cd1e313b7e24b8f9e85230274148863f81ba036c39892ef1e950a4604e8291093618fc76f94971f863e66397848728e63e9a76fc63f013a0a4424d872f0922120c76f94731f271cc47c5d2ef29893b7e39894ad013918fe398809d29220a4424d85930b2a0234397843b070a0ddc21b843d1dbe09ec0bd808100b202fc3c5878f118a22d43c18851105e18fc7c5803b1e863e449fa824501353e461f384b28c7f01647cc83c307be)))) (q (q (ReplayFast.packedGroup 6 0x4e22148cf1d27d6077e04e949100b21cc4397873303be3aa479d8e8901123c740ab8f9b005600b407082911efa10ec068847f093a125424d88af047e528c7c38f830106060467d80be852302740ef8e891d521cc439980892922055c72e812101c2007c0158f9b161e02141488ef928aa3c7c75986411f0e0a343e387a703023e0c6cbc49f1b751e9e02c87a7017d1f1e2448f7a8f4f01643c788b50f4a52640874291a5ea077e04e94910e62077c6cb94551d66386414887c70936164c7d08f1d1d463aec2d593ac85231cbc398808d013a524436887330db60a443d38eac85231cbc398808d29221b4439986db1ce20a447264cfb80b21e3c45a87a50d4233ec7484e4d813a01647264e71813a016478e8e4d9d464ea475d80db092202fc3c788b5105e3934a1b94ca9c9b027475d8ea3092a4eb270cc49d1b75365e0ef8d958e5e1cc404694910da21ccc36d8b4b0f4f3c74148c157005a10ec24d850a83bf0274587829103be51547978f1d1d7e0a440ef94551e5e1cc439980892922055c0708f9b1e3a51d43d380591b2a3a347308f250242020c6cb80bf08fe3e649b293a49b2f01649be4d958522077ca2a8f2f0e621ccc044949102ae03847cd8f1d28ea01640428d95017e122c2468481295a3f126cac09d161e51546cb80590f1e22d43d28d950c8238626cac78f116a1e9402c8e7083bf1e9c148809d0e623b7c78e81df02fe1f1c7408e9725de4eba0efc7a703be4e247a141df8522521c3d38edf1b2a3934245848d0902077c7de4e4da85a090404287310e660224a48815701c24e0c0ac8f9b1e3a016405f878b0f1e231445a87830f4a39341009477012e387412d93069c9b01647408e571d6e3bb26cacf731f4d1e9e148809d161e1e9ca2a8f2f1e3a3e6c75f94751e5e1cc439980892922055c0708f1d27a6027458780591b2a021405f878f116a1e946cb8e4d0c8239c6a4f8e709c9b016470cd49f1ca1365e70c8e969b2b01647928e8d1cc2020c090937e97133d1c78c86411ead1e9e148809d290e1e9c78e8b890f8e3e846ca8f0c97130a44a4387a70e621ccc044949102ae038401586d11e3a3e6c36d8b891f3e0a44a438e930f4d2e26397873301a208fc77e47a7a7a602743988ebb1d463ac474d87a728721f1a3d3c085013a3a8c06d8b888523365c6dd8f851b2e3b7c78e8fa11b2e3e1476f80891e3a52447cd87310e66055c9fb828901c24f9402c82911f163ba473d8e4d1e0a020c09081110f4e22943c88f01017d3e2e7c294709e031cc42408f8a85233e147808f851dbe022478e94911f361cc4399815701c24f941008f4725f23a04148808527693e166cb8dbb1b2e3e1478e8fa11f364fdc1448f9328313e8604e94910e621b4436d87c71f3f3d742c94f9ba9224e64a6b4f9386fe122404293e50e621ccc044949102ae038478e8059017e1e343c788c7116a1d843d294d31f2639eca4f8e4c9f271cc439980892922055c07080590366004401b82011cad3e166cb8dbb169702745a54eb3a8f2522c78c4d97893e3a4c04e849f0f8e12646cb847f00b23a8c7588eb31d5a09d404293f49f030dfc9c34f738e621ccc044949102ae038478e809d161e0164042848d0c823ba47288e7d02420b2c08787a7114a1e4405f80d5273238827aec5a70a0d3cbe04e8f729e1b0344062809d161e5244398872f0e66125c9e2849b1d663ea40ab8641005608fc7934efd88fe027458780591dfa020c05f878f116a1e9478686411e0a3a3475b8e609e1b016474b8e711d6e3c5277ec47f01a2031402c806717f23ba473e8085059602fc9dc94129dbf02747564d958e66034439780c50e6252440ab802b047e038478e809d161e1b7436882fb1d26126c6ca8ebf82fe3a5c7468e198c8239f26cad47501ba11fc04e8b0f00b238647318083017e1e3c45a87a51b2a01642f48e971ce23ade16594109c331b4436c860701ba11fc31f8f051c323a32749cf1d28f5398e79885e91dd138661658cc29b2f0274a4880d501ba38dc9cc8eb299f7527c7314ce990561de2457c09d29221cc439787331d523c7c04488ae97f30274a4887310e5e1ccc7588f25115f4e7c0ab47c782fe060c7498f1d1d6d18fe02c80850ede5052218c28f09324e047cd4139915e04c6410881f06c9027604e81310e6201ac58d4131827204c421893731c5218fc1009402886304c409c847f28010a467a3848b1ea104c604e87310e6610c47d7813905224d940988f870f8e3e0a148c13905220a3439793a685232fe439892ef19d253241484ce982720a44100941698c709145de4bf982623e7c09c847f1b7604c42478f931f6520f6a379480886304e4398843126ca20f40ef849125de3e820efc73103bd20f609c936502623ef47d987c789223f0a31fd3671ead10c609c84311e46123c77e8f2c886311fca5d4139886204e43e38e290c7d1f1e3978139051e04c4a48873306b610c43e3827119d24f1c16280811e120ba474880e702f24ed23e3c431026204e4a138f270116318ca5a4139813a3864a5b8e191b2e04c43e3808100b210c409c9455291602fc3c688c7107a1e2c4628783013a1cc43978bf91f023e1ca4e8f7d011a4c6c24a8cfb1c552fe65fc8e1982725154791813928aa04c47938f1f1b2e1f1c04080590862522c05f8791114a21e43c688c7107a) (q (ReplayFast.packedGroup 6 0xb14170942328fe2034408880f116a21ec452882f0f721f6c734878b02f6524c245853f078a3a2a10cc95d061e01d4a2a809d0e7e1cc439d87331bbe086420a878f19960a545de8de304ca06d44ef478f813a365c979441580ea1cfc39c837513be00643c74219813a377c3988e07043210523c7d4550f1e021c04e8ddf00ca1cfc398873b0e660a344ef81b51ba6099412180a9177a066498992f293bf0a3403286d10db607c417094248f1f02746ef8df30e7e1cf4398873b0e5e1ccc1348dbf13be09149778bc1177a11e43c7495d80ea5154032809d1bb63c9478c873f0e7a1ceca14807304ca01249eb804d1ca238843af8f210f2711ec0ad8443166d0a461488f5e8f23061c069469980ca012c039443b8e66017c4f1895d039e3b5203ac0751d363a8c04e8dcf285207ec74c407580ea3be479d809d1bce50a40fd8ece85270a2434c407780c2012c03b4219a5de10ea03ac293043201d2148c72f0e660c3c5fc42198e624bbc1488793043210ec030937528520184045873f0e761cbc39987908f8f150496c479385221cc49778b8928161cc4977843b28521a840fd8eda887702749d84415813a376c97994ae8523027470382911ead01d604e80751be63c147a3942903f63b5a03ac293013a1cc403a84150f26375c78880610a7e294c9ba843a8f27105410c805d087633eca2f940c8877123410c808b27ca05ec040873f0e761cbc3998cdf019210eca14879184da1f1c11e443b813a4bcc6ff940f017e1e4445288790b05105610c809d1c0e0a46a148d948433022c04e872f0e66377ca14821900320124a27823c843302749858dde80eb027403a82191bae3ba466a87930829086614980751b76123410c8293052210ec3c98cd48433017403a829327ca05ec04084151c42035c10c80be9b77027439f87310e761ccc7038f3128d23f14a14853f04ca3b941218bbc80eb02746ef8f1900ea33526cacf1503f63b9266fc08b0e7e1cec3978733271a08ea10ec30f01021f5ca54821d048a38fa5c4c72f0e662e24a2c8cfc85271cbc149808b05121ccc11f80210032337c039873305121cbc045823f036e0274a068dd699bf02740398dde85271cbc1498ccd819e520a149c09d052637cc792830f19f61e2a631c0df090a02fa3c5cf251e8e1cfc39d873304d238d41228bc485271cc43c592ef1b2a01d420a8cfb05251e4e02493170e624bbc36886db0a010a4e39892ef013a0a4c6ff4415861e4f940bd80810e7e1cc439d872f0e6609a44ef8ccd048a035c5de895d178214fc20a8f11017e06cc3c949df813a1cc439992f318c636fa03ac30f0e624bbc04e873f0e761ccc36d8ddf1ea2018429f89df285209947648bbd048e389402480ad00ea4bb498b87fb1cae3cfc7a784e119bd365639892ef27ca05ec04e8ddb1e323ba4796805d091614fc67d809d1bb61cc49778f2d0102388406b80bf0f22229443c8eb9034616542bf47b38f2202fa3c5c7b30f163ba41878cfb1dda3ba4784873f0e7a1cec399826908f23874220824517751e2e3d98cd519f61e2a428c48127fd1e2e24f87310b26169c2ca805d27ca1cfc39e873b0e5e1ccc13484791b760c3c3c58f4b1c6e09145e08bbd0f1f104c5dd478b80ba05ec04084810f16389471c80df017e1e3c45a8d951c611e2e240830f00ba01840bd80810e66036422080bf17761e2c1228247118a3b24428804b09660f3403a4dbba7ca05ec0408f191c423c9c79580d7090202fc3c78f23116a36561bf83d72709335666a8cfb80924c2a66ac73f0e7a1cc439d873304d211e467d830f199a33547a58fb3048a14fc5de4ccd8e7e1cec13487310e66389471d853f199a2ef266ac7310e6611045dd8cd5048a14fc7a84cfb8e7e1cec13487311e3238847968f270a7e11045ef8ccda8521d7a3d9d3e502f6020404e8dd71bee376c6ef805d01be120418781b3017e1e3446387b30fae08741208245048636fc6e98087009e371c05480e502b204d25fcc64119992d2e24b80d2961f0044a528786915f00843e3c01900e51e9e9ee809a8f3b3ad498a443b813a1b64368872f0e66375c6f38df31c0e0c3c320860727a237ba218d36d023d0a4e29f809d0e621ccc7d78de685230a4479642199e4a3cc42468ee900ba1e3c45a882f04310a4636c86d11e46181c731948484333c8c1bf8e63079501ee026807a83bf3d7c29f8f6c813b0274148821903bd02760ef8291292251543e39399271e02743b394490ebd027614881df1c5252443e3808905160194399835b01a6127c174809d1d0206047a8429183be5244398872f0e660a440468b4b1e3a055c016843b01a24faa05bc8a50f3902760ef809d016e086670c8e28816f365404ec09d1f361e9a04ec1df05225244399828b06b60ba4a2a88af17f202249c181591c524e649c7843119f602741498766813b02dc04e8b0f1cae3c647128f431e9600dc090821907b6514267dce8104e239f25fcc72f1e5e523434a48af83be0a44a4887330516019402c87310f8e02240ab80e101a611fc45780bf010602145fc48af83be5244399828b06b60b6c16280590f1e22d43d288af28a6043a457c1df29221ccc145835b05b6027474347c783be0a44a48873305160d6c16d809d1d4d1e9e06d809d1d450a4604e8b0f03be2d2c1488287051e2e249b994d30c82) (ReplayFast.packedGroup 6 0x19722afc7310abd158639885608ab71cc42ad411f80c6047a03cc06100f102ae04380aa8153021c05440af810e02ba27ac6f109e913c637884f089db1bc427644f38de213ca32dc72f0cb5197e397865e8caf1cbc32b471f8dde1c7a391c6ef0e451c863778720864b1ccc19243218e660c8218ec7330639379e04492c482a302240a8414f8112053a0aac08902a9378e02693089bbf019495d4ddb813a381a6ebc09d1bf5374e04e8df69b9f02746f94dcb813a37ba6e3c09d1bd536fe04e8dde9b7702746ed4d97813a375a6cac09d1ba5332e04e8dca94a702746e3495d813a36fa43dc09d1b9d214604e8de6905f027470147dd851e507a05fc0bf0fba487c92281b3235a020492b8273227620bc86d80d7048a00f40ad944a905f01cc41747dd817e21445298ccb233e481491a90cf010205ec13f830f0366088c3ee887b0f72257266fd31d03b9332e6188ccb17524652665c18704ea018c0bd830f1996047c13a81b301c21e941008cd59fd2056c7ea4ccb81064314889824501ca056c110878b0269294e05f8a53233e481491a827f0366018c0c3811f002e038407583251669294e4288a53186330c481e4c878b9600c2631c469097d30c610091fe97f31fbc3f1c8ad0fc5294e42880bf14a606cc0c3827500c6047c00b80e101d60c9459a8ba9840240525c4c46d0b512cd6043830f0f4a056405580a90346068433d875b0ada0cb43aa86f10d96397c32e8aa91861294e42880bf206246540c3806314a6047a3dbc18701060d740d08159026a1edc45287db052a0882529c0e1002e0c3c0bd8f03010609d410391bf13c6056409a87b7114a1f6c14c822093c7021c05580a90346068433d825f0eb64b2a4aec95d13bf018c79b495d8102038409a815b2249214621880be907b19ec132480f8a664c62000c083061e088c3ee887b0f121e9400080968863018c0c38430901b091412190bc8f4b020c0bd830f101a04d2039c04900c601ca05fc0bf0f4a487c92b880b83f61f5ea1491ec8f4b1e948cf9205246a45e4040817b061e039c02e827f03660b2c4ef47a599f61e343d281fb2852472a3d2c793285207ec8b347938f1e07ec985804b23211e3e165817f0366020c02e8275061e278a3c6c27523fe46548b690c5010605ec18780e7048a08843ee887b0f7204d40ad91128f0b19ec23940bf817e20f2088c081101d02fe05f8785240a47fc818919522da020c187817b01ce1e4c09a815900b2020c13a879d0fb222d43d2878d244e1e3c088478d8fae231c405878d0fb222d43d288508f3b020c0438223044206bc12093e3237d1e4e187808304ea1edc45287db044608840d581af048220548df434381ce05ec02c830f04ea0d0a3c7c125094648921a1c1170f521d7c1a147858f0a1e4c13f808102f61e3c18781b304461f5c463880b28fe10ec1ae82fe8f1f210c91a44a38316169c0d140bf907a1e3c29e879d0f0a48148ff9031232a45b4862827501060c3c02c80db02f6039c01a824504421f643eb87dd116a231c43d87a50f1a202c3c480bf29ba025c0ac8851244e128c977922290a3016413a8c6324460cfc088835d024a06a42d992248f3b1e7441e808102f6214490291ff206245b48628275061e0164073824512ba0882428c17b0102017413f8851246a45e418781b313c7039c4efc22312bb4ecc3ec485184fe01740bd808110860c3c0d982230fb222d43d28201200a039c08b4843840240f241ed21f105f495c408c20120c91e3e3c7879da32a1e4e80a8201233d1e3e3ce808102f61e4c0bd808104fe1e3c91a9179061e06cc073880f827a20363c582228f1f09fc3c7835d040205ec040903d200a0c3ca3f80e728c204f23c7c78f040240f47ea830f048a321c5d4832906411ec62c984d50ac11e3e13f817b0102080414a903d200a0c3c073878e8f3b1e748ca82cb22c11e76040817b0f0a1e4e90291ff22da431413a830f01ce09143c7c13d04421e2e72287b68f0b0b2c8bc820120091d7e43d88108d931d143a98374887749341009056882b204c4214291918a1ec20abc07f01ae093401f809680eb01d4044809d0e621ccc0c28157003e005c0398df31bce02140c2938302b24e6478e809d0e62377c6e5940f1b7e371c13a805b02fe00f414880970f0a231c3c68851017e37dc24592ef1bfd0a4604e8241048a50b46ed421d805a0efa10cc09d1bc5077e0e892d480eb01d40ef8eb11d5a017c2448ea31d523a9c04e8dcf28aa3a8413d93a900ca50a40398e99002e00cc024804d048610ec7098eab1ce6035c221817f0f4d077e0ef80751e7602746f394551e3e3df4032873f0e7a1ceca1480731d9e099402493d7009a090c72e8e2b0f263de20efc95d00ea019436e86d10432087420a879d05ea077c1488f7683bf0a3436e86d105ea20f4a1181de882b1cf436486d10e7201e403993d703520684184853903161c7420185b8843b08644ae830f00ea5154759817b00ca1cfc39c873b0e660d741ba942900f201cc132801900924f5c20a878b058a51fc40588c7043a3d1c7308e350ebe056c59a421da9523d5c77281af04391e2e03286d90da20c140fa862d0bf910ee032818705c2047a20ac21900ea019439c873f06ea01cc024801900f20f3439d9455285209941ae895d061e3acc0bd93a9051a07cc0f8843b0bbe))) (q (ReplayFast.packedGroup 6 0x3f5214ed07f285247d214bc20103660174138808303120a741b5829719f606840d381711fd20cec71b900520fe05e409180df2102169c8418485287651ac712429d99f610ea14bc20110160dac0c4829d052e037c67d81a1034e2bcc5598dcf1be241fc0b886790b51202e10081fb101538ee01081d49c4b0a6410f480b86d60624138808319f606840d38dcf1be240847f4817102e6389440580e5067641fc3aa90050b5a1d5c0bc9083060e1214a044e3982b2025a3c5c1350f16088a71bc18906d606840d381710b664204091900506770b7419d4e3186f20f12715c0ab17120692712ce07101616a40d34e1d86d60bfa66ac17901ce501a133cfd519aa3fa401e809684c7099c3a882629c3307540dd865c9c2719ac4434e07809e097c0b880a89bff19dc3aa4b35a642176a4f1c30b06a5235e33c826891a700fc0d788d1812e511410f47d784e200043eb90c5048a035c468903111a6484a46ad3bb280d234e1b590c5006a444c0ad80970f0e4eec17f82c505ba45b40908dfe91a3444c0ad803d012e1e0c3b1821f035e50a48df48cd8e6e207c1b047d780021f5c8899213119a46fc0c48f051e060b741b58cfb22da40c4090820d2452013c4f1880b02e205cc3aa8717061123361038cfb2061210e1c483870dc92046027826108e202b2405c04f04c202b433b8ac305362bca3edc17d10751f5e000818919f640c4909836b2226081c8df804f041a48a49098f051e06278c183817102e61c6c38b92250eaa049c13080ad0cee0a645614343851e0d6219dd37101d64cdc1a942f98f42501a000c33b068600048cf9235219e495c0d9912502b60be2000c33b00021e4e0fd8201239650a481e478f909a233a05fd32b022d000619d834300ea02fc162878f000207ec100919128524052000c1b304e620443ed946d03f6080400087d720c9000610081fb0366380c1ae8295053a1e4c7ea8cd500011e4e98a930b02b2012c00090bc8f1f0cec1a18075017e0b143c791ad22c21e4c5d4478f836609cc40887d9277608043c7880b20c91e3e10081fb02f61e3c3c690048f1f50a43c791669023088c10f830f048a436a1a1c33b00ea02fc67d834320920b1491a81b324ae09ec8cf81fd23b6013c92680751022061c16c8325224a039459a481182f648d4187827b0366088c3ec93bb0f1a45e21a1ccfb06760d0c42147b78e3618da3d2c4c3171212fa1a1c33b19f601d41a180be8f3b1c0c1794343902206cc13982c500ea0d0c0c381fb0402408421d9015009e0b641928b3501ca3fa21a1c1b304e6080480a9005061e05ec07382230fb24eec08b42f981ca1e92178c2f10dae0be219dc075017e0b148ca921f23fe4814187827b02f60cec862824501ae08843ec87db28d64eeca3687891c060d741a19031006a025c0ac878d262a45b23c6c0e7022d0d0e86280d723fe09148ca878d28524c548df8159035e000219dd21f23fe481403a80bf058a33ec8189113232a0c3c0bd834322da061c3db827b03421e741ae87db28da0cea3dbd19501ca0d0c8b6817b04f60c3c0ac87b728c500160428004800309ec00047a780fe1e9a31fc4890c7d1e9613d87a49197020c73b449381ba3e4213fc4930b0504ce13f8132918f122c9e148c580fe514245ec6ef266922d63999338915b01fca6e48a5813a4bca038c05900e1191e39486468c8b1ca432246438e52190a2a3c72b0a8d150e39585428bb31ba42ec45db8dd2176a09ac0810269026e03f809a813f01fc04f421f8106087a09bc081026d04f6040813c878f017c1e343c580be0f1204bc07f012d106e042841a8787017c1e143cb80be0f2a1e4c05f079107a602e81e8822f016c08b411380b6044a08ac05b0229043e02d810e8833021420c409980fe026244fc4ad25710b0637682c0857f1bb415f42c38dda0b0a274c6eb09d1139e37584e689cb1bac27242bd8dda0af2111c08304451076042841c8e131b9c38443118e5a0c422a4c72b0a9115163958544862b1cb418a43138e5a0c4a386c6e70e19138e37584e28443020c110413b810204ea2eec6e90bb9175637485d48baf1ba42eb480f8dde203a446c8bd1119221e46688ca908f233442347bd919a1ef23b2c8b50ec91e6e45a879a90772314a474821918a20ea40fc821103d201e41088068fe720843f947e790421f9a3e9c8210fa51f1641087c4910b221c4424871910e21c2430c88710c12136443884c8f87221c3e14899915a227a44bc8ad112d212e456884a907322b441c488f915a223a3b4c8d70ed1225646b889890fb235c44a4813902621f2433c81310cd215e40988569053204c4144879914a21e2432c8a510c91d864638760904b231c412473791aa1cda467c8d30e6d232e46587369167234439b48b1919e1cda362c8b30d891da645886c480231da400847658eca00423b0c7610021380e187817b04f60cea6ffc0e700b64e6a6fdc6ed286137de0c48ec28ee71bec3b94df381164d0a6f7c6ef261d1c9637787248867023421940b1810e02c2056c087015907c603281f0886b023421a4439811a10e232cc72f0cb107e603281f883eb01940fa41f380ca07ca0fbc06503ed08fe045823e846f022c11b4239811608e211dc08b047537ae04592d6847b022c11e431f8e660c7a38ec6ef0e3913be37884ee8abb1cc42ae465d8e5e) (q (ReplayFast.packedGroup 6 0x1dd446149c78ce6271a930c4c308f14976153931ea4af0234044924d89aa1582922c03500e250fc4565235804a030408f52298df61c82913c4c91e5f3cbc4584f999f32138a912c72b110d488e37387071172487e44588870d72175a902c8c30e1147fe14281bd03e547d602880ac862319a410d88c927fa0c428f6c1c3038a1b928e5c6e5038a4cda8dfc87f0b3546b60da81f2a33f12341bf85e9079546662f483c8a32b083490d51918312034a8c4c18b01a5460e3358fc2a2f313242a251758c3217748b6d2d30e11459e0318502a2c316fc2ed515ba1ae034c0449336a2a7110421f909ca243390c96050ef85364ba2730ce6121de048409391890c8245d2877d121024a439432090eea2434484320915aa2774294092908ca267197c33b8432a2271d5c37d853121db0bfc39050dd806a110404c50db910a233a21dc0450875435e045828701a5433e33b8658a18b0a2c0f850bd89c2148a3ccc3e909c21e64038508381c6039c84747998f320412806c0ef06a9401680686412009419602d937ea07b014c0ed503180a600c2810c5c70e021b9280ac4910bc20f127f4c5290a5e0ee27ead34910313f161a282b106393f0e2de85d69f7b1d643aa4fb38ad613b27d7c7bd10fd3eb633588c89f530a1c1ac4fa7899e13b27d0c4af0b3d0f06319871c876f0edc00d83c09f3f22cc3b886ae9f370a943f982bc9f3321844674f938aca133c2774f918cca3b527c5c6c10ba93e1e42d888b0baa1afc2714f85899a14a42774f83899e13ca7bec07f0106094a7bdc66d1d913de62b380a71eef051c0ba4f738e06142a7b6c70305e93d7e26684f09eaf1d6c2dc4f51916622643234f4f8ad63d2e26684ee9e8f109c73d480190024d24a1a4f43845a0c8a79fc6190e113cee2b384270ab53cde2b481470ab93cc604080851d7213244368f2f90ba1392795c87f1102216c45d84e50d6a4d52793c4ad0cda1132791c1471e4313542ae4f1f86521d5278cc5290b712dd65ba83609e2b066c06942538536094a788c7e310053c3608081629e13213c3f382549e0b22644594f01845a196277ec7bf0f8a22ec77cc7370d624d52776c8c9054e4ff418a4ee99c861c1a772d34f1d713b7e116831c9db70a9c18a4ed7836e08e2764c08500fe3b2276ac08501063afa767ce4326a93b26256844c9d87020403f81609d7f16fc3234eb98992152275bc287063250ba75ac081010a01fc0ae844d0f83212c3e04eab810e034a754c5670ac13a9e02880aa9697062c5a548c780b6231c99681169d471e843c14e998b8a195a674c03b07aa0f1467480709d2f01240554e9381d2277a748c58f09aa156a746c18d01d2053a745c67b08f53a262aa8de69d0f171434a4e81809a4bda087c17f0596043a73dc4d50ac616142ad4e7781b20104222809a9ce7053c0a980f10ab539c60c481a69cd3100403c47b787fe1eda643c5cd190d398e2e786e49cc33984090812723053986876812522a5397e2b987549cbb061c9fd4841810609ec4204e578b661312728c4970802130a726c5ab034d3916a1f8098832b065408f4e3f80a60efa71cc6770cb938ae00b930a97530d5c1ac832b17511e4603187909bef03340d04dcf8b56069209ac5710ea9002e187827b05221d8c09a800b044504d6187817b02692ea6158933691ab0d24069429d832e0a72469c6970d2a23462e2865c8fbb14ac3c9c4cd0ff5099e1bc83c280030004133924c8677064c03187dc84cf0004133923c85db127c17c42e585da0b94372429d851e4c4a133c00104ce469a000c00106761e4c14e92048f130a4409b429da46a467c867878920920a7489247d58312068214ec36b036609e4072815b0faa049c090926922f20b7427e926b02fa0a723eac2790366056c468824100ba07f410291db24da0dac469917905ba1f544ef48d382b60394040817911a6513493448d3806a035446a8787279e026423f843d11a6499c71f84be91a70fb49ca48d1806a0354468478986d6062491a81b304f2017486794291bee069c8ed826302b215bc01f8247043e234c3ec946b01b21e24933809f26c216cc934925d233e020489284f501ca13843b2839317dd202e15383108faf111404c47a58ae213ba3c9c7a504e60cec0008793233242ec12280d7175250a46fb919102b2234a3c9c7a504ce1e4a3e4c7790f4233523d2d1950fae47fa19dc00119f6373c4059205067641223c5c02f03b50d4698e81da8677467c040923504f206cc02e8f4503120dac19d9179224a05e40738121006e38e40fe820523b649b40278e071c5605643c5830b1c7e1e94068849906a2498493782c50bd2501c3e481e89c7f0fd4930925d06f20046a03932b002138e613c805d24ce0374102926d1c7201c43bc883b0906498271cd267079a0fb49348c318e3618e2405ccfb101630c219dc36b031206840b8833a84bf098412f87549c6f177c31b436d86da1d52712d3fd119138660ee8af3805e0eea405c80b19f60804133901493c719dc70c480d904a10f41d1480b8fae465221dc4e102090be61478696853b278c3c5429785f21e5a133c7d700020a5c101820103f606cc138826721ae44cc12280d702b600f4468426784e210ec10f946b0f12099c06f80d7053a3f5485e930121b9099e133930b285237dc0198e39217910ee122880d2852) (ReplayFast.packedGroup 6 0x457471280910126060436082af055a19143b0868328b5092e4cb89bd025e02340438015011602248cb90b90436025412389cb1366278c8c74001a46a04a43fd82490d8a0004188824b0cde265c4cd86e70e5a1cdc3f989092869092e37380c3010e022c0138089025e0aac39691972172457c1258737100e0c4c16581f123250c4649489030dce1cb439b87f312b62522000c7fb049204a436290fd0002086c33482ab010e022c71290c702b6447a000c7fb04921b9c396800114be19cc39b87f312b62672000ca430e5a000437a86e712fa221c45c93550a32245a000c7fb049204a4362831121fa1bd4373872d0a8200043308887117223b479f8a1c91db1b9c39687370f8a04a40438089012a42e4097890902c90006046808b0112197436f85610001150604680870052005433b92ec862304a43fd854105561b9c18883350d9115063fd824902521b14476856d0ac61d3c15586f50dce1cb4000808d0116240c49e8941129e132432e85bb25b10006155872d010e02240008a211262248a000c6f50dce030c04680870116009c044865d0b7617140fc800111fa19d404a88b125b242e444685411452292c30c839d0ba923f647e8a1525b2132450c48ed8e9e0aac37a86e70e5a02340458945145e23b42b38a47099204bc4878a670cba297c2dd867325b1243e155866921bd23b609489451436025451780870052005452f83bf073a4352362c8ed033e28bc4e182ab0dea1b9c396808d0116243c28c92050e9e15d42b48a1b148e13243628a670436104c91e46c5811a022c32e8a5f0b760e7436288f390c2138a475c087011205d2124c7fb12b223cc475824892b7074c6fd48eb8dce1cb447688eb25ce22e444389038ce62522476c08701120cbc4ff424991e609242ca872d120614444764903920619cc51948ed8dce1cb4046808711da22142cf84a1258222e444386610cea23f4127c57508f1092609488f30dea1b9c3968087011624f4288892926aa22e43f588871bf6093c12490c691e724b419788f292b305642ca90e49247025485c48ed8dce1cb446088cf2582271a3fdc95b12b204a491a87fb0ae615ac87247fb932e25c40468087011223b49028923025e42e48d3915f099a43942948fb323561484092896520221fec1fb8969088246a2902c08701120cbc0ba496d91721faca1a495992b223b415586e712da146407f82bf0fe21fcc43088c309ca4b9c2649204a5db11ec23c84bb07794ba615f92db8fe6230c9aa52b98bae471e44787eea3770a9407b82bea36b0a9415f518b8dfe141a73dc67313cd26262b58f8491e71cb437389c7131223cc73d925c921323c44cb890901ee266a4e4c6f50de6272289ec7ed1bf54406469865aa1fb24a437a81cd1bf61fcc461898a825304a418250df843638924d1c6e71345293e2df85d69347390c4c5c6270e1124c6527894e92071b9c48189b9145e390c97348fd8ce62872094d235018600540138759261607c4498832f06d6067c86f81291316276c0ea895911fa073c4d148fd811623f2094c32f06d6067c0438089025227fe2b9817493b7005401381db257125d6209864291fb462c47e830f2376407c10091d491fb471c8b182cb236923de30e85d68253021c00a808b004e02240ba874f0aea15a413481d5025228a4484897101fe073487090f5059643f2094c2a5025223dc4ed89e10f5f03fc15f918d257504a61528015261627fc3f888fd0f5e21844878a2f12ea03fc26481cd0252139409290e093ff50d415e89ff01fe073447649ff839a25b247ec72b0dda1fcc4ff88fd01fe2854880896c91fb1fcc39588fd11da440633a873693ff1fc443080152616023404389ff120623f447684c9039a139c8808443212127fe3f888610f5e04a495d896d00de07344ff90e10a6644f295dc51324af132427250df810e02244d788f31312270c37682a71cf60afc3f887f310c2437c4dc81750a2615a427284c91379437e396808d00ea1bbc2b987550cc21cda73dc087011203fc0ba8573137124c691a89310a5a296626686fb0a0d265e04680890aca4aea498c8f1126226bc4c482a7057e1fc43e1892d018202340d1815f025e24d673d89bc91e324d44cb88f10202240a4cbc0f901ee265a49ac8eb125203fc49e49318186009c0f8923514b224c41558929057e1fc43d788eb002a4c2c060808b01120dac0d1812900de24d429c913d21bd296600a80c3004e07c4985923514b223dc4c582a5057e1fc43d790e506d604a403789d50a7244f4871820121cd44f689e81250596445a094c1291fc60b2c7ee50e58182068a52cc0c124ae068c91a80c3004e07c496d8015261614c491a80c30182022c044835b14b2437e86f90ea94b3022489e82cb21ca296289ecfe3024a44f2872c12f21e1437e872830f21bd4b6e155808911e2242415f812f0fd2437c87893fd05960c4a92bd2570182158c0d152d78826191a965c4e5258b0afc8c6c7f310c5462e043808b011242cc8c5824523194aee2678560a573021c04582628bdf17bc3724e9d91661dc43544e258e5a022c04483151d3a3892455c8ab116549be459926d911e1752935c015004e076a356c8b30ee21ab2527c12f149d499e3968886a40b02344b88e7b12e925f6331866f12f90c46396831085a71bd416947758fe64812169c2d326aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1a603488de938b018482a83d920bd0abe03082ae91bf031c0d342af9fe20f647f341e380c6018480583d92005042e33982ae80d301a47d58a730a6644f447c40698eb23eac53980cb018e0194031806122321c6c387806905e20bdc9b183450dc6042c299850b0b26078c8cb839f11be26c41e790549363018482948df87ce04848be439f873e129e1ed83e7227d0e7e03083959fce0f3c7f241e3940627ec4e986eb0e5a3eac28686ef018e068c75280910ad219843aa410b8a5a3eaa034cfab0a5a3eac88c871b00c2008c00991a700d20e541de810b140628ac2538a5a82173eac1ca8a730e3627142ef810b095e26c2085c02300260ef4031806100ae078c7fe905320aa042c2418379079e0f2446f89fb140a20b41cf8760938b008c00983bd00c226d44e2917703ce414c82a83cf141145de03089b1094f0e6c82943958a663eaa034ca732232469c7d5871b0a1a008c0098533077a481450189fb140a26c446f80dd0c12018c02b81e503c601a410084a70cd646fc1ca9177021a042c3b551bf9f0e46fa902c3db07ce49fa8d3cfab22321c6c8d3806500c6480e8b591c1824244328dec779235720ac1e151a780ca018481651978046004c1de51199f5614cc88c515f8dfa0bf4088511994e644648af83db00c20f640329037002600840ed918fa04e07ec827515f80c201bc314907ca2bb1bec38f51199f560194030852d13f6263407f915d22323f74106910aa2bb26340308013004228140ed81d11fb60814883513d895e242a88fc29f06c933a61bc8ce8a1fb0194030902f237a081c90149c5938a079c53850e583f607f482550dfa306435e8e382bca1ab3f6c0918ff4a18f080409390f89ff73fec0918fdea1731bec80850b580ca018c03090b51fee049c87150b580ca018409281231fb940460318fc5899a141a4daca3503ce26d2743c6031d0e1812539ca731f57459c06580c700c6164c37d8f8b89aa141a79fc759245129ce48e8533145e29cc89a806300c2416478dc12122fd29ce38d8a729d4b031c742c1a7065e068a73dc6fb0221389633d81dc94e7004c01081db14e52dc63aa85730aea0ee24cec99313392a162b4875495034634a1a4a7b85620bea539c06500c229cc53d91c1040a408a53dc06500c207fc105903294e701940309087245a07f48fc4a5f80ca01848169201040e46e2525c20103fa474a523c201249528ce009802103b528be06584c280071dfc41883db0786000c0384a298ca619542fe4a21847e08e450ec2b114370ca418f4a1986f20f441e14a1580924cba413c827107d282e06781a693ff1a2c2e285fc93df0a2c7d549e988be279e1c284328aab15541aa49e3837e07c24f0c32b25bd275629f813c8f1b05e43c649cd86d60dc418e49cb82ce02a24e4c4d7071a1b924e3c27903d1270e0bf8116937b159c20f8e90937322cc44c86429367226443749af864e3f124cfc99f135e2a9c07f8b70935f03dc0808b0c933f2b4c5a380f918bd267647388ff020223ba4c9c993124a03fc49c499381f203dc4c9499b839e07344cf497d80ca07cc01380d292e322e444585d492d31ccc193875492cb13344b0c7030dc92506338894092b71d6c99949598dfa0f024a7c6c1058125262df85d4928b1ad435b92ca92830e6430f85d4927b186449e888f0bae1acc360870926b20b0249ec7ef117e0b0435b8708926b062486b49318cd6074416087ef0fe2223c43085d70d7e1392496c8a70d5d24a6213847a9247213444849178e061402487d349111a3e2c15f49098e8a1d0c210847892071e3c44f48fd866219ec0538268843b005c10e48d1811a022c46848ed8dda44f246dd02d241e0f54908468382521a0c46d86fb0d05236e3ac81110e4214cc31946838c621a0a3fdd1fd2426190490e468391da27243418001065a04a406280c3011a022c3fd924325261c2445c888b11b61a4c54086412541236e0468087011619e432e8a7304d616ec33581c90bad1fee34180c300020cb409480c50ff623f434947fb8186009c0f888db0ff64a8247ec0870116235a454c88d11511fee046808b0cfe1a043fd89ca91db1a0c061802703e204a454289cd11b7079c90d47fb8cf2196a341c6270d0618243148615150a282c362c759101d1a0e34186f90c4e105a341c6270252182408884178c3a29ea188c6ed01cd092e37c81118eb21c7a073c8b101274d2415e40018002024c4f78129135e1bd491a824b066a262c37a86e712c239ec0458089117222dc3fa88870e561af43948f1b1d0a3a941688279036605e407381108497000409489af12c248d40618027053207c48bb92010596491a049c001135e04a43ac809304961bec38f831113d2279c4b08015004e076414c81cf03ce46da188c9e112c2031400a80270c5a275426189e703b20a640e784af23b9092e3ac812900f90006094824b0eb601f40008a94849700041258a94855f073c2ee424b8182092c0d142ad811a022c32d80c50186023404588d284970cbc3ac8129018603041ad8374849314cc91440938186009c0f84091a1b6166a03ec531245100060949235011a1fec12486c5000224b44e1824b126a26e44e386e70e5a04bc264873711921f149a788951d72151403e89b3012a058203ec48b025e271c46d808700fa022c044856d0a82272c10d8417216a) (ReplayFast.packedGroup 6 0xa0446c8121035a018408783cd13620f3c96f9058835b018446c828102420f3496f9059138a06b446f91970a6e18e20d6c06500c223641408121205a0f3496f905903ba40740d684a50046004c15783bb11b20a04090843d11c2038c08780c700c2015c0d181590aea297c238845d1fa2415c06c809906fe2c3a0eec3cd232e07744c488de83bb004c1e680230776465c27580211c4a018446c82810242378410c8a5f002600844ad81dc94bf019403088d9050204848168de10432018c7528a5f0ea91296032806111b20a04090902d1bc208641e680c700c600f402280431fa2414c80e84a51c0e318c408875520b216d40d38a5f86de0bc482882cb137d2366087828100c6018452f8ffd01c638ec82c84831fde0604820806100c63ff4032902d04e6037c46c4fef94be018471d90591fde41742d384af14d9318e0658c62894b008c009846f0949297e5198a5ea05f038ca0350138302501a164ce37145d043e0878a330591400e0d18fd38ae64c2271dc3cd14734b7c71b9118944b067c4ce49d793ae0f9c1f592ae93af4a8c1f792a691bb05c43aa460587d63e22252c4eb077111ae2b384788593451c87e81fd23b104ce0098e3a821f0184140905500c2043c83c80632006038c1e682c9026628bc83b413391be0184031900306d6418c0bf8065205e411c13982cb08d6037c25293b5026601fc80981671fa50b26030810f20f216cc03190030592038c235819f061111ae0328061205e018c80180c7003e128c0d081a320f60dac2d98181208e418c83b827301be0b2c2428133276a404c46e8605029d043e08784df00c21384836816f879a465a087c06100c6400c091850d018e007c51c810f1fa611ac809815102de3d2c47f446b80c2018c80181231472043c7e9850d1bda372c009903b015602a498d846b0cf6018c281917d144a04bc4eb83290eaa0dcc2d6930288d70184235846f20ee0f8c836531ba2fa24e281dc06100c6400c091850d11fe0a5e2b98f4a821f0184031900301c6043c8098179052e4c62087c03d00c2018c80180e300ca40bc063801f02a20d540ac81050f2e1e6c3d08787021e501c83180b30632025c81d8245208d28e628680631f26140c2bc858500d228ae515851b14714c6601e815b0209451601180130ad64512164c3cd0e3614dc8cb913085030f34065828109860b22989c53b261f15c4984c4cd09e544c6030839f20da41dc1f2907c873f49fc83a83cf210d0b2689882c9073d0a0689882c9050216cc1cf530780ca4b6637f8602a4ff0f6496c439f80c20e7c7f5513f8dfe142a898d13124fe0f9c1648281079a4b7c89f5131a4fe0fac1f3913105020f3498492df255d4b9e126809aa4ff44c41648281079a49fc97392a307de30c495351bf917e1c32898c3db07aa0b248a191310b660a02898c3db07aa0b241e68a2f2285204ea03857f10261eaa164c2af261e4c1c89883cd05020b241f092f9019646fa164c06101960b22987d30707b644c41ec80611fe24c2697c8280a60f44c414092e7229201847f383ef229e4be638d84faa5ef018c97ac6df0da6142a979c5b322314bb63f982c2a26344c4973c3cd05024b7e2d98a2ea26344d4898806107b63f822c0c7ab1026160296dc6e30dae142a140c2810af2459a945c70926b20afa921c0cb0192008ca65938100e93fbe7f7924307be0f6c94a5243a5160fb4944514d8586452e8e385dc94ef032c53b5147840243f28a2c56d07713fbe030905520b60f5c82c4e378b56459a6e0c4cd1f6529ee01180130de20ef253bc467097d298602082450f4d238e96d94348c0b1c0c53d44fb879a18e227bc6b7057d0b3e45c87eb23690a06167828100c23f9c30284fa859f0a040308fe7059e45241f6914d0b4e452a167c281229a16ac88c428185020f341678a2f07b613da27dc06f121513de27b8a33220513de03281fd22290b3e1e6828107aa0f7c1ed8989059e465c8a342cf93120b3c8cb9142859f16948cb91448503018414080690a623fb41e882af1fc90a060308fef0c0a0a02164c4c31fd50a06030828107a23f94157890b0a4229a2157c3cd1312465a140c061079a3fb427b84fb050226242d28feb232e0e7a140c0611fc20f3453491191fd60abc24183d905920b3c71b88e305022982167c06101be3f7a164c06300c23f5c063817f14ee3f8a140c061059e37140328fdd00c63f5c6e08dc314a6015c14082c91fe60a8c2f742cf80c201947ee82731fbd0b269e793c9079600341c18381276a0b3c92142818bd20a049e793c9079600341c18381276a0b3c16492438e0e1da445b460580c21654257860522323faa003c83127924cac9e78007280d2a0e9218a82a5b30f4c83752938b7e19942eb524792321c3430f8910a487187c538523d8dbe1b4c28352358aae164a8bbc5bd0ba9404637f90108c0b12bc1e680cb22ee18141f091bf8986455a8d3c7eb0585181625783cd0196469a300c6050da618028d3c4c3229145f62b88f4aa2ef0f340348638a27f4a2489ec3d5250544661e68a2e94bf292c52f500b884e195a7d5c67b014e11f23b7c76f079529de1b581a694e70dfc20c49a792fe269c0e98a7694b722e4504c7eb057925b64b6870c9407074c33985dc91c3018403f808511c23f4422f905691b3236483249d3a40a41524dfc4af137d)) (q (ReplayFast.packedGroup 6 0x14a448a8a36940f1d3c7918a070cf238943768661141a22ca712c72b14ad283633087e313c9244e1ce8912940f287c503897312ce1bb43a787430cc20204042807f149a1cac45988cf109621c42268eb909423c6451b4a07943e259c3308ec9109e212c3f38a070cf23892503c6ed149a1cac4594849935a287c4b38661140e25cc764884b109e1f9c424888d1419389633089e49463198453a8a310cf227aa53ac6ed0e5a22ca518c6ed0cc222cc396895e941b1bb433088b30d7228344f2c07f010626145548a7e92bf01fc04189e51552257a506ca1f0cc223dc5164a07935a287c4b3874f0e861984040808500fe281c2dc84a1033a067c226884f0f8a28345188a7502c2253253ac967087a1d3c33c80af14e92aa60e9825494eb0204042807f09de13d47c98de725d642ea506c43d135a198426f8a0d0cf202bc52e80ff020223a252ec08500fe020c84a864f214128364a68aa91d69281e50f89670cc214a45188a5d1225245648a852f14192456286808500fe12ac1cb844d1092217427480ff1229244e286808500fe14bc50384ab072e1134424885d09d203fc4894a65945a25e252ec50d12ce1bb4330808500fe0e7422788491096217427186bb116528c6330808100fe020c51b867912d628c40e982550fca1f0c0cf8161127528b633c8a7492e7259c3a78661010a01fc0418a650cf225cc52e81d304aa1f7c3f2934f109a113c1c8839d145a13cc0408085098e133c2a48a44920b051c4824a1f8cc2287c76a8a7e9c0f06d40f84a1f8cc21ca44fec6ed1e0925ee29c8537140e0e744fe496794fe19844bd89670cf219ec7038a1e92f71984041807f03a609543f093490fce1bb415e86bd0e6d259e33089670cee25ec703ced50b7e227444688f69be70ac417948f783a223da6b7c4cf1f65352630781cf0ce63f0a631c88b0f9d2dc62708106968f06d40fa4b3b8cd61752587c6e10c052a0e899865894f71b8c17b43c786f20f1a4e3c1b3138d29de1ce916094d3198c336866b1ad128e633591830bae16fc6b746138c36184c3128dac946b0f6c4eb4a2f9a961a046a749c58c4e18546a4490b8c52189c6a2455581e21552482c4cf0ab923fe372884310731724018441986f610fc20c481386b60d6419393368d2306f46f9468f893648d227dc6770b96109432b44eb89d62ccc0e88b3a89d707340e78b4688bb1bfc2fe43b98d1e0344348439f845a0992140c0510151078e1f18445008203642418379143220b49e4882510aa0e8428984b283bb0de42418e770f0e4f241e141ad8346256c0d0410f8ce2175205fc063079a043c05f81ad03ba0f7c1ed8a3923090776031806120120f5c1e89007200238dc1dc41ad83ba018c05f81ad021e0f340f183db07c228bc618918683c7018405f806303ba06b41e6911903c6401a0eec5b300c602fc03081dd200e0f340d681e39862078a0eec10f017e018c0d683db07c2461c38d80bf021e0f8403183db09f6461a05fc1dd035a043c14083d507b60f8405f839f25f24aaa1cfd2f303b90a0605f81dd050206b4087845d09d616cc08780bf226206b40ee839f09f51c4e0b380aa873f0f34030871b25be0e7a275c3cd018e13ac801853a89d70f34030871b0a5a01a41cf857909424bdc9838a3488bb02fc0ee81ad021e0f3422e871309d614ea389c0c7200513ae1e680610e3628bc1cf445d83ba1174298891888bb02fc31281dd0a1a0a04071810f131223fc38688b910b611741e7848302de165403089050b0a41cc0c0881288bb077428686250e1a22fc41c898911fe0fc41cd8910817f07740d692f9017d05be26484e2817f05bc1e681dd035a043c14087130242242c8cb852d017e0f34032806125be40cc2f28a82817f04841e6919701c601842ef89c509d629dc22e907f09120dfc4c4806500c240cc46f836b0796419c418817f059602fa4e2c5b5138913ae1e68a7b232e13ac921875513123a9251ac06500c2242c51a85e525be40ca51aca3501fe2692485c06125be421a389c1dd14d214b40d681dd14d21c4c0b783910a1a018c47f8531121601a42bc850b098e138c42d887f0b3d29a61e6802300260ef40b781dd0a1a26244859247118222142cf4a5f8cd61aa20b7c10f03ba06b40b7898909d60f3453d8023002600849218ea5138a1d541dd867b03b230c41ec83db00ca0184515d18f206d27161b988de88bb008c009845d077526fe86d859e9363155c0a848e18d9a1b1c28541dd821e07741ed83df11c249c403282012455238671b83cd0196130c0ee810f07b60f541ef83cd2552465c157c0630a06032c06389be83bb043c03081dd07ae0f444d8906f055e0ee61e680cb018e018c01180130a0623841dc89bf9f26164a157c10f03ba0f441eb806113620abc83749b183ba38dc1e680cb097a2386031850322fa15e40348a2b0a1e145453442c9910a20720eec061021e0a041e680c703ba41c41e79085059238dc0d342c9945e16c427a8a2483bb01846fc8065206a375c0d683cd018e008c00982c9210a07740d181a71d4a0dcc1b5906905962dc41e6806500c61d3c8cb84ef137e236636a84a58dc60bea0eec3cd228a3d2c8cb41ad8502018446c81ad03ba0484091905a83bb06b4087806300c23ff41ef9180835b0a0446c8061021e0f3403181ad1ffa0f6c96f8f1a835b) (q (ReplayFast.packedGroup 6 0x1bcc93840b1809e02c29a6c1d326870a9415e533d89c225ea503c39d0cce1bac46788b114922134446844f048e281a3efc56906561f7a976d2ed0e6d4ce61938ea4a6334c646d2533583a60b0a999c66526653e6e2ae86cd0ea935a67cd873698170c9c1588345063d2f9e60586730ce22f9a605cc0b0cea35a2999c6690cce2f8a98dd2cf04a94c6628881011fa14c1e02780aaa607471c16052f79122224c3f9886125ee0b0297cc4950b713f464a28fd0a5ef1b0c27352f390c213a2973c33506bd4b7e0e482bca4ff023c13652718c1a1c2292ec6ed1d9d491e203804d081d490e158834f063948d618e818f02a147663de8816a3331ca42df8665232f4c842eb49b98e5216fc33289b8a31f1bfc3724f1f8e663c7a8c2c4950985460e37c8606a2c3531424a847c922702344898030a28f451469f85211639451628d851f15f944ce2cd933d0e0d44c69a68548a23315c41da84f2a1fb0cb475250df8dce1ba463d50db817e283a85dc02b005a08fc06894c4a0130334067900886af0a1c0c78356a17314447d5c66b1f5541fe15282c0a0f703fc15f50738dde1d5c3aa50698dbe17f2385c0ff0e153afe3328ebea0cf1bfc28050638dfe181a82ec6fb0a01415e396903b8dda497281bc4e7206721844485009847e00bca6250078dbe1b4c280500385ea40060c68fef81d205427e8d35514cb22e43f5885b14c93ef636184e49f6714349654a5b94b61c327d5c619146913de44388b111724d2427b870893932724a624f7d8d7e36c27bcc5bd0c1619ac9374f519136229c3544f238df614cc2804f1ba6920b0a78cc10101fe2ab2788c11f0a153c2601882b91e0b13643724efd89923ae49a884e29ddb03a42854ed59f0e22e2764c6df023603ca75dc11b1d6b13640794eb19faa0d920efc62103bd3abe00d81da9d5b186496a4ea58dde3ef2750c0cd034d3a7e99e870c9d373b6c9ab8dfa9d131a046c346a58b3e1a941b24e3b897614e42dc4e3780a611f2719c3b108f90b3e16792c09c234d2415f4deb8dce1bac6324dcf830a034a552c0ff02022a926d8c7291ea1263605f898c9adf143c2888d4498f30a7c7cf4b7191721c1a547c4e9231a0b0a544c1bd050a08fa53bc185034929d60db81da94931ca43328a4894cb139452ec6c3057d29363968eec949316fc7a84a378cd636c251ace430e1928c637a8c26945b19ac3318c78943f182c86f484182f62102506c04516e1000e06e8002927b19ac49e48c78302231a31fc0dd0c7d23de33588f6940f199453b49f7894228d21cfc679073d27d6072931893df00fc97349eb87c249fa4eac17d13a924a62b3892892cb1bc44b249e5892246623ebc0d90fad27661958f78919709ec465427f830609fa462c035118921262b48848920b1594482441989021062347c1910d1d26c60c889b093a315d47d545418ada15024bdc66522c1064e0c989ee92e7182c8c1496f8ad23c8a4b5c18b1b9d22b606a88ac8a8f02040428eb11d5a020c75094551d36530c75d86d90da2151a4b3c7310e660554016872f02a6033ca62818f00e9008e39780c900c6008c39880cb298a01949f580748aab06442aa49638a5a42e203ec75700f9257e0c88e88929b0a146f54915886e10d42678913870a13ca427c6bf0a9121260a3855e8fbf051c2ae86e3266d1f0604080831db51e3e24f828901a5151e2f48607151111369a582be862b26b43ef89ad12ce1984042807f010619e42a3872b062a25bc524884903a60e7412a878f089d0c564d683150a8e1134396867912ce10f4042807f0aae1f040578e32909319e4330807f010625bc5248a2703a63c24424478f8fce213a2a3c9ad0dda19843c789ad062a151c50f89670cc23b244b9819f0cc226b44b3807f010a113c4248679087a02bc52e899f073a24ec07b89009093021403f866112ce113c1c88a1f1d9225cc3a7852909e9151e3768661010201fc4fc85470fbe19e442487370f8a1f9c7be81611241212633089670a8e1f7c33c874f010a01fc22681911d122534227839114fe0e742798a408fbf287c5474547943e15e44b386ed0cc20204042807f0fbe19e4516884911662324425934f1d92113c2a3897307220e7452689151ade28da424c679010201fc041872b0e5a29344f581471d3e097470847df943e2a3c4fc8a1f0af2259c37686610102021403f87df1efa299442488b31192212c9a78ec9089e151c4b98391073a25bc4b585291add2126330872b0e5a11344b7814712bd1f7e2bc86ed0cc2020404287df0fce1f8c9a7873714ea151c2268a570f83051c4f9444d810202140418eaf0c9e3a7a18ac9ad10921f045038a1f0cc20204041844d13ee274433c82a712c63c4418a444d943e259c3a787430cc2021403f897b1d9211344b984a10b72245433c891292f7213c42587e71461244e50f89670e9e1d0c330808500fe3b24227844d12e612842dc8529122627644b58a750fc63df23e0c9670dda1d3c3a186610102021403f89e50f82113c22684a1095616e42868529122625ec49d8a3b1dfa05823e0c7c10cf219844a6496380fe020c4b18aa913e927963e08679143e259c33089731d92253642787e713c91f0650f89670cc2253450689731d921f047614a0d92ce1d3c3a186610102021403f89150b72128422687c102c1245650f89670cc2) (ReplayFast.packedGroup 6 0x36340e986730dd222cc9d587e3196a43bc95b533381264ccc5cd85bf0cca1ca4374907aa667073c374861d233141ee459888f11ed281e44689728127024c6d98093140e1d643778729266653bc63e86ed116221746c98b29291e360c6b4c57328613486152907a812753bca0586e9140e0bcca78809327c6305c6b48cc481271d643328d210cca1ba4458934910ba526ca7982a50126074c7cf54f395ca523c657549b97fe2c6c6bc81d3293553c6374875919062e946368ad90cca34846338513039e50048cc839b0c12203c62754ef940e1d64377832b028e15a44b784d512d2163c2b093d908c605d2999c66113c24ccaa04c1d3281124c630e8930a9cf471c47b54318a5a3d2aa07c62d101d4f6621a801b29093e7e0e88ba4940f5374a059431140e346c5f3940e9a431bec37485730a5a4f6438e83910c124e6a503d43129ba3484a7386e917ce502c5038beb182e104c4818391073a505c5fb4a078dd22f9ca05829b140e35d4256861d1f3d281e374940b17ce22cc44785bf11ee1ba4a058c590826240c5038391282e319aa73d4dd286234845f394e69a432f9c374940b1a162f4c68a8d210826240c5038391282e343aa76c4ad137d50c6a6e940b287250c468d940f981e31f414d940ea9d7144c07f88b1263e21747de50ef842e0ac418e833521dd534614f94d0a9cb14cc39154d18c3a1aaa356c41105361ba439b87e704ae023c95b88b3111e25ec320839129a21ab2a18d4e50dd250e4a6e940b29ce53ac5638ba511622174a188bdd0fba523c5fb54eba9ba50e4a7294e98dd2502c9b254e78dd2502c9b28bfea8af205ca2b54e58dd22f4c6908c430c3a4dfa8bdc12122f5538e2df8644a9c3346c9b28c0ea9bf536c52754dd92de16440d351cb8e66472c9e9539b8e524e6aa6dc7e711255366395872917f5535e15281d329ab435c527413982721aba40dc81b06bd534e45486aea9a3128423a5431895e50c2a67c39b0c3613249ce4fd586c23f5415f4d8f9b1e2fec2ee888d0fc153362e186f70d02079c2f544b5896a034aa64c4e720662522a61c1d301cd4d465fd81d326a1312e209844897b7325c5ed8d691895523607f948ca9833e1c41b83f0a6e7104c1ce816f1dfa217c096889926e64cdaa5fc2ff04912f260e78bc8a97b1ba48cc54bb873a05bc81985dc951f03fc54754b7851a278aa5ac2a50f5d4e36394938c90371dc440d54b38a2e3122a57c1a7019e13029b2d3650e6d52b614c86aaa957135c37254a9892a10daa53d37910591ab614d86ac8a8b4d3c2a254a5a90a52860288174a93f0b6c18e4fa9a66e3ea418f549d85361aaaa4dc0ff058552663948db8a92f126c21a54938e52221aa48c8bf112e17aaa47c0ff25755236152931ea91706bc3b287d91c91521e28c9108a6ab500c65c4c21a24230827bec84b10bd150e3949402889f104c224844f0b2e091c7be8542a67f4cfc9aa5485815a05d2a12c3452849363639587291b19502e394940aa9073be43f982bd0d7a1adc76754818d7a0af2a3fc5110a2a146457d547d9afa146c69b547b9afa147c5895479893e181a930c087011a031493048f9817e23e200ec089003a518aa3bd451063951b601081c7045e034aa29d46d28a551d6044802727a5330e37a86f3198551ce25684af188951c6395872918d151be25686a8a8db032411c54698656069c0c4831e946b1b9c51a5463863e0c840459450a8c302240458320a8b303040d3545386565144018814327a5514615b82b900614c7e376931ea89f0a6c60a544b8e561ca46cc4ef991863be28b0d16108f55126464934f258d51161c28434a873198c9f154378fba130aa18c51d137d297652e8544a85f198c3378bfa97cf198c5f354258e0637caa11c50d09e950760e682bca83304b496354178ae64f6626693d8a82704b42a4541190320d923f0c29b06561f8440c92b7042e4b9c18e540f8dda4ffaa06c10102bd502e3958d9aa8131bb445987e304aa023c0ba5405839a4d0aa01c6f524b95006395938aa7ff221c40b8364a0bb133482e53f78dea3312708ce110d621af497453f5a5aa22e43608a08a7e3074c30c866f22ea280c9f5c6b721ad35a60e98d68a7cb074416153e3982e19cc6d953dd8dda1efc3e293490e6e1af415f53c383a64f0a82ec52d20b94f6629684ec929f4d244a753d783a64eaa9e9d337063e0a1c11c4e118dce38429e8c6e7224233029e6c6e71d9d3ba63738ee8a78b1b8418e4ecd9d9a4d529e1c8b1111a4ef69dc85da889b0a9407b844d02c5077e5db86f503bd384692e88b10d6e38429dcc39109e54ece95c82c2a7630ac41a6831ca75f159426793ad80a613ca9d5c6ed1ad14ea63768886a74f074476553a58cca45b44a4539f8ce6221a9cec94911e723cc448539ba64225229ccc0ff09c94e0e3f99382a72b143c1cd84e293c31ccc4f0538d8cd2233a9c5c4c91f314e261ce8f86a70b073c96a53838d6e0af2884c0ff1fa143fe87a91090bd243fa9c0c51119654dfe0e99198a6fb03e456c53758d8e1b2c2fe5373842e3afa962d2c509d14bce979889085e70ac44d783450dfa0bf434882f2940f1ca4503536d854a1bdc3b45367a38e0b0a9b2c81f28ad4d8e2ac86e49f331bac7cc4a9f81fe2a7a7cdc7330656051c7cd5359811e05929abc1cd05854d4686b85daa4e3)))) (q (q (ReplayFast.packedGroup 6 0x50e46c781d318d1214e9f48852916b1be43ab85390c5a1c7220fc32b28ea024c0a393d30042034c20f85871091150e1cd8d2a89db0cac973831e889f12dc06943498ae613ba0efc9b3258d024e0ef8da503be36cc2a185732172024c15889bc8127113c45a857328720caca3a809303be1ccc1a489af099a25940e28acf0a1a451427683ab0766514a567c7290dce31f460787371d9e07349c14349889e15cca1c80930e52077c26689bd0a3e2b741a48ad2937b077c4de8092889f024c0ef844f18fa360c8848b28937b1ca4607866927a122d604981df116a1ca44de4acb8a3e2ca24dec6e729c1150e04981df0a8622d63348c0e8a87113c3738c7d181e0734a41444f8a22147c58643499c32500a049c1df012636d20efc1df1b4e0d24371844f0ae638642a1444f937a113c0ef834905622b2c22788b503be345a565c6650e52299c9eb8ca4937b2b2c45a444f916a077c1a482b1089e19943949354889f2b3c45a41df86921b8c5d785731c320d240ef8baf137a300c22782b1054650e43748ef90fe60af40e994d91769113e2b986e30656051c79b85610936113a601c9bd175e15cc0ef83490dc6024c9698c1529324ef25d7c1df116a2ebc2888d88975f0d2415881df137a2ebc60b940b0ce64f5c6624baf8692077c45a86e31e6e15e415893f71d9926f664181df86920ac43718baf22b6300c4de85bf0cca077a601d15b175e0d2415885430a222fdc332872927ae32ba2a1d15b175e0d2415882a31806150c5db4c038cca1ca46014acf86920ac4567515b975e2b2e1a482b1174a309c37a8aca8a8719942a14e198a1a13ba567c6650e521ba45674d8d8e520a8c601c6e929852ebe5d788b506921b8c0498c19137b15cc4de4baf812632124dec5bf0cca1ca437493c2889f15cc279817508be24521a4c44f180e2ebc22789bd1c3213341a48d8d0ae650e49de4baf9c3215cc4de844f175e4adc6c68c030ce6456a9a8c72928914ade2278c071c3213343328729137a15cc9de52b5a7d6175a8adc4cd2779448637f86e51073171c41c4e19889e369c45a89bd089e3862533c6650e521ba40e988b1269222345334e198cca1ca43748d7d180e22c49a4888d25692ebe378832b099e051c8e58703175d30866108bae9a2f2fb428c8abc95770eb427949bd889e31d24bdc0531c31113e22793852242147c597444fa70a448428f844f15761cac4de8573158e199428686e903a622c4446940912f52ed6a018bb495ab19cc9de4acb8b7e199468b444fa70a448428f8aaf15aa16fc33293852242147c28d850d15761cac37489bd0ae6133456484ed271a1f741c8884d10e222c4565888d089e176a890cabb0e564e147d5c6e91f552b3e8908c26957726f42b990b915760d246cd8acf28724e142df81d10c4231c663885d6959f2aeca1c8349270a2e646348acf0a3e4ada55dc32b137a133455d87030de2472c0a3940b22b615cca1793bd17fd456e19584cd0e061bc48e5814718d93086195814712de0c7c9e985910b1e0d34010915a975f0cac0a393d912dd2aee9c289bd18424f8ca17935129b22ebc55d86f50a3e49729a8d3e3099a15cc9de84f30d721af4394839126a1435e86b897a984326f49c28c2127c70cac9f14c2197322b3c28f8c20a70b024c45a946927094ef637493bca8d31cac266857325a61ba4a348c84a77b074c9de88b0a8d322c40e893bd911a4d2415e86c1277950261c884f4a70b22d42b980930dd24e141a48c6b17fa36640e98f4b0a5634ec3119198a70b50240eb88b50ae6024c18084cd1e9651a4279852b028e378c69d8b19270a01bc80e5409916a1bc4049832b099a1c0c8e581471b394f8e482814727b316447d4538583a231aa85cc50d1e95293e2958f4a9493014c66f49bd916a1b9c52790b91492502c4de8d9b190622c442e948f165d26f628893850c423e7c4de53858a224ade30c81cf137929265248349865651d41a450b98cca4f8a527ca4f1169345e3109384949322d43738a49281642e4527c6e717ee3624633862126fd292645a86e7149e14445248c1727c6345c6414a49916a293c288832b028e4cdc10b86e70e5219945248411109246fe2bc8090949f0cac0a39337042e343c5fb8d89149e319c0e991be916b024c6da80931b52024c95b8c188693051c99b88b527a61a441958147266e071418f834912de163ca3652b7a56e024c96982a30dd25264a618c84a56f4adc04992d327b21ba4a4c8c851b3a22c442e948f16614f6696994990656051c2b49337042e5024642534d990a4d34663533d83123ea2999c4d720414b4e339866518294ade0498d8aa56b1ba433981d3266a4cf4a4151bf8c32537c95b50ef8dc21172610c6730dd2308468bc1d329053086a388c2098e3223c8df49bd937a1c32533c97b14c713841614a4f8ce619945f949bda5a6293a2a2c5450fd10bce1ce839b1a4d039e44987d32569024e07380931b49039e04986e92666300c3398c7103a6345c1798cb5054a26f45318d8d01cd298e1958733028e15a44b7858f0b224f643d849bd81264ccc6388d1705e632d460181d30ce626f46c682a50dd2039a4decd1705e6024c9998c711806051c1958cb5054a074c3398a6314ce25bc4de859101a60af41a387ef06421f8c10b829904a1345ea6e80932666345c6018c710656) (q (ReplayFast.packedGroup 6 0x4eda003c05b000d11de0fe90c688eb11dc3a78474a77b010c1ee83790ba613841d253ab87ce00ec038539f9d6250d29cec6e9273d487e374921ea71b1984458538b8a621c729c2c10128694e0e9ae937fa69650d25bacb750e114dee07b92e8a6a7132407c84e526a64d726b9c6630cda35ca8c0d13720b604848c053738cb22534303536f810e023423d5355811202342b0534d8236141a999c11b05ed4c8e6528d0ca5cf1b8c7b64ba98daa1b5c079401d8656022404580c101862ea400e4a638ad2298a2fdc5fb0dc93a4626484e694c7298c2b08e910322034a969c7010c054ade21c8074a48f06141aa4cc7998e348a920c0310286518a91cc7032955354e28f8d5284a3086c1284f218b0a3c823b3cdbf0ece25728e7c72d0e5233f28ccc72b0e5a33ba782c6ff1e09456e044808b266d41ee046907aa193065c18f50bfa17e48e4868824723bd42fe85f8243049a432285fd0bf048a473a8a5c337184d23560a288d492c313544b051458f62157a884c29504291d9e9b78767048a36ea3ebc0410fad43b66058304a173063c1aa507b870a00c278dc4330936140a143c287047d3be6017802b0e620d549bd80cf1d9f532c03a4ead871610ca71dd05b24a2080490b4deb8dda37aa70cc28b03e5331e67f8337198d36662b484dd028a3664a4b85609b3315a4531855d086a05149934141828215726c7c701194a1b926c6c03700e12f9e0e68e9a94972f9c80e8a4b237135360e6820e9a3f07346fd4d17a4a247a412192409a270b642834d1187b20fbc82a4d0d8e063c12652c2b3194930fe16c86e497cf30fc5f34d01893212f2652c2b500613256184821898d3062c0d34c41828a158261fc20703f640b261dd05f24a6080490d4c218ae6134c2774c13980651fca3e424f814e093a526c6ed1499300e6a88d8b0a1e36a25fdc33715d52f9e9008a4b20812f6e08e8f72974315bc83948ab91564804102904094cf15d47454a638ad2156a1c7c4d7071d272638d928291ab13742ae48ab8406083481646ad853e22aa20fc34711a9101e33c872f0ade256a117c093033e2724a1c84070d5a08bc5f9841f28161ba45d088b126922b0c07f93e4845f08bc3568a631b12320c0e993f109c224f2531c093045e101c20f940b28721c0c3568d8914c650e45ed4a638a1a1ba461f8d1f03a61d5c38e8609137b22c4991934914c51ab6a1c822f0d5a2e2453385bf0c32319c0e98ead0d6e5352356c5bf080e50e4117841f28161ba404989bd0d5a1c0c28687570e3a18243748f9f233126f6117840728721c0c20f940b012626f4691841f29d12f6e3749364937b143437487570e3a18249bf93651885107e158841e880f27244de822f080e2e265fb8519158d101e4de822f2872101c5c44bd7959a14846234b899b1214645974407880e299e28c8a6715b1101e30c8406956b2e2428a851915692e265eb8521157126f6a1c8b891832526437489bc976b452c15e4baf8a0e06542804af1881e491c9854acf828e15824e4c989012508be0498989045d26ce60981d318fd1f862df8642845f1f84117940b1f551f863f0809292b31ca46c44543873a150a117c22f12b2024c3f0944b25a60ac437489b31392367426488cf10c2139407f8b309393512c96986e9174626f639b87f3269926cea2592d317ea31949eb8cac92b3024c195856f0e6641cc33082b10dae1f844ac819f281626cc4de8d8892b3024c15885310fc20cac2b7873320e619840cf87570dae1c7430482a3136627245678959099236349ce839b17b925664ac8bfe959f31b4264939d0736313a4e4c60918ce0744a6a49bd9b3613245d749b38eae14e4876495983a62b3c0e9872927563252203cc6729ae32ba117c6e9012608bc20387e112b2512c4d98d731b320e740b7885d17ce22c24d9c22f080e256404987e1065626f24acc22f080e362a3f0c58512dd101e049856f06561ccc33e9072845f08bc20384ed833e024a203d49925a61ba40498c211b16101c68f8d99110e2324a008817269e0e441cd8d4d09761f84a2784ec8fc315bc0968eb90822059c23a44078b7e526496986e9080e1ab683d8ba2880f30846c5949925a6024c20387e109921ab23f0cd8b184231ac0e98c6b16321f8407f8f1a880f1ba46898c4112b2132429784bb26fe3e643048391080d256668994cf1a0108be049819f1842502c4ac8b8915e208bc049807d03ae1d5c37d85310e3a1824399832b0ade50e437785b90336162c5da89c902ce11d41c8938b13652bc6049807d03ae1d5c37d85310e3a1824a1c86ef15e208be04985ab045d2bc6049856f06561ccc2dc819b0b1627245da816708ea0e444a48891111a21840b78af117b62ffa578cbc918762bc407f910497b70a64a084bb5a8ea0c7c9e9933705b60714a364baf8dd23e641cd8bda936726cc6884b89a226024a4acc0930a6225646868bf30536075c0e791de92b3024c3ab86fb0a621c743048bae845f024c0cd81d70a621d5c195856f0e6641cc37794751c7616e48b3895900f2113c5c48467069a0c7411780552666514a5d7cbf70dd2073c8cc4acf8736435a4decd9d26e635da438c1cf172d1ab660c8d2329324b4c37480930ade0a6c20f8d9d271a221c438881709da04b42a486ad03a6321220fc0930656051c18f9337050e066c20f49b397f6) (ReplayFast.packedGroup 6 0x3f367e69019049a40e2a81c02d09b63aa4a81855aaa6f1884a9b54638652518c1149476a8c700c40a69462aa9708b4194951d815609aaa40ce0129023edaa6dc67304ae536c2ed5509893a0be28bad17518c92a6656d8101153152061ed8fa2a74f18643088c76a56b06247b65175873a315a504ca090d821762876c67125693fbe06e80db1e91044e07181129d071bbc31c8f6e9c4f07445c347758dea1dd49a14dcd88be3a9a637cc7b039e2e8a5cdcc6f039e2e6a3c5c0530f160ef26e4c1d1039a3002491c66b22e9114633884511246177262dc6c1057930ae377863098075424038433d8dde18e207dd4812a9603ec28c851f024e1d343788749067a33eca148c031856316c4cf826d0de213ac07b887098b701e467d86ef033e55b41848f6f1c4e100c7b181e31eb530ae3788d7b03a23172601c0792ac6547219ed4812a9603ec28c851f024e1bbc3788de106120cf40cf8d7c9687051c605433daa96520409381231b92378428680fb0a32147c36386cd0a02061c37783090de20cf45a18c5d0b0a316c7f790ed1b9a04bc615433d8de203dc5bc40fb824e048c37786f12aa64e9caab8c0318ca36040e880fb1d060cf4a8e8de91ba2075c02981db005e06dc47e83beaa3b4c2ca14804d1da10cf61ae86f10dde31946c081d10e9a558c6f08dd1060a0dac1628de5067a059ca2f8dcd2a3a376219ecddd04ea1bc43778c651b0207446e881d7048205643a5874d0e9205d46de8269025a035c10b80971d361e0c404833caac733eca148e151dc2100c76c81e31da53a0e377830929f23a0a9d3c6ef0de2067cab6830909c237846328d8128524e9aaa9d5632aa555b6377819f06123dbc7ac8e811bc15206aa5956d0dde2b5c3788b1109c22c9c992c1d10cd6177444987f329024c92ab6cad92a962ca40e89568aad719fc78055698cd64ad2ab3c459092a12faa9ec6732a79559611689aeaac71bbc28c80ff01f22d32ab0c82b10451426241850928d1557e22f83beaabb1034207955b88d23a9aaacc17f205d4eae2de926ea73703749d54da38cca4e6a5bac6f516e935be6c08d6f1b4534fe28a95589a6334fc6b78d30aab3146c6bd55578dde144c07f8c72aaab1b1c366818b030e1412aa9c6ef0de2319458880f716ed55465bb80ff169923c63a5874d0de223ac478554f8c163612aa5c61d2a961bbc3138c7b01fe2c9aaa6c6ef1b59552e37786f10c3a189c6c0544b808a512aaa4c70105f5551e33c85c50cb155160c281a2aa872a346a6554190fa1fa29ebd3d72579397e37883311cbd54fe1c58553298954f60e992b493932724954553b9f0e2dc2a9cc22906452bce00c8af2aa6f074495a55358e5622c2991d3230061534ea6985dca417109c42450c9832243228e2c4d51d5928ae51591c5040207f48f151c5a38a081c9055533805e009c0108019065651daa98c6f10e6215943aa552f8ac615bc0a8552d8e9e1d4c134482786f6106c41383a2aa5701240565529977e07445c855279d9e0e1403a53638e664d8c99b55258dea262aa91c679045a0c8418e86e101de26c432e54c7893e531aa90c57309e5507e0458289283d547e144823eaa3b085c096830f06423392a8cd51923d6494c0fd921aaa335464a8dc20903fe4802a8cd1d3040646e2a8bc6eb110d36b63138dacaa2b07340e78c7a971f2e3c61281cd17652e3e0e881cf171d36b630e86151b59544e01a8096aa2347b411b4e73831e0c64739550f8936279aa86c53d02a1542e2f886e4aa131dfc4328522aa0f0dfc24483c4aa0b00d40385445892a5112a80c0172a010c4e1558312aa0706440a75501805a0eeaa7fc3310cf22e82a7ec40309862854262849508f553ee0de828503e153e60c381a6a9ef0e14a4b54f5884e3aa2a79c28d03ed4be62c392f90ab553c6193855d0ac2126c1c2841f28c54fd628c93cca56b4fd435992b4a7eb4fd438454ef8c3a2f8a9c5c7572715539637d94e4a9d303e427454e38b8e180a911c6190cd61ba491186b30d62465aa70c6df0aba15841c69496a9bf126c21954dd8dc61b5c282487790ee2af42888ab897db2fd46028513158921de28f851917d915fe2bf8137272221daa6cc72f0cee3a92a6bc4d90a0d4f0e2df888f11324f0c2eb4f519ea2190aa6ac7cb0a01533e22c84c0a9871d5c29c871ca9732d2c28054ab8466089404953bf830a02249df549b830a053a46ec17311b951fe0df81f4a8fb06048175475891e2862a38c4831431041e3d19379020d51b6045828501a551a6244837f0785071611d8237038a195aa29c0e91361513e24a8459015e02ac00d804f073e10d23ccc0370f310da61b783690ea9045e0c08116a8970de41e884e10741512632994b8a887125422c80ab003610caa17c5c51e01240e3368902a823051c371831ea8134d2c0af540386560c7a9f8c10123694fae28f937aa7cb0f549554ecd8a223b329f1c0c703454f6681685e920a9459e2999166a7874f0c0e493d7842e099276fc3291dbd4f4e780822d27893c0633c8f00a7a31c6c8b34a21851247b451040038906000a9c5c6fb2715299e0538a668fc319943f04acf8ad22b3a9e1c66529c525263328948873f0ca41cf49ef81ae27ba494c67712513c862b18f2091ab15a446a4fa78aca3e9a86fc6ed21bd3be63998ef8a76f1b9ca2150c780b6))) (q (ReplayFast.packedGroup 6 0x17684b9301212638ac7e4802b01d603b47078e0b041a42a484c82e103ea17dca85400f804a007c03680d3001e426c0c9909300ba03a48478081017a009423f81e9213e56d4855833b093e127485190a7214205f4ac68f8083d356647e480db212d003e0c9909300ba03a4847808101d602f4070802b066a05ec00781d904fe4e84166847f093e12743ca909f214e428420a853f13aa0dfc18781e908390b360078193212603b407580251c1e382c16685ef215201b410295a11f910b3634b800e858f531421a85670ab909fe00780e9211e05ec04080bd0326424c02e81d90f66009400f806d04f711fc06941d9803e009403695b301a61264851400f81d2423c0c99093003e009403690ab001e56cc06990a3092e125484f90a7214214fc0ec41e98c7609ec84a41d9a33e56b413f400fa15603a4847817b0326424c02e8081017a382470681d92b5650ec9e7876d2792427c2f48f5d13ca0f2c84e83cd001e0e0c1c081e9059a0b1c03d90990ed23f2445b83df07c201bc38390a521521c6c59641d98dfe42ac074908f02f60cd40c9909300ba03b407580170056383c70586e50b8a09ec84a832503660c3c17488cb0482076484881cf19ed0ba604080bd27c256aca2d427b847e286c11c4193ab16064a139c02b03e502f613982e9022a0ad405e8e0f1c160a0c13d90ab212a194468642e984e609bc0c9c02b03e102f6139826f005607c413980bd21560a0c08a40bd84e609bc070802b2b76126424f849d2146427c85390a1017a07e4162958d0326423408b932d28d1064e015827304de02f40fc8e0f1c1603a407682ef05d2426c51095b8817b56ec84f849d21420dfc24f90a70932428c13980bd01c200b400b801f004a383c70585df0bea42a41ec83c5105a4e440c9830b28a227542fd80f1211d064eadd85df093a428424f90a7213e09cc13780e1005601b411f909504f6426c1ad8193058a231c84655bb84de007c012806d01a517ee2fc85fa84e7424c1399096ab7309ec84a4487890e0a0c9e74e1d9c3a56de84995b5a602425a70ec03b06f212441e885df078a20d43c093c900be143484b80db040e01c4848913b27460b8484d94fb1c3a567c84a4007800e0f0aad9c0dd210556c61e7826680db420c03690930402425aad7d1ed047d561622984bea18f036c841d5991f910456ac1909a80db01b484680cd022a3f2498580192b1607c208ac06d211a033484c95b105c2381a036c0cd022a0b14acc8fc900da01bcad88185031646b484190a70bbe427c08b848f2b5d045606681f1003206d498595b11f9101b60668fc900da46b4ad8406d80da061c846406dab6642a42fa90ab213e12447e4806d1f9203340f881b52b6101b684f90ab0bbe05dc16281150f5620d41e483cb00da002400690c7050609f4ac2909aab673f241069096ab6342441039096ab5f1eac41a83c8ab5b21e441855ab8922427aa58c3ff296156a600490950796177c8ff55a7858a07c2a9fc553150654faac2d5852129566e240837b08355666acc90a92852566aaccd599212650a484881fb212d569684682e92135568e0c0817d211a3a4c84755a180c2034aacfc08304f64f3a818c843206156763509096ab3742441049096ab335664855828d0bea22bc0f95599a12e01e420195978d42428aacac40300f1564e00b932eab231a9c84b558f809a4c2aac6c3db07ae0f3c7e490a51bc64272ac5c2e12131562624883c8ab0f126ca9f5585a9f6560e16d9098ab031a7c8545301840607ec10090a921223f243509301214551162299444aaff1a8485550b18616392270ece93211e05ec70e909a9ebb17a41bc8491079517ce7ae850a8bdf17cc2f75085a10a41c41ed92a8a10b0f3c1ea908499d71ca46754beb8ce619c45f54d7b8a32147c6bd50ad9982346c19b8cf697f72b945fd8af498774b046604bed9db23b442228e14972f0ca461d4b399672091c12190b0967342b4122916490ef21dc5f64b33a28a2c4a55ccca51ed92a5e54b8ab9167203fc5994ab981ee03e45cb4a9795722a5c0808aae828315a40a04ceb8e561cb4675557d8aea11ca8a9d15322854546abe91510886428aabec445087e4282abdc0ff18a555e66f4955f1be155deabb8f68a48b0354922555f80a21bc41c2955eaaef03ec72c55759bf203ec6e1557386123db2ab8c6ef06023dba9bed065000e00341e14c3b8646063c18e48ab915630ea8a2cf1926fa2d3a80bc1c9073d40162c9914501a528ae077814e83ff28ac0ff9005202e28ac0ff9005203555be27083d115f140ae6578ce7066e343a0ffca2b0412082c0ff902aa02f080c80b556d8e5a334aa87c3db079e41d222dc45b0a96543aab1c019005e0ef29a8c66726a1463e266918e8aef168c2bb5557895a167a971c101263d46de07b8e108223189c08851458e620314060808d011245128adc247048a43e24ebc32722b5234633c88d093731ba44dc48138cf64b8a341c32d064e000220bc60907c2275a088c41702221824060938b034d0446304915f022204a4125868282230304061860922be022c044955310261b5c1b58110a00b0814106820b236d3f3e158915a9f9b022c04482b106453f2e7e690051f96090c7e75005848a091c80d4b0f8dae2c3a7fcd0051ff1554e0458089203140e6045808906520c8280cc3270641) (q (ReplayFast.packedGroup 6 0x42ae6ce812f171936e66db86811b7142a6531842d01a605062c88140a14f17142e4823e857703ac15d50a58cba195c14486969ebb16cc25e4b399eba2ce485750a38c2a5332850c2a70581427e0e8936711ed0bd617a82f7051607620fcc28b03f1190e14f925283bf104c0ef8642a13b14b49ad509b8cda53b2797c6eb1e5d426633b89e0a12f1bd484ac6e727d926f60e8866b0dd626f2849c1d12119424626a8f3aa11b1bb44598737111e1fcc846508f8ce6074c44587eb211b316c2eb5083852a1b7ca7a50798dda53aa805c61b0c3235427fec3ff09892ed61538bb49f9317d4a794f818c1a1bcc9f9483b893620ea0aac14f02aa06442ad4f5d811e2ce48b1824d22e53ad61ce8c469c631d6c4b44e2b892a10ca3ccc0e50f31387602781749c1f22c435c85d49c1b19e487e4e0b8ce2199c6d949c583a218849d946138c2627122c4c5890281382633b900a847b00bc11b823d051213ea701c5111dd135362e682949a1b19e4116832904d530fe60589af068a03a48ff82fa97530e740874b458d724b52596c74508f9288607b939e93cb1ad43588f2e93ab1adc3598d9318da270e0e894e7057925f626b85069197171c2fe48c785323532454c66b2a6d206e037905e8d57206c355483b870a53123f6c6912a911ee607c80ff16891e5624a8459086d1dbe046849b231117de2fb8245048e475c22291dc8bef17dc1269233088a48da2fbd1c9088a4732138c27121a6430412190ca8bdf12ec982441da302107487481271ff9107609281231fc110565808b030a222c221e2d08507ce41e21c1c75906e90d6e335860b0b7a1aa445485d486770a949bd42ef8cea025498d42eb8fda5012174c679045a1972166c0310b9a08d414ac4271c710a1633b867b012509fe2b980a3076a11ea127c67b049d09ee2428183107509ce147919084e309c491d824723c509c6126824523a107a6028907a83670ee434b849d0cb9045e043832b0146490208ac42101c319dc74c405b892a07a2007d09700b6425c070828d2156565c070828d2156425cacc8fc9001e081c848820d215242641ff83f5213e429484e8e1d022d003e070828d2156425cac0909f001e425cacc8fc9040e4244036c1b52079003eacc8fc9001e038414690ab01a2425c10390912132045c38d85b3262612f2007c0e1051a42ac142909501060a2c84d826f01a2425c2f881eb00da42840f4909d06f2003a036d0ab212a020c1bf800f8bbe124486395991f920164007806d1c1e382c1039091213240f484e83d51c3a0f1485293c9022a4f3c0bf908c81c3019484b90c72b323f2402c806d0366428c9e090a1010a427c244837f041a081c0709091213242ac8d693a31c0e0b8413b85df213642340bf876e836706ccac890a88367425c0d985f52afd06ce84f909700da56740f981b312f907a61fa958483b306fc0f941bd89060f3c71841b3a1561274850849f214e56341bf808500be56cc23f81bd212a09c49c395a30302060cad24117892209dc86381b3212a020c08b90a507be4e8c5a3909b05c2423489d817f26f906ce8ff8117a602424a08ac11f09f213fc61f40e1a12e42a424c806d2b323f241009093051a17d44be40bd893252c205cc67904d901761f09014801f427c02e908f001e123c2448483214e4284851855725dd003e84b800f00b702e4849400fab323f2408a85df001e423402d80e1212e431c05e8285212a020c145909b02fe4f3c9e4805d211e03c4077909f1c1e382c1e486ff07c206ca08ac0e1212e431c007908d0516426c0bf8285212a020c13f40e1822e427c007908d01c200acacc8fc907b609cc2ef83c910624cac0f882c5138604520d9c6e50be242a20c9c5950965045e08b90a7003e00945a590a2822f00ac0c9909303b20a2cad3819321260764145800f211a060484f805d211e03c407780bd01c200ac7078e0b022e1eac41a81b3276a020c0428009212a42841e583190bbe2a240fc865505d61b920d9c02b0366177c0f941d9a136427c070800f211a076408b87ab106a4eec0c990930302016c05e81e9276a567cad441d98326424c162800f0af2017484780f1005644fc0fa4193a12e02e6100908280bb009484b805d003e01b486380d303b242ac007908d02f2020484f805b017a11fc24e84990f2a4284851883506fe56341e1405da18e076485581932126003c0968ba9211a05e484f80e100da0a3c144909b212a0b2c187805d052a04f424784830a7a429c851941b09b202e20ecc1932b6d06ce84f800f211a038400f802500da56cc06990a3092e125485388c72141064e0f4812d03b2064c01581b30529064e84f800f00561244855828d032607e20ecc02b03b20a2cac181f083b307a42ef909b03b242a42f885f504f6427c8558491052b003c846808102f2038405e93b484f7427c8558491001e42340bc808100b602f4070802d00560b1484b90c703e253eca2d879501a242549c88835061e04f429e8a83298a42841bf83ca83b304b4007801f004a01b430482cd051a09ec007812d0c120b3414681d9211a05e4040805b017a1ecc99582950f190b365d490ef0bfa1b7c07942958056569a13fc0bd01c200ac9da81b3858a07d20c9c2b51d6901763dc875f28d606cc16588cb052a380a007c00f00ba42ac1469093002e425c100930b1f91) (ReplayFast.packedGroup 6 0xb4a654da3814e19ec8b046759b4635ac33a8c0c9b4719cc3388be89af3074430e8bb49a2b18748494cefa31a495a5baccef16ea52cc62e4cef95922b442878acc985b1cac3968c2c96f31ba4335926696eb14742898c4696b31ba46d14b338322054a52ec29f0dd219ac9ff49e58cd622c24a0c0ff15011dde37a928a89ef1b9c27b46a38a22495a2e8d36129f90c061968331060206a22a2c61f0ce225021afc50d1e96304a189c66314690c064f283310a8a2ccc351830106be26242e88e1106260cdc1558a5d0fee205c45c93b686270cdc5a78c6d025e1ddc18947b9893a10ca2e8c98915550d7e351854506020cdc1558b3313ca0cc41af8c85057e1fa49fe90ab06250d7e351854506022794194919906621b9c2e88625066e2d3c636812f0626201c3ff8737102e0d7a312c33716e9174619b82ab1fa90c0635189e5065246645998b5919fe1bd41808c35054a4a2c98f85d10c4a334a2e8c7dd18710c062a286a306520cc4599832d0f722d6467f89e51bd60c0437a9199229640ac6778b5d054a13248da928b25c61fa43b485d121590c06599832916b20cb43dc8353060244b25acc3290662262454d46a38f720ca419889e516b2323a1afc6a306bd2d666588b55184e4e0c4c48f1894bb0aac3f587ff057e0c4c097898914b92cce3dc832d22252c6e7f1812521d529766bc810118d92886336937e8f7747fc13147b994ba1ee428689e506620cb43dd8989166628842bc8b1b155a2de428c8b8c96372d6458d8b1326a62b625accb590a3236745ab8c8496b3319c9a78d7896670cc481d4a21834204740c494dd2ae526f63368c588f771ee428687531e962794198832d0f7214345ac857914ba15143dd8c67169e31b48a2829f26ba47641b247bb8f762ccc5568b1b26a62c4a3ddd38b0c121cb43dd8a21137a2e1a510c29f14411eee6bc87bb16f129764f283290ea61ee42868a5d23324e2c7a58609186a339c4de8cf6999f1b847644c398cd619b466b4b5f8c6207fa52ed3a30f72143452e858d023a537495a4a5d866229722a2c9890a892bbe33590928a8b1ee42a28331065a2bba5abc12f02022d5a577c50d16b115164f2833106520cb42bc8d150a8a332461c8b5f15de1eee09780f70f7515165b084c9228a333c621812f0a894d4e09784c90a8b1514a1a534f825e1eea55cc0c3194a2ae254dca9b18693c666138ae796aa04046574ab98e064e4c55c47b98f720cc41968ae716b306840c3850295cf0cc42c68a5d8ea61d3439f875103591eee0af87bf0f764d249a78a5c954704bc07b94088f7314a429889e506620ca43dc8aa315ce04047e88b3119fe4d4c6ce4ae7a81a339c9c18d789547319c61a8c6d26a62b623dcc331169e14c4198852913ca0ca43dc8b7893ab189451a47b995ce2dec5518b5913aa1ee44714ae79e322b9c5ad4f1995023c645554a819502495a78ccf191fa127969f989890662279481dce11166603e407b8c669c232ab45a780ff16f1279681d93f328b614349d98329131237ac9da89e51c222b624f2c9891c2230d4633872d13ca4fd2a04d409286940ee19893b306524fcc4c493b520752aae555955101f203dc6324aab96222aac0808ad6a8b70ca49f983311e423a342c28502a297452c61a54498e5a0cdc466503b971a321467f8d8b0e5a40eaa1dc29f1a45508619b8312a7670cc419493f30df6135479085850a624eca17ac6e105e9503607b8b32a077040481d4415882a354e28c8d52a7e70cc419681a8a76b0cb49da8585066206a29f6c6330e3d4c6698c8c7ca77319946ba53b58ea619b426a855b276a19ac3318db2a76b109c9bfc66b1ad92d5e9bf940c95cf3f4454dcae716ae03fc54d4ae7820203dc57353b39d1a14129d1c32d06112c96335866316494be63358b04a18f4be486353199b064c645c353a18dae1b3c36e86e32b5d4e3e0aa8560a71319bca4e53878ce24e221a0c1830681460684c9180987f0ad461f537b87b2543a8c7c6f1231d4da62119502a6cf0ca4a9142518cd20942726c18b1c994be62b192f89b3300ac6cc519584024652539c48914e538363978e0ca637120cad848cb8dfe232a55dc57115751d9e9c78766a6271cbca7f531181aa5412980c6ff29c54ab624a94cea54b1274a245241824651f291dc06528d90076014801ca46f06349b452338e5e1b4436c8603077107761e781dca44f0cac9204a6389aa298a8f1c6ed2905475e33294c89b33005c6cc51d18ce252ea554c6731551007600a801c92c31cc44b04f9b8ad23e6a8e6c1d703b606dca9651c9848a544a842c051070a117c1dd4ed7892a56121a0c283068129ee14486531dad1b5636a8a7a878b0f1484283df07ae0f4483743c5878a47241f483e320ed472695183ed20d90f161e292a493a7274c94451c788060ff44e8519f851607da8c8c70d1172222c45d86e72772383a774c39d0a2254ea74fce9f0b35250637388b11dd2223435989409dab3b543865181812645ce33d89e08c2f0a3470342578fc6095a109c61703ce084a4b8cee90e0e1ae44b851638c5a092a89fc66d28dd44ee0f79420838f07b40e350e98dd6489a869c6ff099a140209cc29f02713c7e33d8f1ea19719bc45843c5878a4ab2863c4bf0b7107e60fc8ddf063943061db83bd00a24c42857d267117142862eb91c72141)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34f4157956d05a60c5c79042d39a6e55b43958d3d0eae1ca46a781d516ce158c377872720e6031c33c8d2d1a8e0edc5ee839d012a02bc71642af855e14343958d3d05a63e4c69b42d3855e3544166c51915fd0abe6a882af1a860b342bc82d31a6e351c3958d3d0aca133c6a8873520164642169c6b11d990b366278d510e5634f4ab68735059a313c1578d510e52353c3958d3d2ada3f440808b6703aa0dbc3ae42af9aa20b4c62782af1a6e1cac69e85a71f250b4e6a8872b1a7a55b439a8c4f055e0b3669b890516ce46dc57f42af9fa203fc57f406b895a01aa155c567084e0a54739855e842734d42a18d4483cb3cec86341d590923e6c32787de821b0cac7bb40fd80260eeca7a814d059903d637280cb8026321a064c29f0d55031e2b38dfe817f159c21386771e76157c97084dd029d01ae1ce8f8e80d319e43aa4065845215d40538065070e0e2c745406580260cac913831902e9018e16d94fa80c3171433c865f129a460a009c0bf141e01ac034891d11be004c4b1806500fa0bf42988a3300c6018445a89b5134a29c407f81d11fb64384092910480d701a4009806511be01f417e81e7139d01a648e88df0026258c0328531144a3fda032c01300d215e48b38a3300ca01840ff806b002628cc05f898d140a07444b189fb11f203fc87d406b802601a42bc93d0802702fc0098a0e80af03fc471401f8cce25d2009c01f00260aba011c1fb1ba9007e00993e30026007c02b88df0196031c0118593028e302c4e740238046273a02bc91d003e004c5368a910dea28fc766857912de295438589aa803f247451f80131522007c02b402391be0194031802280af29b428f89cf00ae166c79580ff1355015e46f806500c615e4011c6d50e063dcc1b584a4803f004c5368a910a3e1b9c37a92c11d9a22e445f88b71182216c3e887f5110a167c24289f10e5a0aac00f806b00ae008a035c10d03060b4a02bc8e500ae132495d816f0ed203d407e837d14fa12c42e0876a80472394242857900c6015c52a858309aa21e428587b30dfe01ac06f8213150d008633c8658803f0aac0f2833905a1004e20e88df0192007c0118013033e2542009c06500c2008400981d503fe1824477891f124a54f44a3401f91be031c00f952f0ad615bc60588e712a224944978939133a189c28c896c8047107446f895700460194031891112b61b3c363836b05f5244646f8a330192067c032806103fe18c430486790cc2239c4a88947129624942df81d1127a31c44c9850d2021107620e80c9125623be0cf88de8193255c06483048267146407c8ec8819303244888919115223ba064c133146625dc064917a92ef05644c985358a6a3d3a064c01311be0564011806500c225dc06480ab0cf6256c6e181fd1c95032646f801f02b2031c032806300c225fc33c80c9029e0ac41a2954916bd032646f80c90042302c11f826292ff237c196826c92ef237c196815900261d3c2b680ab04d9255e519945a826704cc4ab806300c225fc4d3829922ca406c4bb891892af019403081ff0c12018c4ab899b28fa54f485a9165203623bc0909168a8fb266c03180610532459480d891112ef04848bd495792ae22a44bb544d8e5642528bdc06500c243d47ed820121f145a60328061002600840ea90b52217442c7ef81fd21f142d614c8956883b10741628304883b14bc48e806300c21072819d03316753fde03290b5222d237e46f947d289a3fda86ac5651f053fde5198ff6a06b45ec8944ff7a1aa01847fb9025206a412a7fbcff7040245a27fbd0d500ca470c81a92069feb3fdc0fd8ff4a1ab28cc48e806300c242d4a48948303f64352a48c127024a07f487050e7824e0494873548380c601847fd5169923a01948b4812523be07f4903516980ca018c8b281fd22d142fe7e590bf024a2ce2a3ec06500c228cc0ff546f89060f0a81ac06500c2081c0fd9034a8db222c3f58c5b11ed1dde1528776a8d70cc4053867b04d9436e335860b21b50b261648362a4db02cc03847c98f924c42774c6711dd10abe29582aea1b716f493648df923a436c0318061083a14bc46f46d580ca018c36a8f72a8b701940308a4aa86716f4a484827904e3ae2a06c207206950262de860b0ba94fd611a9336a7e708b47a183210dc20ac40cb83431e013de63748f78a7cb1b9418d951093ef27dc84393e5255d4f2e37086d70dba1b8c30194b721dd4dee32b865d051254424fbc9f726f641f26e4c57309e92e6e6e48b9a8f0b3a5c9ed856d0f09373e0448dce9d9f242c7b74bc7853e2f1a714ce291d9d4ede3f382509217187448553b59c5201d29bec30104d900262228041079e0de40de95610745001e9be8009000d4ece2a9849b1d59190e3138642a7470ca418e53938c3a35aa991c37926fd48e691c9322a6ff017c24893ca874b138402283a4a6a7137426d8030a53f4a7c3509250a69f19ec2f752f389aa1bec2c293150a094ad6174849d1e01476602781daa31b1cb467f51618cf217341158658a2b71694262514b865208b446b478f81161e3a3edc0810fb504d63788134a28b0c9c18e4f9f839e3e7a896c04d077d444e26a8504a1d7456c00750ab9b16144c6d4502b818a10b42af8561053a1b7c32f4fe386a649f278cca73286651a2546ca8d04293b261ce92f3175138460c8849b26be) (ReplayFast.packedGroup 6 0x2c567c98b1499431ca43329096959b189c3948663212d296e566851115a10c4e189910515c2320c52d94871955296e18991050c4e1c3445c888b197a54dc0e8867114b6328436085d907224c3a882c3131906189c37a870711721fac1898db321a707449a150c98dce198ca4950c7963e12b458350c187fe18e2189c6270e520c4a85ad439212d42a6318929c97272744473824e968307440e78b9292db03fc4b6478f895e2f82355c6ab0f1e2d0283dd1bb190523e606888f896cf1b5c5b3410f8a22043a2cdc5750b35031e39880c6a07314c4979503181aa47225a2c6b11689402e24d900aa05719aca04410d8ad204320eac32903a936662b39368957700b46cc44d189a22aea808c6ed24cd0e0e17e83829c1f1ba470749198e662462482d35512093d463318f5091f3031447c457f82fa15fa49cc4d51271077e33381de968b1cd45a2433b8dea0cea3ccc1270f313e0e2b38f82a0170e2ca9f50058cf2552a801c6ed26d923b639688ec924b40e44924911a8c224425a8cadd01ee2d42300d51f0c013fde1cd839916013f4637f84cd0a562eba7cdc5150a422c4a7c7c0a300a920ee03a883b0a1529f6313870d1172222c45d86e7146a383c53e44db8722136a7bbc7430e8e0992611cc230a22307a7b5c6f50de632ea7a7c14b1e9e157c37190c89e9f052c2b04f2b8d9e4f2a6bdcd830a322ca26a8cd7b1aa13c862b98a4e9e2b00b426b8bae9d5332e42888cae9b83257c2814cf98e5a1ca467c49eb9b82099209ac67b0269264e3788992882f105c4f5906d07ca41da688cd1120b20f849444a2b899a15942ad8561194a1644515414992a205247544f098dea0a9407f851925d13ba68ff82649b9f13646e74ecd8ade1d6c9a24ec992a2156a1b6c0d109810d9e1b3836c9d5707bc34a440f8a5e103a745c76700e939ce08d82fa9c5b1cb46734dcf8e064d326e0d30704d133ce38184cd19e5363e06781a49aa32c742888b0c9a9719c44434d458ac61d5253ec72d14f9076697381d89a7b1334285414189aa05020e2c1c50cb534d65c38c0f012a35b23f6c2b1068a024c3f64d2fa792567a681c4cd1a051fb660589af20021fb2694c52b21a5340e29584f099e71bc4372873d09dd32963788731099e1b92643c6f109a6247a610c55b0e961b925eec34d069e034a5b8c621181d2d9e37182e70a152d7e13291d904d12b2628c851515912d2e15883452006302a57fc72d27392ae61d48472953f07b49694a919ed64972543c7291b6529f63948cf294e30ca49e9493589ae24d2536d29f25290bb61768d2494c702841dd4a55860a4a7251fc391146714a46e04a258b0a444a508c42f0cad015e28c805693f727ec6a84a0f9a8e22a46274a0582024a2a4fdc06b1a8e32644fd866b212d136e2ba84da93f7402c6a349f18d161a3406949cf84d24c748ec49b5a0020bea4d5c6e924dd039e0738d48934f14344d2c3911ebd26761c89422933703dc27b4993899a24d24c6c4d309dd25fe2dd8b3a92ef033c0d049758cda19ac694496fa48e05d220ec3310839258e98e903c8f1f1aac54f401380261e3a4abc0131b9d254600993529297004c91c4947802640aa49ec013157124e600990a88edf004c3b74839802620e249ac0132241045e0098116925f004c9e041e9802607a2495c013206109ce0098272924b004ca31491f8026363a48ec013200924660098f089227004ca0f4911802651da482c01329e123fe00993be91f3004ca5c48f38026489a477c01314c5239e009907a883f004c20f48e580263082227c013089d238e0098ca4896b004c25a48df8026514245bc013122521e600988fe9093004c49a47b3802646223b5c0131d551da60098f148e4f004c5a5429d80260a72069c01301a512e600984b88063004c01844d38026134a36ac01325851aae08080f91591197e1ce8af68b83032c780459b9e3e426411745838c3a2bba2a1c67b21f9043e1ce8ee90d661ad4479810e8a6f4e1c5b844db8662029c53381750822504a258c5c526e51296197857529b10df61be9292883b19ec053826a870f19ac9e1437da76e224a176c4ad1a5d0b4e335909483cb0ca49f941d5845a4f14174406b8e5634f4035837d1a8e402c6a8872b1a7a01ac2b284cf0e6a3e4c286919080d71cac69e84d51a6e07546a3806b05a655b43948d4f03ca1cac69e8427070e4d9c5ee8b670af20bb439386bd0e6a1ae420e85c51a96182c627810103a64ae4160441da9ea1bbc2138e391c1208cc9f2849f0df21a5a1c3c32b28222b3a176cd430d623544609900b22650b4e3948d4f0e56424469e41d58e5634f42c280130e5634f42b187291a9e2844ab68d4703aa109c33b8f3b0abe1b7c26d814b1c7208cc22790c12681075669b87291a9e1cac69e956d0d7234b41ce82ed0eae0b4c0ea832706522d9c6818bdd189e0a6c04a81d329b50bb669686b10d723544805916d17510abe176831929e907963958d3d03ca0df41574339893e1ec20f2c33903ca1ca46a7872b1a7a55b40358567084e0bb418c924c85db19dc21382950cb617141764339855e1cac69e833906fb14b47c9433983ca55b43958d3d0e52353c03582ab9e76482c36f82aa80d7351c69b8d431a5a13141db806a83cb1cac69e85850e5634f42b182af0eae1ca46a78339099e14dc0f243398e56)) (q (ReplayFast.packedGroup 6 0x1c1e0e789a2880f268c84a81cf0e562e62099c6270e0e101c09989c52a6e382c9dc49c59ada2a1c6d28e0b15951c1e0cf89890e0e101c099913316de356c6ba81010b7e19944e2470793121c1c09951338ce254da4cdc39d2299101e2038133144254da203c99b080e3694510839f19ee1cb4565cacb1469101e099899b144244cc67b872d054e34d46c192e3146a4c7c5c380fb080d44ce099899b033e1c1c802c22d200a44cc00b801b21aa4e3c37092e11e854e3e17492b508654d1633893a89c2f29a484a413398fa31643108e17033e04ca990c39d18cd478e633839d15b2146476a413398fa316431081331c2f31d456c8b4f8a3e1c3451fc8c1110a555a099cc59169e31f4310899b1c2e320c56c813318ce28fc5ac4e17969e316463e8ad90266319c69ac6f11a692e5e33c822d1e022e5c4f8908095a331749a28ad09853499c6144d358e5e19e42f149a3968a268a4cdc99b0c4e3e7c5a291d913471b9c9908b450bae1acc4d1499ba3b231f460781cd1a6a067c4cd47079b062ca46bd87069a6b369456591e2933734d45c38c0f18fa07348ec8627015e385c4cd8b28a70354f463353738e1254f4518536d865e0c141ba4f719ee228d29b4c089011a157a9b3c1d119054d561978a849d93239c764527d8e562ffa17ac6df0db20bd293dc573002e25ba383c0ff0e0d071e15981c6a393472449a4a658eba397a4a2c1010e0f251453287068fc31bd43f051e98e5628d212bc2570fdd312625594731891416e8f4905b040e4942573cae709ed35963948d749a87350c2558d64a0a349ec93e83db20a144ce80280511a193e6e2889132942302844f88a10936b26d450d4d37a3fe527a166cf9b059a34da9a9c75b1a894d3628a816ea68b146429b413382661464359853681eb1cbc07a5207840a481a993c4b508f94be63379185180219ac2888beea5e733ecaca847497a30a7c5e852e98842034a970cb9702a14b0e11980d2a57b18746064e63a63a398a70ece1d2909360630e8d809ac719b46af4b099ac635642898b0897a30a645e84bbd8e561cb45de4da38aea368a600c66b180128de1cd94c0940f198c51b4915940e22c2109c91504252cd63748b349b0b233c4598861111e176c35f85bd09ce361260acc1516b23032579caf31086173a57bcb0315ed43de87590f6847b032c11e80309423417c04580cb142200c295dc49f21494ace33592b2a107508484192bca56719bc5df4c018cde30027c1c3911f05420e10b812d210536763958d9ca06f1ba49d54fcb873a40dc5d44601951218020c7c31d06b20c740c7933696732ce40908fcaa4bb029401851858cde19ac606465f95f2197c57e46498b9a192283dc66f0cd62afa4b8c6b112e135be8c2847a8c93032c324808b20bd325e1d48677084a12ecabe43878c160e1a542c7311509194684b8c96847b08f491c46498772032c32886490186497269fd41b0a0534c66988d3f1add3a267448d88996319bc5fb4afb8e5632c248ac91515f63602087c619021d35ae33b8e3920f6195a57dc397073635aa48ac39907363562217d2b315f510a62688565085e4e3c2148914a57312ec33b9304a53f19b43358d6aa51f1d5c390528d8cda4be26ffc72f1bfd35163988d44a32f1ba48cb442f805a1594217938e99db1cac3968ceca4bb172c82f93270d2d48e62128e38a44f126c32d51338a322c82874c6811b5d42ae8558b3091df1cac8744141828244cc47752058e5a33da8ecc66f17c719b43358be2a3931b8c2854cc399861c228e1c26304da19e4ad751898c72242c8c44ebf8e7a1cc439d872f00ea549c75f516d8c7245b28dbc67724c2032a8c8c62f1969462629d8c132539380e37a8e02a2f70ee451792a0a2df1bfc41c86069e33110c78c516d921620ba8a9c497097d45465d7802d29a924d678289350061041e0718107205d129e253914307aa45221cac3951fd545068a89153228145a610090e2a2cf1cbc2e2918e9fb73f6c0fd8fdca27b2ad45fa85171589350601683bc9a5727c42584afb9a5612b46a04af795ee12b457d4b03895e12ac58151338852034a872d0e52059448602983baa227150c31c45e5996a27ea2f1c56b12b517862f085e30bca4a3a2f0d2110bc24872872d21107b64852840c1b30cb110ae2158656a0f70a2411b505f8cb2196c04680caa0a7414c87290250402477a829d207281a470a81ad053040240d2829d117024245ba81fc5a903453afe23e84369c1f03340d1428f851e4fba4fbc037006a003a320d03f211619048404417882e27da688cdd31b8e0f3c6e54cb59a22383a4e9c9d3196a44f482c4e0fa0be4a641ed928c9a9f19ec0d64cb5a40a0f3c82942f79c320bda3e7d331098508563e782149957408441c891e992f4e046534b7f8e1222e445d888b1c1d2b8635f84e6959b15a40a394e089b7136c0b74a058116021c13549a5803653123f0c2a5140909f67c887e11d7e09f4a454337866e5102189c313134a2b3457085210a32147c64b8cab0a6a32d2566c9a5165e269418985191b122b34189851f0a4226945bf85351a9d2dfe37a86270e1222e43f5907b16fd2b361898519134a3624189850d052d269656689a515c944163329104934b2b341898519195e0c4c28f8521159a143431389a50a6a32624d2ccb3134a2d62882c7292129) (q (ReplayFast.packedGroup 6 0x195a0a4c88b129218944bf800127ee51ac0e48922817f18944bf80570002299c4e88495286d0006312819f00ae1bc44bf8575065e0004399822f050a0da4aa980bf0dbe172c88c8910817f1bc43998575033e0a141b4955315a10006312819f0332015c378897f0aea0cbc38280010caa0e441d783b5265e283c3fe86771bfe0dcc266865b2322171437f9167017e0524806845f02e9196e33b857525fe11a476b84c31e7625bc0688499005608dc32d47fd8e0e22e44458949167e320a32ac97f261e015a169c7fd0dea46641694117881218e202bc625065e25fc02b899d0e0a045c18291890e0e22e42ba88eb014e23f4a3582170392511c4d381b7006205d41d8812d1b46276432a47078e1a1c2437a87068cab222c3ff92931906469c76d8ae919c5045e197857511d6066418291890cf6029c2ba88fd28d608ac11381db07624c9a02bc117133a189404991cf00ae199432a40578c4a024c64193f72a7a2b0c5f98057178119563fe89711c064e045fb4117933a18944bf8575065e1c1439786770caa0c14475918915a21b2c2e585cd06d223cc1d8811695a31c14182819903ae27944e594f30c62546227dc4fb219e08d401849cb93e2279232ac99d14b61c344e588b8822f17342e586e10cee15d48a281170caa11ea54dc427159d296e38288772a7a28c652d85190a3e31724f2c677219e195ca5592e886731cbc2ba84271c12482c0a38f4f0671272e4e58b791789272ea9e8aff186902fe33b84271c120a546b589f10026244c00c90a5017e157c4e58908933b067c312497f92fe3a8c099497f933a143409981c90c4a19ac51887091172222c2ee83911b922674312819f12fd269e0178eae933b04cc0e49222882b1c1420a497f9846296c37a8ad092e325c463a4911922223ca3fed14d184d1f860eb81328e0f32e4754851b0fba3262312c6190c4903f626884cf21aa446407e46258e0e0c4c6bc8625133a1ff4a9e877503920e7c7d387e08ffb1bd438488bb0dd2310c33587fd174a0754a9a8c6c8ffb1c2445f87711172222c33b93890ffa4afc33f8567084e1284704897f08e5267631283131af2309ca9e8bb70cd6075457d89a715cd18963838d79177a27945aa877716ba2d84312899d15352d8637a870911721fac9f891e3133a33225aec7070dea1c2445c87ff0eea07246bc83130cee2d845ae830127ad2d564f28d79171622e4384870d16aa1ac435b850d0cd64b8c8be8cae97172de4647497f872225fa4f2c707062635e45188709117222ec3ff8c1718862e2c8cc86e913c9305e518870911722de460d4bbd8e0e2ef4a9e8bb717a618945e24bbd8e0e251438488b9062635e46138c170cd62ef260bc7ff18862e2e8418c34922308d448849458dea453451847fd8e1222e4a9e939d0e5631b2383c6190e0d03062e281d50556109c6cc80e1052a08ac01880c113e11c1e3fe87071af215c43328c208ffb1ff4383894516aa16fc37a86651c4e4b524a2cca112891ff63838a3122091c1e6bc87070cf6305c37885711f06320c5c593f7198a0a943fe8e311b351ff63788cc5054a4fdc67e87fd1b37369c9f58b2e8ffb0cb44ad93530ffa04bc6cd4f838e0e22a47fb499d8cd615c44ce8b7f1f0646627fbcd790dd228c4384866b1172499c61a81d5244a31b260bc8a90e0e320c60b8d7918ce48e463a866b03aa14448f48c6c982f1cbc6bc867b0ada15044ad86cf0d9644cc91c47078e0e305c7d3c66b1f4d305e38386e9174a4dcc33788b9110e2dfc39583911fed2cfea9e8c168e0f2cfc5d286730e0d2cfea9e87e1976e2fdc3f08b3ea47328c461a91e38e5a0b4a4a2ccaf128a1464572514daa7a2eda5dec6e9110e487c61681d317790aae05283b11251075621382e903aa1b7c15551339dbe4ad420f50af9172384e3748e12a01708b4a17868d031d40161cd934c9af318646bc84f71d470724ab44d798c4213dc0e489bd13451ad630c867109ee07244d144f789ee1ad46b644f78d6a35e4336862709ee2e1c705c0f7165135e635a8c7c86670c041994c218e52267651a899d16fd1ad635a866b0f1b54dc62c409b81363a8c3c64255839e095235acc211c160ac43138d750d6a189c3388b7f072243547d39005281635e27d3cb7f07224354a9e927d134d1ad633886e716fe0e441cc8c4f2016425451a86b50de614346408fa71a52459c636857925ba320a805c72b1fef43546364d758c4e44cc6ba4e0ba266382a48fc5c5123d35e66bc8a349c17189c3388c351aea1cb44d34d798a1a3d7a4d3cb7f134e28d26bac67123c530a6338839d16fd30866ba8621062635e437a870911721fac8698c29073e18845ca8c210e0d30a637389bd185135e64548c1c9aeb19c43108b7f073a268ca9b86710c420c4c6ba8f9f200a319a5bfc6e716fe1acc358926e9aeb1b9c61a8a31215e1c222a2c51b0ce215124b8d53d180d15162a2839912e12b466a9851f15a12f5e74b8ea708112b265648bd695fb2c14586839715f9197e7fb865e984319cc3388b9489ef13dc35886bd2515050601481408183005c06041c78b92071a5ccc6df201522962e592388ecf1cc497780750ece50ac45241498e5e4dea060c0c102912dbe3988c2080cb022c03242af8e5a3de2030c0611d310aae15782aa959719ac6bc46518ca228d24e2c1d10ee9) (ReplayFast.packedGroup 6 0x52e26a8c0b02961c0415885c513ae1cbc372854f8e9227c474c405798160ac42ff854d0a9e154402b87010b8a2dba02bc74b2aca17fc5a18565064e1d1406383830c6236b40eb84f71556441c736805706ed17fe605816b181606143a582b113ae05446f38017005a16343818c3e86ef5454606430f8c4a0744637428f80364cbc10c830f00364cbc3978733005a00bc1bb85ff24660a3c03a8dcb11ce371c68883d1017a375a2ffc01b265e0ddc18787331b7e17fc9b580748bff376c36c86d1003600b401788e71b96181c6888dc70d3e0f4441787b71bad0dde187801b265e1cc4397802d005e515486281f11b7636fc759885100ea0334068828d27f2239c9af84371bb6372c6888dc710f610f402f84912ace05ec530895c861f006c997873106ee00b401785ff061e51540fa8fc9218a07c46dd94a30bbe376c6df93b5019a372c04186a127f24d7c6e9937f10f64bbca44430f8e5e1ccc016802f1b2e2f24147951f199a21446dd935f10f60c3c4ef8c890596332a5e4c6d90da21cbc6ed8607145d17fe36c86d10e5e20bc5e492331bb617fc5174bc983e236fc146869f1bb52f1e33794ac97831fac42d8bc0978b185414c81e72a8650125e0c2bf0d864e625dec299039a09445fc8d1e976f0a7c14c8bcc859b28cc1664b8b989e37ec66949f78dae1b8c4e982d90a15124e4fb80708577124c7548cad0a2632da05fc0bf215506e60dc82ba96c3479c82c81fd24292d7602f808509124f3a5aac787279206f42ef8630965b1d0c5964b41968230f40e68bcc967f2fbc0e68c5e95c7014c028826c95132a245af45b98e663f3c2dc423b812608ea54dc6f12232163248ac66b1229101e1958569084e2a6c9058f4f0dbe101a0efc5bf0cc64b1c0ef886d10de22344258b3b0d3a312a1c3c681070d2b5e37692ec8c1f428caa091b48bdb183c2de85ec90a72b5c639851318c9124e7548ae28833120442984188903120421f84929637097c70e4ab385320a7c5594477824e11dc09290e284d7089c1354aff95fe47bc92c820720d52bfe57f90430416475257fc209041a407a57dcb1b024e048c7ff4ae9a9f6098a50dd33d14352b9e00b8d4095a3282c2614ac989a613c2561c6fd251d2ad602c805f20a92abe3a3874514cb29940ba478f89561e3a34bc4990d2d29b6908848f2431092612493ec871f135c1c7850b0936164a4b3d1ff1c320c724a5c8e30062252c4b38a5a94cf1cc42b3854294cb06140d344a78e06129a52dc2b51d7528c602780a893b31cac6c949b38dd61bb462f499d91ce11e24bfc6e91a9525c69a58164929f2fd40808b3c90e3074443846bf9f321afc4d549459ade13120ecc6fd0dde07641784923801e43ac126911c923f073c0e88aae92132cf407b8ac480af1ba433588b1111a015c4d9902b03a245d2253c2b526650e56253839480af19ac37480571b0a553c1ce8d7091e704740c592e71ee50e0e1a283270705239629588e5076654821dac8e5076a13d23d2c7a5077613c2475c60b18fd1ff62de90a08f270ac476f47078d721aec03593950c3640ca32dcd77073a362a32ad1ed2a39015e37488b3111e3f0c02b8c7e860719dc79d84270605015e37480568b730ac465545a993e2433a2c6c72f123d021e045808704d11506114953280d31cbc0344421814a0ec49a7440fa97a320a19cc6e312950b4e1a28df2845f000418986770c4a1cbc382822f05a60cc419c84bb0c721864ab885a8867351ac33b82f903b608ac47e42d3845e26240008339045e1c1418382d3097618e455a86190532494a17cc575014638da169c339045e0c4c33b8625084213ec98582d30c12103a169c625045e066c19c8421062615047a3858d05a60cac17c458d8b8a27c483194fb219d10865078ab51592187ca9e42f980020c4c11783391e8e143431285750a8219dc27d819b192e10842dc82d311be0be47d444fb8aea028c7194421845e16342c5800106263d1c2a0862509f60b4a19cc22f00020c4c31285750e0a0ce419880a728d6196c18384210976093ca2384270ca9196e3128313067251ac19880a7045e15d42da85a725ca511c79d8655a29625ba19cc22f00021c1418383390a521e4c21043398e0a0004183822f062618942a08339084212ec0cd86551b5a42a232ac9f114d9108638286390c324a7219cc70500020c1c11783130842283c31c86191e8e1c3445c885b24a6075c8f58339200a190e14c8bc68bb327c408a42f98976325c33b8167028617bc48483b105f113ee46f82f902863ea2210c52f045d101e33b8657002638e21d7c143266d0be606584fb05f22442181d2bb0cad08be30c8001062619dc39786250e0a0c0c117946b0392101c1d787dd14621dd4754440794ca46221d7c0a70606101c2138929075e093a203d46b288e029c2ba833102ea25bc09f81a6875f0fcc1fa929c845f000438283af0cd60c0c11786391ee108be3ee822e875f08bc286917c845f0c4c3128a5b0cd608bc3358a5b0e1a22e43749537110e1ac420343398c862f22117c94502924f343968c352a7a2f120a4c32b15361b7c19c40bf9f3651ea000c6190001015e458894f232d0006312819f0c4a25fc2ba80570de2000433d80a7065e1c1c45c888b033202fc1c883af24c205246ff88fd28d6089c0e480d30bb2242421085bb0932)))) (q (q (ReplayFast.packedGroup 6 0x14861817501d23a4ca12935b12de304c29e84d5079a245c908868f1e32484a002c041242a067488681e3087a028c22c84692426483c1bd8005205a285498b83cd242e4844244944b2356208a002c041242a078c22c921308da10f40ce816723264434072817302b23bc477a8121024e45ac90b8e5d0d5613f41b49219241a4804245853f04ea036c00241e383c6010490a84c500824854886825f205a049c90b83ff1155097e0f18041242a2854201921b2402130424c869f2439078e8868041242a16cc90b812703c50676020921519f640b412f81a30b6608e2020c041033a078e67d902c833b06741d181e3034616bc11c419d87460a240ce81a08513010412fccfb0511067620c859507464844241804109423bc477a819d090e40b487280dd04be02bc054843d00a212cc90789d710a9097e77a8ef100820e8c20c819d090e1d6c12f8a4a890f3a5c6a793da8833010467d83a303460a260c3828887474844241805f008212847788ef502b2059c0b9910d232603941d1902d21ca0374090812722d6485c0c38419034e1aac2e9920f06f213f490c84f9241a0f0c040882d27924e449e78487026e09bc90e853f0ed6127490944f982e60dbc27f84f91496013c12f8cde8d5705f427e92188ba740b406e8ef11dea174c1b4920d108247f4a2f8a4a8833010488683a3205a049c90b817102e63bc477a85b50eaa106490785d39022292a20cc04102ce464c88683a3205a049c90b85a7243216d42ca85d3242614fc20c45d39dea01040b98ef102e21d541d1816708c62c6c52543a399f60102144c3a322d50106020920f2b1e40b411c8041241e563c52582890082483cac7902d2402174c9098385232a014c1fc81d7077629d447e45d3851205648618041241e563c81680d921ba1e1c45593c907f218cc90885df28290e8e8e0902c85130104907958f205a480425086a724364394144920307f2061c0d1910d0a521aaa144d58f205a08e64b39216808301041e683e700f240b20f1c18724050106020902d2402430c0f184450f0e20fc45689ef0d42090412291b9243a47f40db8a7b051208e4909863b2b35078e9e489b28083430c985804b2372078c90d85d324221114020837907461eb64b4882283c701e420281e3242d04ae3d6812a93cb33ec86149d7a792099a4e5c82b13674c6c90849af9bc6485a0f1c1e3242125c63c393c9263525a6415931a92cf049c886495fa4021a8490e495d8d4248524a8c3cf00f6483a4a7c241048a51748fe492389fa45aa475c6e91f5923667378e6b0ea9039e14c81cf01cd0df614c81cf0c3a0df227dc147045a13ea463c951188200c226ec71b24c505160a284dd29e905260a480928d571aac57c8b6301ee311a428c73320124d7a3efc7c524fe059227dc1e50fbd12d633d84b509f62e4a3e8c0f712e246ea12bc66f053250140e682568bb70b0497b87f10bb6218457047b78a02140c26c89de8de717d414691ac8da32c2c2568b208c9f155ca6f40f38dbe1b84079464d8dd226ca2ecc8eb18f515fe379943324e1153e59c8549924643da169c0570125078629f857e81c31c2445d86e7212a432c5f140bf929e2e8a02bc0e10c4e0c9c05f80572aca0e0c31881d70266078477091eb06e637fa0f0c70300ae0384ab281d702660e0c05f863103c20c9c6ff89af046a0ac44b3837305a507860708627064e26bc11a82b1017e259c78981fb1ea5038605f9565070603846d686310297075c1bb8ee081c30c9c4d78235056202fc4b382172aca302c1a283830e5e1c0c17d814b2002038433b864d1b5a25940f040e1864e26bc11a82b1017e259ca1280570e5e03820a5c327135e08d415880bf12ce509402b872f12c21934070c3730ea902fe15889d7181602fc07087491d3206144f840e18e5e55942e2814b017e015c19381d7026603846ff868b0e020ac43728c0b135e0dcc16992c92475052e60582b10e5e171438085490e821b9405f87431d320e0c0a58d9d2aca0d142a7900112be0bec2fa90df230a22c442e896503ae131c55585030a1a13941bb8d81220d153e60582b1017e1d0c74c89d7027e27c22a4c5c50e02015c4d785490c12153c4b4864b0bf9153e05f8c0b030a0ac44eb854e8a930d146058185017e052c2e28701135e08d415889d707061cbc2a4900102a2379c17d8017005a1b94643874915563a642fa8e6a8a93067c60581850b8a0ac44eb89cb0706052c2e289af042e0ac4ab2872f12ca1eda05fc14b0e02015c4d78233042e0ac44eb956518160c9c1c1872f0c9e02fc3aa81850de2034c0eb85d913fe04cc30486d103c3067c3db40bf8822052c2e28701181604b41589565068a0e0c39787410eb61b942638851200223640f0895d0c4e02fc45c88bf10d61f442a48bff118e31b205fc70d231e02fa4aec5c50e5e463c55589e512ba15224f2cbfd18d62dec58c866f01ee4f740af495d90e61f14436934902be2d349ab8b3c90a3302c158872f0b8a1c044d789d70eb608ccab292a502960e0c09f89e501a627fc4b28609042e075c3ad81330f6f367433a8deb10a221dc1bb87b690a3367433a8deb06ee1edc6068bf517d247445fe47b785324b42368c1d70de21b420a5c5c50e020ac4ab28c0b07061cbc5a18ca50296109c2ac86e503ae13dc368caab0bff391c1bbcf9f06ed) (q (ReplayFast.packedGroup 6 0x1ed43be879b027a041490781591b9904f63b7814f0936443402d919301ca00448619217000a10ec0ac813d205a4e6c90a845902db16ac260413d811a01249ed8e97044a108c46f83228277053c29e830b221a016c8c980e50022430c046813d027605ec0ac920d053a4874900944f12b9053e24d80112186485c88689e9241e1dbc0a78795086e484490a843d02a71eb4a25414f8c76443490b80112186126c4f4920f09c20114185805b23260394002826f046647f40a781050f2e1d8c0ca8221035606bc12088152371053e00890c302b2053c055801b29bd053e02d8011218605640468425029e237c024804f1495053e11983251e864cdc1a3834d14621d1c90091b9176e48a4187405b8022430c046805b2432126c2ab819101a6053c0ac89b102a600ac00b80ab0152118c112832916bd053e0a79215242e0044861805b2432126c2ab89e9241e4434002816d22d6038c21d8797105651c490841958c7609bc1858233044647f20b6c05b2432155c24d808d01d248dc0ca82b117ba1e7202dc0112186059c00890c30822053c90a805b242e443474b845f241e08ec8b5827b2421016e81680dd00b5053e00890c308223bc477a845902da48640a781591d2e05f6816805b02ef036c900414f830a05dc2a88f931dea00448618459092a485c886817d015602bcaad9307002e006c90784f7029e10d42708b77065219e483984c082fb00440b390c282ef00448618167288505b622c85570322193c3ca9443005a006c2e5816d06aa02b433c8f010b42506a008d217221a0014008902d01aa48441ef931102ee464c0ad879902fa02dc23f920e82ef00448168005242e48441ef93110efe21943bd88250ef220ac2088177243244342ab827325d6483c270837914320f1c29283a5092218342bf4273882200440bb92190aae40b490b921107be126c06a9215016e0564a29932904e645aa008d2110022097e90b910d000a4cbc026920f1ebe55ba008d211242e443400283cd04be12841d18403241e486c270801122d60aa490c9475106221943138524855316ac726930d0e4a3724083c627162100469088379221a138402f803d00fe00147778ef301c609ec90c818b062e28641e380bb0bc240bc083801100261e8c3d582a923fa209443381af074a3e04292431789c200f44168831104a21941d08523088e167213dd241265a51d212fd211242e44340029215016e03640ac815b232608ec8b582730d1e48642cb825e84e7120c88680051de2165412f92190aae1dbc2d689b10b462ccc137802d000e537c3e5817f1bfe0c5c906425f8906060420c423b830a514c98a930d01d254bc7ab4177a05a035402dd21724264434816803700b2001402d921507da165c03887790efe219411d8177217a483a11dc875105612142cb9213000a1274908921d0d3a56242f3946f0a4e1a1c384857d07021f6c8984177a42e016c90a8597205a0fb42428005221a00dc038878110ae12cc21e89e70a7a40b490b921507da4434002803700e21de443a8597090a15f202dd217205a125402d84c1092a443401b80051de23bd421e845908aa114c22b90c3241e0fa4038823b0ef205640ad88090f42464c920895714ee45ac137835d06d23a34906830b03060cfa02dd02d02ee016c45541778b2a485c8868037000a483c1f484e1180502de900825f205a02dc0bb8053000a43944a788c484bf02dc0bb8053261505de05b958f149502de90a920f242225c43eb400d801a117c753829708be0e1402883be801b117c0288385000a3fa4006956702ed0036028845f070a14ac1df4003811a001403f8003079a0fec1f983f9242240b455a92152436037498884830ef220ac1e183c9001a1784240849d22d613f490c82730f21000e0019215092a114c7ae4003800601ec816400381b2097c908910d007a00140018071016e1dec9f3827b2326056c4fa809909be10f41db427ba422097c06c8005221a00f403884830ef220ac1e1800d090245ac0c684fd2432017c03f808d12be1274069827384e609bc13d920c89030014001932b011a4434aac9013241a486414e895e84bf128490883d7135e43920bed10d02b603943bc877b05224f9c09b910d02b605f40bd9219241a126c424825e88ff14f4975441981c6160480943a3870a4bac2298f9322590deea3a94a708750a269cd94950901097e8fe9031240108ee98880d51c8908e624f80d2833b20ac3d083c3001a501a0bbcaf7242901760c581a28083182c3088b26806b0f7c1bf8489237a4c42002c19d205a08e400290c3033a40b406a805900fe010490a85b3006a068c25181770312483402e83cd07e64844536920f06f20f0c9e493cf04ea480202ec041242a16cc3e78035808248542d9800521860674816803501aa3bd40ac825f15a2130c26280d108fe125424c843d0aea4844909921d01320dfc3c387832792208402e841b243618ec3fd91130475097e020921507fe067481691952401067602092151cd206720f1cfd30a7506760209215033a16ac90c921726c2483c03c840324364844a3a882d104a50a488693bd237106768869217008248549b0920f024645ac0c3930d1b9206743a2857503c6484c1b6892e83c7485c00290c30886354c9148b08833b010490a9361242e048c8b5930d1b92061c74294f9241e) (ReplayFast.packedGroup 6 0x423201ac1d1053e19ac90f82148013010c0048037006a19ac4d140439f3e0022006c39116fd002601a8037176e003402186310c72177c0eb830923a62d040248365102e20643f588bb0e121adc0049041024e0afc63e4009879a0ff4aca800880932afc0e68ad28013474c924924f2496011c00481bd06f24334416880d2a55010e5db80370612494a006cbb7006a00dc38688c3103e00341b28b40801b2edc0eb800c807b15b42b784f6806f189c01ac1d717a20ddc006c30923a5002e846840e800b03940ad81e0800744340029211001a00d40019361241e39a490b825f1b921384201921b117a041a001c035001a05640058187242244347788ef5205a00dc00183cd07be0f8446d9217243616cc9fd80bd1d0a0d7490e803d0086430c024843d08ca119c04c84fd02ea0da43c192191d26483440482c50681012601a902d000648441ef921707c2486c2d98ffc808716cc2348ffc807b035486184690989000e8868003242648440029469106a1e040bb8d8c806b00d40068159016e430c0b8817302ce0f3487293d5265d00d60068159016e430c90a800b007a037401a403d8006484c9089469106a1e040068159016e430c005910d000a363401ac07320590036005930d006a485400581872422000c9098ef11dea1654006803d218603642208509079a254201ece97090e11bc3c2400d806a485400192132422122481690e5001900d601a85b30b6244347a5903a806b4c34005400d8006484c8868005006e03741448071241e1e0442b84b3087a110475390c280170034005910d22d6000c9099211009251a401a87a327d24f9c539853d0086486429f9193013e05640b390c3007a026406b9200813f06141e6959302a1010e908800324260dfc244916b001601241e580350f464fa420d863b0086177c1dc4043a422000c909837f091245ac0058049079600d43d193e90836170c53987a90ebe51a41e6800d221a038c02f80851dde3bcc90e87fb0d12179c31e80772372010c3b081b1013e1f1c8c9409f80be000c9098085221a038c1bf80430ec206ac0c5848927d2106c31d8a730a7a0f34056920d02fe02cc04f81a512d6169c90a83d7242d027e886804326f24f9c002815902ce040c86181cb013d02ce1ae833f0616564c92340ad86320a1a01ac003242648448b5800b009251a41e6837f0912003488680e300be0214002811320263354aac82c52432464c90680772372010c01a841b107e1d940d78eb723f900d6044829d000600d2024d10d01c6000c909837f09120014416883127d24cac20d811320263354aac82c52432464c9068089053a00d675b87fa801b45ac908800324264434002902d006e00340249468801b4434816800b22d6038c001921324220dfc2448085000a0f3487283df07c2485c90d80bd243a4bfc90c818120261e8c3d593e9106a106c1e5868902ee4192005d10d22d6000c90992110912001421e800b242a00349078443218600d481688db008a099c024c831106a4cac3c0926d205d00d688680e30006484c244800500923a5c389931702b2464c90b817907a210ec0ce8796801b45ac0059215087a484400690c3006a40b46f183f722a6140a01ac003242600140568035242d00368b5800b242a10f400192132422122488680052ab6059c8c9817924024d84816803701b6003490b80ad87e6395a006c3df00e206743bc400b887a000c9098441087e430c90780511d4e1c4c0ac91930016037c900400b82f2443407192110006484c00587a327764e445ae813704de14fc90c818b0ed6127c90e82772401002e0bc910d000a40ba001c00b001a430c001805b892a11642d984c08007000c90a40118a7a5312001c003241e001402d877927360044816405b8006272c907401193ca0036001920f0016443400692111cd2485405b80d9088a4c6c24183cf02b2056c9e4919310aa064caa2400d811e40b406a902d0006483c005910d000a484446d84930ef220ac3d08267017629b481789228007002c00680032185002e00890c3015a012490b910d2422002c055843d08b2117c90a8153241d002e0059219242e4844886805b2326039400890c3000a05641bd800d241d02b60059219082205f2005c01121863bc477a800b08c2118c05680a7031606b2056c0112186002c22f920f221a016c8c980e5087a116490a80ad01520564002921708761e7c414944b242102b6886921709c201141f180050092013c81691b927361dec4129379074e0744506400b8936443402d919301ca00448619217000a04ec907800b015e02b4a958159003640b421d879908661e5c059853d0f11002e886813b241e011402d919301ca020400890c30482002c00d8049009e525c81691b90c7601643b7826f044e47f40d7821f0fb21d941bc9210801704ec90793b3020a126c886805b2326039400890c3242e00147788ef50156056421d8797052205cc00584371576538429e813702f205ec8b5920d05ca277a005c6790c760cc40ac9193011a3bc4034876f044e47f4005920d053a0dbc32c905f199e0d4a09dc011001a430a082c05b0022430c90b910d029e154c2a5813d020a1384907845f23ea014409d413d829e152c2a9805b0022430c8868033008a483c22f91f5027753dc48281e4820b443402d919301ca004486180050276))) (q (ReplayFast.packedGroup 6 0x2bac4488893109a1fcca028ac1033e2c7c863889f08a2023c086914b162e104c5954231854a0744335823120fe0e743f7888f0bae28e435c827b262601cc5f2427b84620e746b084451261083e01384a50eb21bec38e860926b61bbc14b819f041e460465d8b231b5635fc67c86632919083e2cd8cf903a219ac00540278eb21bec38e935b0dde083c0138c7704f612942cd8c83185e0df45cf881325ca299c8e380a722a23a2a13dc20f052e318463b8ad918aa09ec28982c084f71d6437d871d0c124e1c43f95570581083e3ac940f15b2083c6a3806f04f60a8456c851d0583067c63a42a180f22b646a3806f0eb21bbc0a98813173a0a64825427b8df61c74a078d4715b235a462983b718be12ac28b839720e256544e4420f8eb209ec150819f281e35a41db84c516ea31241078eb525510a863ac940f04f635a41db8ad9188a0a840378517073601e4838427b833e1d64a078079094a320c56c86ef18ea45f45ba81531026075c627806f095e409413d8870854335a4628420fa81e10f41cc8d69098a0edc9544007800e177c0c9c759004f1bec1e04007804e1b140c9935b079a0a5c10786090eb21bbc1508c0f0b7a074447b800711262eb43f980ff1bf60b045d3859b17550a865588007157d083e9ad81cd178a19bc107941d05861b0435e8ae50c124d6c07f9197194d083e3f7888f1a922f1466041dda22a003c88881dd221d064e79f86c5052e1c4430483cd004e083c00382a10422064a150c1e7054a1bdc19a82d10fee1fe442d8897214636cc70693130ad22ca46c98da5291e360a0c9c7590dde2ca415085691b06064c07f860f1b650a866b682a11b2504a6a30812885431cac5948d830992067c6d28513291e250442f885919ee225c3b89003214644fc2dd956b1b6508463ac935b0dde204c25292e514ce454403a420fa6b633040cf935b197216f447b889110c22b9465780ff0a2613943618930800f079c15286f70b7a074447b888911261fd443e87d30fe60b4416a85eb0bda083c108907f02fe0a0c34282a10242001a243ccfb285209b2242c02b002e4d1c48c415380f2375a076c26d00964732013c48501da320c25285df004e1d6437d871d0c124d6c6138c5903ce054c63a84ad245613141fa941724424c8463e448581da320c3ac86fb0e3a182456c935b184e054c63a8513052e319a0a9d31318fa039c5d240ed8d02177c31d83b9004e4d6c0cf80ed246249e40fd820123f650a484540ed98ea18ec56c851302a6277c076834918cd054e63a85130bbe0ee452c8e89183e079c8b88c1f03ce177c74483b90246446a013c7590df61c7456c935b0dde3f246ef81f503ee0064013802b005e0704068819f1c524c2c4ef815318ea13542668a83298a320c7308ff90c82048c2898e891fe5120623384c488ff302485f8b2288ef331c828446f9ef236da235d537190511967c98b7a88c7133c86a90850ac101060208b2308c318646db445f99f63a041c0930b2572269222cc4591ff6412a22cd0e72069111e22b8477088e048c7fa4457a2163f6c103820121e911568788fd9040243ca223c4771ff50316062883928f1111658385131aad110e39b8b350fe6316a160c2c10d863f2a220cc830c4e4a4a21fc33100d105e61cb8428816b2b1c377856d0eae3c7c33d86fb0a6201f4180806901664b346a2807903a236544d3944729aa01d49b890b90a0a332c43d8dbf298e05e405a443b839a23b221ac66f00e510ce03585831a8d10a66a38ad900d6160a20cc88b03a2282220ad4310e8a1dca207c5151da90f8e3a1826c879733bc8da40b7866202da1dac73110a109ae33c826a874f2d1c57443a5831223ca1d1c57307690e8630c8a5e85eb1b4c17a43819d024bca17bc4cf05ed0dee37885e286f3172454f435d8e664ce208ac68b02290d4e37f91c8869b19e45084345a6de4c9a17ac6cb05e90d069b48ec8867f199c6254325882a2c2218bc2d71a6d094e3378252861f171432442f7805a10a2175c3cd22790aa602b87ec852319bc4ea428f8a62162c28142898e5e1cc414792b6850f1044481401f8b86007a13dc6650c4628da139cbdd0f25036642d886b01b109be33392d684cf26e474e843f1355097e26688e484a319ac6b1421b8dda19bc467417b83a616fc33482a7043637ec74d90d70fde1fa402287e311324ff455482510c8a191c40580d702b6110c141848d02f64f7a0a8c34502a1078e0f181a8847b16cc568423b85320734546941c846319ac30e81d126061772111c6211389088684f821f8d72160a10ac61524a5078689a871b22a9072e820871b209d06c63f590d2835f38047d183d51f2906b618482f6833b2b145d180ff17e906565558625133d064e1968068830303dc5c0417d8cd61ba491241778ada3c7a0b9c0570001054e37288e328fd054615889b4829f3e7c60781cd18f904f61bb8eca8093247c024413b86ee47aa09bc2250969041e37f8fd10a56535a082c9f1285d040e2ac8de681cb0c9c11283470641038e64186272749037e0a284270cee11ac12789390146032c11e82310529036626484da817b02f43358c7c817b19ac6c19487165102ee9d385d8816f028413440b38ada41ca04fd0610402495204cd3d920c101ce37682ea808719ac0e88d150d7a287a01bc1d11f86224c3f982bd0d7a) (q (ReplayFast.packedGroup 6 0x565436a918a813701ac04d88af03e2431406186c90155026e45780070d3201aca7d8cfb04c604cc09480e703e243141ba958f0eb6026c15d832510a60db42fb82568327396472d8754825344dc68b819c8137067404d40ed915e07d2073c8af065a0cbc9ed86830ea61d440358699000e02ac0f880cd00f2563c74285ef032a04cc1bb90fa815713d4026898c8153062c11c409b90ee44da035c007060901765aa8e7680ab098446e40278a3a3e82005d0db0fdd001e3ac800700161be438e862d004e01e402a898920762b6402e806f00aa26247f6851718cd01763ac86f90e3a18b46274055a6b61be402e87b6804f002c3ac86f90e3a18b4003802700f21be40358fc500d601543ac86f90e3a18b46a38f3f26b62ca40378dc51fda3f5c1b58afb0a2e3fec65382a505963f7498f85f50d363fca035c0550eb21be438e935b0dde01ac529809b015215b42a181d714a609ec2f8845681534d6c37c805514a61bbc4ef8e0f09b2511c4f18456813718b46a383b7013613141e2409b8df218b43db858b097e0e52035c7590df21c743168f4b0ae24d6c7af950113bd01563ac86f90e3a18b49ad8055133d009e0058007004e1d6437c871d0c5a4d6c02a903a804f002c37c87590e3a18b403c80070016009c6e28582804f1be43ac871d0c5a1824013806b15dd009e3ac86f90e3a18b49ad802700ab13348be8f5f2a022eba013c7590df21c749ad806f0cd6074430480270bba224c3f982c326862a62013c06f07362b6c86987ef111e087c47b400b8326002c01384cd0eb2203c37d935b1ebe0ff40f58bae801703b4003802703261d6440786fb26b608c4005805500ce33ec740840328524c2c3db85070032062c36d84d503ea068c2c5845f238a450404d824104c608440ee829303ce43fc60e81d11939026e304812901360a9c11d81dd03ce2eaa04dcc8b19ae039c5dd4055800e064c01380ed26b63cfc3ac823100160dc440786090df61bbc529805503ae115ca798ddf03ea07dc0df897d0032070406680d11c1e131c26a80a915061524a1c94c5013612ec23a8391174a02aca1a91b5174d02ae3f787f1111e21848bb84e717dd026e05483bf0cfa40fc8a08b37172a2eec9c18bde80ab001c076935b1e7e064c3ac802703d6526c118800b06e2203c30483cd015607245a389a708aa0154007809b1c7e0a2488b90e31fba04943e4428983ce0a2433682a115b2307c6128459073a08047f242a185861fbc4478fc311da3232144cc1d193a322c33587fc8137003c1208a53087a150c8e6803305123f747ef8fd703ce035c04d4289a48a116481a812522d101569ad8f3f06e202ac529826100a902ae22b8ddf03ea0e9c41e8019015508c64ef843103d5002e005816d8316140a005cf3f06e21d6440786fb26b61bbc78a87b70a0e48f436d84d50016075c0b681a30b4616ac2c591991d4a37fc5eb8661238a08c422b8e8122822c1c6ab8c55291a327a118d4f31bbe2a0a0b6cf3f03ae1b6c26383710c124d6cac3816d0702115c6ef81f525de00642048391015211fc2a48bf123ae30420b6c67d0aee3a92005c6fb0a0e135436d935b1e7e1edc1b88759101e0844ac3816d19f63a0420183810016450466c8c55270635720b6c6fb0a0e13549ad8f3f0f6e0dc40b684571bbe0e9c977883d17ad05b637d935b0f6e3c541188e3f0812125c0b642318df6141c36d867b00a9084633c805483d700aca2381f508ad03b600381ea80172dcc5c18b5316920a940058b6b0cf603b42a141eb9e7e0dac9ad83270df61bbcaa981eb063e4514749818503460844281858b258507ae9ad86fb03d5084678a8485175e1b8c26a831f200237020f5c6e305722eba094c1d70252053c87a412983ce309a013c007207650c482e874f0e7a001c79f86ef004d043605480ab060220f202ac6fb1e7e4d6c37787b7004f0dc4978400b83a219c41ce85da800f001c79f8027021a0dac9ad8f3f0df63c543ac940f065e015403c84a50e3a18241088129287206640cf84ed239e07ac015801709b20e8c1de906725fe002a0f5c6fb0e3a075c78a940f0aea01e408f8a5903d63e3ca50924709aa2eba0f5d1cf2872182401883bd03d6140c24b800b878a351c0e8800a83d7075c26180d303d605ac1e2842880ab1d6437d871d281e35a41db8f3f26b61bbc1b5819f00f20a24262805513be09eca2385f120a60f1422b84291a8e03fc09381d105da408a02ad23d0df6141c0cf819909aa34fc3ac940f09ae0a8426a935b033e131403c819900aa1bec38e8d69076e18241188607078a140c2148d470b2607440688e071a5a0b0473082d11a66474469c42d1824a049c87042c1a052408c350901a84634d6ca7d918280ab1bec1978f3f26b617141b58199025227c402a820f8cf2551c32b94fb04610156377935b1e7e1cbc2e2827b065e0dac09481990eb2503c03c8d69033e0edc0eb8055041d0a8626a8f1a84f7277c030c0eb1e0901564f886fb00aa141c371940302d653ec2818b9900c105ae223905280ab05ac0b380551f16141c26b84d9122225ba118c5c50ca6181a107c4c508522c0c024902323e20fa48fb410d800e009c1078daf26b61d6437d871d052e182433581d1021a2b7c6548c9f01fe266a086c2971b0e074433587590df61c74304823101fe2c1c1ce8acb0bba) (ReplayFast.packedGroup 6 0xa42668989023a0094a90930f09e61cf44b284f701da13dc03c81ff02831c0c170890b085e0642012c025023a262406280290e06133403d81a3028204cc8b68965121610bc0c884c505c24a620c8d2f50a0e456c8ab9087230e048459841418282068c0f683011312133433d911909a22814018826d014e06420d1c141023a009403d80c5060200a44c48703099a1bc40d185710cf6446450281ad0432129c43c41ad860219ec502870322da0d9c7398878834704cc262890b085e48b48fc81fb24e5009608e8141018a00a44c484cd0de20094330873b0e9e19ec4b2902109e613bc24085bb07760e44026850d0612242c94c842f0e1a22e44458cb50baa351a012c0c5131200940f18f5e804b26240ce8301140a050401480c50e061334378826d142a01440d18739204221e41dd946b0049068e64a875482ab298ca904141818a18d401480150e060c0426686f1028219ec268815512ca173c8f6826482ab03143098154828326240628029002a1c0c26686f10c2613140aa896502822bcc517952107724ac427b842e82ab133439e882f00f613ca0a0c029002a1c0c378896515e600a44b280150e060c0426686f12a4213cc20b874f265e006c07341358e6204d41c294d481db1314076413584324dc403a411d8c720316a1880c50a5a00a400a870306021334378874f0e8a1cf42b8857312ca210c073940f15c61e92073c5cf1cc6006432a40c58a5a3d7a014c029026a031402880e6818b00a408e80c50a5a14ac31784cd02821d3c9d69309009a1eec0ff4141805204d41808ae301cd04d62669118823b00a4062852b002a00a4062852d0c722c3c877913b16cd039e4c480150602133427982b10e9e15cc07340c586023d2c3a78ae31ebd00a64c48028810f184c317917a8053021c0d48ea1005235a4184402980521dcc04380c50566276c0d4825f0dba0c0409a94af141619841588015023a473c34a81410c2618bc94c92a1085e2bdc51785211469050615a8b6722dd047604389db14161eca062c0870dba00a472f81a8810f1b741808029026a0acc1588015010e397c70793a103b65472043c08705660ad415886dd099a1d3c06288b702aa4cc408e83a50f624b6a076c90b037d03164ed82b30e9e097c99786dd060200a40cc8087213a0ad401882b10dc21c0c26686f106ea0b94171834b0282034c92392db018a05d4317826103fd021e84e82b3056a276c01886dd060200a409a82b10e060b5c98589a7010e1d3c076825f0c7207fa076c301099a1bc470784f31d4e470a043c2b305621b7400a8703060213343788e5f16be383cad74029899a00a429485ad122d00a63a183010052021c47140298e860ac400a830100521344073ce0f274227aa014c6dd0e8a1d0c37880ed06d24274159802901ce0ac400a8301099a097c27984ef09a2068c54482f083474cbc3a28743056a0acc158830105ce13f41a0896f16be131412d8133085e2d82076c4cd03e5039e1b9874528620c22016c02d1f56351a00ac0e70562068c0d684cd223226240f581dd002a014c0258f5f1a0614340e482b103d200b431380ec83d313144e98c31082d005633c80e70dc2068c00d84cd22320774108822703d60ac40d68015131213dc0f48e9700a2340c016821f0cae340438189d305b202a4285421fa9be38ac4fb42118cb21ee432e41e9860202e20eec0e70562068c0d682b505661b8433c8703060228ac86a93af03d209b20d6c0150602028493d93af04d624e20d1c98901ce0ad415986e10cf21cbc18084cd035a281401881c10346239c32b865d044e4cbc0ee8e5f03e602a41b98b67149507ce6348bdb034d07764c481dd035107ae38184cd0a5a344c20a41dd81ce0acc15a83010cf206b4502803105620bdc0d186e111ce195c0e084d11312427427b8ced21be19fc94f842f12163a720d1c0e705660c0433c81ad140a262438184cd21aa2b24a9081dd0a16047608e81a283bb0c0415a82b3140a00c437084fd0e06062c1c741c18756340a076c0ed005906fe2179298835b039c15981da81db1c3445c87eb1715039e073898901da06762b981a881db03b429680e70253262418086f101eb1d7403440ed81ce262426683490351039e39789650b9a04a47af903d02523d7c26683490cf21c0c18086f1140a039c07683b301e904a6295909d13121cbc4b285cd22ce133407381c903b601dc0299119275e184c31a80570b76466426284171a8e25d48cb40e7a13a459c18086791dd218d41368a1503fd00b669d8429189a33445518b64804b0094086802c804b0094016ca330351009608d82b5005a005c012802b06021334378812914b6252c3d2852d0612039c49e8f6d0632429a0c8d54514b504a601595010cf62d7a086cdcf0a5e06a4076c70309b2046c28580ed02520fe41f99447072208740ce8a5b029a155c2c7854d0a5e14cc2868191123a046c15a80170e060d2c17d923b03de043423c87bb1b5a198433b8a7d04e230520cec70309b2046c28581290a5e296c0c88195a662164a094c4d90236462c094834b005607cc1b584a68253296c38184d90236142c8c58c3f1666289415a802b05f6383c0f940ed8a56373a073c11b056a00ac38181ad2ae502ae2a080928137014c025840880d7026cac780ed00d6039c67d8431261600648628375165a))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc5288eb910e61f140a84155826a254c040807f0f86054678689a8826b067c07c411d8f8226a207cc11d026a2a4c0a880f9000e14b452041418a66001a07cc0070a1a02040428eb91e6221bc44c814115b203e44938155132212946418f9113410556003850d010a020477e83970a66263a0a0c08501023ae4439880710da2174003850d1dfa3cc43ac86ef291e04043e088f511d246040a04151800e14343ac86ef00fe2664483852d0a66289c500831501fe05544ee8383137605443e88a1713c224fa0a8c08500fe05420aac8010f8104d608e8a6b148a001c286852d18ea35f448680ff1e6104765498135023a1d643778155062a4d544744155864e1d6418a835d2a62159c56c8901000e1434040807f02023c343df885d09d20506299817911f504d608e8383000e14343ac86ef010201fc09a831506ba4d542b381410a66055407c815d0f7e4d2442e94e909ca1b0c15f898f072e26420aac08500fe249c499893701fe0546254839709d23df42254141810201fc63a89c1089a250a09ac11d0706001c3ac86ef0a5a01fc4ca89b7062a1f449aa893a823b27cc00387590dde020403f8135062a4d5408e8c75124e14cc56c898f01f2009c7d78162823b020403f80830f82200c402884b0f863c344a18f7b149a19bc08e4135800e04d42968d7c826b001c09a87c11006212c7bd852d0f824ff439680810106284c52688eb14ce19bc4bc4135800e14b44ca4129955229e208ec93714ce248208dc001021e01a408e8671021a000408d822f02522f2c5d88bd90dea187c38488bf0ee21e3c14f86ae825304a408ec10d023608bc08e8bd517562f84a7786f50a361c2446088850f1e167a08ec10f000201a2087c11b045e04746be82f3021e349c128861f081d047608d8a0f026a144430f839b023904d608d822f0252349464d851b258222e464d81b118a104a6094861f0a8904a608d8a0e823b19ac76a411b823a04a4087c11b1972043c657411b862604d4338810d02362fdc30c90970eea405c716411b8ce20e7408d413598ea043c63341299e42189208ec66b045e1e3208dc61916fd04663828008821b0434120814e821b189c33989a281eb1bc429d8c131ed103b63378b9c810f039c0ed400589160012034c9890352006e266898900d21bfc00d94f918d2142a00dc01b0ae60c040cc800b00d21bfc0ba80a7099a54844c48d69004a0554a808463023e34f4a0d8639119501a66b48025060a15cc266800b00360c040ba80a700d20d24a908de3131235a42629191010d01a62b98301131235a437880690eba1334a90800b0ae60c0400d8175014e1bc403483491bc626246b4802506e6131431b85e4805b029c4a289d0803700b41808573003650c4012816701da09b2016c9a700161334a90802d0776009400d84cd2a4215cca18830101424eb457180ed84c61d0c75b936c805b133488c80a70cf60c04a33946a80370094005830101da006c2b98989060200b40538a64805b15cc266898900160c040aa8a64803715cca188313060e262400d84d114163a8425e8185265e0d64016847713f500b62b98e93131250c4266952107220c1c189949909a235cc0b381851d420d6450584bd1d7e006c1c4802f01121bc40a3859325b60d4c0c781f9052636dc2f0802c81db15cca188128818b273c13240bb860a4a62005c02500163c8469485350a563e4c7e8810702320652005ca4f0aca0094086800b0176000468187dd1b3a36dc1c8929f018902ee29584cd069214ac7c980f51a060eac29587dd004a133405d822d271e1b8436983231d26141a05dcb291a0603d408683b3075614ac3ee84cd017603b427b40bb98f62e146c88cf501764e0a07ac10d1b6a00947b58a870c4e1f7470b4041a8ca09b2005c989021a009418086f10082002c31283130ae603d2005c041021a340c1c88db708de2cc464286bd0e56340c1c8852b099a046c00582be823703dc1a484648083043468190df07660eac29587dd004a13340208c7b253e34645938cbf054a512467a80bb1faa4c7c19a872b124a364205dc0f706922e12020c0bb023601047b58b1d1966367c1528611251603dc1a48b7c80833dac18380408237359c64e8b050eee03dc1a48b68808319b4548851f008242543958b1481772b6463a80bb169e314a086c52b004a001ca5f8745149d039e01786790b9a039a076c67903b606ec073c22b042103166d6802da06e36d2014c03111be54e2012c4cd002a0094014852b1a0600b4381850700a61c0c08d930b026900b601286f10052340c38184cd12c500a637884cd0e0600540148025005a031407386130c6a01dc41740e7934e398a016c025018a005438184cd01da039c4c48053275e012c7af91192a4214340d4815119d6131431c84170059039e26686f101ce1c0c1a8802481db133401486f101ce408401280ed0ae244842668703002a0094073802912ca17c407685710ae615942b586990b7607240628f5f0a1a502c08684c514d2242c20b8d47005a31c40a08b4a821b15ac0ce40ed81ce1bc43818025099a4c749d681da81cf009400a80c5099a039c39886d90e0601dc10c80ed05b60b8441d40ed8c72180a073c73d26110096012852b0fba00a400a8703060213343788a4f0382340c67983490e9e1cf41d9810d140a264c0734025818a) (ReplayFast.packedGroup 6 0x23e2092c03b0dde06bc31c8e011dc20bac7df403f807e049470083ff0679049601f8125040a0ffc1a24205807e06be37786f10b6614ea092c03f00761bbc8608ee0807f06bc2ef803b007e0f341028dd11dc23b4c76e83f500723b4418180db9d8a036c377820100e23af40928ecb060a0b8473a4205aaea017c103820481af049c729405f9bf2081c7a6403f80761bbc160834b007e18e47df403f858200ec37882eb1bba37946f6827500be0f446f483b708a611a421e8df11b7a122401f80d7049a1e9c0c192ff1bf90bae160874d0dde1bc43a483e907be3e247a083b708d209b4717824d05d50d2e6e88ed307be3b721a4c0fb11b10d161038f52840b03ec72941af807630ac0c94039807237a40238dd0832738040b3cf5302bb081c770403b832600ea056c2050406377201dc0ad0c1200ec36586c702ba059c0d78603068a39020d7d54d0159059e01d80ad02ba06bc6e1415d8222182436586c70dde1bc46d6815d26ea180c0b3849903de0c24192c19901a50c56301954c835f1bbc3138b310242083472941138bbe36b2056c1af079a00ec3a5874d0e821d2418a80ad1ea623640898e95064a0d163a68749036a0b84a7d834196be075a193cf53064b080478941139ea6036c0908d8d0ef21e8419282c502250c960b38325168e3c4a192c2011ea5059e36586c726ea185c30140ad8dde00ec31881d724d606bc1ff874b0d961b1c3a687490d9a0c1419282e10c0e05ec13490670b564bbc05692ad02ce4932192c6cd23150c560d78e0107fe55d20d7c2c1067a06ba187c6ef12150c1e378838508a60efa01dc03b1eb2064e029874d0de21d240eb89a703b60efc234804080771bbc7998de100763dbc31c863107fe177c7ad8f690326080400143038ef220ac1e341939e66036c3a5874d0e821d243798f75032612440938ce8807708347994039807600e476841af835e0c0c3028dec86070f4c1f08de8809b0b043a586f10e923edc70083cf1f2a0edc5739563009a267217bc6031b590bce377939285e30d1409942ed8dde101431c413d8dde075c09e42e78c4e33040a782e58eea31f20a5c6ef02950b8e3408db285ab43a46d540cf819e1da2168c22711ad0b2e2b4867b014e108c1d4847a858310cc62742bb86e23a92133c5bf04cd0a86050879305622f747a192b50286032a046c10d11721fac0768dfb2565022e045808d1c710a4e15b93f4851331d467882512021043e087865084ff1cd4709866f17dd09ee335825a84d702f451a4261985a221a0c0c18118e904ee0eb813a84b71b9c12d425f89ee07243f586e7110e26f46fd8c3884b7390c08642558e0a2952129ca0b0f21091e0868cc2834b0ca497d8d8f12ae069450d834f063d020e041810c848b1b9ca9a41c383a6070a11fc6e31f5108ee337843a84734c7c3618f2e81db19ac0764231821a22e4373821f910e1cac0ca410d843e262410f802503f2087c01286270e1a147c563810d1651087e313870d043e146405e8d7b2a6e2b6210fcc671b06262c35885828423160c63341f99b4a043460341f397720e6c5c88aeb0a2e54a454741eb8de22924278407f80fe4c8a0f4c6a71ec5078e14c829f17a50776012853a83971c049698eab0bf9070e339908c8383137493241bfa23e187433581d1243e205a0cac1951b2506b60e5904a834703fc5e0419598da06462c1818f8d721af44e14187830e091c1268f16830f3b041228ec482f7061c489417982f20804106922e82f3481c93b416387e613120aec6271555055603f817a82a315d433b872f084e1f7486a8145099e09fc1d691b70606264c46381c3052904d66fd8aea823b1bac39b40f998ae2d3404a8ba2815b383c393407f80fe29fc45489ac810722e4373922480ff01fc07c89f91d861f0c40e911e80ff01fc4aa4081844a4ec203fca9301f202b408e89f90102389403f8083130a26b43768150810b03fc6be408181020474049840713f229bc4c2808500fe020c12987e5109a3c9c5114081823a26144f9808101062f9c4d6411d823a057404080851ad2055208ec11d026a069c1988575027e05d209ac13502bb15a4198811d14c905564f98a5714823ae443988070f8226b208ec0a7023a04d6040808514de295c5118f7b1ad221147728a40823b059c2b48a6f023a029c09a84ad144504d619886ef0102021404191af233609749528a85234246cc34f91a90e2e46c208ed2ad2499042618782e8815b05541989313023a021403f80830e661cc42a380ad1c4204d471a40ad8a8e3be43988733014e0424056823f00ea034421b41098a8e3c7404280831cfa3c940848e111e59055603f808302aa151ca16942b1c41055607c831517421d5c377808100fe23740b490b7130a0a6c4fc415184a619bc9674135a1760ed208ec315174103e607c811d025314c4003411d94f20c540948a8b01f23e4445188a1100e04d44c0811d02aa27b451d873306f504d67c888a30fce199403f808304a904a64d48151130201fc0418315026a0c9c4f687c110061f8c094413582a226040ae872f026a254c07c875b0102021403f875526a615ac5288a3b1d7221a4786415d80fe020c37889a9147629e40aa87e51551054609a895301f21d6c041832d1a6a19e451d8155100a04744f6822d02a235144d481011c9d05464a98081010a)) (q (ReplayFast.packedGroup 6 0x1d04377874926ea36b41a440398076004c01186ef07fa0fdc9ba8dad00710136377804d0c72013402c801300461b2c36386ef080a18c4303807f1ed10136009804d00b6008c20080130072004c13a404d8026008c03386ef00ba28549ba86131f4606bc026405d8dde018a02cc6ef00b2017402f806392163efa02fc33d00bb004c02c8fc11e9a008c02e84030d423ec202ec0590026016e7e08f4d0d3e3efa02cc8e10026008c377805926ea016c6d680130071016e2d28e5080b30bb401140399f8e3d4c3508fb68027008ca14803b0026008c3a5874d0dde1d2401c840107f6101467d826d08fa052c1bb8bed05e500e601c80fb0026008c3a686ef0e923b741bb8cfb04d900e63a4874d00b209b400986ef0bfd004e01c80230e961d343778749002600ec313848719f6563c18487e108fa100c2008fbe807701e401140138a1a004c36386cd0a01004e3a68749004650a40c5801304ca1bc401d8b8919f6061a01dc05b1cca1d343a480232852062c0098265093e15e43a586cb0dde169c48e803b03f20a3402e405b8e9a1d2401194290316004c13285790d961bbc47880a9051a03ec02d85a7007607e402ec4051d3e4b646d6405b8e9a1d2413286f101f63d3476e8f2904862b1c5fb80ff1749016667d8022807f35f45528c7480771bbc378853a8073008c799803900763dbcabb840103d100ee01f8022807300e437780f4807300e47b1803b058201641ec8f5a80b33a0c01dc02300763dbc01fc4052aed00ee79981e90073008c36586c70dde00e42018f6f05ee008c01c84031ede0444200828d2aaa12e201cc6ef0c721bbc767402380ba016c01d80390e9a1bbc3a4802303ae09a402f80591bea37546f08dd9015a380431c83cd0bbe1bbc18282c5138e1f3441a803e80b31d243a681d704d2177c37780591fde08341008f071e26000c773863900c60c24725812702423c2c73c83f906d613f477d8eff1dee3c3c24181bd030634ba031c3cd0bbe018c77d939b0ef220ac0de8efe80c7557c77f8f03282a20d40318e4a80bf01743a4874d0076008c0eb826900b6177c01c86ef1e92377478b8eeb1e663fbc0568f530c720f3402f8f3d1e820fe4aaf8f4d1e8a035ca0a88351ca6018e3c08d8c80bf177c3778f41037a20cc3b68305058a271a02ec03b00721bbc02e81d7036e517c12081db00a6017c7a48eeb1c463cf40568e771ea62d547a0405f80ba06dc0ed805303ae0904a2f803b00721bbc02f820d04023c1c70d8efb1e2639dc5aa8efe80bf00e402e945f036e076c02981d7048200ec3778df51baa36f46f480ad1cee38045aa8dec80bb00ec011403f9bda541c0de9578804700fc01180db1ba1008e1038022807f377401f8ec480b700ec37786311b5a0c9c700403b8dde00ec3188dad23fe38047a9815d0e9a1d240da83408077016c01d803900c600ec02f805b0072075c02e85f502b901760eb805c80ff0b84182405f80b600ec01c805f00c738042fa8e050d4237d202fc05b007600e402f8f9d1f4617d43508fa480bf016c01d803900be17d4a4082c1081601b40ae405f8482016c2ef80390d961b1c37785fd0c720f3402f806300fe3e5c0de882d27ce39dc1038e3d272e3b8a03fc6a100b5018e7f786ef1f763e3413b807f1ec60c1416d82e11efe05fc747405f80da017602e82071db1017635082071dc5016e01d85df00721d343a48f531e9237742fa80dd1e823d541ed805d00be388c089826529f63ccc03182e11e7239fc141817f00fe18fc02d8f3c822700e401d8f531e823d2402e814f1d89017e7a98f4900ba3b143a68749011e09b40a7405d8dde01b49cb81d71e7a388c120805c807700ec6ee80391e920fbc1608609081601b4089405baabe3d1201dc20d00721a9c6fa403980be00ec01c805b0c12103205fc60b08c100ee05f803b0072083405f403b807600e4089c20b1d8902fe01d8039024a055c3a5874d022637c4aaf8453060e02fc47f94a082af182436586c7051a064a089c1670072017c02d820502221824089955d0ed21302089c16700be37b401d8dd11bba0f3401c86ef1b7a02fc0ac81570f0e4f240899506817f37446ee8dbd049a1d243a6826d0de21bbc27b80bf1b85059e02f8ded06fe122402d8205007637446ee8125079a00e421e84691b7a27bc3c387832792208480a9507083638142ef863b051a1a4a02fc30f0071016e01c811100761d343a4812500be0bac24c828d00b6099417880d280b7049402f81670072182436586c70d9e1b3402d8691129a28a45b785b329f61bbc154800885e31b345ed94fa80b70494175828d093200ec3a488d305e2016c0c342f180722dc437792bd0071061e0c38e231c2a090c70f42eb8072182413ac6cb0d8e064e377819280bf00e430486cb0d8e1bbc02f81938bfa36b202fc125051a017a0b3d54d0071049601c86090d961b1c18a405f8072044439340398076049401c83ff032500e636386cd11f200ec01c805f1db900e6aba803b0072059c103803e82cf3b1406dc2011d7900fe0fe8eea807300ec092803f2aea09d40b383f50072212414583f5079a1d343a4826505d61de406d874b0dde1d240c4876b06ee0bc400442eb87ea20ac17583cd1da60f1c76842eb90560f341038f41078e3cf213ac74b0e9a1d043a483490bbe30aa102c6c70d9a) (q (ReplayFast.packedGroup 6 0x9aa0bec001181e507463e40bd8292016415982b10dc6043445c87eb00020a24902825f017a04cc0e481db00a654840be8dfb19ae33842888a3e82fb2304442800118be314c2889556817b01641588001021a22e4902825f018e19e439787050dce1d744438e5f017905de3978113256a0ba4756832905d208b40bb41578b8a022c06682270b51016606385c502ae1cbc8c7805882e7267c16141498e0a1f840044137898e1324071c293032903763ee800c818f0c4c08688b9000243246d940838002008a03fc13303920aa2026c67904c9011e39781490415000600080830036189406380018c3201fc6ba80470c4a020c1898679055a000402680e301ba04dc1418c37032a1c2c57641379aea0134023800101c606c464840e38cd635d4023862501060c4c33c82ad009a328c37a87091186207c071833719b9038e65186f5050651340ca407f9aea01fa023c627008e30a40718137008e043445c8627009a19ac66e95170106405c5a240e3808e01340718d65009a29a412d40e3821a22e4445862717521acc35c80e2826f1cb413d40e3821a22e41ce934501c5011e023807f809a356a023c04d026e05cc03f82b1008e06545668156808f04dc0b9807f05620c2c08688b9113621ac4458627010609040be8a3d1b1216fc4a4841304de011c1c9821704fa0c8c265941882fb04dc0b9807f021a22e444586272526362203fc2b101063f34335810d117221ac44586270cf23d0c03f8283025a0a440e481950822213c2eb41738cd6043445c86e71c5a221a09bc04d0d6902961668929014a076a063c0250105013611780c7021a013445c4041827e050c05383310cf623f40208136828b0b2c1158145006103d625d856d084a2ae2063c22f021a22ec041870503aa05cc07a866b048a0654180875d018d03d633581d5045e05f47a380f4859b08ac6a640d98a2203620b9c22f03aa05cc08682cd11710756117810d19061ca4857417d821a22e404181d502fa0652166cb791869087e19785750401020e08c8001021a22e4445862701063e7c94940838cd611ac33581190002189c08688b91116087c2ee83910bae16ec3f088bf0ee2020c0ca8e09268219fc25083a081070464000866b0105087e08c80010cd6087c08688b90dce4d9c02b92672a51088e2ad8194843f088c33f81190002189c08688b9211e19cc44586e70fc23e7c22085d70b76382410f42238232000408688bf0ee2189c5e341b1858a000437a86210e12230c40f81b104460cdc62141b18c4e1bd438488b9186a06c467b42b7872e0b02154c2e5198109b615b873b065e09b467d82a8856f50a4154c219065e0dac03a87310e5e36fc15494a9086e374c24e86a11bb50aa639e87310e5e1ccc05388fd217625ba14ecce520ae3192149c1471e6e2b3c072876e8523050c11680b702110a3637688c88507051c2b4822d09f640644a3841e81c31bd42888d830016038213bc0a7060219ec020826d05f2511c5c94275865209920a5c67b0ada052a134d0390329098694392810a7e469212ac6ed0d5909361e28409058102d605a8abe80bb1ca402e401380262922030c01300c1031600980c480ab004c02a4243802610fa11ac0130b71082e009858c840b004c9a94201802637fa0fcc013126907a60098ecc818f004c06341bd802642620d7c0132301064e0098f1e830f004c8b94183802624aa0bfc0130bf505de009936282cf004c409415d802623720abc01312c1054600991ca8297004c4ad41498026408209ec01310850496009931c8237004c3aa411380261b92088c2d7161d03f600986df067103ee33c8fcd0f2608b4139829d244d03d608688b90dce0982013c5670329003600680db045e0edc01380f502360b0430f862506261b9c166870d117222ec3ff80fb195e319c6ad953d21da19c4a9a8bf70392065433c833109f64f5c67340fb8fd64e1c6518b0b1a423162006c0db045e046c160861f0c4a006c5198beb001903d606d811b13120b0406d80271a1e145406e861f045e14dc68540dd8dea324a06dc0db004e046206dc0db0047008c66040db8036037463e402781b6009c00080dd99822ca47848d82804f2624160800101ba009c8a389d900020a4460740278002036c1608989228e30ec460888501ea0b3c56e8027196503d60008989228e30ec45c856501ba036c86a80fb01ea0cbca52814723b2404467b40fb931200044cb80dd01b603ec0a480fd16a2189c54390b481f7036c06e800121aa0e444c49147132e03ec0a8943914f903d6267856509ee25ec27940dd81ea037207dccc1170e0cec59440f581ea00043829147121618e412a801b0a7503d60cf80dd81b600043138cc1170e0a9437a8e0b2515036e3828639058218ac382830515b201e440d40d78dfa1c7a056c539158502a630e804d053e24b203fc2a11a1901ae38d882e806b187401a406389560b0202fc39b05810176331823880b7004c0bb4059817a08c2026c1d128d900ee03c8fe08073073c884402b8b9a00ac11a82b705260a5491a40238c4e008c16286f50c4a1c2445c87eb170e46ec5944023858a189463e40138026013428686c70d9a141a009c0230d96004c01d80590d8e1bbc3a484030c62181c34c8039009a14343a5874d19f611f4136800900d61f84170813c80b30134009874b0e9a) (ReplayFast.packedGroup 6 0x33ca47820e86d7104c15ac63b0426082c2de836902ae36b47a8401f8e5227f400f42b385660ad448e4369895a03621b3c0a7066215d40a38174812b4d740b280c9012a03321aec65f15f908664c4819f025205ca035c173000e0864174806a86af01bc80e4355823203dc08643539b960cf46e9400f801e2b5c07c43518dd2110a1a7c21303a20162010c02105a10d363048dad29861bf430a861d19750d2e14e822285ab009c16782d483bf13240ef4071879a01c21a4c3cd07850d161e683c885830fc41604341879e0b0219ec3d905810cee1eb82c086730f54160433787b60b02193c3df05810c661f382c0862b0fbc160431387c20b02188c3e905810c3e1ee82c080df01bc160430787ca0b02181c3d305810be61f582c085ef145c16042f3895e0b02178c3d105810bb61f682c085d7143c16042e98c520b02173c53d0b250b9629e843885c714f41aa41958aba065216ac55f03290b462b08194859f109c0ca42cd885a0652165c58703290ad62c78194856716440ca42ab8b0a06520a6c14d0329051e0a38194855315a40ca42a18aca065214ec4d503290a5639881948083022402042539d42094a07ec6db01f909ce7e68272852719aca68410591a20412115c32b0455092637d824885131ba448a42838cd6534a13fc329201509f60cf806884f719ac109426b8c360b0212fcb59010d096e1cc82c0848f31d46788b9b11d9091608c81d3026508c625482c0845f0c4402c422b85720eba113c8cd1a1d043e466810e8003000414e4213800236d209dc00102750606000818081f3000407c420f80022cc2105c0011b6d0816000837683eb000432d41dd800224220eac001042506e6000929e836700048c241b1800246320bec001287505e6000867482e700045554157800236e20a5c001293105260008a94828b00046ac413380022fa208cc00118ad043e0008d08821b00045b640f580022cf2076c0011865039e0008c0481c300044c140df8002348a06ec0011aed036e0008cfe81b300046d440cf8002362a066c00119b503260008bc2818f000467240c580022d6a060c001171902f60008ba2814b00045a6408d81fe415a043c001190652642c18db481070004503407f8002306202cc0011909015e18c835680a723540ca402385c60b52010c4cf032900562b68200801b0a7c6494001804600049028015001a031c01086e70c4e091c45c80531442221a029c3310aea029ca358057288e076c02980a512dd015e33c85cd22c208ac16881b2801b008c00a80c70e5e0004382800d240a015c313866f0012052433b80dd03d2043a02bc001181d00360a480c70cee008c0009205001a043445c87eb0c4e005439787050dce00240f4888701da4acc97c827f1a3e25b4563400d8e0a002408688b90fd60032011c021002a008c02c87050c62015c0eb83052a310166a7d81f5233e54ca02bc0c7045a19e400a82ad05060e7c47e80b7010d008e0638015004601361958fcf0542452a011c057023100560008023009a05e40638001021a005445c87eb00b213dc0e4817280b3031c02680150c4e00840008705133e18c489c80590612143402b81b080b300044cf804d018e1cbc3829159227235440a58308809b04643138021048e22e43f5804d001b00340a4404d8c4e008412388b90fd6000463e899f029e0b0a006c0c700021f74006805702fa31f41538cf6808b0a6414f8bce807b171404580cd046616a2010c001007a0b9c0638021045a171417492b5065219e439786ff008a47140624045818e171401082e906522344000803d01b61cbc21280450842052c46f900a808b031c010822d11fa000401e80db00164c62010c001007a036c1e680c70e5e013401087dd029633dc6608da51b06549428888b9118221ac44280450b32128402c819501b245e40978b8680b3234406f80c0808b21ac42d8511087a18ec0008579212206542bd80d902de1a8c5c38045025e209a010c0c70cf201341968021040a04cc000803d01b648142e2872f0dfe13540898f2b0c1201642bc8cc11ada369425686f501c24cfa02cc5c50dfe1cbc26a81130372142a010c0c7000200f402685c501ce008496c860900fd013601e80c7009a020c073805900431714a7d81f10d1a008202cc001007a42b406385c500b2418a041c03d018e1cbc382808302ce1d740ab811511a21da2026c0c711a2000401e80db0b8a013414a82ab028a0302026c03d000242b402680598cfe000468d862714420322026c6ff018e1714107803d811a052405e80590562031c468808d056a0a8c08688b90fd603d411889bd057a072427b803d066201344b782270142238c06788d10cf217143b489f1085503d605e8059018e234404682b505660a8c371810d11721fac2b18179057a072427b82430b120d3407a4179800231f207ac331057a07241f1408d818e016405e85c50116023407a8179058103d633b842101ea238a0bcc059056205e40ea80011b05075631385150361023600080c700b20ac415980bd02f219dc151810d11721fac2e2872f0e0a35ac004842703d208c4076808d057e2cfc08084ea82f302f42b68f84817b0164151810d11721fac0be80bd00b2075401280010e0a34c438286390c4e1c140ee8079253a422416b817883ab0ac431380010fba35440d8c001240a)))) (q (q (ReplayFast.packedGroup 6 0xac4116879305be19e40bb80cb009e09d2034c069003e01841168679055a084c194839f13d60724027802b114a237c0188f4304fe0534105872b051101a68a580618106052c04382130dd222cc44785bf11ee0162012c2ab0a05003e00e800e8037009c1678472801f003c02c82210425003e0b9800b804a002c4858989004a003c00582f301b1003e4c4800b001e1f3c030800f004a084c005801b003a01a404a930f0722067c22984c301a212640e2825e812b119c9874069804a006c0044061801e002c4c484c4801f003c012800b0c7100a612d92aa801f009400780ba80433fac8ab83132291004e86c91a902b644d2005c52b1e960a843a9873d099a3d7c00587dd004a003c01481070dfe3f446948e9300260184075845b0b8a0c14102808702a24794209802080cb4774176901a809b062c173402d85e6018c6af40258a5a001c00782ff0829003e016856b001e14b4003819c801f00b42b8802502f2437c2b9873d0e06133402681c90162004c0f58d030a1a083c2b9802505421cac2b8856b119e003c442835500d20602026c02d0ae200940bc857321be084c150872b00ca04b4467804d0f86083c0b0815f01ee03e2032c02d0ae200942b980af00c901a6118859e809b15cc0128571009901960168571004a05e42b9821300ca0136052804d01e90196012820500c9013608681d305421cac0264065805a15c401281790ae6084c150872b0ea6019405e8133009b01341a8406582f2437c109872b00ca01a4158831f18164cdc19a821705de043a034c0ed041e03dc04a934b266901960bc812f216623b407c405785e626fa016d431005901361c88d0304b500b64c480250366084c38184cd149e13cc135835f0722013405e80e101ce0bcc02b802d01921cb45da8065106e21fc1609557013a091488c84d111c6044c2dd89aa80cb222c4bf902b12920914105808709a22a6a02bc0bd03ba167c4878880809b016426684f30722084c527826b03a6280c44987f3057a1af456a4041818a0404063403d869e23b2010c13302322ef4066401d8042010400f82d3003a00a66d68631060a04ea00ec041003e00a4142801d012600f408a83248053007c020802d0426036406e81cf0c3a12b414c802905063c840fa4041803e067c004402d803e01fa014c639098a08140eb91f8803b1ccc00e81e9055a024a010c009003f00840cf801f027e050c0148057005a021c0268679003a0d0c05b402d803e00a4010819f00ae23f4010819f00d2084c00f8147025a0102014c021033e01a40148edf2746085c11282130042067c00f8147010600b4043813f025a007437493510b7e1ba46d8841101ba113c1274029803e051c014802d8992033a014c01f028e04b4109802910da00b404386790522104475c80ce805b1ba433295348053016400f831b0546051c09682130dd24d240148087057a4d440e4841d01b900a69a4805905464b7c1cf401f80421ccc195801f0642287418f82b90336047c2b7817504ba046c2da85ad29b9007e0108029003e16b402d401f804200a4032819f032e0074195801f0dc60c8c7d4822901f9007e010802900ca084c0cf81e5010e16fc041802d003e08ac02c821701562254395828c80cb15bc19593d52942169c2d5824c803f00840cf802903ca020c0cb94c7005a084c1958065017e3ea41ac86d70dc20a2c02c8607010e082c0ab801f01b902fe04385bf056208d4191820b042e02ac44e81f5111a40aa032c27d004100a6010819f00d200842b7832b056a0cd4016872b0042067c10986e9037200a41138021037200b4395819f04261ba41ce810e805300840cf820f03720cd4016821300520ac41918f43042e021c2df80ab113a228c450888d10ba207c426894900ca3a440a28d0f08261124353836280cb016407f83611a1d00a6010819f00ca00a41958fa90dae0ae478840ab84de0372032c19b004100a6010819b09ae00b43718f430042067c00e806501560cac3998323045215bc06980a104ba00a4269811b043a16d42db80bf03aa2bc467d811681a715bc0ba40bf86120982055c38b05c901963718323044a15bc195867b014e019422794a1260900b6010856f005a0a740ca402d8042067c00e832b0ade02ac0cd82cb005a2f7411f82d0815715bc1958321063e0894371876905960652016c021033e00741b381b904261ba419581e50596525ca638197010e052c5ee838d01a63ea414586d701ba181c05f815704cd008601680dd01b2084c374802101560aa40a4875d0486052c14e801b05a207d4143414981560aa401080e581ca041614e82b3032902ae01680d90e5602ac04380dd0826084c39580dd0dd2240c00d81f481570084109802d01ba19c41958679045a3d0c151822f03920992010c021027e04140a3812d005a084c043801b0083037406781f503bd00b60a4836d035e1d741ad81430aea19ec010873306de02ac47e946b00820c6c01686ff03050d6e2ba80a7065605d2010c32b06d6051c154802101ba0ad6053817480430dac15481470416084c21e836906e6021c0ab82b506b6104401081f486d70dac043837384260db406e8671041605241b48dad06e2229c445901712e50dc6116822b0cf21aa433f80b7816e17021b6c22d11f90dae10580d904260cac1b580dd0cf60e1c02c885f0036) (q (ReplayFast.packedGroup 6 0x1af435d80a51f66001a00ec03b000200b4052801d01fe002c10c8101000e143401f8aa1133e0e7430e841900b900ee01680a5003a03fc946803b008d017643f9556808f007405280ff165101060008007002e1c6c020875900c21d3c1968017028e038c0ba86e304ba273201dc001003a002c05280ff005a00ec0a0865e80770004052801d01fe07444768aeb0c3a00ec003850d0bba2244430813709c500ee000802d002e029400e80ff0432001c38d81d7009200ec21a8abf157a2adc30e84ad073a47e40b191f28077000400b82fd014a160c56e402d814a007407f802d007600040058219014a1d6402488ed15d606bc023403b803a029400580af008d00b600580a501fe19ac83d80af133d0076000801705fa00b4337866b003a2ecc0008661000e005c38d80a50a1a0f2c8ec8027010d00760008017000e1c6c020866121fa143405286630cda19ac01d83cb004e02c4000866b0282007201dc001002e0bf405280070a1a00ec0138a8124ae218c3f982c3039232f41cf8c8c8077000400b82fd193900b600080070a1a08e4052401f8002005c003871b00f2020a00ec4c5005a000400b80070e360ba48ab40178002005c3ac8248802f01a4000801722c6007c005807321f61e2c89783190075005e0009163003a007c05281d1002e01ac03982f300fa000490280a5000e143411c805d19e22e6c1288da11502009c70640738002092c003850d03c101ae0058d82802f02940e8801700e5007600b80a500fe07440398001014a01fc0e89163001602340358b0d00f20072035c001014a07441c19163002e002c0428b8f196601ac1db8c9d056e44ba042c001014a07448b180070a1a1d6415283cb258a0adc04e8b9b010a357a04ec07d000102360008383011a21fc3f5885b00020294003850d001646d415f8fbd194d0236000916305e6001c286859e80ff0294034822100fd0216013819280ff0004034916321f601dc7f0806f165101a60058017014a267c0c7806880e7002c4cf40698016005c05280478b06267a00fc001000e16cc00b87ce803b01bc7f04017800201fc3ac819f002e06bc05b800b003a2c846a18085226900760008017033e002c003807f003a1cac3ac915d0c1206bc052850d05e6167c43f8883110a211c42d87710436007c6ad8a4317ee19b41b88d89067e096c6c1401fa91e011c585401d833e007427682a9028e039200ec32f0552051c082834704660c8200bc00100d2002c05286ed000e143400b8aeb1626246c396909b161612940578b2f158e01740aa8b28802f0004034800b014a001c2868759002e339c07f81a300ba21fc67e9557043e337200bc069003e0074000872d22be182400580a50dda001c28680bf00020294153872d0dda001c286875901fe005c3d79435013a01849a4938c803b000405282a70016001c28687591b06023400b87af003901a6000800b033e0294003850d1afa33c41538b2101fe4b140a0805f1b49007604e801c803f00040cf80a50dda001c286801f15d62b94590872d21362c2c25280af287201cc563401f8002029405d86090016067c37680070a1a007c034872d017a35f405fc1c321362fdc0578d5a817b000405280bd000e143407f92c500fe017a034c0010016067c6788ce7028201a205ec2a7054a323a00fc19f1b4a000400580a50eb248146608d83296a007ca4640bb9cf6000205bc001028200040cc819f065e001c3ac915d098a4bf4261870f0aea06bc24a834b016e05d450a846d0ece3a9205bc2e309b23bb2058c129000102be000875904da059a035c56d00d502ae135810a80d319ac02f870700d101ae000854300f201aa052c001000e14c40a08c7505e600040038ad9028201bc052800b0a1a31f4633805f0cd60b047c38836814b00040a082e8812b01bc1749086810b021463a40878002010415d408380de0ba47f8407f82820002020c00102820a543978079105e01046e583031b8e51143b3406b801601ac529407585f20c0c83b403d807a0c54183833d20d900f601e9075068241f202cd2af0672421a020c353105d00f618c8337254d007e14a801d8cc2018200bc0ff034604aa007c29f15e900260318c788003002c02c8001001e036a000c00104f605cc82b40018002007400f801704f600f2000c009003a067c00f827b20ae33c400081b10472144c107401d801e01fc11d80da802f01d40634009803a0164376827b0106002400b81b10e6e1fcc02040838392002400e80c100b21bb413d801703621cdc06780830cf2040418087de80d30bac02f8068810709ec00e80cf001e016437580870e521cdc3f980c1270a036a00ec27b019e020c03f801d01b608ec02c408382fa005c06f81b10262047203ac0ff041d006e1c8801a808337ec02082c280d309ac35f4061865e0aa408d4047856e0bac0b7402b8e36375c36c862d0df2372c19d8dd31dae01d49bb94270c0d005e030914b00c201a41588f43045a0ca49d892430f2619e4156801f0056005ca868bdd01f62e5c16686df044654bc0d2402b803e0184034802b05623d0c1168329276219e4156808301e203a402382f52101020e1588f43045a0ca49d892430cf20ab406581092102040c023402b80c219e4156806900560ac47a180f10f260b7407d8f72805708b400f8329010600ac452925c8107) (ReplayFast.packedGroup 6 0x4402022ce5503920d9440f88170e6e1ef49ac866126f9007672a801b03ae43e40248365102e1ef442d951702ca19848ec808f003a00f692b8e9105ee0e442f74037a07600dc14d8e55003619bca8b9456806f0214032903b010609040e682c30fde223c01b80c703ae43e40228d49009500de16187f110c2025c17b9257003900d6001824d00fa00f402c402d94d2090c8ec402986ba017c15b957a802721fc3524003800602f403c80350026027401b8029005a09dc57b806f2082018c04a402d83ae00b45cd8356806f000c05e803680bb002c1db403785e6004c01ac0e3000500b60eb804901ba474a006cb2900862b62001c003014a02fc03f80730e861d14058802d0016003414f82f300e2025c009805f05d617440369284801b000c05f807f014a01cc058800b005a494479a82eb0119000e06b8609000632040348daf053e19ac79a90928007000c04e80e68007000c07691ad00b9000e00181e7006a01ec057800d042900d604c8633001600d463e8083053e3cd452e40358c1200d4038866b006d00d61fe8067053e00d492892491b0613848914099949638ec04c83b90d2e004c07c809b03b603bc0db81bb0cf2420204cc003013e02642f48a4681df075c02ec14f00b903b68ff81f7235a02bc7bb8072812b0a7c04a406d9c7601b482d404d815a141c281804d053903a607880ef022502d605a80f501d203b207dc6eb003503e6176833b20a903a619c80e881ef300412340f585e20c4482340b5a08a496c193925e80eb0bcc0164059816a01d402c40b5a0de4aac18992a2811b08446c1400f812e017c15b808c800f001c007400d800e0032000c0b5000100ae003802b00010116003804481db06b400040eb800e1f52074c1c10001039e0038ea081cb001c53240e3800e08f2070c00703c5037e147800081bb001c55940b38166000206dc0071ce103660038ad081af22f400040d5800e190a069c007066503460038976819f001c98a40cd800e37da065d313000103265d08000818f22d400040c5800e5162060d073000102fe6f78000817b14cc00040bb8e3a000205bc717000102c63ab8000815f1bf400040ad8df60002052c6f90001025e0038d0e812b001c682408d800e341a044c0070341021e0038a9c810b001c57a4083800e310a03fc62d000101f638d800080f71c8c00040738e420002038c0071a3501a60038d1c80c31c64000404f901e0002010d1270002440c0308021009e18b410381fb1fd644548ff8cfb04c5018689381d72206001c14f8b40809f455c8938203041a082488a8feb0d32440a010c0010042455c0f09149064e3fac74080010042455c0f0914305e24522010c60922920084187830322aa378c8a1404b800e2eda019c00705fd00be0038a0a803f001c1294019a7160002009c0190026479c56c81d100f5004e000801f00e600040098089003e511c0eb82410a6600cc94b92890136140c791848f03b6063414e81ab036e06d4171923f00060c2c01782791c921f649e48349068a0dfc2f492912a124a6a019c001003e14cc03e86fb00261a3c94881d70482004c00f8f672512026c244837f03b60d240d581b7036a0494416923f000615549f082792161004e00f801915b201a40308241065201ec0e891e72676076c0258033009e416486c801301aa025ca1f807080f7006459440738c5a5392034c001000e007c7b3806900e653943168ea11ce253e40ec4073815a0002034c00700322fec7f1401f803e4a54944832705e2416403d9282803f001c000801f000201cc03f87152506002c7b3806880ff4a0c94c82f900f24162039cde320b201cc94c820d249d01de238815c80e700040058f670e2a0184035c167076d018600c806080d30064030816706b90066034801900de4162034c001003241642999295024e44d2032c007035100667b38019013a001c000807919f606a475081a729f22abc0c480d70c5a076200cc001000e10c403c9429261644d48bf91e70032048c94a8539080a3a8494c81f12a3501860038ab3249d002601682f3098a01e4000800700c21c6c7b28f6120b201bc0044061800e0ba404a8fb91f6a002657a8009161500be01788df04524e8a02ec00703c6474a023c00703ae053c0f18065007d010600381d7029e078c763403f800e075c0a781e323bd00ee2988000805b002c6be8c751b4a017c135932480130ba433680088037006c6c140298002001c00fc07d0351006e00d8d7d003a1cac108401d8002001c134401b800e19ac6878a5d223e187409c872b0d72256440b84a1095a222c6ad8b3b0cee006a00bc0071a1e06fc6334007800200a400e800b0282005c5868007167e02bc4cf801e802f00040a0801d001602940e88b13000f0004174801d001602c46be82f3002e001c38d806f005a47e47349026805b000400e800b016235f41798029002e001c38d81d700ee02bc3e780948053000400e800b016235f400b80070e3602940148b011aaa074430e814105e6131404a807723f100a60008141000200b430e801d001602c46be84ad000e005c38d84c5076e00a2016c001003a002c0588d7d095a005c003871b161a0504262807901290076000801705fa029400e872b0e5a00b407f803b15d60cbc1548147008205d40478ac704ae2b9201dc01d005a002c81d402d8002))) (q (ReplayFast.packedGroup 6 0x5c02f8c66802f2b64005866b18ce000c00380050c1201bc17b801700f2054c0359070802f002c633903b1cce1afa00ac26b0156318c01c401180fe000a000c003000218ca001c003002a009400c80108007000c56c8b290082160a00ac003010a000c9468ad900322ca436880a88023029c198857501c9002600a80648007002c001801101fe005a001c01d000600840414003804a002419a82b100320cac06280ad0002000c00f82fa804b00640324021986a1cb452e8c7c80130064032800900162e9463380830cde1bac02093648013002c00c8c750662319c0418513053e00242568c590aea029c0724011802231f430e801101060a7c8954013a0f2068c009401180220064005829f04420d9440b8d830346144c6d24011844201c2007c2390d761af496540098592167a001c3170005001e05b8002800b01f400140018016000c0008005001201fc03c807d076e0932000c00900fe01e401480030002001c005800900fe01e403e8037001e015456c400180060044003800b001201fc03c807d006e003c54b80450001003e00380110ada003c33d80d3018100460038064801f000c004807f000a01e405b807d00ca016c02340078006002405b8167000a01fc03c807d008d00160058003001201fc002860900fa01e41db80b5001e0134001807f00fa004417b8006802341c40378006801f0a7c00740058006002403f92ff00f202dc03e8609014a00a4280829d004200940b39439000a02d4025804d00be00aa002c003001201fc97f80a500fa1edc0108025200e01e4014850305b20b8483193c7018602dc0b381d702f6071c0fc80a32872140426b829d01b212dc008856d0b2a0e44233811b02d200ac002802f006214fc826920903fa4782018c1d723b644948248127009100be807832723390016894927521a249a400291a28057037402682f7280100a6001807f00fa375c0158dc705e2372a012c003001201fc06c8033094201e403e8089019e00dc0758185004a2b6400d8b250002287457591cf054e4b8c55380a9010d0086004807f022a130c0108003001201f403f811509864bfc06780790066033401b8957004a0b5456c801b000209cc5758b571559008600186770b8a022c3978009016e02940cd81bd02ce34aa004c003007a0184004804f01c50026001803d007600840308009009e019415485750ae614340314021800600f401d80e7001200bc032850d014a00740108751065605a40b880c5008200a4170803509621174a1c86df0b8e03cc41c805100a600c488c84790c9a0b1c8df80f6806301740184053800601840274051800600f40308050806b000c01e8061006a01460278078806b000c01e803b01ce0024010801d00ca0cac0b88111005e00a439f817f099a1d441bc823711a6104417080db00c200c4027839101ee075c2868069053a2fdc02b8aff00ce0c3477e4029814a3a1a010c003003a00f401d802f00c2008408d872f0db2072a010c00300760194014801d014a1cec010930105ae04f4018c40b0069008601d80650052008400481d7007601940ff802999f60392010c003003a0b5c16d8009007601940108093063a1714325845c8043000c00e81ed05c2198401e803b00ca0314004850d004200c4005864d03ae010407b8051116202449a4857900a623bc070814f2036459409080588043002c0018009003a0b84330803d007614343268021008203dc04885791ee602948344021800600f428680610076002400e80210c9a0b5c39d8661005e17e40bf84c70396080402080511f320e44205802880a3025c02693fe8043198401084c70c9a0142010c00305ae1cec0eb80a5022600842e2840b076219f2028c041110e3cbc40b8097009a0d92004c003007a00ec032805100c2061c027800880a3002c001803d007600bc032806101b601444e8952702cd0146001803b0066036c0328331018a00bc052806d2a4e08740888379027a060c018805101721804131406d807a02f403c803480d30ba4138406783e62efa010c02100ce0cf418a8fe680cf3fc419b914e80af002c326805720f632c43d7854f1749015e395805680c71cac32691d900c601d44df40639afa500401488ee807700ec01e4059826a2b62026c29f012d00f605280bb01620314017801f0099009603f8025001600f401b8055952e01160378fed1fbe0bdc06a403d80aa009403f86e3008e000c01281d7007a0b6c0b5403d807a01fc06c84b70336011401281d7015e0bec0f7923b0ed242fc4c34055815e141a022c00300aa02dc012803d00fe011402c815d08da00d202cc16d0111011603b8280807b00f414b807f076e011406f84bf006900f603f806501a212fc4c4803c804b002c001807f016e016401280d1097e00f202cc05502ce19ec0328301016501566eb943d199500960128059015e17ca00bc0171b05009602c833113b6009406f80810ed1009636f80af0db60cc402c856f00aa05d4074819b05c6009202ac00300b20cc436d80c9016e276c02a80a104ba071c07e405980fe036413b800b008b01fc06c803d876e00d200ec0330005005600d8e55003a005456c80b1273e0d94575881700b64a34a8b4015803a395400d80fb01a2033402290f901620d9440b87bd0fd6216ca8b8165058619840478a2d137a005401e8259059e) (q (ReplayFast.packedGroup 3 0x6400b8b87000e0b142ef856f01962a1c0018015069a0ee4011801b005a095200dc00702ce471c6ed400980160a7c0ac801b000a04040044019802e303c00580e1002e00140e68b291b0601c407f8eb10585001e0038002802f010c00240158c66000a002cc7d0006005c002807f0082053c1448c80800b006402f8083002e0a7c00180050c1200fc0a78ba505060bb400a40198016005c33581d701060a7c37488711d8e4ffa00bc0190006005c03f8083190240ac449888b103e229c149867f0d02320ca20833514e20abc61a40198016000c0038c67073a316400c872b0e5a009c0c98c348033297404140178016) (ReplayFast.packedGroup 1 0x8011000636bc0c880048007005c038800b000a005c00680031b06369407f8513001e068c39a88170025000e00e8009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38014 : (runProg 6 (evenMask 217) (s38014,get4 s38014 0) p38014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h63 h64 h72 h74 h76 h80 h84 h88 h90 h99 h107 h114 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s38014 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,Z6756,(R u1 Z5 1)⟩,⟨(R u20 Z976 20),Z4483,(R (R Z7578 u28 28) u88 88),(R u20 Z976 20)⟩,⟨Z1862,(R Z5292 u114 114),Z1862,Z1862⟩,⟨(R Z2662 u99 99),Z6022,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3760,Z6870,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),Z4696,(R Z7742 u28 28),(R u7 Z1148 7)⟩,⟨(R u7 Z1981 7),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u56 Z2826 56),(R Z6192 u88 88),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z459,(R Z4011 u76 76),(R Z7089 u74 74),Z459⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z4849 u76 76),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 (R Z2236 u99 99) 107),Z5596,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨(R u121 Z3059 121),(R Z6424 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4247,(R Z7253 u28 28),(R u7 Z723 7)⟩,⟨(R u1 Z1674 1),Z5040,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z5777 u114 114),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3359,Z6584,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3620,Z6800,(R u65 Z26 65)⟩,⟨Z1047,Z4540,Z7608,Z1047⟩,⟨Z1900,(R Z5319 u90 90),Z1900,Z1900⟩,⟨(R u20 Z2681 20),Z6056,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z290,Z3808,(R Z6895 u74 74),Z290⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z4740 u76 76),(R Z7768 u28 28),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2030,Z5460,Z2030,Z2030⟩,⟨(R u56 Z2888 56),Z6248,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z548,Z4055,(R Z7114 u74 74),Z548⟩,⟨Z1497,(R (R (R Z4888 u63 63) u76 76) u127 127),Z1497,Z1497⟩,⟨Z2262,(R (R Z5649 u63 63) u127 127),Z2262,Z2262⟩,⟨Z3120,Z6464,Z3120,Z3120⟩⟩,⟨⟨(R u80 (R (R Z805 u72 72) u76 76) 80),(R (R Z4291 u90 90) u114 114),(R Z7348 u88 88),(R u80 (R (R Z805 u72 72) u76 76) 80)⟩,⟨Z1734,(R Z5204 u90 90),Z1734,Z1734⟩,⟨Z2482,(R Z5839 u114 114),Z2482,Z2482⟩,⟨Z3422,(R Z6644 u99 99),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3666,(R (R Z6829 u28 28) u88 88),(R u1 Z42 1)⟩,⟨Z1076,(R (R Z4587 u63 63) u127 127),(R Z7648 u28 28),Z1076⟩,⟨Z1928,(R Z5350 u90 90),Z1928,Z1928⟩,⟨Z2735,(R Z6102 u74 74),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z324 71),Z3863,Z6957,(R u71 Z324 71)⟩,⟨(R Z1312 u28 28),(R Z4779 u76 76),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2080 u72 72) u120 120),(R (R (R Z5498 u63 63) u114 114) u127 127),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u57 Z2946 57),Z6354,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z629,Z4092,(R Z7146 u74 74),Z629⟩,⟨(R Z1578 u63 63),(R Z4940 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2313,Z5691,Z2313,Z2313⟩,⟨(R u126 Z3200 126),(R (R Z6506 u88 88) u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z853 65),Z4343,Z7496,(R u65 Z853 65)⟩,⟨(R Z1764 u114 114),Z5231,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u57 Z2516 57),(R Z5957 u74 74),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3455,Z6698,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3713,(R Z6847 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1121,Z4654,(R (R Z7712 u88 88) u99 99),Z1121⟩,⟨Z1959,(R Z5377 u90 90),Z1959,Z1959⟩,⟨Z2772,(R Z6148 u74 74),Z2772,Z2772⟩⟩,⟨⟨Z387,Z3931,(R Z7039 u74 74),Z387⟩,⟨Z1375,(R Z4809 u76 76),Z1375,Z1375⟩,⟨Z2151,(R Z5545 u114 114),Z2151,Z2151⟩,⟨(R u121 Z2962 121),Z6394,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4200,Z7182,(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z4990 u63 63) u127 127),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2346,Z5733,Z2346,Z2346⟩,⟨Z3319,(R Z6549 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z917,Z4396,(R Z7519 u88 88),Z917⟩,⟨Z1828,Z5261,Z1828,Z1828⟩,⟨Z2619,(R Z5990 u28 28),Z2619,Z2619⟩,⟨Z3530,(R (R Z6738 u28 28) u74 74),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3606,Z6760,(R u1 Z14 1)⟩,⟨(R u20 Z983 20),Z4494,(R Z7585 u88 88),(R u20 Z983 20)⟩,⟨(R Z1866 u99 99),(R Z5298 u114 114),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2666,(R Z6029 u74 74),Z2666,Z2666⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3775,Z6879,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z4707 u63 63) u127 127),(R (R Z7749 u28 28) u99 99),(R u71 Z1171 71)⟩,⟨(R u7 Z1990 7),Z5419,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2838,Z6200,Z2838,Z2838⟩⟩,⟨⟨Z493,(R Z4020 u76 76),(R Z7094 u74 74),Z493⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z4857 u76 76),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u107 (R Z2240 u99 99) 107),Z5606,(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6432,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4256 u90 90),Z7289,(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1695 65),(R (R Z5050 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2431,(R (R Z5785 u63 63) u127 127),Z2431,Z2431⟩,⟨Z3378,(R Z6602 u99 99),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,Z6805,(R u65 Z30 65)⟩,⟨Z1054,Z4560,Z7621,Z1054⟩,⟨Z1908,(R Z5329 u90 90),Z1908,Z1908⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z6064 u28 28),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R Z294 u72 72),Z3828,(R Z6899 u74 74),(R Z294 u72 72)⟩,⟨(R u57 Z1244 57),(R Z4747 u76 76),Z7808,(R u57 Z1244 57)⟩,⟨Z2041,Z5468,Z2041,Z2041⟩,⟨(R (R u56 Z2899 56) u64 64),Z6260,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),(R Z4060 u90 90),(R (R Z7124 u74 74) u88 88),(R (R Z567 u16 16) u28 28)⟩,⟨(R u126 Z1535 126),(R (R (R (R Z4893 u63 63) u76 76) u114 114) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2269 107),(R Z5657 u114 114),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6478,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),(R Z4307 u90 90),(R Z7357 u28 28),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,⟨Z1739,Z5209,Z1739,Z1739⟩,⟨Z2488,(R (R Z5852 u63 63) u127 127),Z2488,Z2488⟩,⟨Z3428,Z6656,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3674,(R Z6833 u88 88),(R u65 Z62 65)⟩,⟨Z1083,(R Z4627 u114 114),(R (R Z7689 u28 28) u88 88),Z1083⟩,⟨(R Z1945 u46 46),(R Z5356 u90 90),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2746,(R Z6116 u74 74),Z2746,Z2746⟩⟩,⟨⟨(R u71 Z328 71),Z3873,Z6978,(R u71 Z328 71)⟩,⟨Z1355,(R (R Z4787 u76 76) u90 90),Z1355,Z1355⟩,⟨(R u57 Z2089 57),Z5511,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2950 121),(R Z6360 u88 88),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z638,(R Z4100 u114 114),(R (R Z7153 u74 74) u99 99),Z638⟩,⟨Z1582,(R Z4947 u90 90),Z1582,Z1582⟩,⟨(R Z2320 u46 46),Z5700,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3204 126),(R Z6514 u88 88),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z864,Z4352,Z7504,Z864⟩,⟨(R Z1790 u43 43),Z5239,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2548 121),Z5962,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3503,(R Z6713 u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3733,Z6852,(R u20 Z155 20)⟩,⟨(R Z1126 u88 88),Z4666,(R Z7719 u88 88),(R Z1126 u88 88)⟩,⟨Z1963,(R Z5393 u90 90),Z1963,Z1963⟩,⟨(R u62 Z2781 62),(R Z6160 u74 74),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3975 u76 76),(R (R Z7043 u28 28) u74 74),(R u65 Z424 65)⟩,⟨Z1384,(R Z4822 u76 76),Z1384,Z1384⟩,⟨(R Z2162 u46 46),Z5561,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6404,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u80 Z681 80),Z4212,(R Z7216 u88 88),(R u80 Z681 80)⟩,⟨(R u80 Z1635 80),(R Z5006 u114 114),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u126 Z2384 126),(R Z5739 u114 114),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3323,(R Z6554 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z943,Z4404,(R Z7527 u28 28),Z943⟩,⟨Z1833,Z5266,Z1833,Z1833⟩,⟨Z2632,Z5998,Z2632,Z2632⟩,⟨Z3563,(R Z6742 u74 74),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3611,(R Z6769 u28 28),(R u1 Z18 1)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z4512 u63 63) u127 127),(R (R Z7590 u28 28) u99 99),(R (R u20 Z994 20) u28 28)⟩,⟨Z1871,Z5303,Z1871,Z1871⟩,⟨(R u56 Z2671 56),Z6039,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z261,Z3782,(R Z6887 u74 74),Z261⟩,⟨(R Z1177 u88 88),(R (R Z4730 u63 63) u127 127),(R Z7754 u28 28),(R Z1177 u88 88)⟩,⟨(R u7 Z1996 7),Z5432,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2873 u120 120) u127 127),Z6216,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4026 u76 76) u114 114),(R (R Z7100 u74 74) u99 99),(R Z515 u43 43)⟩,⟨(R Z1469 u30 30),(R Z4866 u76 76),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2254,Z5628,Z2254,Z2254⟩,⟨Z3106,Z6440,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z746 71),(R Z4271 u90 90),Z7314,(R u71 Z746 71)⟩,⟨Z1712,(R Z5194 u90 90),Z1712,Z1712⟩,⟨(R u107 Z2440 107),(R Z5826 u114 114),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3386,Z6612,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,Z6812,(R u65 Z34 65)⟩,⟨Z1062,(R Z4567 u114 114),Z7629,Z1062⟩,⟨Z1918,(R Z5336 u90 90),Z1918,Z1918⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6076 u99 99),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z298,Z3833,(R Z6906 u88 88),Z298⟩,⟨(R u121 Z1274 121),(R Z4769 u76 76),Z7848,(R u121 Z1274 121)⟩,⟨(R u56 Z2050 56),(R (R Z5487 u63 63) u127 127),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u57 Z2938 57),Z6272,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z615,Z4068,(R (R (R Z7130 u28 28) u74 74) u99 99),Z615⟩,⟨(R u126 Z1546 126),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u107 Z2274 107),(R Z5666 u114 114),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6492,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z819 1),Z4322,Z7390,(R u1 Z819 1)⟩,⟨Z1751,Z5215,Z1751,Z1751⟩,⟨(R u80 Z2495 80),(R Z5858 u114 114),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3441,Z6674,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,(R Z6839 u28 28),(R u65 Z68 65)⟩,⟨(R Z1098 u30 30),Z4643,(R (R Z7693 u28 28) u88 88),(R Z1098 u30 30)⟩,⟨(R Z1950 u46 46),(R Z5363 u90 90),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2758,(R Z6124 u74 74),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z332 71),Z3877,(R Z6988 u88 88),(R u71 Z332 71)⟩,⟨(R Z1363 u28 28),(R (R Z4792 u76 76) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2117 121),Z5530,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2954 121),Z6370,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z647,Z4114,(R Z7158 u74 74),Z647⟩,⟨Z1600,(R Z4960 u114 114),Z1600,Z1600⟩,⟨Z2330,(R (R Z5707 u63 63) u127 127),Z2330,Z2330⟩,⟨(R u126 Z3208 126),(R Z6524 u88 88),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u20 Z879 20),Z4371,Z7510,(R u20 Z879 20)⟩,⟨Z1820,Z5245,Z1820,Z1820⟩,⟨Z2561,Z5974,Z2561,Z2561⟩,⟨Z3512,(R Z6721 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z163,Z3739,Z6859,Z163⟩,⟨(R u7 Z1132 7),(R Z4674 u114 114),(R Z7723 u88 88),(R u7 Z1132 7)⟩,⟨Z1969,(R Z5399 u90 90),Z1969,Z1969⟩,⟨(R u62 Z2789 62),(R Z6168 u74 74),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z3988 u76 76) u90 90),(R Z7055 u74 74),(R u65 Z431 65)⟩,⟨Z1388,(R Z4830 u76 76),Z1388,Z1388⟩,⟨(R Z2186 u74 74),(R (R Z5571 u63 63) u127 127),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6410 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u80 Z692 80),Z4224,Z7226,(R u80 Z692 80)⟩,⟨(R u80 Z1644 80),(R Z5015 u114 114),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u126 Z2391 126),Z5745,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3335,(R Z6563 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4418 u63 63) u127 127),Z7541,(R Z964 u84 84)⟩,⟨Z1844,Z5272,Z1844,Z1844⟩,⟨Z2643,Z6006,Z2643,Z2643⟩,⟨Z3569,(R Z6746 u74 74),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,Z6794,(R u65 Z22 65)⟩,⟨Z1027,Z4524,(R Z7594 u28 28),Z1027⟩,⟨Z1893,(R (R Z5312 u63 63) u127 127),Z1893,Z1893⟩,⟨(R u56 Z2677 56),Z6048,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z269,Z3801,(R (R Z6891 u28 28) u74 74),Z269⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z4736 u76 76),(R Z7761 u28 28),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u71 Z2013 71),(R (R Z5453 u63 63) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2877 u127 127),Z6240,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4042 u76 76),(R Z7105 u74 74),(R u107 Z532 107)⟩,⟨Z1487,(R Z4881 u76 76),Z1487,Z1487⟩,⟨Z2258,(R Z5641 u114 114),Z2258,Z2258⟩,⟨Z3116,(R Z6452 u88 88),Z3116,Z3116⟩⟩,⟨⟨(R u80 Z787 80),(R Z4283 u90 90),Z7337,(R u80 Z787 80)⟩,⟨Z1724,(R Z5200 u90 90),Z1724,Z1724⟩,⟨(R (R Z2475 u46 46) u64 64),Z5833,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3413,Z6628,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3656,(R Z6818 u88 88),(R u1 Z38 1)⟩,⟨Z1072,Z4582,(R Z7639 u88 88),Z1072⟩,⟨Z1922,(R Z5342 u90 90),Z1922,Z1922⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6088,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z310 7),Z3859,(R Z6922 u28 28),(R u7 Z310 7)⟩,⟨(R u121 Z1280 121),(R Z4774 u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2061,(R (R Z5493 u63 63) u127 127),Z2061,Z2061⟩,⟨(R u57 Z2942 57),Z6288,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z623,Z4082,(R (R Z7135 u28 28) u74 74),Z623⟩,⟨Z1564,Z4927,Z1564,Z1564⟩,⟨Z2285,Z5683,Z2285,Z2285⟩,⟨(R u126 Z3195 126),(R Z6498 u88 88),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z845 65),Z4332,(R Z7491 u28 28),(R u65 Z845 65)⟩,⟨Z1760,Z5223,Z1760,Z1760⟩,⟨Z2501,(R (R Z5871 u63 63) u127 127),Z2501,Z2501⟩,⟨Z3447,Z6683,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3707,(R Z6843 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1107,(R (R Z4648 u63 63) u127 127),(R Z7703 u88 88),Z1107⟩,⟨Z1954,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1954,Z1954⟩,⟨Z2767,(R (R Z6130 u28 28) u74 74),Z2767,Z2767⟩⟩,⟨⟨(R u7 Z338 7),(R Z3895 u76 76),(R Z6996 u28 28),(R u7 Z338 7)⟩,⟨Z1370,(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127),Z1370,Z1370⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5537,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2958 121),Z6382,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z652,(R Z4192 u90 90),(R Z7168 u74 74),Z652⟩,⟨(R Z1604 u127 127),Z4971,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2339,Z5715,Z2339,Z2339⟩,⟨(R u126 Z3303 126),(R Z6538 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z4383,(R (R Z7515 u88 88) u99 99),(R (R Z913 u84 84) u114 114)⟩,⟨Z1824,Z5251,Z1824,Z1824⟩,⟨Z2584,Z5982,Z2584,Z2584⟩,⟨Z3521,(R Z6732 u74 74),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3754,(R Z6865 u99 99),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R Z4687 u114 114),(R Z7729 u88 88),(R u7 Z1141 7)⟩,⟨Z1974,(R (R Z5404 u90 90) u114 114),Z1974,Z1974⟩,⟨(R u126 Z2807 126),Z6182,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z453,(R Z4002 u76 76),(R (R Z7084 u74 74) u88 88),Z453⟩,⟨Z1392,(R Z4839 u76 76),Z1392,Z1392⟩,⟨(R u107 Z2219 107),Z5577,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 Z3046 121),Z6416,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4231 u114 114),(R Z7242 u88 88),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R (R Z5020 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2401,(R (R Z5767 u63 63) u127 127),Z2401,Z2401⟩,⟨Z3351,Z6572,Z3351,Z3351⟩⟩,⟨⟨Z969,(R (R Z4467 u63 63) u127 127),Z7559,Z969⟩,⟨Z1858,Z5287,Z1858,Z1858⟩,⟨Z2652,Z6014,Z2652,Z2652⟩,⟨Z3577,Z6752,Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3594,(R Z6757 u99 99),(R u1 Z7 1)⟩,⟨(R u20 Z977 20),Z4486,(R (R Z7581 u88 88) u99 99),(R u20 Z977 20)⟩,⟨Z1863,Z5294,Z1863,Z1863⟩,⟨(R Z2663 u99 99),Z6024,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3761,Z6871,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),Z4702,(R Z7743 u28 28),(R u7 Z1149 7)⟩,⟨(R u7 Z1984 7),(R (R (R Z5414 u63 63) u90 90) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u56 Z2829 56),(R Z6194 u28 28),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z461,(R Z4012 u76 76),(R Z7090 u74 74),Z461⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z4852 u76 76),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u107 (R Z2237 u99 99) 107),(R (R Z5597 u63 63) u127 127),(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6426,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4248,Z7279,(R u7 Z725 7)⟩,⟨(R u1 Z1675 1),(R Z5042 u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2427 u43 43) u63 63),(R (R (R Z5778 u63 63) u114 114) u127 127),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3372,Z6592,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3632,Z6801,(R u65 Z27 65)⟩,⟨Z1049,(R (R Z4551 u63 63) u127 127),Z7618,Z1049⟩,⟨Z1902,(R Z5320 u90 90),Z1902,Z1902⟩,⟨(R u20 Z2682 20),(R Z6058 u88 88),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z291,Z3809,(R Z6896 u74 74),Z291⟩,⟨Z1235,(R Z4743 u76 76),(R Z7798 u99 99),Z1235⟩,⟨(R u56 Z2033 56),(R (R Z5463 u63 63) u127 127),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u56 Z2891 56),(R Z6252 u88 88),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨Z550,Z4056,(R (R (R Z7118 u28 28) u74 74) u88 88),Z550⟩,⟨Z1498,(R (R Z4889 u76 76) u114 114),Z1498,Z1498⟩,⟨(R Z2264 u43 43),(R (R Z5652 u63 63) u127 127),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3121,(R Z6468 u99 99),Z3121,Z3121⟩⟩,⟨⟨(R u80 (R (R Z806 u72 72) u76 76) 80),(R (R Z4292 u90 90) u114 114),(R Z7349 u88 88),(R u80 (R (R Z806 u72 72) u76 76) 80)⟩,⟨Z1735,(R Z5206 u90 90),Z1735,Z1735⟩,⟨(R u80 Z2484 80),(R Z5841 u114 114),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3424,(R Z6646 u99 99),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3670,(R Z6830 u88 88),(R u1 Z43 1)⟩,⟨Z1077,(R (R Z4588 u63 63) u127 127),(R Z7650 u28 28),Z1077⟩,⟨Z1931,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1931,Z1931⟩,⟨Z2740,(R Z6104 u74 74),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z325 71),Z3864,(R Z6961 u28 28),(R u71 Z325 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z4780 u76 76),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2081 u72 72) u120 120),(R (R Z5502 u63 63) u127 127),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u57 Z2947 57),Z6356,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z631,Z4095,(R Z7147 u74 74),Z631⟩,⟨(R Z1579 u63 63),(R Z4942 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2316 u46 46),(R (R Z5692 u63 63) u127 127),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3201 126),(R (R Z6508 u88 88) u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z854 65),Z4344,Z7497,(R u65 Z854 65)⟩,⟨(R Z1787 u43 43),Z5233,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2518 57),(R Z5958 u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3456,Z6700,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3715,(R Z6849 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1123 u88 88),Z4658,(R (R Z7714 u88 88) u99 99),(R Z1123 u88 88)⟩,⟨Z1960,(R Z5378 u90 90),Z1960,Z1960⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6152 u74 74),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z3947,(R Z7040 u74 74),(R u1 Z389 1)⟩,⟨Z1378,(R Z4811 u76 76),Z1378,Z1378⟩,⟨(R Z2157 u46 46),Z5547,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2963 121),Z6398,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4203,Z7203,(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z4992,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u126 Z2377 126),Z5736,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3320,(R Z6550 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u20 Z919 20),(R Z4397 u114 114),(R Z7520 u88 88),(R u20 Z919 20)⟩,⟨Z1829,(R Z5262 u114 114),Z1829,Z1829⟩,⟨Z2620,(R Z5992 u28 28),Z2620,Z2620⟩,⟨Z3531,(R Z6739 u74 74),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3608,Z6762,(R u1 Z15 1)⟩,⟨(R u20 Z986 20),Z4496,(R Z7586 u88 88),(R u20 Z986 20)⟩,⟨(R Z1867 u99 99),(R Z5299 u114 114),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u56 Z2667 56),(R Z6030 u74 74),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3776,Z6880,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),Z4715,(R (R Z7750 u28 28) u99 99),(R u71 Z1172 71)⟩,⟨(R u7 Z1992 7),Z5420,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2863,(R Z6208 u99 99),Z2863,Z2863⟩⟩,⟨⟨Z496,(R Z4022 u76 76),(R (R Z7096 u74 74) u88 88),Z496⟩,⟨Z1447,(R (R (R Z4858 u63 63) u76 76) u127 127),Z1447,Z1447⟩,⟨(R u107 (R Z2241 u99 99) 107),(R (R Z5607 u63 63) u127 127),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6434,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4260 u90 90),Z7308,(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1703 65),(R (R Z5053 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2432 107),(R (R Z5788 u63 63) u127 127),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3382,(R Z6604 u99 99),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R Z6807 u88 88),(R u65 Z31 65)⟩,⟨Z1056,Z4562,Z7623,Z1056⟩,⟨Z1909,(R Z5330 u90 90),Z1909,Z1909⟩,⟨(R u20 Z2686 20),Z6068,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R Z295 u72 72),Z3829,(R Z6900 u74 74),(R Z295 u72 72)⟩,⟨(R u57 Z1248 57),(R Z4749 u76 76),Z7810,(R u57 Z1248 57)⟩,⟨(R u56 Z2042 56),Z5469,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R u56 Z2900 56) u64 64),Z6264,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4062,(R (R Z7126 u74 74) u88 88),(R (R Z572 u16 16) u28 28)⟩,⟨(R u126 Z1536 126),(R Z4894 u76 76),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u107 Z2270 107),Z5661,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6480,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z811,(R (R (R Z4310 u63 63) u90 90) u127 127),(R Z7358 u28 28),Z811⟩,⟨Z1740,Z5211,Z1740,Z1740⟩,⟨(R u80 Z2489 80),(R Z5853 u114 114),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3430,Z6660,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,(R Z6835 u88 88),(R u65 Z64 65)⟩,⟨Z1086,(R Z4628 u114 114),(R (R (R Z7690 u28 28) u88 88) u99 99),Z1086⟩,⟨(R Z1946 u46 46),(R Z5359 u90 90),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2749,(R Z6118 u74 74),Z2749,Z2749⟩⟩,⟨⟨(R u71 Z329 71),Z3874,Z6980,(R u71 Z329 71)⟩,⟨Z1358,(R (R Z4788 u76 76) u90 90),Z1358,Z1358⟩,⟨(R u57 Z2102 57),Z5513,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2951 121),(R Z6362 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z641,Z4106,(R (R Z7154 u74 74) u99 99),Z641⟩,⟨Z1584,(R Z4948 u90 90),Z1584,Z1584⟩,⟨Z2323,(R (R Z5701 u63 63) u127 127),Z2323,Z2323⟩,⟨(R u126 Z3205 126),(R Z6516 u88 88),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z869,Z4356,Z7506,Z869⟩,⟨(R Z1791 u43 43),Z5240,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2550 121),Z5964,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3505,Z6717,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3735,Z6854,(R u20 Z158 20)⟩,⟨Z1127,Z4667,(R Z7720 u88 88),Z1127⟩,⟨Z1965,(R Z5395 u90 90),Z1965,Z1965⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6162 u74 74),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3976 u76 76),(R Z7044 u74 74),(R u65 Z427 65)⟩,⟨Z1385,(R (R (R Z4825 u63 63) u76 76) u127 127),Z1385,Z1385⟩,⟨Z2173,Z5562,Z2173,Z2173⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6406 u88 88),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u80 Z682 80),Z4215,(R Z7217 u28 28),(R u80 Z682 80)⟩,⟨(R u80 Z1638 80),Z5007,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u126 Z2386 126),(R Z5741 u114 114),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3324,(R Z6555 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z956,Z4407,(R Z7529 u28 28),Z956⟩,⟨Z1834,(R (R Z5267 u63 63) u127 127),Z1834,Z1834⟩,⟨Z2635,Z6000,Z2635,Z2635⟩,⟨Z3564,(R Z6743 u74 74),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R Z6772 u99 99),(R u65 Z19 65)⟩,⟨(R (R u20 Z995 20) u28 28),Z4515,(R Z7591 u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1879,Z5305,Z1879,Z1879⟩,⟨(R u56 Z2672 56),Z6040,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z264,Z3783,(R Z6888 u74 74),Z264⟩,⟨(R u20 Z1183 20),(R (R Z4731 u63 63) u127 127),(R Z7757 u28 28),(R u20 Z1183 20)⟩,⟨(R u7 Z1997 7),(R (R Z5442 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2874 u120 120),Z6224,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4027 u76 76) u114 114),(R Z7101 u74 74),(R Z517 u43 43)⟩,⟨(R Z1470 u30 30),(R (R (R Z4867 u63 63) u76 76) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2255,Z5630,Z2255,Z2255⟩,⟨Z3107,Z6442,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z748 71),(R Z4274 u90 90),(R Z7322 u28 28),(R u71 Z748 71)⟩,⟨Z1718,(R Z5195 u90 90),Z1718,Z1718⟩,⟨(R Z2451 u127 127),(R (R (R Z5827 u63 63) u114 114) u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3388,Z6616,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z35,Z3649,Z6813,Z35⟩,⟨Z1064,(R Z4568 u114 114),(R Z7635 u88 88),Z1064⟩,⟨Z1919,(R Z5338 u90 90),Z1919,Z1919⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6079,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),Z3840,Z6918,(R u7 Z304 7)⟩,⟨(R u121 Z1276 121),(R Z4771 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2052,(R Z5488 u114 114),Z2052,Z2052⟩,⟨(R u57 Z2939 57),Z6276,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z618,Z4075,(R (R Z7131 u28 28) u74 74),Z618⟩,⟨(R Z1547 u90 90),(R Z4921 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u107 Z2276 107),Z5668,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6494 u28 28) u88 88),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z823 1),Z4328,Z7391,(R u1 Z823 1)⟩,⟨Z1753,(R Z5216 u114 114),Z1753,Z1753⟩,⟨(R u80 Z2498 80),(R (R (R Z5859 u63 63) u114 114) u127 127),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3443,Z6680,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,(R Z6840 u28 28),(R u65 Z71 65)⟩,⟨(R Z1100 u30 30),(R (R Z4645 u63 63) u127 127),(R (R Z7695 u28 28) u88 88),(R Z1100 u30 30)⟩,⟨Z1951,(R (R Z5367 u90 90) u114 114),Z1951,Z1951⟩,⟨Z2761,(R (R Z6126 u74 74) u88 88),Z2761,Z2761⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z3878,(R Z6990 u88 88),(R (R u71 Z333 71) u72 72)⟩,⟨(R Z1364 u28 28),(R (R (R Z4793 u76 76) u90 90) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2119 121),(R (R Z5531 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2955 121),(R Z6374 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z649,Z4115,(R Z7159 u74 74),Z649⟩,⟨(R Z1601 u127 127),Z4961,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2332,Z5710,Z2332,Z2332⟩,⟨(R u126 Z3209 126),(R Z6526 u88 88),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z882,Z4374,(R (R Z7512 u28 28) u88 88),Z882⟩,⟨Z1821,(R (R Z5246 u63 63) u127 127),Z1821,Z1821⟩,⟨Z2576,Z5976,Z2576,Z2576⟩,⟨Z3515,(R Z6724 u99 99),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3741,Z6860,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R Z4676 u114 114),(R Z7725 u88 88),(R u7 Z1135 7)⟩,⟨Z1971,(R Z5401 u90 90),Z1971,Z1971⟩,⟨(R u62 Z2790 62),Z6172,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z436 u74 74),(R Z3992 u76 76),(R (R Z7057 u74 74) u88 88),(R Z436 u74 74)⟩,⟨Z1389,(R Z4834 u76 76),Z1389,Z1389⟩,⟨(R Z2187 u74 74),(R Z5573 u114 114),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u57 Z3020 57),(R Z6411 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 Z693 80),Z4227,(R Z7227 u88 88),(R u80 Z693 80)⟩,⟨(R u80 Z1651 80),Z5016,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u126 Z2393 126),Z5748,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3337,(R Z6564 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4419 u63 63) u127 127),Z7544,(R Z966 u84 84)⟩,⟨Z1855,Z5273,Z1855,Z1855⟩,⟨Z2644,Z6008,Z2644,Z2644⟩,⟨Z3570,(R Z6747 u74 74),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,(R Z6795 u88 88),(R u65 Z23 65)⟩,⟨Z1032,Z4528,(R Z7595 u28 28),Z1032⟩,⟨Z1894,(R Z5313 u90 90),Z1894,Z1894⟩,⟨(R u56 Z2678 56),Z6050,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨Z270,Z3803,(R Z6892 u74 74),Z270⟩,⟨(R u56 Z1197 56),(R Z4737 u76 76),(R Z7762 u28 28),(R u56 Z1197 56)⟩,⟨(R u71 Z2018 71),Z5454,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u56 Z2882 56),Z6244,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u107 Z535 107),(R (R (R Z4045 u63 63) u76 76) u127 127),(R Z7106 u74 74),(R u107 Z535 107)⟩,⟨Z1490,(R (R (R Z4882 u63 63) u76 76) u127 127),Z1490,Z1490⟩,⟨Z2259,(R (R (R Z5642 u63 63) u114 114) u127 127),Z2259,Z2259⟩,⟨Z3117,(R Z6455 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u80 Z788 80),(R Z4284 u90 90),Z7338,(R u80 Z788 80)⟩,⟨Z1726,(R Z5201 u90 90),Z1726,Z1726⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z5834 u63 63) u127 127),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3415,(R Z6632 u99 99),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,(R Z6822 u99 99),(R u1 Z39 1)⟩,⟨Z1073,Z4583,(R Z7641 u88 88),Z1073⟩,⟨Z1923,(R Z5344 u90 90),Z1923,Z1923⟩,⟨Z2719,Z6092,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z315 7),Z3860,Z6926,(R u7 Z315 7)⟩,⟨(R Z1282 u90 90),(R Z4776 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2067,(R Z5494 u114 114),Z2067,Z2067⟩,⟨(R u57 Z2943 57),Z6292,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z624,Z4083,(R Z7139 u74 74),Z624⟩,⟨Z1574,(R Z4931 u114 114),Z1574,Z1574⟩,⟨(R Z2294 u76 76),Z5685,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u126 Z3197 126),(R Z6500 u88 88),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z847 65),Z4339,Z7492,(R u65 Z847 65)⟩,⟨(R Z1761 u114 114),Z5224,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2507,Z5930,Z2507,Z2507⟩,⟨Z3451,Z6686,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3708,(R Z6844 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,(R Z4650 u114 114),(R (R Z7705 u88 88) u99 99),Z1108⟩,⟨Z1955,(R Z5374 u90 90),Z1955,Z1955⟩,⟨Z2769,(R (R Z6132 u28 28) u74 74),Z2769,Z2769⟩⟩,⟨⟨(R u7 Z340 7),Z3914,Z7003,(R u7 Z340 7)⟩,⟨Z1372,(R Z4803 u76 76),Z1372,Z1372⟩,⟨(R u121 Z2126 121),Z5540,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2959 121),Z6384,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z657,Z4196,(R Z7169 u74 74),Z657⟩,⟨(R Z1605 u127 127),Z4977,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2342,(R (R Z5716 u63 63) u127 127),Z2342,Z2342⟩,⟨(R u126 Z3306 126),(R (R Z6542 u28 28) u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4384,(R Z7516 u88 88),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1825,Z5254,Z1825,Z1825⟩,⟨Z2585,Z5984,Z2585,Z2585⟩,⟨Z3522,(R Z6734 u74 74),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3756,(R Z6866 u99 99),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R Z4688 u114 114),(R (R Z7734 u28 28) u99 99),(R u7 Z1143 7)⟩,⟨Z1975,(R (R Z5406 u90 90) u114 114),Z1975,Z1975⟩,⟨(R u126 Z2818 126),Z6184,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z454,(R Z4007 u76 76),(R (R Z7085 u28 28) u74 74),Z454⟩,⟨Z1393,(R Z4842 u76 76),Z1393,Z1393⟩,⟨(R u107 Z2221 107),(R (R Z5580 u63 63) u127 127),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6418,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4239,(R Z7244 u88 88),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z5034,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2403,(R Z5768 u114 114),Z2403,Z2403⟩,⟨Z3352,(R Z6576 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u20 Z971 20),Z4474,Z7563,(R u20 Z971 20)⟩,⟨Z1859,Z5288,Z1859,Z1859⟩,⟨Z2657,Z6016,Z2657,Z2657⟩,⟨Z3579,(R Z6753 u88 88),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3595,Z6758,(R u1 Z11 1)⟩,⟨(R u20 Z980 20),(R Z4490 u114 114),(R Z7582 u88 88),(R u20 Z980 20)⟩,⟨Z1864,Z5296,Z1864,Z1864⟩,⟨(R Z2664 u99 99),Z6026,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3762,Z6874,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),Z4704,(R Z7744 u28 28),(R u71 Z1167 71)⟩,⟨(R u7 Z1986 7),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u56 Z2831 56),(R Z6195 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z462,(R Z4018 u76 76),(R Z7091 u74 74),Z462⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z4853 u76 76) u114 114),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2238 107),Z5601,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3071,Z6428,Z3071,Z3071⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4251 u63 63) u127 127),Z7283,(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1692 65),(R Z5045 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2428 107),Z5781,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3373,Z6596,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,Z6802,(R u65 Z28 65)⟩,⟨Z1051,Z4558,Z7619,Z1051⟩,⟨Z1903,(R (R Z5321 u90 90) u114 114),Z1903,Z1903⟩,⟨(R u56 Z2683 56),(R Z6060 u88 88),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z292,Z3823,(R Z6897 u74 74),Z292⟩,⟨(R u57 Z1239 57),(R Z4744 u76 76),(R Z7799 u99 99),(R u57 Z1239 57)⟩,⟨(R u56 Z2036 56),Z5466,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u56 Z2894 56),(R Z6255 u28 28),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z555,(R Z4058 u90 90),(R (R Z7122 u74 74) u88 88),Z555⟩,⟨Z1499,(R (R Z4890 u76 76) u114 114),Z1499,Z1499⟩,⟨(R Z2266 u43 43),Z5653,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3123,Z6472,Z3123,Z3123⟩⟩,⟨⟨(R u80 (R Z808 u72 72) 80),(R Z4294 u90 90),(R Z7354 u28 28),(R u80 (R Z808 u72 72) 80)⟩,⟨Z1736,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1736,Z1736⟩,⟨Z2485,(R (R (R Z5842 u63 63) u114 114) u127 127),Z2485,Z2485⟩,⟨Z3425,(R Z6650 u99 99),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R Z6831 u88 88),(R u1 Z44 1)⟩,⟨Z1079,Z4623,Z7654,Z1079⟩,⟨Z1937,(R Z5352 u90 90),Z1937,Z1937⟩,⟨Z2741,(R Z6108 u74 74),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z326 71),Z3866,Z6965,(R u71 Z326 71)⟩,⟨Z1341,(R Z4782 u76 76),Z1341,Z1341⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z5505 u63 63) u127 127),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u57 Z2948 57),(R Z6358 u88 88),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z632,Z4096,(R Z7148 u74 74),Z632⟩,⟨Z1580,(R Z4944 u90 90),Z1580,Z1580⟩,⟨(R Z2318 u46 46),(R Z5696 u114 114),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3202 126),(R Z6510 u88 88),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z856 65),(R Z4346 u114 114),Z7499,(R u65 Z856 65)⟩,⟨Z1788,(R (R Z5234 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u121 Z2544 121),(R Z5959 u74 74),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3458,Z6708,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3729,Z6850,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1124 u88 88),Z4659,(R (R Z7716 u88 88) u99 99),(R Z1124 u88 88)⟩,⟨Z1961,(R Z5380 u90 90),Z1961,Z1961⟩,⟨(R u62 Z2777 62),(R Z6154 u74 74),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3971 u63 63) u127 127),(R Z7041 u74 74),(R u1 Z392 1)⟩,⟨Z1379,(R (R (R Z4812 u63 63) u76 76) u127 127),Z1379,Z1379⟩,⟨(R Z2159 u46 46),Z5549,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2964 121),Z6400,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4208,(R Z7204 u88 88),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5000,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2380 126),(R (R Z5737 u63 63) u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3321,(R Z6551 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u20 Z922 20),(R Z4399 u114 114),(R Z7525 u28 28),(R u20 Z922 20)⟩,⟨Z1830,Z5263,Z1830,Z1830⟩,⟨Z2623,Z5994,Z2623,Z2623⟩,⟨Z3533,(R Z6740 u74 74),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3609,Z6763,(R u1 Z16 1)⟩,⟨(R u20 Z989 20),Z4499,(R Z7588 u28 28),(R u20 Z989 20)⟩,⟨(R Z1868 u99 99),(R Z5301 u114 114),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2668,(R Z6031 u74 74),Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3778,(R Z6884 u74 74),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z4718 u63 63) u127 127),(R (R Z7752 u28 28) u99 99),(R u71 Z1174 71)⟩,⟨(R u7 Z1993 7),(R Z5425 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2864,Z6212,Z2864,Z2864⟩⟩,⟨⟨Z499,(R Z4023 u76 76),(R (R Z7097 u28 28) u74 74),Z499⟩,⟨Z1459,(R (R Z4862 u76 76) u114 114),Z1459,Z1459⟩,⟨Z2242,Z5613,Z2242,Z2242⟩,⟨(R (R Z3097 u28 28) u64 64),Z6436,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4266 u90 90),(R Z7309 u88 88),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),(R (R Z5056 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u107 Z2434 107),Z5819,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3384,Z6610,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R Z6808 u28 28),(R u65 Z32 65)⟩,⟨Z1058,Z4563,Z7625,Z1058⟩,⟨Z1911,(R Z5332 u90 90),Z1911,Z1911⟩,⟨Z2700,Z6071,Z2700,Z2700⟩⟩,⟨⟨(R Z296 u72 72),Z3830,Z6903,(R Z296 u72 72)⟩,⟨(R u57 Z1253 57),(R (R (R Z4750 u63 63) u76 76) u127 127),(R Z7823 u99 99),(R u57 Z1253 57)⟩,⟨(R u56 Z2044 56),Z5471,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z6268 u99 99),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z599,Z4064,(R (R Z7128 u28 28) u74 74),Z599⟩,⟨(R u126 Z1541 126),(R Z4896 u76 76),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2271 107),(R (R Z5662 u63 63) u127 127),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6484,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4311 u63 63) u90 90) u127 127),Z7364,(R u1 Z814 1)⟩,⟨Z1743,Z5212,Z1743,Z1743⟩,⟨(R u80 Z2490 80),(R Z5855 u114 114),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3433,Z6664,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3677,(R Z6836 u88 88),(R u65 Z65 65)⟩,⟨Z1088,Z4635,(R (R Z7691 u28 28) u88 88),Z1088⟩,⟨(R Z1948 u46 46),(R Z5361 u90 90),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2752,(R Z6120 u74 74),Z2752,Z2752⟩⟩,⟨⟨(R u71 Z330 71),Z3875,(R (R Z6982 u28 28) u88 88),(R u71 Z330 71)⟩,⟨Z1359,(R (R Z4789 u76 76) u90 90),Z1359,Z1359⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5517,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2952 121),(R Z6364 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z644,Z4107,(R (R Z7155 u74 74) u99 99),Z644⟩,⟨Z1590,(R Z4950 u90 90),Z1590,Z1590⟩,⟨Z2325,Z5703,Z2325,Z2325⟩,⟨(R u126 Z3206 126),(R Z6518 u88 88),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u20 Z875 20),Z4364,Z7507,(R u20 Z875 20)⟩,⟨Z1818,(R Z5241 u114 114),Z1818,Z1818⟩,⟨(R u121 Z2551 121),Z5966,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3506,Z6719,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3737,(R Z6856 u99 99),(R u20 Z160 20)⟩,⟨(R Z1128 u88 88),(R (R Z4670 u63 63) u127 127),(R Z7721 u88 88),(R Z1128 u88 88)⟩,⟨Z1966,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1966,Z1966⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6163 u74 74),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3984 u76 76),(R Z7047 u74 74),(R u65 Z428 65)⟩,⟨Z1386,(R Z4827 u76 76),Z1386,Z1386⟩,⟨Z2183,Z5564,Z2183,Z2183⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6408 u88 88),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z686,Z4216,Z7221,Z686⟩,⟨Z1639,Z5010,Z1639,Z1639⟩,⟨(R u126 Z2388 126),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3326,(R Z6560 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z958,Z4415,Z7533,Z958⟩,⟨Z1836,Z5270,Z1836,Z1836⟩,⟨Z2637,(R Z6002 u99 99),Z2637,Z2637⟩,⟨Z3566,(R Z6744 u74 74),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,Z6773,(R u65 Z20 65)⟩,⟨(R (R u20 Z996 20) u28 28),Z4516,(R Z7592 u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1885,Z5308,Z1885,Z1885⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6046,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨Z267,Z3784,(R Z6889 u74 74),Z267⟩,⟨(R u20 Z1193 20),(R (R Z4732 u63 63) u127 127),(R Z7759 u28 28),(R u20 Z1193 20)⟩,⟨(R u71 Z2007 71),Z5446,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2875 u120 120) u127 127),Z6226,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4035 u76 76),(R Z7102 u74 74),(R Z518 u43 43)⟩,⟨(R Z1472 u30 30),(R (R Z4877 u76 76) u114 114),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2256,(R (R Z5631 u63 63) u127 127),Z2256,Z2256⟩,⟨Z3114,Z6448,Z3114,Z3114⟩⟩,⟨⟨(R u71 Z749 71),(R Z4275 u90 90),Z7326,(R u71 Z749 71)⟩,⟨Z1720,(R Z5197 u90 90),Z1720,Z1720⟩,⟨Z2454,Z5828,Z2454,Z2454⟩,⟨Z3390,Z6622,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,Z6814,(R u1 Z36 1)⟩,⟨Z1067,Z4570,(R Z7637 u88 88),Z1067⟩,⟨Z1920,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1920,Z1920⟩,⟨(R (R Z2716 u84 84) u114 114),Z6080,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u7 Z306 7),Z3854,Z6920,(R u7 Z306 7)⟩,⟨(R u121 Z1277 121),(R Z4772 u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2057,Z5490,Z2057,Z2057⟩,⟨(R u57 Z2940 57),Z6280,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z620,Z4076,(R (R Z7132 u28 28) u74 74),Z620⟩,⟨Z1553,Z4923,Z1553,Z1553⟩,⟨Z2279,Z5670,Z2279,Z2279⟩,⟨(R u62 Z3181 62),(R (R Z6495 u28 28) u88 88),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z840 65),Z4330,Z7489,(R u65 Z840 65)⟩,⟨Z1756,Z5218,Z1756,Z1756⟩,⟨(R u80 Z2499 80),(R (R (R Z5862 u63 63) u114 114) u127 127),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3445,Z6681,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3691,(R (R Z6841 u28 28) u99 99),(R Z87 u74 74)⟩,⟨(R Z1101 u30 30),(R (R Z4646 u63 63) u127 127),(R (R Z7696 u28 28) u88 88),(R Z1101 u30 30)⟩,⟨Z1952,(R Z5368 u90 90),Z1952,Z1952⟩,⟨Z2764,(R (R Z6127 u74 74) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z335 7),Z3879,(R Z6993 u28 28),(R u7 Z335 7)⟩,⟨(R Z1365 u28 28),(R (R Z4795 u76 76) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5534,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2956 121),(R Z6376 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z650,(R (R Z4119 u63 63) u127 127),(R Z7163 u74 74),Z650⟩,⟨(R Z1602 u127 127),(R (R Z4965 u63 63) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2334,(R Z5711 u114 114),Z2334,Z2334⟩,⟨(R u126 Z3210 126),(R Z6530 u88 88),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4376,(R Z7513 u88 88),(R (R Z911 u84 84) u90 90)⟩,⟨Z1822,Z5247,Z1822,Z1822⟩,⟨Z2581,Z5978,Z2581,Z2581⟩,⟨Z3517,Z6725,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3750,Z6861,(R (R Z189 u72 72) u76 76)⟩,⟨(R u7 Z1137 7),(R Z4679 u114 114),(R Z7727 u88 88),(R u7 Z1137 7)⟩,⟨Z1972,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1972,Z1972⟩,⟨(R u62 Z2792 62),Z6178,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z444,(R Z3995 u76 76),(R Z7082 u74 74),Z444⟩,⟨Z1390,(R (R (R Z4837 u63 63) u76 76) u127 127),Z1390,Z1390⟩,⟨(R Z2188 u74 74),(R Z5575 u114 114),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u57 Z3022 57),(R Z6412 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z703 u74 74),Z4228,Z7234,(R Z703 u74 74)⟩,⟨(R Z1654 u88 88),Z5017,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u126 Z2394 126),(R (R Z5749 u63 63) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3339,(R Z6566 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z967 u84 84),(R Z4447 u114 114),Z7552,(R Z967 u84 84)⟩,⟨Z1856,Z5275,Z1856,Z1856⟩,⟨Z2646,Z6010,Z2646,Z2646⟩,⟨Z3572,Z6750,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,(R Z6796 u28 28),(R u65 Z24 65)⟩,⟨Z1044,(R Z4532 u114 114),(R Z7596 u28 28),Z1044⟩,⟨Z1897,(R Z5316 u90 90),Z1897,Z1897⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6052,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨Z271,Z3805,(R Z6893 u74 74),Z271⟩,⟨(R u20 Z1199 20),(R Z4738 u76 76),(R Z7764 u28 28),(R u20 Z1199 20)⟩,⟨(R u71 Z2019 71),(R Z5458 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u56 Z2884 56),Z6245,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u107 Z538 107),(R (R (R Z4046 u63 63) u76 76) u127 127),(R (R Z7107 u74 74) u88 88),(R u107 Z538 107)⟩,⟨Z1495,(R (R Z4883 u76 76) u114 114),Z1495,Z1495⟩,⟨Z2260,(R (R Z5646 u63 63) u127 127),Z2260,Z2260⟩,⟨Z3118,(R Z6456 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R u80 Z794 80),(R Z4288 u90 90),(R (R Z7346 u88 88) u99 99),(R u80 Z794 80)⟩,⟨Z1729,(R (R Z5202 u90 90) u114 114),Z1729,Z1729⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R Z5837 u63 63) u127 127),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3417,(R Z6634 u99 99),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,Z6823,(R u1 Z40 1)⟩,⟨Z1074,(R (R Z4585 u63 63) u127 127),(R Z7646 u28 28),Z1074⟩,⟨Z1924,(R (R Z5346 u90 90) u114 114),Z1924,Z1924⟩,⟨Z2722,Z6098,Z2722,Z2722⟩⟩,⟨⟨(R u7 Z316 7),Z3861,Z6953,(R u7 Z316 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4777 u76 76),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2078 u72 72),(R Z5495 u114 114),(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u57 Z2944 57),Z6350,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z625,Z4084,(R Z7141 u74 74),Z625⟩,⟨(R Z1575 u63 63),Z4935,(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨Z2295,(R (R Z5686 u63 63) u127 127),Z2295,Z2295⟩,⟨(R u126 Z3198 126),(R Z6502 u88 88),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z849 65),Z4340,(R Z7494 u99 99),(R u65 Z849 65)⟩,⟨(R Z1762 u114 114),Z5227,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u57 Z2509 57),Z5954,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3452,Z6688,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3710,(R Z6845 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1112,(R Z4651 u114 114),(R Z7706 u88 88),Z1112⟩,⟨Z1956,(R Z5375 u90 90),Z1956,Z1956⟩,⟨Z2770,(R Z6136 u74 74),Z2770,Z2770⟩⟩,⟨⟨(R u7 Z341 7),Z3915,Z7025,(R u7 Z341 7)⟩,⟨Z1373,(R (R Z4807 u76 76) u114 114),Z1373,Z1373⟩,⟨(R u121 Z2128 121),(R (R Z5541 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2960 121),Z6386,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),Z4197,Z7176,(R (R Z674 u16 16) u46 46)⟩,⟨Z1606,(R (R Z4978 u63 63) u127 127),Z1606,Z1606⟩,⟨Z2344,Z5727,Z2344,Z2344⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z6544 u28 28) u99 99),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z4391,(R Z7517 u88 88),(R (R Z915 u90 90) u114 114)⟩,⟨Z1826,(R (R Z5257 u63 63) u127 127),Z1826,Z1826⟩,⟨Z2586,(R Z5986 u88 88),Z2586,Z2586⟩,⟨Z3524,(R Z6735 u74 74),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z194,Z3757,(R Z6867 u99 99),Z194⟩,⟨(R u7 Z1145 7),(R (R (R Z4690 u63 63) u114 114) u127 127),(R Z7736 u28 28),(R u7 Z1145 7)⟩,⟨Z1976,(R (R (R (R Z5407 u63 63) u90 90) u114 114) u127 127),Z1976,Z1976⟩,⟨(R (R Z2821 u114 114) u120 120),Z6188,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨Z455,(R Z4008 u76 76),(R Z7086 u74 74),Z455⟩,⟨Z1427,(R (R Z4843 u76 76) u114 114),Z1427,Z1427⟩,⟨(R u107 Z2222 107),(R (R Z5583 u63 63) u127 127),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 Z3048 121),Z6420,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4240,(R Z7249 u28 28),(R u7 Z720 7)⟩,⟨(R u1 Z1669 1),(R Z5036 u114 114),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R Z2422 u43 43) u63 63),(R (R Z5773 u63 63) u127 127),(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,⟨Z3353,Z6580,Z3353,Z3353⟩⟩,⟨⟨(R u20 Z973 20),Z4475,(R Z7568 u28 28),(R u20 Z973 20)⟩,⟨Z1860,Z5290,Z1860,Z1860⟩,⟨(R Z2660 u99 99),Z6018,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3589,(R Z6754 u28 28),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3596,Z6759,(R u1 Z12 1)⟩,⟨(R u20 Z982 20),(R Z4491 u114 114),(R Z7584 u88 88),(R u20 Z982 20)⟩,⟨(R Z1865 u99 99),(R (R Z5297 u63 63) u127 127),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R Z2665 u99 99),Z6028,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3763,Z6876,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z4706 u63 63) u127 127),(R Z7745 u28 28),(R u71 Z1169 71)⟩,⟨(R u7 Z1987 7),Z5418,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u56 Z2832 56),(R Z6196 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z464,(R Z4019 u76 76),(R Z7093 u74 74),Z464⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z4854 u76 76),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u107 (R Z2239 u99 99) 107),(R Z5602 u114 114),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨(R Z3092 u64 64),Z6430,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4252 u63 63) u127 127),Z7285,(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1694 65),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2429,(R (R Z5782 u63 63) u127 127),Z2429,Z2429⟩,⟨Z3375,Z6600,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,Z6804,(R u65 Z29 65)⟩,⟨Z1053,Z4559,Z7620,Z1053⟩,⟨Z1905,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1905,Z1905⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6062 u28 28),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨Z293,Z3827,(R Z6898 u74 74),Z293⟩,⟨(R u57 Z1242 57),(R (R Z4745 u76 76) u114 114),(R Z7801 u99 99),(R u57 Z1242 57)⟩,⟨(R u56 Z2038 56),(R Z5467 u114 114),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u56 Z2897 56),(R Z6256 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z561,(R Z4059 u90 90),(R (R Z7123 u74 74) u88 88),Z561⟩,⟨(R u126 Z1530 126),(R (R Z4892 u76 76) u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2267 u43 43),Z5656,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3124,Z6476,Z3124,Z3124⟩⟩,⟨⟨(R u80 (R (R Z809 u72 72) u76 76) 80),(R Z4306 u90 90),(R Z7356 u28 28),(R u80 (R (R Z809 u72 72) u76 76) 80)⟩,⟨Z1738,Z5208,Z1738,Z1738⟩,⟨(R u80 Z2487 80),(R (R Z5849 u63 63) u127 127),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3427,(R Z6652 u99 99),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R (R Z6832 u88 88) u99 99),(R u1 Z45 1)⟩,⟨Z1082,Z4624,(R (R Z7688 u28 28) u88 88),Z1082⟩,⟨Z1943,(R Z5353 u90 90),Z1943,Z1943⟩,⟨Z2744,(R Z6114 u74 74),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z327 71),Z3868,(R Z6972 u28 28),(R u71 Z327 71)⟩,⟨Z1352,(R (R (R Z4783 u63 63) u76 76) u127 127),Z1352,Z1352⟩,⟨Z2083,(R (R Z5508 u63 63) u127 127),Z2083,Z2083⟩,⟨(R u121 Z2949 121),(R Z6359 u88 88),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z635,(R Z4098 u114 114),(R Z7149 u74 74),Z635⟩,⟨Z1581,(R (R Z4946 u90 90) u114 114),Z1581,Z1581⟩,⟨(R Z2319 u46 46),(R (R (R Z5697 u63 63) u114 114) u127 127),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 Z3203 126),(R Z6512 u88 88),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z859,(R Z4348 u114 114),Z7503,Z859⟩,⟨(R Z1789 u43 43),Z5237,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2547 121),(R Z5960 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3501,Z6710,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3732,Z6851,Z141⟩,⟨(R Z1125 u88 88),Z4660,(R Z7718 u88 88),(R Z1125 u88 88)⟩,⟨Z1962,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1962,Z1962⟩,⟨(R u62 Z2780 62),(R Z6155 u74 74),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3974 u76 76),(R (R Z7042 u74 74) u88 88),(R u1 Z398 1)⟩,⟨Z1381,(R Z4816 u76 76),Z1381,Z1381⟩,⟨(R Z2161 u46 46),(R (R Z5550 u63 63) u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6402,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u80 Z680 80),Z4211,Z7209,(R u80 Z680 80)⟩,⟨Z1633,(R (R Z5001 u63 63) u127 127),Z1633,Z1633⟩,⟨(R u126 Z2382 126),(R Z5738 u114 114),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3322,(R Z6552 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u20 Z926 20),(R Z4400 u114 114),(R Z7526 u28 28),(R u20 Z926 20)⟩,⟨Z1831,Z5264,Z1831,Z1831⟩,⟨Z2630,Z5996,Z2630,Z2630⟩,⟨Z3534,(R (R Z6741 u74 74) u99 99),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3610,(R Z6768 u88 88),(R u1 Z17 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z4510 u63 63) u127 127),(R Z7589 u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z1869 u99 99),(R (R (R Z5302 u63 63) u114 114) u127 127),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u20 Z2670 20),(R Z6032 u74 74),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z247,Z3780,(R Z6885 u74 74),Z247⟩,⟨(R u71 Z1175 71),(R (R Z4719 u63 63) u127 127),(R (R Z7753 u28 28) u99 99),(R u71 Z1175 71)⟩,⟨(R u7 Z1995 7),(R (R Z5430 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2872 u120 120) u127 127),Z6214,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z514,(R Z4024 u76 76),(R Z7099 u74 74),Z514⟩,⟨Z1461,(R Z4864 u76 76),Z1461,Z1461⟩,⟨Z2253,(R (R Z5616 u63 63) u127 127),Z2253,Z2253⟩,⟨Z3105,Z6438,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z745 71),(R Z4267 u90 90),(R Z7310 u28 28),(R u71 Z745 71)⟩,⟨(R Z1706 u99 99),(R Z5193 u90 90),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u107 Z2438 107),(R Z5824 u114 114),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3385,Z6611,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,(R Z6811 u99 99),(R u65 Z33 65)⟩,⟨Z1060,Z4564,Z7628,Z1060⟩,⟨Z1914,(R Z5335 u90 90),Z1914,Z1914⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6074 u99 99),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R Z297 u72 72),Z3832,Z6905,(R Z297 u72 72)⟩,⟨(R u57 Z1254 57),(R (R Z4768 u76 76) u90 90),(R Z7825 u99 99),(R u57 Z1254 57)⟩,⟨(R u56 Z2047 56),(R (R Z5472 u63 63) u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u56 Z2904 56) u64 64),Z6271,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z609,Z4066,(R (R Z7129 u28 28) u74 74),Z609⟩,⟨(R u126 Z1542 126),(R (R (R Z4900 u63 63) u76 76) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u107 Z2273 107),Z5665,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6488,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u1 Z817 1),Z4316,Z7383,(R u1 Z817 1)⟩,⟨Z1749,Z5214,Z1749,Z1749⟩,⟨(R u80 Z2493 80),(R (R (R Z5856 u63 63) u114 114) u127 127),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3437,Z6672,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3679,(R Z6837 u88 88),(R u65 Z67 65)⟩,⟨Z1095,Z4636,(R (R Z7692 u28 28) u88 88),Z1095⟩,⟨(R Z1949 u46 46),(R (R (R Z5362 u63 63) u90 90) u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2755,(R Z6122 u74 74),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z331 71),Z3876,(R Z6986 u88 88),(R u71 Z331 71)⟩,⟨Z1361,(R (R Z4791 u76 76) u90 90),Z1361,Z1361⟩,⟨(R u121 Z2115 121),(R (R Z5520 u63 63) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2953 121),Z6368,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z646,Z4108,(R (R Z7156 u74 74) u99 99),Z646⟩,⟨Z1591,(R (R (R Z4951 u63 63) u90 90) u127 127),Z1591,Z1591⟩,⟨Z2328,(R (R Z5704 u63 63) u127 127),Z2328,Z2328⟩,⟨(R u126 Z3207 126),(R Z6520 u88 88),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4366 u63 63) u127 127),Z7508,(R u20 Z877 20)⟩,⟨Z1819,Z5242,Z1819,Z1819⟩,⟨(R Z2556 u114 114),Z5968,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3509,(R Z6720 u88 88),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3738,Z6858,(R u20 Z161 20)⟩,⟨Z1129,(R (R Z4671 u63 63) u127 127),(R Z7722 u88 88),Z1129⟩,⟨Z1968,(R (R Z5397 u90 90) u114 114),Z1968,Z1968⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6164 u74 74),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z3986 u76 76) u90 90),(R Z7052 u74 74),(R u65 Z430 65)⟩,⟨Z1387,(R Z4828 u76 76),Z1387,Z1387⟩,⟨(R Z2185 u74 74),(R (R Z5565 u63 63) u127 127),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6409 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z687,Z4223,Z7223,Z687⟩,⟨(R u80 Z1642 80),(R (R Z5011 u63 63) u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u126 Z2390 126),Z5743,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3328,(R Z6562 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z961,Z4416,Z7537,Z961⟩,⟨Z1837,(R Z5271 u114 114),Z1837,Z1837⟩,⟨Z2640,(R Z6004 u99 99),Z2640,Z2640⟩,⟨Z3568,(R Z6745 u74 74),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,Z6793,(R u65 Z21 65)⟩,⟨Z1023,Z4523,(R Z7593 u28 28),Z1023⟩,⟨Z1888,(R (R Z5309 u63 63) u127 127),Z1888,Z1888⟩,⟨(R u20 Z2675 20),Z6047,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z268,Z3789,(R (R Z6890 u74 74) u88 88),Z268⟩,⟨(R u20 Z1194 20),(R Z4734 u76 76),(R Z7760 u28 28),(R u20 Z1194 20)⟩,⟨(R u71 Z2012 71),Z5450,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6232,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4036 u76 76),(R Z7103 u74 74),(R Z519 u43 43)⟩,⟨Z1476,(R Z4878 u76 76),Z1476,Z1476⟩,⟨Z2257,Z5634,Z2257,Z2257⟩,⟨Z3115,(R Z6450 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z751 71),(R Z4276 u90 90),(R Z7333 u28 28),(R u71 Z751 71)⟩,⟨Z1723,(R Z5198 u90 90),Z1723,Z1723⟩,⟨Z2459,(R (R Z5831 u63 63) u127 127),Z2459,Z2459⟩,⟨Z3412,Z6626,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3653,Z6816,(R u1 Z37 1)⟩,⟨Z1070,Z4575,(R Z7638 u88 88),Z1070⟩,⟨Z1921,(R Z5341 u90 90),Z1921,Z1921⟩,⟨(R (R Z2717 u84 84) u120 120),Z6084,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z309 7),Z3858,(R Z6921 u88 88),(R u7 Z309 7)⟩,⟨(R u121 Z1279 121),(R Z4773 u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2058,Z5492,Z2058,Z2058⟩,⟨(R u57 Z2941 57),Z6284,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z621,Z4079,(R (R Z7133 u28 28) u74 74),Z621⟩,⟨Z1554,Z4926,Z1554,Z1554⟩,⟨Z2280,(R (R Z5671 u63 63) u127 127),Z2280,Z2280⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z6496 u28 28) u88 88),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4331,(R Z7490 u88 88),(R u65 Z843 65)⟩,⟨(R Z1759 u114 114),(R (R Z5221 u63 63) u127 127),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u80 Z2500 80),(R (R Z5868 u63 63) u127 127),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3446,Z6682,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z88,Z3696,(R Z6842 u28 28),Z88⟩,⟨(R Z1102 u30 30),(R (R Z4647 u63 63) u127 127),(R Z7699 u88 88),(R Z1102 u30 30)⟩,⟨Z1953,(R Z5371 u90 90),Z1953,Z1953⟩,⟨Z2766,(R (R Z6128 u74 74) u88 88),Z2766,Z2766⟩⟩,⟨⟨(R u7 Z337 7),Z3881,(R Z6995 u28 28),(R u7 Z337 7)⟩,⟨Z1369,(R (R Z4797 u76 76) u90 90),Z1369,Z1369⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5536 u114 114),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2957 121),Z6380,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z651,(R Z4190 u90 90),(R Z7165 u74 74),Z651⟩,⟨(R Z1603 u127 127),Z4969,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2336,Z5712,Z2336,Z2336⟩,⟨(R u126 Z3302 126),(R Z6532 u88 88),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4382,(R Z7514 u88 88),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1823,Z5248,Z1823,Z1823⟩,⟨Z2582,Z5980,Z2582,Z2582⟩,⟨Z3519,(R Z6731 u74 74),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3752,(R Z6864 u99 99),(R (R Z190 u72 72) u84 84)⟩,⟨(R u7 Z1139 7),(R Z4686 u114 114),(R Z7728 u88 88),(R u7 Z1139 7)⟩,⟨Z1973,(R (R Z5403 u90 90) u114 114),Z1973,Z1973⟩,⟨(R u126 Z2806 126),Z6180,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z452,(R Z3996 u76 76),(R Z7083 u74 74),Z452⟩,⟨Z1391,(R Z4838 u76 76),Z1391,Z1391⟩,⟨(R u107 Z2216 107),(R (R (R Z5576 u63 63) u114 114) u127 127),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u57 Z3033 57),Z6414,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z705,(R Z4230 u114 114),(R (R Z7238 u28 28) u88 88),Z705⟩,⟨Z1659,Z5019,Z1659,Z1659⟩,⟨Z2396,(R (R Z5752 u63 63) u127 127),Z2396,Z2396⟩,⟨Z3341,(R Z6568 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z968 u84 84),Z4455,Z7557,(R Z968 u84 84)⟩,⟨Z1857,(R (R Z5276 u63 63) u127 127),Z1857,Z1857⟩,⟨Z2648,Z6012,Z2648,Z2648⟩,⟨Z3574,Z6751,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,Z6797,(R u65 Z25 65)⟩,⟨Z1046,Z4539,Z7599,Z1046⟩,⟨Z1899,(R Z5317 u90 90),Z1899,Z1899⟩,⟨Z2680,Z6054,Z2680,Z2680⟩⟩,⟨⟨Z272,Z3806,(R (R Z6894 u74 74) u99 99),Z272⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z4739 u76 76),(R Z7765 u28 28),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u71 Z2023 71),Z5459,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u56 Z2885 56),Z6247,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R Z540 u76 76),Z4054,(R (R Z7108 u28 28) u74 74),(R Z540 u76 76)⟩,⟨Z1496,(R Z4884 u76 76),Z1496,Z1496⟩,⟨Z2261,Z5648,Z2261,Z2261⟩,⟨Z3119,Z6460,Z3119,Z3119⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4290 u90 90) u114 114),(R Z7347 u88 88),(R u80 Z800 80)⟩,⟨Z1732,(R Z5203 u90 90),Z1732,Z1732⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z5838 u114 114),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3420,(R Z6636 u99 99),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,Z6825,(R u1 Z41 1)⟩,⟨Z1075,(R (R Z4586 u63 63) u127 127),(R Z7647 u28 28),Z1075⟩,⟨Z1925,(R Z5348 u90 90),Z1925,Z1925⟩,⟨Z2723,Z6100,Z2723,Z2723⟩⟩,⟨⟨(R u7 Z317 7),Z3862,Z6955,(R u7 Z317 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z4778 u76 76) u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2079 u72 72) u120 120),(R Z5497 u114 114),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u57 Z2945 57),Z6352,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z628,Z4091,(R (R Z7145 u74 74) u99 99),Z628⟩,⟨(R Z1577 u63 63),(R (R Z4936 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2310,(R Z5687 u114 114),Z2310,Z2310⟩,⟨(R u126 Z3199 126),(R Z6504 u88 88),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z851 65),Z4342,Z7495,(R u65 Z851 65)⟩,⟨(R Z1763 u114 114),(R Z5229 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u57 Z2512 57),Z5956,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3454,Z6694,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3712,(R Z6846 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1119,(R Z4652 u114 114),(R Z7708 u88 88),Z1119⟩,⟨Z1957,(R (R Z5376 u90 90) u114 114),Z1957,Z1957⟩,⟨Z2771,(R Z6146 u74 74),Z2771,Z2771⟩⟩,⟨⟨(R u7 Z344 7),Z3927,(R Z7037 u74 74),(R u7 Z344 7)⟩,⟨Z1374,(R Z4808 u76 76),Z1374,Z1374⟩,⟨Z2136,Z5543,Z2136,Z2136⟩,⟨(R u121 Z2961 121),Z6392,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4199,(R Z7178 u28 28),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z4981,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2345,(R Z5732 u114 114),Z2345,Z2345⟩,⟨Z3318,(R Z6548 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4392,(R Z7518 u88 88),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1827,Z5260,Z1827,Z1827⟩,⟨Z2613,(R Z5988 u88 88),Z2613,Z2613⟩,⟨Z3527,(R (R Z6737 u74 74) u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3759,Z6869,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z4691 u63 63) u114 114) u127 127),(R (R Z7741 u28 28) u99 99),(R u7 Z1146 7)⟩,⟨Z1977,(R Z5410 u90 90),Z1977,Z1977⟩,⟨Z2825,(R Z6190 u88 88),Z2825,Z2825⟩⟩,⟨⟨Z456,(R Z4010 u76 76),(R (R Z7088 u74 74) u99 99),Z456⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z4848 u63 63) u76 76) u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2225 107),(R (R Z5586 u63 63) u127 127),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6422 u99 99),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4246,(R Z7252 u28 28),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z5038,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2423 u43 43),(R Z5774 u114 114),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3355,Z6582,Z3355,Z3355⟩⟩,⟨⟨(R u20 Z974 20),Z4476,Z7572,(R u20 Z974 20)⟩,⟨Z1861,(R (R Z5291 u63 63) u127 127),Z1861,Z1861⟩,⟨Z2661,Z6020,Z2661,Z2661⟩,⟨Z3591,Z6755,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38014 ok38014)
