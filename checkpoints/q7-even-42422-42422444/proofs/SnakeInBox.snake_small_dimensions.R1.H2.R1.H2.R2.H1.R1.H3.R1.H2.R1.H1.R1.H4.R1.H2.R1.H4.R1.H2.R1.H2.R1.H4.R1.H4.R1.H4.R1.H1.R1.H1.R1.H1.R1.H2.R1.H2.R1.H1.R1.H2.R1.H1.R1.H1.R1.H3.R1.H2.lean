import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s26861 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12214681654) (lf 90117) (lf 90117)) (node (lf 35737416605737) (lf 109959619084340) (lf 35737416605737) (lf 35737416605737)) (node (lf 9224371956933029675162) (lf 1130534359092019232) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3309863)) (node (node (lf 81000834017446539126980612) (lf 8456044572) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11732696719070832541726) (lf 1116992771602710582) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 8121032807) (lf 5903624711100845686792) (lf 8121032807) (lf 8121032807)) (lf 3277145)) (node (node (lf 1269906) (lf 136347495776284) (lf 1269906) (lf 1269906)) (node (lf 15638012101) (lf 918844283602698312) (lf 15638012101) (lf 15638012101)) (node (lf 1007699) (lf 6494001592850987663380) (lf 1007699) (lf 1007699)) (lf 11543085067)) (node (node (lf 56628540137507) (lf 94565113954348) (lf 56628540137507) (lf 56628540137507)) (node (lf 6107586579) (lf 1130511267736879112) (lf 6107586579) (lf 6107586579)) (node (lf 69826975096895) (lf 7231916400593078714404) (lf 69826975096895) (lf 69826975096895)) (lf 119855223881739))) (node (node (node (lf 1597603) (lf 123158187999296) (lf 1597603) (lf 1597603)) (node (lf 100067571941522) (lf 123153758814260) (lf 100067571941522) (lf 100067571941522)) (node (lf 12913288357932668928030) (lf 1130500274902138922) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3375413)) (node (node (lf 3288473609) (lf 918834384642424860) (lf 3288473609) (lf 3288473609)) (node (lf 9445602264933595545776) (lf 981896874993221690) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61030211084363) (lf 828759097586614280) (lf 61030211084363) (lf 61030211084363)) (lf 3514795)) (node (node (lf 6375612447) (lf 105557411659816) (lf 6375612447) (lf 6375612447)) (node (lf 8560262142083443753096) (lf 1008918475173527628) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 991349) (lf 999900282278887444) (lf 991349) (lf 991349)) (lf 105557411463175)) (node (node (lf 57727649128457) (lf 900814491930394668) (lf 57727649128457) (lf 57727649128457)) (node (lf 119311307530389) (lf 1130500272888872972) (lf 119311307530389) (lf 119311307530389)) (node (lf 3260675) (lf 114361558679590) (lf 3260675) (lf 3260675)) (lf 15435874332))) (node (node (node (lf 13221568645) (lf 136353133035596) (lf 13221568645) (lf 13221568645)) (node (lf 105015777091751) (lf 7822284278442500816950) (lf 105015777091751) (lf 105015777091751)) (node (lf 9445746397715736690848) (lf 1130534360165761072) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3211583)) (node (node (lf 14161240211) (lf 900825483422728220) (lf 14161240211) (lf 14161240211)) (node (lf 1613893) (lf 123152416636986) (lf 1613893) (lf 1613893)) (node (lf 7315742765) (lf 936830095748923404) (lf 7315742765) (lf 7315742765)) (lf 3457393)) (node (node (lf 10625756950164884652048) (lf 119852807700520) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 42336231399437) (lf 1117009264277127252) (lf 42336231399437) (lf 42336231399437)) (node (lf 2039929) (lf 828753601236353050) (lf 2039929) (lf 2039929)) (lf 94561892663303)) (node (node (lf 26941055082509) (lf 94566456573996) (lf 26941055082509) (lf 26941055082509)) (node (lf 2023647) (lf 1130491477466808342) (lf 2023647) (lf 2023647)) (node (lf 3162383) (lf 1071961177267748926) (lf 3162383) (lf 3162383)) (lf 16643981352))) (node (node (node (lf 1122436) (lf 15033417824) (lf 1122436) (lf 1122436)) (node (lf 34638576115739) (lf 8043735279319965663286) (lf 34638576115739) (lf 34638576115739)) (node (lf 129757540286628) (lf 1130514570298343492) (lf 129757540286628) (lf 129757540286628)) (lf 3490121)) (node (node (lf 1252017190627065862) (lf 1117004865827602460) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 13758931077) (lf 8486457142587358347328) (lf 13758931077) (lf 13758931077)) (node (lf 7449976937) (lf 114361558466572) (lf 7449976937) (lf 7449976937)) (lf 3375485)) (node (node (lf 11476967587) (lf 981901273039798312) (lf 11476967587) (lf 11476967587)) (node (lf 8707854109071898132620) (lf 138000521404464) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1007675) (lf 114361558630432) (lf 1007675) (lf 1007675)) (lf 7114014731)) (node (node (lf 8707655931444491223180) (lf 119852807700532) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 136904298930389) (lf 138001058578458) (lf 136904298930389) (lf 136904298930389)) (lf 3244315) (lf 13690830900)))) (node (node (node (node (lf 155655) (lf 13690830906) (lf 155655) (lf 155655)) (node (lf 35737416572945) (lf 1117004865827602484) (lf 35737416572945) (lf 35737416572945)) (node (lf 14832853197) (lf 138001058660388) (lf 14832853197) (lf 14832853197)) (lf 3195179)) (node (node (lf 112161729912964) (lf 94565113888796) (lf 112161729912964) (lf 112161729912964)) (node (lf 175926223028272) (lf 981890277923356730) (lf 175926223028272) (lf 175926223028272)) (node (lf 66527500754985) (lf 8559955857719852957704) (lf 66527500754985) (lf 66527500754985)) (lf 3473755)) (node (node (lf 14631002258) (lf 819749693805658152) (lf 14631002258) (lf 14631002258)) (node (lf 14027399305) (lf 981894678385999944) (lf 14027399305) (lf 14027399305)) (node (lf 111830139851395718072385586) (lf 6494019607249497178132) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 12885426187)) (node (node (lf 10847144912192639614982) (lf 8264961094718503436332) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14295916691) (lf 1130525561388253192) (lf 14295916691) (lf 14295916691)) (node (lf 14093884496544902398014) (lf 8781442902787499622436) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 136347898544139))) (node (node (node (lf 1409359877) (lf 12885934144) (lf 1409359877) (lf 1409359877)) (node (lf 11363716796102272647188) (lf 136347898544180) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1843297) (lf 1130525563669954602) (lf 1843297) (lf 1843297)) (lf 3506485)) (node (node (lf 1812111379) (lf 1035927976698888220) (lf 1812111379) (lf 1812111379)) (node (lf 5033730115) (lf 112158642372666) (lf 5033730115) (lf 5033730115)) (node (lf 61030076801099) (lf 8781695088973470040072) (lf 61030076801099) (lf 61030076801099)) (lf 3457383)) (node (node (lf 4228112407) (lf 123151745187880) (lf 4228112407) (lf 4228112407)) (node (lf 58829979607107) (lf 1117004866230616140) (lf 58829979607107) (lf 58829979607107)) (node (lf 8523817079) (lf 972891878654148628) (lf 8523817079) (lf 8523817079)) (lf 119852807454731)) (node (node (lf 58827831877675) (lf 918828889097732140) (lf 58827831877675) (lf 58827831877675)) (node (lf 990910679573217476) (lf 1130525561656688652) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3449251) (lf 1071957877524906022) (lf 3449251) (lf 3449251)) (lf 11543085096))) (node (node (node (lf 11074183301) (lf 126458065109076) (lf 11074183301) (lf 11074183301)) (node (lf 9076653869361651925158) (lf 9150449851752004452406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6913024067) (lf 13960151157) (lf 6913024067) (lf 6913024067)) (lf 3375425)) (node (node (lf 46732801122323) (lf 1008911876090232860) (lf 46732801122323) (lf 46732801122323)) (node (lf 11953832472922519257092) (lf 126452293746746) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1941709) (lf 8781316788803793485836) (lf 1941709) (lf 1941709)) (lf 3424627)) (node (node (lf 1835169) (lf 8456192040) (lf 1835169) (lf 1835169)) (node (lf 12249124496039062568972) (lf 1117012562409242714) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1693419988130267224) (lf 7969849208440028119066) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 105557411659787)) (node (node (lf 11068532857727317475340) (lf 900819985864507444) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53332287332425) (lf 1130500273559961622) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293455) (lf 127557308973160) (lf 3293455) (lf 3293455)) (lf 109962706092076))) (node (node (node (lf 1638537) (lf 16643981418) (lf 1638537) (lf 1638537)) (node (lf 11585104751532957909018) (lf 9150539923744552026166) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 61029808365607) (lf 1130525565817438282) (lf 61029808365607) (lf 61029808365607)) (lf 3293515)) (node (node (lf 12282159251) (lf 1117009263874179100) (lf 12282159251) (lf 12282159251)) (node (lf 1892553) (lf 8265123235300205346880) (lf 1892553) (lf 1892553)) (node (lf 202317522370664) (lf 828747003763834900) (lf 202317522370664) (lf 202317522370664)) (lf 3473789)) (node (node (lf 15235080355) (lf 1008926169741606952) (lf 15235080355) (lf 15235080355)) (node (lf 7449731147) (lf 138004682154094) (lf 7449731147) (lf 7449731147)) (node (lf 2056429) (lf 8781505950983259668512) (lf 2056429) (lf 2056429)) (lf 1008911876090232839)) (node (node (lf 1450155) (lf 8456192052) (lf 1450155) (lf 1450155)) (node (lf 1794139) (lf 138002669191194) (lf 1794139) (lf 1794139)) (lf 3440925) (lf 15435874356)))) (node (node (node (node (lf 548883) (lf 15435874362) (lf 548883) (lf 548883)) (node (lf 12886352044) (lf 1117009263874179124) (lf 12886352044) (lf 12886352044)) (node (lf 1826911) (lf 1130496976098770982) (lf 1826911) (lf 1826911)) (lf 3326251)) (node (node (lf 647185) (lf 112155286732828) (lf 647185) (lf 647185)) (node (lf 106115691389105) (lf 1116998268757737530) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047028777) (lf 828752500516749320) (lf 7047028777) (lf 7047028777)) (lf 3211615)) (node (node (lf 18143888187405) (lf 918828887084204072) (lf 18143888187405) (lf 18143888187405)) (node (lf 128107132035269) (lf 954875278302806092) (lf 128107132035269) (lf 128107132035269)) (node (lf 2023603) (lf 7010555462912068419604) (lf 2023603) (lf 2023603)) (lf 15435874315)) (node (node (lf 22542605918217) (lf 918828887084318764) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698569875) (lf 666609718919331852) (lf 14698569875) (lf 14698569875)) (node (lf 17248821441) (lf 8781695104366632828964) (lf 17248821441) (lf 17248821441)) (lf 12214255644))) (node (node (node (lf 2483134469) (lf 126457259802696) (lf 2483134469) (lf 2483134469)) (node (lf 34638307581975) (lf 954863182198292534) (lf 34638307581975) (lf 34638307581975)) (node (lf 193520556818464) (lf 1130511270421233712) (lf 193520556818464) (lf 193520556818464)) (lf 3424567)) (node (node (lf 10134659219) (lf 105557411708956) (lf 10134659219) (lf 10134659219)) (node (lf 1614019) (lf 116555346772026) (lf 1614019) (lf 1614019)) (node (lf 109412288176133265261609034) (lf 6051198665889813790732) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3457387)) (node (node (lf 35736342749213) (lf 900819985864507432) (lf 35736342749213) (lf 35736342749213)) (node (lf 99740291233317385788735498) (lf 981901275455766612) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523800631) (lf 7969714098252183502870) (lf 8523800631) (lf 8523800631)) (lf 136347495137291)) (node (node (lf 10994736881380184383498) (lf 954857687458938924) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 990910679573102740) (lf 1130493676355878932) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3178761) (lf 8781695105466144456742) (lf 3178761) (lf 3178761)) (lf 12885426216))) (node (node (node (lf 188423) (lf 123159932829786) (lf 188423) (lf 188423)) (node (lf 9076653868811560468630) (lf 8265042165009354391606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859747) (lf 138004682702958) (lf 1859747) (lf 1859747)) (lf 3522881)) (node (node (lf 46732801122309) (lf 105561572507676) (lf 46732801122309) (lf 46732801122309)) (node (lf 13758931139) (lf 8265042170506912530496) (lf 13758931139) (lf 13758931139)) (node (lf 7449960551) (lf 936836692818788364) (lf 7449960551) (lf 7449960551)) (lf 3408249)) (node (node (lf 2885984291) (lf 105560230330408) (lf 2885984291) (lf 2885984291)) (node (lf 114912724082829) (lf 123153758896224) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153058410315186360) (lf 7969732118148251156512) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 8456142859)) (node (node (lf 103915728511141) (lf 1035927976698888244) (lf 103915728511141) (lf 103915728511141)) (node (lf 1549291054346960968) (lf 138002669158422) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3162391) (lf 123156845821996))) (node (node (node (lf 614411) (lf 3489988636) (lf 614411) (lf 614411)) (node (lf 1564735) (lf 9150566945342316298294) (lf 1564735) (lf 1564735)) (node (lf 16040927463) (lf 118761215451224) (lf 16040927463) (lf 16040927463)) (lf 3490125)) (node (node (lf 50029725442067) (lf 1117012562409111580) (lf 50029725442067) (lf 50029725442067)) (node (lf 57730333745221) (lf 9150593972437638709312) (lf 57730333745221) (lf 57730333745221)) (node (lf 974965) (lf 828750302298767380) (lf 974965) (lf 974965)) (lf 3383707)) (node (node (lf 1351717) (lf 1035951066443415592) (lf 1351717) (lf 1351717)) (node (lf 123159329734856) (lf 1130488177992351752) (lf 123159329734856) (lf 123159329734856)) (node (lf 2105565) (lf 8781623044573571514400) (lf 2105565) (lf 2105565)) (lf 1117004865827602443)) (node (node (lf 1400999) (lf 981890277923356724) (lf 1400999) (lf 1400999)) (node (lf 12765696389844703002698) (lf 1130493677161185312) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3178785) (lf 12214288438)))) (node (node (node (node (lf 1335429) (lf 109964048269376) (lf 1335429) (lf 1335429)) (node (lf 3959873587) (lf 119855223881780) (lf 3959873587) (lf 3959873587)) (node (lf 69825498701903) (lf 1130514568285077542) (lf 69825498701903) (lf 69825498701903)) (lf 3178801)) (node (node (lf 1140957193) (lf 8456142876) (lf 1140957193) (lf 1140957193)) (node (lf 106115557171377) (lf 1008916274136809530) (lf 106115557171377) (lf 106115557171377)) (node (lf 136904835915977) (lf 828753600028393480) (lf 136904835915977) (lf 136904835915977)) (lf 3375457)) (node (node (lf 1279039888305586188) (lf 1116987273641295912) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 128107668971721) (lf 9150566957436944203852) (lf 128107668971721) (lf 128107668971721)) (node (lf 1859795) (lf 855785094202769428) (lf 1859795) (lf 1859795)) (lf 94560953008139)) (node (node (lf 57727112241161) (lf 8043645201829859950636) (lf 57727112241161) (lf 57727112241161)) (node (lf 12544308436063486623812) (lf 1130491476795719692) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3195139) (lf 8560081975002093977638) (lf 3195139) (lf 3195139)) (lf 13690830876))) (node (node (node (lf 4630814725) (lf 116561923440716) (lf 4630814725) (lf 4630814725)) (node (lf 11437512784544503578646) (lf 100062672142390) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9445746397716005191888) (lf 1130522265537675312) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3440955)) (node (node (lf 10403111059) (lf 123151745237020) (lf 10403111059) (lf 10403111059)) (node (lf 1663171) (lf 119853881704506) (lf 1663171) (lf 1663171)) (node (lf 109412288176132714901618730) (lf 828743704692031500) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3309935)) (node (node (lf 53328528777233) (lf 1035927976698888232) (lf 53328528777233) (lf 53328528777233)) (node (lf 14631403723) (lf 1008922873220038740) (lf 14631403723) (lf 14631403723)) (node (lf 16712130743) (lf 936836693758312474) (lf 16712130743) (lf 16712130743)) (lf 100059182333959)) (node (node (lf 26941055131685) (lf 1008900881645305900) (lf 26941055131685) (lf 26941055131685)) (node (lf 14967054487) (lf 1130507970007253012) (lf 14967054487) (lf 14967054487)) (node (lf 3293449) (lf 1044936280431722544) (lf 3293449) (lf 3293449)) (lf 14630469672))) (node (node (node (lf 9740205138888510980100) (lf 14630764634) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 136352328261814) (lf 8265060179407863906358) (lf 136352328261814) (lf 136352328261814)) (node (lf 15637979301) (lf 1130522266477199422) (lf 15637979301) (lf 15637979301)) (lf 3227973)) (node (node (lf 116558232961156) (lf 109959619084316) (lf 116558232961156) (lf 116558232961156)) (node (lf 14295834821) (lf 918839884214009920) (lf 14295834821) (lf 14295834821)) (node (lf 69826438324327) (lf 828753600296828940) (lf 69826438324327) (lf 69826438324327)) (lf 3506553)) (node (node (lf 6644097059) (lf 981896874993221672) (lf 6644097059) (lf 6644097059)) (node (lf 114912724033677) (lf 137998776573974) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056315) (lf 7969786161343779700768) (lf 2056315) (lf 2056315)) (lf 112155286781963)) (node (node (lf 103915460010125) (lf 105557411708980) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101272265) (lf 1130493676758532122) (lf 15101272265) (lf 15101272265)) (lf 3293463) (lf 12214255668))) (node (node (node (lf 42333143932933) (lf 112155286634524) (lf 42333143932933) (lf 42333143932933)) (node (lf 69823216705591) (lf 9150593966940080570422) (lf 69823216705591) (lf 69823216705591)) (node (lf 16040911015) (lf 1130531064717836382) (lf 16040911015) (lf 16040911015)) (lf 3473749)) (node (node (lf 85231410240267290920763402) (lf 1117015860944044060) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1477237858288345156) (lf 1116998268758081600) (lf 1477237858288345156) (lf 1477237858288345156)) (node (lf 1007735) (lf 8560009907512451268628) (lf 1007735) (lf 1007735)) (lf 3539327)) (node (node (lf 11611185285) (lf 819749693805723692) (lf 11611185285) (lf 11611185285)) (node (lf 6107603027) (lf 1130496974085505032) (lf 6107603027) (lf 6107603027)) (node (lf 1810621) (lf 8560036937906308562980) (lf 1810621) (lf 1810621)) (lf 116556688949259)) (node (node (lf 1958055) (lf 1116998268757737524) (lf 1958055) (lf 1958055)) (node (lf 104576584825607806998102042) (lf 1130507970812559392) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3162407) (lf 116560447045686))))) (node (node (node (node (node (lf 155653) (lf 12214845494) (lf 155653) (lf 155653)) (node (lf 26941055115281) (lf 981896874993221684) (lf 26941055115281) (lf 26941055115281)) (node (lf 9224362949183415074970) (lf 1130494776941264932) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3424553)) (node (node (lf 112711552835717) (lf 819749693805658140) (lf 112711552835717) (lf 112711552835717)) (node (lf 12886466742) (lf 900825483422728250) (lf 12886466742) (lf 12886466742)) (node (lf 7047274569) (lf 6124985639985762959368) (lf 7047274569) (lf 7047274569)) (lf 3359067)) (node (node (lf 14631002258) (lf 8456585244) (lf 14631002258) (lf 14631002258)) (node (lf 13490495625) (lf 954873080621727816) (lf 13490495625) (lf 13490495625)) (node (lf 1007667) (lf 828753600833699860) (lf 1007667) (lf 1007667)) (lf 425991)) (node (node (lf 10846928731713944436742) (lf 94566456131628) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1745107) (lf 1130514566271811592) (lf 1745107) (lf 1745107)) (node (lf 69826438225983) (lf 936845490522554404) (lf 69826438225983) (lf 69826438225983)) (lf 123152416636939))) (node (node (node (lf 106663500726404) (lf 126456722931776) (lf 106663500726404) (lf 106663500726404)) (node (lf 29140480991253) (lf 126452293746740) (lf 29140480991253) (lf 29140480991253)) (node (lf 12913288357382577569822) (lf 1130507971483648042) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3391797)) (node (node (lf 3288604689) (lf 954863182198259740) (lf 3288604689) (lf 3288604689)) (node (lf 9445602264933595480224) (lf 1008918473160097850) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61030211084331) (lf 8560081958509419560968) (lf 61030211084331) (lf 61030211084331)) (lf 3539297)) (node (node (lf 2080595991) (lf 109955995041832) (lf 2080595991) (lf 2080595991)) (node (lf 1663051) (lf 1035940071595622476) (lf 1663051) (lf 1663051)) (node (lf 958549) (lf 1071957876316946452) (lf 958549) (lf 958549)) (lf 105557411463179)) (node (node (lf 10920940892388331929636) (lf 7822338316140471222316) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 117112149942421) (lf 1130507969470382092) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293443) (lf 972878685722574886) (lf 3293443) (lf 3293443)) (lf 868380))) (node (node (node (lf 10000375941) (lf 13691240524) (lf 10000375941) (lf 10000375941)) (node (lf 105015777091735) (lf 8043645207327418089526) (lf 105015777091735) (lf 105015777091735)) (node (lf 9445746396616225063072) (lf 104465953628222) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3244351)) (node (node (lf 7748434236364146507923) (lf 918839882200645660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 46734143692867) (lf 1117015860944044090) (lf 46734143692867) (lf 46734143692867)) (node (lf 893005) (lf 7969660049559096819724) (lf 893005) (lf 893005)) (lf 3482023)) (node (node (lf 87046201075363972919820304) (lf 123151745237032) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 59928551710733) (lf 8486511200076538052698) (lf 59928551710733) (lf 59928551710733)) (node (lf 13872496543863466164312) (lf 7969741122048971030554) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 94561892663307)) (node (node (lf 11068262641749675245580) (lf 1116987274044571692) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1826967) (lf 1130493676490096662) (lf 1826967) (lf 1826967)) (node (lf 3211535) (lf 114362364133444) (lf 3211535) (lf 3211535)) (lf 1032232))) (node (node (node (lf 13422895236) (lf 15435907174) (lf 13422895236) (lf 13422895236)) (node (lf 34638576050203) (lf 8265096208204882935862) (lf 34638576050203) (lf 34638576050203)) (node (lf 129757942939812) (lf 1130534361507938372) (lf 129757942939812) (lf 129757942939812)) (lf 3162443)) (node (node (lf 1252030384766599174) (lf 112158642372636) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 14295801989) (lf 954868681233039424) (lf 14295801989) (lf 14295801989)) (node (lf 7449976881) (lf 828744804740546580) (lf 7449976881) (lf 7449976881)) (lf 3391869)) (node (node (lf 12013838499) (lf 1008922871206674472) (lf 12013838499) (lf 12013838499)) (node (lf 8707854107422429315212) (lf 138001460928574) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056411) (lf 972878685319921696) (lf 2056411) (lf 2056411)) (lf 136347495383051)) (node (node (lf 8707709976289488486540) (lf 123151745237044) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 136903762026697) (lf 1130507970409906202) (lf 136903762026697) (lf 136903762026697)) (lf 3277083) (lf 14227767348)))) (node (node (node (node (lf 155659) (lf 14227767354) (lf 155659) (lf 155659)) (node (lf 4362477609) (lf 112158642372660) (lf 4362477609) (lf 4362477609)) (node (lf 15101305045) (lf 1130507971080994852) (lf 15101305045) (lf 15101305045)) (lf 3244331)) (node (node (lf 13691617421) (lf 100059182432284) (lf 13691617421) (lf 13691617421)) (node (lf 175926223028256) (lf 1008911876090232890) (lf 175926223028256) (lf 175926223028256)) (node (lf 57731273269289) (lf 828750301493461000) (lf 57731273269289) (lf 57731273269289)) (lf 3490139)) (node (node (lf 18143888236565) (lf 94561892663336) (lf 18143888236565) (lf 18143888236565)) (node (lf 15638143177) (lf 1008916276150272072) (lf 15638143177) (lf 15638143177)) (node (lf 2056439) (lf 828755799856988180) (lf 2056439) (lf 2056439)) (lf 14227767307)) (node (node (lf 127005875298467) (lf 819749697295401004) (lf 127005875298467) (lf 127005875298467)) (node (lf 1794259) (lf 1130531058946473992) (lf 1794259) (lf 1794259)) (node (lf 14093884496544365527102) (lf 114361558663204) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 327708))) (node (node (node (lf 2483101701) (lf 112163608428616) (lf 2483101701) (lf 2483101701)) (node (lf 1387172460461588500) (lf 864791188308705334) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332690018337) (lf 1130531061228175402) (lf 53332690018337) (lf 53332690018337)) (lf 3522869)) (node (node (lf 1812127763) (lf 100062672109596) (lf 1812127763) (lf 1812127763)) (node (lf 6644342851) (lf 981901273039798330) (lf 6644342851) (lf 6644342851)) (node (lf 61030076801067) (lf 5534689831825006821388) (lf 61030076801067) (lf 61030076801067)) (lf 3359083)) (node (node (lf 6375596055) (lf 126450682724392) (lf 6375596055) (lf 6375596055)) (node (lf 99739700883462732043010058) (lf 8486484175180238897236) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147495) (lf 8781623037976501747732) (lf 8121147495) (lf 8121147495)) (lf 123151744991239)) (node (node (lf 58827831861283) (lf 9150503889449974857772) (lf 58827831861283) (lf 58827831861283)) (node (lf 990910679573217428) (lf 1130534357749841932) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3482023) (lf 936856485773213734) (lf 3482023) (lf 3482023)) (lf 426024))) (node (node (node (lf 13221666949) (lf 14227947604) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651925142) (lf 864791192469504054) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6913024035) (lf 13960151163) (lf 6913024035) (lf 6913024035)) (lf 3408193)) (node (node (lf 29139004465157) (lf 1035933474257109020) (lf 29139004465157) (lf 29139004465157)) (node (lf 11953868501719538221060) (lf 8456585274) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1941677) (lf 936833394283855884) (lf 1941677) (lf 1941677)) (lf 3506547)) (node (node (lf 15033958561) (lf 954868679756480552) (lf 15033958561) (lf 15033958561)) (node (lf 1495254455082844172) (lf 119855224012890) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 141303956185273) (lf 7969903251635556663322) (lf 141303956185273) (lf 141303956185273)) (lf 116553870114827)) (node (node (lf 11068532859376786243596) (lf 918834384642424884) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 66526963769429) (lf 138001058545686) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195157) (lf 972891881472720958) (lf 3195157) (lf 3195157)) (lf 112161729380396))) (node (node (node (lf 106507) (lf 1032298) (lf 106507) (lf 106507)) (node (lf 11585104751532957843482) (lf 954863185017077814) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 65428391780391) (lf 1130531063375659082) (lf 65428391780391) (lf 65428391780391)) (lf 3342667)) (node (node (lf 12215050386) (lf 116556688949276) (lf 12215050386) (lf 12215050386)) (node (lf 1892547) (lf 981890278997311552) (lf 1892547) (lf 1892547)) (node (lf 1657385143260479536) (lf 936833394820726804) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 3506557)) (node (node (lf 12013887651) (lf 119853881704488) (lf 12013887651) (lf 12013887651)) (node (lf 7449862223) (lf 1130480481410842632) (lf 7449862223) (lf 7449862223)) (node (lf 2056413) (lf 7969876233336327274528) (lf 2056413) (lf 2056413)) (lf 105560230330379)) (node (node (lf 1450151) (lf 900825483422728244) (lf 1450151) (lf 1450151)) (node (lf 52232909905947) (lf 1130525562596212762) (lf 52232909905947) (lf 52232909905947)) (lf 3473693) (lf 868404)))) (node (node (node (node (lf 548899) (lf 868410) (lf 548899) (lf 548899)) (node (lf 1466419) (lf 116556688949300) (lf 1466419) (lf 1466419)) (node (lf 53332690034767) (lf 1130500274633703462) (lf 53332690034767) (lf 53332690034767)) (lf 3375405)) (node (node (lf 253963) (lf 116553870114844) (lf 253963) (lf 253963)) (node (lf 106115691389089) (lf 105561572507706) (lf 106115691389089) (lf 106115691389089)) (node (lf 66527500509225) (lf 8560027915313891016712) (lf 66527500509225) (lf 66527500509225)) (lf 3277151)) (node (node (lf 1279039888305635348) (lf 981879282806915112) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 114912455598217) (lf 9150539935839179931724) (lf 114912455598217) (lf 114912455598217)) (node (lf 2056419) (lf 7969786154746709934100) (lf 2056419) (lf 2056419)) (lf 868363)) (node (node (lf 57727112241189) (lf 981879282807029804) (lf 57727112241189) (lf 57727112241189)) (node (lf 1744981) (lf 1130484879725854732) (lf 1744981) (lf 1744981)) (node (lf 141303889002688) (lf 828755801064947750) (lf 141303889002688) (lf 141303889002688)) (lf 475164))) (node (node (node (lf 4630618117) (lf 13422641224) (lf 4630618117) (lf 4630618117)) (node (lf 65425170161703) (lf 981884780365168694) (lf 65425170161703) (lf 65425170161703)) (node (lf 193520556769312) (lf 1130514568956166192) (lf 193520556769312) (lf 193520556769312)) (lf 3522871)) (node (node (lf 10403094675) (lf 112155286781980) (lf 10403094675) (lf 10403094675)) (node (lf 13624713411) (lf 1117009263874179130) (lf 13624713411) (lf 13624713411)) (node (lf 109412288176133265261609002) (lf 6124985642184786214924) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3506539)) (node (node (lf 53328528793629) (lf 918834384642424872) (lf 53328528793629) (lf 53328528793629)) (node (lf 120410282221763) (lf 8486511196778003169364) (lf 120410282221763) (lf 120410282221763)) (node (lf 7986798647) (lf 828753600967917590) (lf 7986798647) (lf 7986798647)) (lf 8455946251)) (node (node (lf 10994736881380117200906) (lf 8265123224305089069100) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1777875) (lf 1130494775867523092) (lf 1777875) (lf 1777875)) (node (lf 3211529) (lf 7969786166841337839658) (lf 3211529) (lf 3211529)) (lf 13422362664))) (node (node (node (lf 319495) (lf 126458467762266) (lf 319495) (lf 319495)) (node (lf 136902151184567) (lf 9150485880549023481910) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504007331) (lf 1130511271360757822) (lf 15504007331) (lf 15504007331)) (lf 3547567)) (node (node (lf 10182981046450943836164) (lf 918844280247222300) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 14295802051) (lf 9150485886046581620800) (lf 14295802051) (lf 14295802051)) (node (lf 8523735147) (lf 7969714092754625363980) (lf 8523735147) (lf 8523735147)) (lf 3424633)) (node (node (lf 6644080675) (lf 105561572507688) (lf 6644080675) (lf 6644080675)) (node (lf 112713566560397) (lf 1117015861346893920) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153058410315055288) (lf 828753601639006240) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 100059450884103)) (node (node (lf 97318390243469) (lf 100062672109620) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101272277) (lf 1130525562327777302) (lf 15101272277) (lf 15101272277)) (lf 3211543) (lf 11543593004))) (node (node (node (lf 1155085) (lf 100059182333980) (lf 1155085) (lf 1155085)) (node (lf 35738356244535) (lf 981884782781349942) (lf 35738356244535) (lf 35738356244535)) (node (lf 16577798375) (lf 138003609157726) (lf 16577798375) (lf 16577798375)) (lf 3375445)) (node (node (lf 50031738724379) (lf 119855223881756) (lf 50031738724379) (lf 50031738724379)) (node (lf 48933166948361) (lf 1008911878103760960) (lf 48933166948361) (lf 48933166948361)) (node (lf 958563) (lf 7010483405318030360596) (lf 958563) (lf 958563)) (lf 3408255)) (node (node (lf 29139809902627) (lf 123152416636968) (lf 29139809902627) (lf 29139809902627)) (node (lf 14027423944) (lf 1130491476527284232) (lf 14027423944) (lf 14027423944)) (node (lf 2105533) (lf 6494001601647080685604) (lf 2105533) (lf 2105533)) (lf 112158642372619)) (node (node (lf 1564843) (lf 1008911876090232884) (lf 1564843) (lf 1564843)) (node (lf 12765696389844703002650) (lf 1130494776672829472) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3211553) (lf 105565330604086)))) (node (node (node (node (lf 1597573) (lf 112163071557696) (lf 1597573) (lf 1597573)) (node (lf 3959840803) (lf 1035951066443415604) (lf 3959840803) (lf 3959840803)) (node (lf 69825364451407) (lf 138002669289510) (lf 69825364451407) (lf 69825364451407)) (lf 3211569)) (node (node (lf 2214731789) (lf 100059450884124) (lf 2214731789) (lf 2214731789)) (node (lf 106115557171361) (lf 109958276907066) (lf 106115557171361) (lf 106115557171361)) (node (lf 16712016073) (lf 936839991085285384) (lf 16712016073) (lf 16712016073)) (lf 3408225)) (node (node (lf 2214846491) (lf 94566456066088) (lf 2214846491) (lf 2214846491)) (node (lf 119311039013001) (lf 981896877409255500) (lf 119311039013001) (lf 119311039013001)) (node (lf 1859763) (lf 882806691967041556) (lf 1859763) (lf 1859763)) (lf 100059182235655)) (node (node (lf 26940786647049) (lf 7527172396562072010796) (lf 26940786647049) (lf 26940786647049)) (node (lf 12544308436063486623764) (lf 1130493675819008012) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3219847) (lf 855785095410728998) (lf 3219847) (lf 3219847)) (lf 14227767324))) (node (node (node (lf 9463472261) (lf 123158993305676) (lf 9463472261) (lf 9463472261)) (node (lf 11437512780695877238806) (lf 1116992771199549494) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8302034753247350751392) (lf 1130525564072607792) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3473723)) (node (node (lf 12013723795) (lf 7114014748) (lf 12013723795) (lf 12013723795)) (node (lf 1728707) (lf 1117012562409111610) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 7010429357724455305228) (lf 1941613) (lf 1941613)) (lf 3375473)) (node (node (lf 53330676293661) (lf 100062672109608) (lf 53330676293661) (lf 53330676293661)) (node (lf 119860459299010) (lf 1035944469642133588) (lf 119860459299010) (lf 119860459299010)) (node (lf 2023655) (lf 7969714100451206758426) (lf 2023655) (lf 2023655)) (lf 100059182333963)) (node (node (lf 26941055131661) (lf 1008900882987483180) (lf 26941055131661) (lf 26941055131661)) (node (lf 1777815) (lf 1044916485665652756) (lf 1777815) (lf 1777815)) (node (lf 3178765) (lf 8560145030894435418160) (lf 3178765) (lf 3178765)) (lf 15033172008))) (node (node (node (lf 79791760605864921497911300) (lf 126458870415456) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16644513974) (lf 918834386655871030) (lf 16644513974) (lf 16644513974)) (node (lf 129757943185604) (lf 1130525565012131902) (lf 129757943185604) (lf 129757943185604)) (lf 3260741)) (node (node (lf 14228299908) (lf 954875276826345500) (lf 14228299908) (lf 14228299908)) (node (lf 13490495621) (lf 9150503900445091135552) (lf 13490495621) (lf 13490495621)) (node (lf 69826438324303) (lf 7969759128750899150860) (lf 69826438324303) (lf 69826438324303)) (lf 3539321)) (node (node (lf 3422904355) (lf 1008918473160097832) (lf 3422904355) (lf 3422904355)) (node (lf 130306155323533) (lf 137999045009434) (lf 130306155323533) (lf 130306155323533)) (node (lf 1040507) (lf 855785095008075808) (lf 1040507) (lf 1040507)) (lf 116553870163979)) (node (node (lf 130303739076749) (lf 109955995090996) (lf 130303739076749) (lf 130303739076749)) (node (lf 16711950553) (lf 1130494776270176282) (lf 16711950553) (lf 16711950553)) (lf 3326231) (lf 475188))) (node (node (node (lf 42334217805837) (lf 116553870016540) (lf 42334217805837) (lf 42334217805837)) (node (lf 69823216705567) (lf 1008906380545622070) (lf 69823216705567) (lf 69823216705567)) (node (lf 16577781927) (lf 1130534363252768862) (lf 16577781927) (lf 16577781927)) (lf 3490133)) (node (node (lf 85232590831888008332066826) (lf 123153758814236) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12101532535098123517960) (lf 105561572851776) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 974947) (lf 6493992585651732906004) (lf 974947) (lf 974947)) (lf 229383)) (node (node (lf 94569074278532) (lf 900814488306352172) (lf 94569074278532) (lf 94569074278532)) (node (lf 5704933443) (lf 1130500272620437512) (lf 5704933443) (lf 5704933443)) (node (lf 1153058959399813308) (lf 8781397866791225835556) (lf 1153058959399813308) (lf 1153058959399813308)) (lf 119853881704459)) (node (node (lf 1958079) (lf 105561572507700) (lf 1958079) (lf 1958079)) (node (lf 122610245066907) (lf 1130514567882424352) (lf 122610245066907) (lf 122610245066907)) (lf 3211559) (lf 119858981978166))))) (node (node (node (node (node (lf 286725) (lf 12885426234) (lf 286725) (lf 286725)) (node (lf 3288703017) (lf 1008918473160097844) (lf 3288703017) (lf 3288703017)) (node (lf 15101305051) (lf 1130496975964553252) (lf 15101305051) (lf 15101305051)) (lf 3457321)) (node (node (lf 11543879812) (lf 94561892663324) (lf 11543879812) (lf 11543879812)) (node (lf 1581121) (lf 918839882200645690) (lf 1581121) (lf 1581121)) (node (lf 7047274537) (lf 6493920521460625080328) (lf 7047274537) (lf 7047274537)) (lf 3391835)) (node (node (lf 1786011) (lf 136347898544156) (lf 1786011) (lf 1786011)) (node (lf 14564335817) (lf 8265123239698251857992) (lf 14564335817) (lf 14564335817)) (node (lf 811091) (lf 7969741118750436147220) (lf 811091) (lf 811091)) (lf 475147)) (node (node (lf 10847144904496058220550) (lf 7379517379178834346028) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14698586323) (lf 114358337101832) (lf 14698586323) (lf 14698586323)) (node (lf 14093884496544902529118) (lf 7969786163542802956324) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 123153758814219))) (node (node (node (lf 1089541) (lf 12885770304) (lf 1089541) (lf 1089541)) (node (lf 1387172460461703204) (lf 136347495776308) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101321435) (lf 1130514568553513002) (lf 15101321435) (lf 15101321435)) (lf 3424565)) (node (node (lf 1204243) (lf 981884780365135900) (lf 1204243) (lf 1204243)) (node (lf 9445602263833815416992) (lf 112157300195386) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 59930565173291) (lf 8781442887394336833544) (lf 59930565173291) (lf 59930565173291)) (lf 3359079)) (node (node (lf 4228112411) (lf 112155286732840) (lf 4228112411) (lf 4228112411)) (node (lf 58829979623499) (lf 1035940072937799756) (lf 58829979623499) (lf 58829979623499)) (node (lf 958517) (lf 7969849205141493235732) (lf 958517) (lf 958517)) (lf 112155286536203)) (node (node (lf 10920940892388331913224) (lf 8043699245025388494892) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 121510599237829) (lf 1130514566540247052) (lf 121510599237829) (lf 121510599237829)) (node (lf 3318163) (lf 999900283486847014) (lf 3318163) (lf 3318163)) (lf 16643981340))) (node (node (node (lf 11074117765) (lf 119860995244116) (lf 11074117765) (lf 11074117765)) (node (lf 101717107859607) (lf 8265006136212335362102) (lf 101717107859607) (lf 101717107859607)) (node (lf 1859683) (lf 104465953677374) (lf 1859683) (lf 1859683)) (lf 3277119)) (node (node (lf 1220629) (lf 954868679756480540) (lf 1220629) (lf 1220629)) (node (lf 46734412161093) (lf 123153758814266) (lf 46734412161093) (lf 46734412161093)) (node (lf 892973) (lf 8191020978444014092300) (lf 892973) (lf 892973)) (lf 3359091)) (node (node (lf 10625756967207516225552) (lf 126450682773544) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1495254455082893380) (lf 1008926170412744794) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1693419988264583272) (lf 7969759136447480545306) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1116987273641295883)) (node (node (lf 11068532859376786292772) (lf 100059450884148) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1108007568621060246) (lf 1130494776001740822) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3244303) (lf 114362766786634) (lf 3244303) (lf 3244303)) (lf 11543150636))) (node (node (node (lf 13422895236) (lf 136354877866086) (lf 13422895236) (lf 13422895236)) (node (lf 32439015923739) (lf 8486457137089800208438) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892455) (lf 138002669584458) (lf 1892455) (lf 1892455)) (lf 3195211)) (node (node (lf 1252030385236402182) (lf 981901273039798300) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 7822338331541218279556) (lf 9150539929242110165056) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449944113) (lf 7969669061156398088212) (lf 7449944113) (lf 7449944113)) (lf 3416479)) (node (node (lf 15235063971) (lf 116555346772008) (lf 15235063971) (lf 15235063971)) (node (lf 8707854109071898083468) (lf 138002266234954) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 208915397509228) (lf 936853186835628064) (lf 208915397509228) (lf 208915397509228)) (lf 8456192011)) (node (node (lf 8707709974640019669132) (lf 7114014772) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 136904298930377) (lf 1130511268944838682) (lf 136904298930377) (lf 136904298930377)) (lf 3375389) (lf 14630469684)))) (node (node (node (node (lf 286731) (lf 14630469690) (lf 286731) (lf 286731)) (node (lf 11215908654132547092496) (lf 1008922871206674484) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 15101305037) (lf 1130514568150859812) (lf 15101305037) (lf 15101305037)) (lf 3260715)) (node (node (lf 112161729912964) (lf 3892740124) (lf 112161729912964) (lf 112161729912964)) (node (lf 175926222913568) (lf 1035933474257109050) (lf 175926222913568) (lf 175926222913568)) (node (lf 8121032777) (lf 6125057697579801018376) (lf 8121032777) (lf 8121032777)) (lf 3539291)) (node (node (lf 18143888236557) (lf 864785690750451752) (lf 18143888236557) (lf 18143888236557)) (node (lf 15638012041) (lf 109959619362888) (lf 15638012041) (lf 15638012041)) (node (lf 2023651) (lf 7969759133148945661972) (lf 2023651) (lf 2023651)) (lf 14630469643)) (node (node (lf 126456052375714) (lf 819749698637578284) (lf 126456052375714) (lf 126456052375714)) (node (lf 1728659) (lf 1130534357481406472) (lf 1728659) (lf 1728659)) (node (lf 17249018081) (lf 972878685588357156) (lf 17249018081) (lf 17249018081)) (lf 11543085084))) (node (node (node (lf 4630585349) (lf 116561655005256) (lf 4630585349) (lf 4630585349)) (node (lf 1499191) (lf 900819985864540214) (lf 1499191) (lf 1499191)) (node (lf 193520556818520) (lf 1130534359763107882) (lf 193520556818520) (lf 193520556818520)) (lf 3359031)) (node (node (lf 3422773267) (lf 1116992771199516700) (lf 3422773267) (lf 3422773267)) (node (lf 5570650179) (lf 1008922871206674490) (lf 5570650179) (lf 5570650179)) (node (lf 61030076604459) (lf 5682263784414951669772) (lf 61030076604459) (lf 61030076604459)) (lf 3391851)) (node (node (lf 6375858207) (lf 8456142888) (lf 6375858207) (lf 6375858207)) (node (lf 99740291179273090748661770) (lf 981901274113589332) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147447) (lf 8781695095570539806740) (lf 8121147447) (lf 8121147447)) (lf 7113768967)) (node (node (lf 10994520700901422022666) (lf 918828890439909420) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 972894631594852500) (lf 1130488178797658132) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3547567) (lf 972891879862108198) (lf 3547567) (lf 3547567)) (lf 12214255656))) (node (node (node (lf 13221798021) (lf 136353669906516) (lf 13221798021) (lf 13221798021)) (node (lf 9076626847213796245654) (lf 7527172402059630149686) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1892579) (lf 16846028984) (lf 1892579) (lf 1892579)) (lf 3440961)) (node (node (lf 46731190509573) (lf 105560230330396) (lf 46731190509573) (lf 46731190509573)) (node (lf 13490495683) (lf 136347898544186) (lf 13490495683) (lf 13490495683)) (node (lf 15906480301) (lf 7969687071156861091852) (lf 15906480301) (lf 15906480301)) (lf 3252619)) (node (node (lf 1335331) (lf 981890277923356712) (lf 1335331) (lf 1335331)) (node (lf 114912724082885) (lf 1117012562812010586) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835801273) (lf 8781623041275036631066) (lf 136904835801273) (lf 136904835801273)) (lf 7113965579)) (node (node (lf 95119232770189) (lf 981884780365135924) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426865737) (lf 1130507970141470742) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227925) (lf 999913479236993086) (lf 3227925) (lf 3227925)) (lf 116559775957036))) (node (node (node (lf 221195) (lf 16644030584) (lf 221195) (lf 221195)) (node (lf 11585104749883086422042) (lf 8265123229802647207990) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 108203214782563847118798886) (lf 1130534361910591562) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391821)) (node (node (lf 1269787) (lf 1008926169741606940) (lf 1269787) (lf 1269787)) (node (lf 15436677314) (lf 9150566950839874437184) (lf 15436677314) (lf 15436677314)) (node (lf 202317522370608) (lf 7969687075554907602964) (lf 202317522370608) (lf 202317522370608)) (lf 3539325)) (node (node (lf 15235113123) (lf 1117012562409111592) (lf 15235113123) (lf 15235113123)) (node (lf 123709085556937) (lf 1130484879457419272) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056381) (lf 7969903254934091546656) (lf 2056381) (lf 2056381)) (lf 105561572507659)) (node (node (lf 1564849) (lf 918839882200645684) (lf 1564849) (lf 1564849)) (node (lf 52232909840411) (lf 1130531060154433562) (lf 52232909840411) (lf 52232909840411)) (lf 3490077) (lf 16643981364)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16643981370) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3691421747) (lf 119853881704500) (lf 3691421747) (lf 3691421747)) (node (lf 69825498701915) (lf 138001058676774) (lf 69825498701915) (lf 69825498701915)) (lf 3440941)) (node (node (lf 647199) (lf 119852807651356) (lf 647199) (lf 647199)) (node (lf 141300197744825) (lf 954873077803057210) (lf 141300197744825) (lf 141300197744825)) (node (lf 16712016103) (lf 8781388844198808289288) (lf 16712016103) (lf 16712016103)) (lf 3318163)) (node (node (lf 1279039888305635340) (lf 1035922479140667432) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 119310502109321) (lf 954875279644983372) (lf 119310502109321) (lf 119310502109321)) (node (lf 2056403) (lf 8560081965106489327636) (lf 2056403) (lf 2056403)) (lf 16643981319)) (node (node (lf 26940786663433) (lf 94565114003500) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933972369429) (lf 1130485979237498892) (lf 48933972369429) (lf 48933972369429)) (node (lf 3162371) (lf 828759099599880230) (lf 3162371) (lf 3162371)) (lf 12885426204))) (node (node (node (lf 2483200005) (lf 136352864600136) (lf 2483200005) (lf 2483200005)) (node (lf 65425170161687) (lf 1008906378532044854) (lf 65425170161687) (lf 65425170161687)) (node (lf 123710025113761) (lf 114361021456432) (lf 123710025113761) (lf 123710025113761)) (lf 3359035)) (node (node (lf 12013707411) (lf 116553870163996) (lf 12013707411) (lf 12013707411)) (node (lf 14161584323) (lf 116556688949306) (lf 14161584323) (lf 14161584323)) (node (lf 109412288176133265261412394) (lf 6272559594774731063308) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3539307)) (node (node (lf 53330676293663) (lf 954863182198259752) (lf 53330676293663) (lf 53330676293663)) (node (lf 119860459299010) (lf 1008922871877861460) (lf 119860459299010) (lf 119860459299010)) (node (lf 16712130791) (lf 855785094336987158) (lf 16712130791) (lf 16712130791)) (lf 3489988615)) (node (node (lf 11544125602) (lf 981879283881033772) (lf 11544125602) (lf 11544125602)) (node (lf 1827033) (lf 1130500273425743892) (lf 1827033) (lf 1827033)) (node (lf 3227913) (lf 114361558761520) (lf 3227913) (lf 3227913)) (lf 13690830888))) (node (node (node (lf 40134926016521) (lf 14630600794) (lf 40134926016521) (lf 40134926016521)) (node (lf 12886417590) (lf 7822338321638029361206) (lf 12886417590) (lf 12886417590)) (node (lf 15638225061) (lf 1130514569895690302) (lf 15638225061) (lf 15638225061)) (lf 3178821)) (node (node (lf 10000416900) (lf 954873077803057180) (lf 10000416900) (lf 10000416900)) (node (lf 117111747322053) (lf 7822338327135587500096) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449960527) (lf 936838891842076684) (lf 7449960527) (lf 7449960527)) (lf 3449251)) (node (node (lf 2886000675) (lf 918844280247222312) (lf 2886000675) (lf 2886000675)) (node (lf 121510062301381) (lf 137997837049864) (lf 121510062301381) (lf 121510062301381)) (node (lf 1121531562716496056) (lf 7969741125347505913888) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 105557411708935)) (node (node (lf 103915728511117) (lf 1116992771199516724) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564368585) (lf 1130534358420930582) (lf 14564368585) (lf 14564368585)) (lf 3227927) (lf 136350985551916))) (node (node (node (lf 24740152582149) (lf 3892641820) (lf 24740152582149) (lf 24740152582149)) (node (lf 69823350956091) (lf 8486511180285328752694) (lf 69823350956091) (lf 69823350956091)) (node (lf 15638257831) (lf 138004682899566) (lf 15638257831) (lf 15638257831)) (lf 3391829)) (node (node (lf 50031738740763) (lf 1035951066443415580) (lf 50031738740763) (lf 50031738740763)) (node (lf 57729259970569) (lf 1035933474525855808) (lf 57729259970569) (lf 57729259970569)) (node (lf 958547) (lf 936836693355659284) (lf 958547) (lf 958547)) (lf 3441023)) (node (node (lf 29140078370853) (lf 123153758814248) (lf 29140078370853) (lf 29140078370853)) (node (lf 15034097868) (lf 1130493675550572552) (lf 15034097868) (lf 15034097868)) (node (lf 1941725) (lf 828753601907441700) (lf 1941725) (lf 1941725)) (lf 116555346771979)) (node (node (lf 1958059) (lf 1035933474257109044) (lf 1958059) (lf 1958059)) (node (lf 12765696389844702937114) (lf 1130496975696117792) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3244321) (lf 109963377180726)))) (node (node (node (node (lf 1335443) (lf 116561118134336) (lf 1335443) (lf 1335443)) (node (lf 12282388643) (lf 123152416636980) (lf 12282388643) (lf 12282388643)) (node (lf 69825364451359) (lf 1130525563401519142) (lf 69825364451359) (lf 69825364451359)) (lf 3244337)) (node (node (lf 3288473613) (lf 864791188308672540) (lf 3288473613) (lf 3288473613)) (node (lf 106115288670369) (lf 109959619084346) (lf 106115288670369) (lf 106115288670369)) (node (lf 136355080093896) (lf 8560036922513145774088) (lf 136355080093896) (lf 136355080093896)) (lf 3440993)) (node (node (lf 2214846487) (lf 100059182432296) (lf 2214846487) (lf 2214846487)) (node (lf 128107132035209) (lf 1008918473831350348) (lf 128107132035209) (lf 128107132035209)) (node (lf 1728691) (lf 909828289731313684) (lf 1728691) (lf 1728691)) (lf 100059182235659)) (node (node (lf 57727649128485) (lf 900814490588217388) (lf 57727649128485) (lf 57727649128485)) (node (lf 12544308434414017740820) (lf 1130494775330652172) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227907) (lf 882806693175001126) (lf 3227907) (lf 3227907)) (lf 14630469660))) (node (node (node (lf 10000343173) (lf 126457528238156) (lf 10000343173) (lf 10000343173)) (node (lf 101717107957927) (lf 100064014319670) (lf 101717107957927) (lf 101717107957927)) (node (lf 9445746397716005191840) (lf 1044931878425788464) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3506491)) (node (node (lf 14161207443) (lf 136347495383068) (lf 14161207443) (lf 14161207443)) (node (lf 1859779) (lf 119855223881786) (lf 1859779) (lf 1859779)) (node (lf 893035) (lf 7231790286609372577804) (lf 893035) (lf 893035)) (lf 3408241)) (node (node (lf 53330676293649) (lf 100064014286888) (lf 53330676293649) (lf 53330676293649)) (node (lf 14631395522) (lf 1035944470984310868) (lf 14631395522) (lf 14631395522)) (node (lf 16577781943) (lf 8560009910810986151962) (lf 16577781943) (lf 16577781943)) (lf 112155286634507)) (node (node (lf 59926672416811) (lf 9150620983040286703660) (lf 59926672416811) (lf 59926672416811)) (node (lf 1827027) (lf 1130534358286712852) (lf 1827027) (lf 1827027)) (node (lf 3195149) (lf 8781695110963702595632) (lf 3195149) (lf 3195149)) (lf 15435874344))) (node (node (node (lf 9740205152082650513412) (lf 15033253984) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 136352328261814) (lf 9150503894947532996662) (lf 136352328261814) (lf 136352328261814)) (node (lf 129757943185572) (lf 1130531062570352702) (lf 129757943185572) (lf 129757943185572)) (lf 3408201)) (node (node (lf 1237015) (lf 1035940071326973980) (lf 1237015) (lf 1237015)) (node (lf 14295867589) (lf 8043735284817523802176) (lf 14295867589) (lf 14295867589)) (node (lf 13503584176538450182222) (lf 7969786150348663422988) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3187075)) (node (node (lf 6644129827) (lf 112157300195368) (lf 6644129827) (lf 6644129827)) (node (lf 121509793800333) (lf 137999716098084) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007723) (lf 882806692772347936) (lf 1007723) (lf 1007723)) (lf 119852807700491)) (node (node (lf 6936768500368374268044) (lf 112155286782004) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16711885001) (lf 1130496975293464602) (lf 16711885001) (lf 16711885001)) (lf 3162395) (lf 12885426228))) (node (node (node (lf 80999653353768227677749252) (lf 123151745089564) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11732417495893935570974) (lf 1035927978309894198) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 9076870068535266394278) (lf 1130534363923857512) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539285)) (node (node (lf 85232590957989897477251082) (lf 126450951569436) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14027399365) (lf 1116998269160849472) (lf 14027399365) (lf 14027399365)) (node (lf 974931) (lf 828752501322055700) (lf 974931) (lf 974931)) (lf 229387)) (node (node (lf 1368103) (lf 918828887084269612) (lf 1368103) (lf 1368103)) (node (lf 5704933395) (lf 138001058430984) (lf 5704933395) (lf 5704933395)) (node (lf 69826975227999) (lf 7969759141945038684196) (lf 69826975227999) (lf 69826975227999)) (lf 1117012562409111563)) (node (node (lf 1071961176731369638) (lf 918844280247222324) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 122610245001371) (lf 1130525562998865952) (lf 122610245001371) (lf 122610245001371)) (lf 3227943) (lf 123157516910646))))) (node (node (node (node (node (lf 548869) (lf 13422362682) (lf 548869) (lf 548869)) (node (lf 4362477613) (lf 112157300195380) (lf 4362477613) (lf 4362477613)) (node (lf 14832853205) (lf 1130500274499485732) (lf 14832853205) (lf 14832853205)) (lf 3162411)) (node (node (lf 13691363460) (lf 918828887084204060) (lf 13691363460) (lf 13691363460)) (node (lf 35738356162593) (lf 954868679756480570) (lf 35738356162593) (lf 35738356162593)) (node (lf 66527500755017) (lf 828743704423596040) (lf 66527500755017) (lf 66527500755017)) (lf 3440987)) (node (node (lf 14631002258) (lf 94561490010152) (lf 14631002258) (lf 14631002258)) (node (lf 15638077641) (lf 981894677043822664) (lf 15638077641) (lf 15638077641)) (node (lf 679987) (lf 8560036929110215540756) (lf 679987) (lf 679987)) (lf 12885426183)) (node (node (lf 10847144912192706764806) (lf 7527091331768779194412) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14295916739) (lf 138002669043720) (lf 14295916739) (lf 14295916739)) (node (lf 14093884496544902529086) (lf 8560081973902582349860) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 136347495776267))) (node (node (node (lf 872488965) (lf 136352327729216) (lf 872488965) (lf 872488965)) (node (lf 1387172460461703188) (lf 8456585268) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15034212570) (lf 138002669322282) (lf 15034212570) (lf 15034212570)) (lf 3473717)) (node (node (lf 1543675923) (lf 1008906378532012060) (lf 1543675923) (lf 1543675923)) (node (lf 1597507) (lf 1117004865827602490) (lf 1597507) (lf 1597507)) (node (lf 59930564976683) (lf 1044936277747367944) (lf 59930564976683) (lf 59930564976683)) (lf 3424615)) (node (node (lf 6375596059) (lf 116553870114856) (lf 6375596059) (lf 6375596059)) (node (lf 58829979639883) (lf 112158642618444) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023543) (lf 7969903248337021779988) (lf 2023543) (lf 2023543)) (lf 119852807454727)) (node (node (lf 1400875) (lf 8265060173910305767468) (lf 1400875) (lf 1400875)) (node (lf 119311307415701) (lf 138002669076492) (lf 119311307415701) (lf 119311307415701)) (node (lf 3416479) (lf 1044936279760633894) (lf 3416479) (lf 3416479)) (lf 1032220))) (node (node (node (lf 13221601413) (lf 123159530176596) (lf 13221601413) (lf 13221601413)) (node (lf 7010591510958326464662) (lf 864791191127326774) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181492323) (lf 138001461477438) (lf 7181492323) (lf 7181492323)) (lf 3350935)) (node (node (lf 46731190509587) (lf 981890277923356700) (lf 46731190509587) (lf 46731190509587)) (node (lf 97926090784102505085681668) (lf 126450951569466) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315497005) (lf 8559955859918876213260) (lf 7315497005) (lf 7315497005)) (lf 3391859)) (node (node (lf 1573025) (lf 7114014760) (lf 1573025) (lf 1573025)) (node (lf 1495254455082893324) (lf 1035947768177016922) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1693419988264583256) (lf 7969786158045244817434) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 3892740107)) (node (node (lf 11068532859376786292748) (lf 864791188308672564) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1777753) (lf 1130496975025029142) (lf 1777753) (lf 1777753)) (node (lf 3260687) (lf 118761215950936) (lf 3260687) (lf 3260687)) (lf 105564659515436))) (node (node (node (lf 13422895236) (lf 15436071014) (lf 13422895236) (lf 13422895236)) (node (lf 11585104751532957909034) (lf 954863183674900534) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 61029942616103) (lf 1130522267282505802) (lf 61029942616103) (lf 61029942616103)) (lf 3244363)) (node (node (lf 10256632915856606773254) (lf 1035944469373550620) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1646787) (lf 954868682575216704) (lf 1646787) (lf 1646787)) (node (lf 7315726385) (lf 6493947549655459119124) (lf 7315726385) (lf 7315726385)) (lf 3441021)) (node (node (lf 12013854883) (lf 116556688949288) (lf 12013854883) (lf 12013854883)) (node (lf 6375989323) (lf 138003608412254) (lf 6375989323) (lf 6375989323)) (node (lf 2105595) (lf 7969849211738563002400) (lf 2105595) (lf 2105595)) (lf 981890277923356683)) (node (node (lf 8707709976289488437388) (lf 136347495383092) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1117015867454554312) (lf 1130514567479771162) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3391773) (lf 15033172020)))) (node (node (node (node (lf 286739) (lf 15033172026) (lf 286739) (lf 286739)) (node (lf 12953460909) (lf 1035944469373550644) (lf 12953460909) (lf 12953460909)) (node (lf 14832804045) (lf 1130534359360454692) (lf 14832804045) (lf 14832804045)) (lf 3309867)) (node (node (lf 253969) (lf 109955995041820) (lf 253969) (lf 253969)) (node (lf 106115691421881) (lf 105560230330426) (lf 106115691421881) (lf 106115691421881)) (node (lf 8121032745) (lf 6493992579054663139336) (lf 8121032745) (lf 8121032745)) (lf 3162463)) (node (node (lf 15944730714125) (lf 900814488306286632) (lf 15944730714125) (lf 15944730714125)) (node (lf 119311039013061) (lf 1117002667207360584) (lf 119311039013061) (lf 119311039013061)) (node (lf 2023635) (lf 828759098391920660) (lf 2023635) (lf 2023635)) (lf 15033171979)) (node (node (lf 26940786663461) (lf 864785690750566444) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698569923) (lf 666609718516678668) (lf 14698569923) (lf 14698569923)) (node (lf 17249018049) (lf 1044936279626416164) (lf 17249018049) (lf 17249018049)) (lf 426012))) (node (node (node (lf 1409392645) (lf 123158724870216) (lf 1409392645) (lf 1409392645)) (node (lf 34638307680295) (lf 918834384642457654) (lf 34638307680295) (lf 34638307680295)) (node (lf 1585320401457315872) (lf 1130507971886301232) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3408183)) (node (node (lf 5570256915) (lf 100064014286876) (lf 5570256915) (lf 5570256915)) (node (lf 6644392003) (lf 1035944469373550650) (lf 6644392003) (lf 6644392003)) (node (lf 58830516477995) (lf 5903624713299868942348) (lf 58830516477995) (lf 58830516477995)) (lf 3441003)) (node (node (lf 1318945) (lf 100059450884136) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385855918090) (lf 9150566961834990714964) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8523800679) (lf 7969687076654419230742) (lf 8523800679) (lf 8523800679)) (lf 7113768971)) (node (node (lf 10994736873683535806474) (lf 954857686116761644) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 990909030104334484) (lf 1130491477332590612) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3383707) (lf 1044949473900167206) (lf 3383707) (lf 3383707)) (lf 475176))) (node (node (node (lf 73735) (lf 14228111444) (lf 73735) (lf 73735)) (node (lf 9076653869361651826838) (lf 7822320307239519846454) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1859779) (lf 138004280049768) (lf 1859779) (lf 1859779)) (lf 3506497)) (node (node (lf 46732801187861) (lf 1116998268757737500) (lf 46732801187861) (lf 46732801187861)) (node (lf 117111747289283) (lf 7822320312737077985344) (lf 117111747289283) (lf 117111747289283)) (node (lf 1957999) (lf 828750301761896460) (lf 1957999) (lf 1957999)) (lf 3375481)) (node (node (lf 2617548835) (lf 1035933474257109032) (lf 2617548835) (lf 2617548835)) (node (lf 130306155323595) (lf 1035951066711900256) (lf 130306155323595) (lf 130306155323595)) (node (lf 1153058410315186392) (lf 828752502127362080) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 136347495333899)) (node (node (lf 103915460059277) (lf 1008906378532012084) (lf 103915460059277) (lf 103915460059277)) (node (lf 66526963769417) (lf 1130514567211335702) (lf 66526963769417) (lf 66526963769417)) (lf 3277077) (lf 119858310889516))) (node (node (node (lf 352267) (lf 94560953106460) (lf 352267) (lf 352267)) (node (lf 12953559213) (lf 981884781439172662) (lf 12953559213) (lf 12953559213)) (node (lf 15638257891) (lf 118761215402072) (lf 15638257891) (lf 15638257891)) (lf 3457357)) (node (node (lf 32437539397651) (lf 119853881704476) (lf 32437539397651) (lf 32437539397651)) (node (lf 1646665) (lf 981890280339488832) (lf 1646665) (lf 1646665)) (node (lf 202317388120112) (lf 6493974571253223391252) (lf 202317388120112) (lf 202317388120112)) (lf 3359103)) (node (node (lf 8338730055520019054755) (lf 119855223881768) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 123159329734856) (lf 1130485978969063432) (lf 123159329734856) (lf 123159329734856)) (node (lf 2105581) (lf 8560262115688654241824) (lf 2105581) (lf 2105581)) (lf 112157300195339)) (node (node (lf 1958065) (lf 954868679756480564) (lf 1958065) (lf 1958065)) (node (lf 50033349713947) (lf 1130534358689366042) (lf 50033349713947) (lf 50033349713947)) (lf 3522845) (lf 1032244)))) (node (node (node (node (lf 1204357) (lf 1032250) (lf 1204357) (lf 1204357)) (node (lf 3959857203) (lf 1117012562409111604) (lf 3959857203) (lf 3959857203)) (node (lf 53332690034719) (lf 1130507971215212582) (lf 53332690034719) (lf 53332690034719)) (lf 3457325)) (node (node (lf 9961593097067841011718) (lf 136347495333916) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 106115691323553) (lf 981894675969933370) (lf 106115691323553) (lf 106115691323553)) (node (lf 15638257865) (lf 6494001586253917896712) (lf 15638257865) (lf 15638257865)) (lf 3342687)) (node (node (lf 1279038238836817932) (lf 94565113888808) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 128106595131529) (lf 981896876067078220) (lf 128106595131529) (lf 128106595131529)) (node (lf 2056371) (lf 8781442893991406600212) (lf 2056371) (lf 2056371)) (lf 1032203)) (node (node (lf 57727649128487) (lf 94566456180780) (lf 57727649128487) (lf 57727649128487)) (node (lf 48933972254741) (lf 1130488178260787212) (lf 48933972254741) (lf 48933972254741)) (node (lf 3187075) (lf 936845490656772134) (lf 3187075) (lf 3187075)) (lf 13422362652))) (node (node (node (lf 4630683653) (lf 13422805064) (lf 4630683653) (lf 4630683653)) (node (lf 11437512784544503578662) (lf 1035927976698921014) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709622460577) (lf 138002669371440) (lf 123709622460577) (lf 123709622460577)) (lf 3391803)) (node (node (lf 14161191059) (lf 119852807700508) (lf 14161191059) (lf 14161191059)) (node (lf 15235326147) (lf 1008926169741606970) (lf 15235326147) (lf 15235326147)) (node (lf 109412288167125515646877738) (lf 6493920523659648335884) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3285391)) (node (node (lf 35736342732817) (lf 1008906378532012072) (lf 35736342732817) (lf 35736342732817)) (node (lf 13691871426) (lf 9150593983432754987092) (lf 13691871426) (lf 13691871426)) (node (lf 2040055) (lf 828750302701420570) (lf 2040055) (lf 2040055)) (lf 3489988619)) (node (node (lf 1417261) (lf 9150566939844758159404) (lf 1417261) (lf 1417261)) (node (lf 16577716441) (lf 101165002874900) (lf 16577716441) (lf 16577716441)) (node (lf 3260681) (lf 972878686393663536) (lf 3260681) (lf 3260681)) (lf 14227767336))) (node (node (node (lf 9740061023700435124228) (lf 136354072559706) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 136352328261814) (lf 8043699250522946633782) (lf 136352328261814) (lf 136352328261814)) (node (lf 15235326117) (lf 138002669486142) (lf 15235326117) (lf 15235326117)) (lf 3195205)) (node (node (lf 14228299922) (lf 1008916274136809500) (lf 14228299922) (lf 14228299922)) (node (lf 13758963909) (lf 8265060184905422045248) (lf 13758963909) (lf 13758963909)) (node (lf 8523735143) (lf 7969732107153134878732) (lf 8523735143) (lf 8523735143)) (lf 3473785)) (node (node (lf 3422871587) (lf 109958276907048) (lf 3422871587) (lf 3422871587)) (node (lf 130306155323589) (lf 137998105485324) (lf 130306155323589) (lf 130306155323589)) (node (lf 1153058409375531192) (lf 7969759139746015428640) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 105557411708939)) (node (node (lf 130304007577741) (lf 100064014286900) (lf 130304007577741) (lf 130304007577741)) (node (lf 16711885013) (lf 1130491477735243802) (lf 16711885013) (lf 16711885013)) (lf 3277079) (lf 11543756844))) (node (node (node (lf 42333143965709) (lf 105557411561500) (lf 42333143965709) (lf 42333143965709)) (node (lf 69823350956087) (lf 1008906379203444790) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007335) (lf 1130534362850115672) (lf 15504007335) (lf 15504007335)) (lf 3424597)) (node (node (lf 50031738707987) (lf 123152416636956) (lf 50031738707987) (lf 50031738707987)) (node (lf 57730333745161) (lf 9150620994035402981440) (lf 57730333745161) (lf 57730333745161)) (node (lf 958515) (lf 7969714097152671875092) (lf 958515) (lf 958515)) (lf 3506559)) (node (node (lf 11611185315) (lf 8456585256) (lf 11611185315) (lf 11611185315)) (node (lf 15034097864) (lf 1130494775062216712) (lf 15034097864) (lf 15034097864)) (node (lf 1941693) (lf 936839992964333604) (lf 1941693) (lf 1941693)) (lf 1117009263874179083)) (node (node (lf 1564839) (lf 105560230330420) (lf 1564839) (lf 1564839)) (node (lf 12765696388194831515674) (lf 1130500274231050272) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3277089) (lf 112162400469046)))) (node (node (node (node (lf 1597587) (lf 119859653066816) (lf 1597587) (lf 1597587)) (node (lf 12282388627) (lf 1117015860944044084) (lf 12282388627) (lf 12282388627)) (node (lf 12913153249393756454942) (lf 1130534359494672422) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3309873)) (node (node (lf 2214731785) (lf 900819985864507420) (lf 2214731785) (lf 2214731785)) (node (lf 141300197695665) (lf 954875276826345530) (lf 141300197695665) (lf 141300197695665)) (node (lf 61030211084387) (lf 8781397851398063046664) (lf 61030211084387) (lf 61030211084387)) (lf 3490145)) (node (node (lf 4228128799) (lf 3892740136) (lf 4228128799) (lf 4228128799)) (node (lf 128107668906121) (lf 9150593979034708475980) (lf 128107668906121) (lf 128107668906121)) (node (lf 1126035161941164210) (lf 114361558532116) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 3892543499)) (node (node (lf 57727112224777) (lf 9150485875051465343020) (lf 57727112224777) (lf 57727112224777)) (node (lf 12544308436063486509076) (lf 1130496974353940492) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3252619) (lf 909828290939273254) (lf 3252619) (lf 3252619)) (lf 15033171996))) (node (node (node (lf 11074084997) (lf 13691076684) (lf 11074084997) (lf 11074084997)) (node (lf 101717107957911) (lf 7527136373262611120182) (lf 101717107957911) (lf 101717107957911)) (node (lf 9445746397716005126304) (lf 1130531061630828592) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3522875)) (node (node (lf 12013756563) (lf 8456192028) (lf 12013756563) (lf 12013756563)) (node (lf 15235375299) (lf 1035951066443415610) (lf 15235375299) (lf 15235375299)) (node (lf 7315742797) (lf 7453151215494289850380) (lf 7315742797) (lf 7315742797)) (lf 3441009)) (node (node (lf 10625612834976808796176) (lf 116553870164008) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1679437) (lf 116556689129556) (lf 1679437) (lf 1679437)) (node (lf 2023607) (lf 7969732114849716273178) (lf 2023607) (lf 2023607)) (lf 94561490010123)) (node (node (lf 24741897609229) (lf 1116987273641803820) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728663) (lf 1130488178931875862) (lf 1728663) (lf 1728663)) (node (lf 3244301) (lf 972881985465417790) (lf 3244301) (lf 3244301)) (lf 868392))) (node (node (node (lf 9740205152083120300038) (lf 136354475212896) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16644571321) (lf 918834387998048310) (lf 16644571321) (lf 16644571321)) (node (lf 127558517031076) (lf 1130534361105285182) (lf 127558517031076) (lf 127558517031076)) (lf 3457353)) (node (node (lf 10256632915856606773254) (lf 112157300195356) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 117111747289221) (lf 8265096213702441074752) (lf 117111747289221) (lf 117111747289221)) (node (lf 1958118) (lf 855785093665898508) (lf 1958118) (lf 1958118)) (lf 3219847)) (node (node (lf 11208532131) (lf 1117004865827602472) (lf 11208532131) (lf 11208532131)) (node (lf 8707854109071898132676) (lf 138000118751274) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1007707) (lf 909828290536620064) (lf 1007707) (lf 1007707)) (lf 7114014727)) (node (node (lf 8707709976289488486564) (lf 116553870164020) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709622493385) (lf 1130500273828397082) (lf 123709622493385) (lf 123709622493385)) (lf 3195163) (lf 13422362676))) (node (node (node (lf 81000833945388945089052676) (lf 7113867292) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11732696719620923932702) (lf 100064014712886) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 1908841) (lf 5460866824533992112136) (lf 1908841) (lf 1908841)) (lf 3178841)) (node (node (lf 85232590957989897410068490) (lf 126452293746716) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14564270277) (lf 918844282260521032) (lf 14564270277) (lf 14564270277)) (node (lf 974899) (lf 7969732111551181389844) (lf 974899) (lf 974899)) (lf 327691)) (node (node (lf 56628540153895) (lf 1008900880973856812) (lf 56628540153895) (lf 56628540153895)) (node (lf 6107586627) (lf 1130507969201946632) (lf 6107586627) (lf 6107586627)) (node (lf 69826975227967) (lf 828759099465662500) (lf 69826975227967) (lf 69826975227967)) (lf 119855223881735)) (node (node (lf 1450033) (lf 1008916274136809524) (lf 1450033) (lf 1450033)) (node (lf 9224371956933029675210) (lf 1071944680097038368) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260711) (lf 126456051843126))))))
set_option maxRecDepth 524288 in
private def p26861 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17f2752c0531d393a8e08d810d012e01fc750c5c10dba16ea74fc5c5012d3a760aa81849d37158c19c42a58ada159c28b850b049a0a941414e998ac60da474bce0d18653a567068be69d27015c00180de9d2300fc6fb4bb180c200f401f8bb08c371b7c30d4e8f807a0182745c6cd0ba939e636685c48c3f025c2e2859f0baa039a2d2c5a50c3d39be036806f17b939965ee8123178d395636e85d098fb014473c4c5180ae26ae04b89ab0b61252626b8976928b06a44a484d912890cee1488241050503be07781ed188103be077833b0ada15a40ff89c383e6077a303c053012e26f42e282850b3e0a0c2fe822d030503be0fb8e6f1cf62fbc745833b039a30b462880ef18020a4c7228bd502463952077ce8b0676074c6208e8f171a02840e68c2d183e05540298e6f18fa39ec5f78045010e01bc0db89c305060a14106861918ea165c1ac83510b2a181c6318c6d035a00b415480ef002917e673285f89cdf3a2c19d81d3188201140fb8c1f032a39ba736c12301bd397e0fb824c98fb31f460081471cbe31f663e8e8f171931f6745833b039a30b40fb8c1f02aa074c62089c305060a1463e49c39d160cec0e98c41032a07346168155045a39b44e14e8f9cea3a2a746c6dd0bf13a2e19d81ed1d0d3a2636f85de9d0f15b42b481f303c53a1604b85df1d071b7c2e14e818be2050273fc0a3027e39f604b89ab0be139ee2b181049cf302ac73bc0970b8a167c2ea80e09ceb0114030433b867607cc61681ed188206e40dd8c0f175639ce02280849ce302c40754c7d832a028c63e8053027e17c42fa85970b3e17e42da818500ae11940168c751bde318a736c053030617e42cb85b1014231f4736800300ad39be0308b8c9cdb014c0ca80df030639ae2eb86b70bfd39a606f80571ccf1744732c6dd0b61398e18480629cc30cfc1954e5f98020a4c628433986a20ce272ace5f014a02ac72a4e5f80a20a0c11681f701ce307c2ec8155030616943004e5d8076018272dc6f30d5b1b943564e4b848603aa724c601012e16942e44e478ac626fa722c24305260a0a18ac31500cd31f62b1811b023a2fbc4df8bd496d305540c149c39c8a2f524dfc0b9021126f610680970c3226ae36e85c0933f010c04249198ac60d9c48ace0d18d90cee19d8b690ab2144c285827103ee07b460f8c41133e246448d8ddd08fe11f42408914933f06545c6890f933e018219dc33b0506243c24a89ab0032267c0c68b8d183e31441488c41032a1ea24d5c90f09360cec14189ab18a20a440bd8c4102be1ea40338c1f032a2e324d5c283181e31441488c410f52066c0338b8c921f15a4289850b08ba116c026817b02be392a19dc5690a2626ac19d8b8d133e019c18f831508b50cee19d85670a16243c63e85510482307c0cc87a8921f0cec4d5854d18a11b0627585ab8b561b0219dc33b0faa11fc4d583c70ab209c448787d6933f15a4289803f00821182487c5290b0e376c2a1433b93560cec63e85690a26116c17f890e8677144c2b4845b18fa142c19d899f1232122c4de8e4708f90cee2b1833a935715a42b385130a1609c463b8e49135626fc22e845b0a9e31f4026899f05ee31d41898b8c937f392472d89c3137d396e1388e491356125463a85690a2637bc17684611cb3006c010817a9caf010418949c38ac639244db89c308fe09c42ac85150a1612f427486bb0b5e1aac377858b0b0e104427d84b1078a0fb40748e559c9a2fba4d5cb690ab226ac24d8497137e270c4de84bd0a5e394e2c38e518dde16bc370c6e10ac926ae2b485670ac6144c285845b0a9e0cee16b82cd137e26dc4d5833b064a31b2727c56b0a2a0b641d44e4d8ac60422724ce470ad2144c28582711c92116c725c47d1bde31d2724cb690ab211fc3eb8ddd8a523772723c24118a139161218c509c370f3c2468e1a9c870b54319c40f075116b62d686329c5338a431a4e4187ae154a0b4c16702d2147a71fc52b090e150a71ec0f3022538ee29486249c731b4471bc6e50c4538b62b284311c5a1b8a71ac5390b1e094c2a94e3382ca008a718c5310b1138be14582390c9218b6378862c9c5b1b9434d46258ab616222d4c625051616a43264e2b8dde38a637886209c2b089c700c5651c0218922d3c5a70dc638522a3c5210a8d1b2636485088cef1b5433b4e278d161a8431e4e258ce61a0e37886829c4716a431882389c4317a470fc6d50c4938762ad858509d21bbc37886ba9c37150c34ec42d0da61b5434e4e1988b6385e2ba83a8921f1234247890e9c2b130c2b24e1387860ef40614e11816a0352707c2b90669383615c833c9c1702c406a4e098a6e1552703c26f0af5381635b85d69c070bb4239c46f08e6147a700c6d50dcd05960b181650a3d37fe29d82ec9bfb14dc2a74dfb8636018a6fcc50d0a320f12347c6dd0d1d37de18e80649beb10d41bb4317862e01926f9cb8307da2e226f8c3c50a7637be17e8ded85620bb26f5c435084d0c4e18980629bd3159414486e30dca192a6f3c6f10dc137962b286170d861ba26f1c515099a3786206857a87f3157c20d83f906d216126efc55f064a0fda6eec5450b0e376e3678dd98de21bba081c0c10205375e2908493079e15226eac5210a5a151a1c4c3870712008a6e9c4c5040e13ba6e8c561043209cc1334dcf89860d122a1c5210a85) (q (ReplayFast.packedGroup 6 0x79c0f481e48c6f39ec13d46238de617d63728636827f013c04f811d027e037c74585f485231adc306427b85221efc2b685671da62f7c311827b16e206545f08bdb04822f8c1518ef484f709ec7478bac8c4709ec5d686231d1e2dc2311ced317be09ec5d687bf0ad614540cd81a117b22fb402484590c460ea406d46238f7e3b4c5ef8be104f606845f68b5b0a9a3b6c311886a9db71efc1488ed317be2f847778be3032a2f6c0fc8ee28c4721a431a86d10dca188c76d87ea9da709ec5d68e8f16e23bdc76e8ef704f62d6c14887bf0a2e142c77c824b04a621ac40988690fd6085c113862b0ca61b6c7694ef984f62eb405887bf1df22f6c0c88bd91df7012406a4ef9852209145f04ef783da3bda777c24103da3bba779c1d31ce50cee369864c84f71fac19d827b0ab221ac409882504ea165a19dc27b0f7e1fac5f0825f1de62dc40cd819117be2f6c19d8ef797c63bd6435881304ea2092779c0c50ad6145477483ab075e0f8c778c04100cd09ee13d890f16e109ee1488be104a603145ad87bf10d6204c38987eb10d209ec37286d11da7123c31a427b842e013c5ad8291045a1efc2ac86230c6e0894134826d02e605d40c8827b035e2f6c30582450d9a2efc2ea8ed29ddf2f6c0ca8bde9dd71fac774c84b019e1e8a2d1c6950b4539f62a28e298aca1b4437286e2968f189c302c6c30c0927de73e814293a71adc2e3429190260a44400827910d50a464098291100118d629485448523274c2ac82190c6a05c4148828316c638a44fb4291852239ec5f042918f7e144c2858a1d052207dc0fd872d02fe096c431849508f9287673d8be28e5b1cb460946858dca1a1231ac86b0a6208643df8559143a149413486350c7218fc37886d50ca6188431886f9044a08e411b819101ba05fc5a3825b121e2df25a3c5591c62144c2b48a250822158c2858515168e10547758b4e944b125422e4a1d90d63ba45128a1d0ab23bbc3174a1d843214c42ac823901ba28747188eef0de528762b18a150a16145420884151dd62872774c5310ab2148477485450da23bbe3728637189d3ba6289856908fe11724e9c7bf0ab2274c10c8ee89ddb14b42a28237032e0a22775c3db0789274e3df855913a6085c774c2690c6a1bc43248ee784160a22369c6d50da519d637286749dcb149476dc217044d3b661428edb1db22b2a771cbef0ac62b2c2c18beb1dc337ac5f44edf87a60eaa76ec29117c13b6e76d827304f22bea76dca7f04ea291a76cc27714713b5e0d9860b0d9a17f4765ce9d1d87119426f4e65842e0892726cc5506d2317a627c21904f209a2377c6f10dde38ea2e5c5cb0dbe16ca049c1fb01de024c7654c0997ba12b45f3409383ee024c60a818f032a065c6048b7d189e3a446264df39be62dc2725c0f5083a2faa722c3671d85024e04981fb0e592fc60598e4c975f057c0bd459d8b3a2ebc5c9810b172d2ebe088810d175916765d78bd7021e2e622cbc5250b39024e0fd8597012639ec030801717e2392c75a459d842e38a2049c5970126014c0f985631c8a26d448b8995032a065c76080f516f22e2c5b881551c9a06bc00f80a50166182c19e8b6d0d9a11645c1859d17020aa401b80149c8b165c0778e451cca3ad4726801d002e05ec7608ed89d6b3ad45df811b1781399607781f30b2e391473284ad1c8e3b5c093811b07862ff276bc5631d2939965fa811b023a2f747238bc69c8b165c07781f31c8a3b5c73d8e649daf12b476b81951db3134c48d4ed78ac62dbc5c18123067a2dc400f8e4c8b2f07fc2cb4ed381be02ac0538bac980b06bc5cdc0971d0618222cbc90f0b2d25266028b9b173d25165d28c6510df0c242cdc03b00c9165e43780ef0e5a165c2cd83691d79166e077872d10de165c051805303e62de403780970c0e170c2cd8609040a055403781af095a3af22cbc1950dfe165c3e184db0f7d167e2b18e0d1849165e0ca80a300a6025c2e085c50b2e167c2d885fd00ae1f0c3df800509b20612303c053012e17142cf85fd02aa3a743038465128a2522437c72d01de158c4378bf11d722dcc0ca8ed31dab38345fd4ed380a601c41b480970b8a167c2fe8ed303e62fd2769c053095a252474e4ed198ca37ac6344ecf8d9a17f2766c0a1013a2daa765c91b09a6245a760c18f032a2dd2602c1c103763012437c86f17e30a4c0a3486f80c2005c01d803f007a39347438b9917e22ebc5eb810f0382063c43745b58d9a16d275ec5631c1a2e0a758c053032a3ac2396c0ef03ee3b047658ebd04863914141828503e630440758e4717b62fcc08d8ec50ac6007c058833d1766306408584ad0e5a23bc04b83ed0b8230742cb84270be210a40a14ebd83ee3b2c7608563178a3af408e812b17e630746f58c1a9d9701bc0f98c109d7b07dc5e2805101de3b1404b85c50b3e175475e8ec980a20382763c4ad18313b162b183691d87383460c461f80a2187a760c0a1013a2ddc72e8b9c9d7b02940558ebc9c53089471482689d7f1bc431a4ebd9c9a2f6a75dc5631c193ae605180a116e53ade29282251c72151275ac11d02462f5a5cdc1b917353ace01e80629d6300a402b45bd8dbe16f26f3c5090aca379c36245899ca21622757c5211ca238ea2d7c5af0dde1892756c3c318e53aae1e18ba89d53135c2688b4a9d4f1b7c3044e799cf2) (ReplayFast.packedGroup 6 0x25c2e185c50dbe1b342ef86090cca17544bb80f907863c445e7497780da049402780970b8a1b342ea818102b607e44bb415b809e3c440ad4977830204fc0368125009e025c2e286cd0baa05640aa815702b607bc4a3c1b109bd08be7568bd08363013c2328e49032a066478b415b87862f520abc12500da08ba07cc263024a01b42ac83ef002212b419681b303622b2c19f84c7001e05440ae815b036e15fc07c807b1bce2d5c5ae8045011904fe2b18e0d024a06042b1846b027e055c1b48f2b078631940f88f2d1bd63b141188bfb1e1a07a46194157824a0604036804f012e171436685d502ae07c4119c3c31e222f1a0abc13f00da049402780970b8a1b342ea8181046607a40ac8157078608bc5e7415783020494036804f012e171436685d502b20fbc0ab4159809e0f0c7888bc482af013c04b85c50d9a17f42ea85c10dba186413885170a1615641e182510c8a06544a381b5036e083476c84d11c92061c0ab823116b205624a3c5c50d9a17f42e086dd0b62013c010814d02c206140c1846504620bb45e182ef18bd19160278f0101ca2f22119c06d024a30441e18232827f060423582710ac6145c2858c2d18da07c460f8645064e0f0c63a825117aa37ac76c80ab0462300451c80f3027d191661681f1183e049403683c3045e2f52305c1e9185911ae0fc812503de0f0c0fa8c1118422f1c0ca8469846239a2119cbc7045f02ac118861e8303158c7068ed7030231ec0368c69045e028461d81ed18b607a461484ad04c607ac56580a1187607a46148c7318f630740aa81b30c161b342fe84d7009e144c2858e9d158e015423e8307153508be76b818118f631a41b4822f18b607cc61484ad046607dc60e42339dae060463d81f3185201b407681ed187606544bb86071c96251a117ced7030231ec1b4806d009e049404b85c30dbe177c3048665045e07c47908c28845f3b5c0c08c7b06d201b4092804f012e170c36f8609183a08bc61484ad04c605540d9422f8302307476b8c7b06d201b4092804f012e171c35b864507de2d9c2ac81e91876065427184e518e631e41838373067e11a42358281159608cc11784a91bcd11ae1b480970b861b7c33284d309ae0cb40098e4888d3138c036812504c2056423584691bcd317e015805a96cb1cb460a41818ac638340c044ab81de317a164c655059106061f68ed71232049c0368c6d030230942558c5503ee07b47a58f1c89573b5c1f68c6d0b0606046128263102d09fe1f68c190b06098c56584ab09462d941f581270ab2171c35b86451e2a0a020c0ced707da31b448c812700da013c0f981e918aa30cc2c180a1012e171c35b8645030209fc1428287028e2fea0c0ced7123201b4093804f07da07a461980a1012e170c36f85990b821b742d881f11832065463681f318aa3d0c5b283eb0ab203dc130815908ca119c6f78c6b18c20c1c01682ed00b60a9c179801518ce06041dd861f1e61056604b85c50d9a17f4724818702b208cc2718de69e9702847a54f1d983230cc0ca86069daf158c7068f511e3a01b40278c6903de07e40fd81f51876307462d8c29014205540ca81251e9a0c9c76b4f4d809e3d327a8c1fb1e520fb40938f1d00da158c7068f509ea7028404c8ba09ea307d40fc81ef009e30946198c19014206540aa84df08ca061472485fd08361b343058643035a081c13f4f4f9c1a31927a0cf41012d3d367618e489e9707b46194f49974a078c7a2c1bb131d3d0e1f68c649e3b3d1407980f500da013c7a181ef03f607d478e8c231e0630bc04c802703763a8403e4f478372024a7a2cf4503f6316a7a2c26303ea30a27a1c26303ea3c9a7a0c5c50b6a016a79fc0ab1e493cf621b83769e3b316c62b8ba307da3c7279dcbd518be02ac13180fe9e732f345e78f3780220cc2784c5831e113cd62b18c23185230b4799c58310b13c861318559095a0fb41f78011159606c40d9832d16ce15fc7904f3197a60fb45e74f2f98f60fb448a4f2d97aa0da45e74f2b8b3e0da461649158ac62452794c56318b638341f68c549e4f167c1f68c288847160c2114f25809e0382604c63718122fba198c4ad06613c8e2b1858307da23ca790c15d02b6131c6f3401184c6004400980ff065206ca785c5631e153c7e2e080969e3b3a6c62a498f850e098c4c74f1b9cde2f740aa8e489e33158c1b38e949e2f11c461f457d86d23c2a156c4ad157206bc5a5832f066209942be82ac9e2b08cc1178de69e2712b455c4e499c920612156c4c7055a0abc6f34ed58ac60da476a46c78dca1b1c2844f058ac63c1413982771579290e2b18a4315de09e4544400380060382788c0ab01c13c3e02781910056015a26ac4d514dd09f6131827c8c3b16d430e4f0d813e06547344f0b9c1a31a2784c4ad18d13a4e027802d05ea0162722c5631c8939a60278e930d2a18040c1800f000a39a2749c04f0b7217647494f079cd6037a48cc36b123139e673c81869e0b158c539827514653c0e1b38ebb18a93c06617823117913bfe74585e09d07005404b8e830b3117262e481ad0c1f1a5430746598d9a196277ec1e918213a8675080969df301140e6816102f53bde2e180969deb30841318c2e9ddf0cec1464ee38b6a16fa76ec26303593b6e03781ac93a7274c04b46358a4218d2769c27505112f862b6856916b7))) (q (ReplayFast.packedGroup 6 0xab62b685630ace12ac6168c7b03e237ac60f82a318020654143894c8467001c2b18c7506d23d3a0d8ce99188102be00381f51846167c1b3846b1851004e0fa8c20800f004400180af000e004c07781f716c605662b1896f09a625aa009c1fb000f02bc001806d009e158c0ad800703e2025c2e186df0bbe18243328159036208cc2558e0d18aa12b4198832f00260cfc0d781b70376022c5d1423382b601b413180ff001e02a405581ad036e06ec0dc8ebb04663ce425783c3055908ce5de8bab181e012404241b182b2056c036804f000e07c404b85c70d6e1a4c2e286cd0baa308c61680030466108c156415983f2001e0ad80af000601b402785630362025c2e185c50dbe1b342ef86650bfa001c0ac8c57182e12ac706819518aa3a741988465055215f66f78c5282b3000c2b1826315723aec0ac8ec7183d05660ad806d0006098c07f80a50ac62af4027819516d23a7411684d701d63cea003c15b00da013c0d880970b8e1adc34985c30dbe19942e086dd0b6202bc0018563000e315c60b8e0d032a31540ac8def18a600b4154805b06560bbc179833f18b20dc41da8429083e316a0acc0970b861b7c33285130a16119423e8e49060e300a003c15b00da013c0d880970b8e1adc34985c50d9a17540018007183e05642be400782b601b402781b1015e000c2b181950c3219143038465000e135c4b74007815e0654036804f012e170436e85b1122a001c6f7805b18c60bcc3964645836200440fe46198ac6309c63a8ea90c0f025c2e086dd0c320514724822d029a3c140da81b7041915f62118c1c8363056c008806d036215f43038c168afb01b402780970b861b7c30485df015e0044001826301fe003c0d681b7037606e44a38bd0836319140ad80af03ea167c608857d05de01b402780970b861b7c33280110006137c0d88c0386e6004c730415b824a046c5ac815a97a32e747398c0296c30cfc1b9464583ea309a057c0110006158c057864518822d940f98c21095a2152322c0af04e2133c62f40af8022000c036804f185e04940578c41012e170c2e285c70dbe1b3435b85df0c1219942ea869316ca19140f88f37184119166178c41024a000c6098645084630ea057c1f9002230bc0928b61000601b402785630ab2304c04b85c30b8a1b7c36685df0baa2d940fa864518423bd40578c3a9787098c1188a3296cb158c74b4b63832a2d92396cc770776055c5ea400780da013c04b85c30dbe19940018025000e0014013832b0e5a2eac19f81b701191cb6036804f012e171436685fd000606544de8183045a3c12322c3c30c89181e0aa89468afb01b460881951d86060226acc2f095e3102008c1eb002112be2b182630b062af2119c04f04650ab62b18c2918f638341318f1318d1056e092812718b500460f68010828b39e404b40118ac600440a281ef18c10516008806d009e051462d8b590236025c2e283c30d9a2f342ea8f3e828b00445b18c17000601b402785630ab2049c0f784ab012e170c36f86090cca383462a81e91846055415640118006158c28b850b024a00440a2842703de10a470683c304a23cb4782815b1d8a08c426a415b8ac631d40ad8deb0ba2300436e8606828b158c0f789190afa31ea008c12500da013c00880970b8a1b342ea815900220494036804f0006025c2e086dd0be2158c21384290822145c2858157045e37ac1e1825117823c140a240118006158c0f78011183a307c2c18abd04c63bf2008c12500da013c0f780970b8e1adc34980030ac6383400884af04c62ae47848abc895f12bc2c0c1e9185112be0928003084503f60868f2280230494036804f012e170c36f86650c12177c001860b122a098c0aa8011065603f40d6833f00f606dc0458baa815f2ae4056cabd01fe129c2578581015e02b46f342a58dbe19920c0c04f012e170436e85b100b60014724413f83d2308a001c181027e000c04f80a116b207b45ab4003800607dc001813f0ac638340fc8e4d1785000e2b18181084e10a420880ed17a2133c6338c6b18e637ac70683c31d6a0a9439680031daa3a6479680ab1e1a3c9411685d105061b7414286078be20512001c06d009e025c2e085c50dba1b342d885d503e631e40ca860700ae000c5e34c799e7e2f22639c06d0ac6306c61b822f032a38340918c6506d2181c0f98c2698d707b4633cbd1099e04fc2b18bc318c338347264bd1827e12ac0fd8bd098bf07ec2554bd1830204fc2b18427085201b460b8b591c1a0f0c0fa811b18aa2f346118bc3064e02ac0aa8f250ba2175c36e86b70be218340a080f303652f0e0c0813f00da013c1e18bcd0156048c73b4b598ac6315c6f58bf8827f06042b185170a1609c409f809f01422d5c563826303d63aec5ac8deb17f62fcc1e181ef04a22f046008b5d846212b451c4b5984e2104428b850b18ca3ab41178c1b04a208c40f78a39095a31d25abc56317ee37ac61b4ac78ac625dc6f581e917e925de0f48c2681f3177c304866501f104fe2b18e0d027e098c092818100da013c2b18977084e10a456383c3179e02ac07085d10bae1b7435b85f10c1a2d5c6328deb17f6051414381eb18652d5e5e782710a2e142c60c825102aa08c40d98a3d1cd2136c0ca8c6d03de30ca563c13f12ee098c193881295370a1c5474977827e04940c0806d009e) (q (ReplayFast.packedGroup 6 0xca41f7826309aa39742bf458186da01922bfc0030ac62dcc75c8287151e2a24193857d82ae0f0c5b744d5802208bc11985670ada0a8c2b1842708520ca4254c0031cba2dea1f7c0031cba2de2194c053024a01b42b6856903c60fbc131815509520ca426a8b99037602744ca81ad064e2e6a26ac4d504c60ca42b58569050e263c5478949064a00fc542831306c513560018b731e8a2daa254c26300a601b4001856316f62fdc5d0809b021a221445d88b7037e0c941938ea3005e2ec21f7c12500da158c6108b9f17ea043404e828704ff050c46688c70bee0c9c4e942618b8e025a119c5670ada004415182331cba15b42b481e304c2098c13f832907da2ff47a28ba88653158c5448993050e06ec5cc427f8ac62fdc5d08c3b021a0fb445b42618ac630845cf8bf51852043414383ed118d08ce001856316f22dec5b98df304c61742117c011015e39742b1856d0ad615a40f18361184e098c61b8ba7037626544c983251321056e2b6856903c6158c5d08ba907da264c4a480fd807e018207cc3d900c5039e07e8b6a802307a400840758032018202acea10101004600881ef02b63022008ce6f000615b42b585630ace15a402a81ef181208bc0088b7f18aa12ac2568c4700ea039c21383b508860c24032803d007e00ec2ce81e518162e8c0df888881cf000c5bf85631e52315c1848065007a00ec2ce88ee80eb0a740a340118a2e142c1288263002230645e78c6d00a605540558231147a28e426c8f070311004613185170a1609442b1807501ce2ae400884ad0462307a073c263046601d42b180e7084e0ed41308c1f178a3b1407c805101561b7c2e980e084c3098c2b5856700a608c45ea80111e5a2f2c07c8ed90dbe2a3c2e1829d012e110c5e083090136019401d8b9481cf0fb47988231183901d613185630ea628cc51c8327002212b419480ab183e05540ab80e70bae1adc2d0860d002a06b40128075036e02145d5423380062ddc5b78b5d171908be0f78c090a2e142c02a82510006158c5bc8c23184a30445e38c2d04620da41178157184e37ac1848bf50136166c5cf422f8ac630a4793858314e5058613083ef0afe12a42508de682b3145c28582510006158c5bb8b6f16fe37cc5e1405580aa07bc6048161045e05640a3422f80aa07bc60483c302c2158c1178c5517f23ca425584ad18ae0c242cd88ef021a2e8a117c3c3181239bc119822f18322fec7858053123212bc632827f0612025c2cd809b174908be13183c301ba158c1b484ad0ebe2ae41f680f917fa1b7c2e1809701362ea4437822e8467098c1e1856318023cbc63a83090b3622dc0868baa82b3145c285815882c3000c2b18b7f17062e3413184ad15720f0c6f94159853a0924075801700c102b630485df07da000c2b1855916ee2dfc5aa815504c602b40d940af80062e1a02acc2503de2f741e18c2907da3cd2009c6b70b9d000e75d8e7b000607cc0fd8012800701540018a1c80ab158c70680af00aa07c473d801280ab02bc02a8e7b00062fbc0098bdf17ce2f6c038836902b204a400383c3177d05660ca80a1000618dc02780970b821b742d88159177e08c4268814482b30654050800302b202c47588bac82b3000c0278f0f00ae2f64012802d02c2008c1588be4802300445ea40af83f202ba09fc90d121609d448d40af80aa39ec0018bdf17ce2f6c0508195015e0f0c5df812908d102be00181f517ba05540388bdf0142001c5f58f19128d01562b18e0d03de39ec0f4801380063022008c4ad178d001e094812d17a6391c5f540038ac6000c00380a10022004c7a98c371d363d2c0fd80ef03ee304c0f98c21095a25ac02a8199015e2c1a009c1ed0023001c050809f0006004c09f801116ae135461d401183d604fc00180070142026400981590ac600445d184ab182e3a6c62a84ad12d604fc00984ab0006001c050809902b22e8c74d8c55095a158c02a8199160e0c1c62e4011802204fe00180070142004c0ac809f0ac604fc5ab8c2f1882308461d81f10b06304c4b780070142000c2b18055033202bc584413f8006001c009809f0ac6182c563813f046607c47998c288467001c77e809f158e004c3058003014205642b185810b0607a44b780070006158c02a819916120c1c61541598ac630dc62b8c7512ee098c55c84ad1e9d02be1838c3e802707bc00380a1002630bc008c2630006158c40640078006004400380af046603bc0fb81b11d8a06540ac423383f602be0038011000615b42b18567015e15f448c81b10466167c1318ab9157a136c63d8deb054630042e8c2871511167e003857d0ac631822bec1f90c0e17540578007012a013c2cf8f03182e316c0ca83c3179a02ac79285d10bae1b7435b85b10bfe015c74e802d08ca15f22cfc6070022000c2b685630a2e142c2b3859f0c8919961e182508c8b19142b18003015e098c2ea8c1d032a2502322c0070baa39140ca80af04c6000c2b189408c3306ec4c94607815e001c00185630a2e142c62b81f904c6306c7068c6506ce08bc756823104a228ca2eac1f9002230bc61b8007000615b42b185170a16159c5b283671876167e6f583c305460944156cf05148502be0038011000615b42b185170a16159c0578919036208cc15683691e5607c47858deb05463b5470683c304a23154235c2871485) (ReplayFast.packedGroup 6 0x15a4008806316fe31546178c2303f212ac2568097015a019401e803f0076077c4a4859d111102b62558c2f00062dfc18e80e6812f315c031c5670ada0044151800703e2018c6198bfb184a0a1c1318a93151e07e42698c6c80c7001c00885670ada0a8c031809701c2050c13180ad0ad2144c1898065063a116a0a1c5670ada0a8c0f88c21185a2fd414383090b362fd45af85630ab205845cf40e1800e00442b3856d0546018c0f88c2704c60184056c56b0ac615a401e803b008216741b188b711760c94459409783f2001a031c1f100062dec0fc8142802307ac003c063012e001c2b18ee0800f018c5f3807100222f8c5ed800717be000c5b8856d0ad203f40ab8bd917ba077c0c781b9027d001e5f1800717be014c5f58f1900062dc414280fd17b2063c0d88e5d172d025e0318bdb00a62f9c038801117c62f7c13d856d0ace0a8c5eb811f050e028c07080ad18122fbc1b48be9012e26f40db84d1036a053472440ad97c62f6c13d85170a1602b4193866508d502b6051811f17d2025c05640e18022018c5f18bdb17be2f5c051811f17d63c640018b7117d2025c0568c0917de03842728bec815b014c26f81f508ca3c6a04bc00316e2063c0cb8bd91d222fb2031c01100c6315404b812f16b2305c62d83ed185e000c5bf80fd1816063c0ab8c2f181615b42b185691846077c0dc8912812f018c0088c5500da2fe408d80ad1c9a056c6178bf90146305c02980970b861b7c30484ab00062dfc62b81e301c2308a0f1c00316fe055425681af037206ec6058e751745056e2558c2f01cf139462e40e18ada15a418e8e9100ca006401d81e7036902b66238c2f17f2305c0018b7f015a039c184815b035a302c0a7811b00a6137c23283c3030a2f3430080ab0d2a176407041ad807e01920adc00316fe063c032803f1815039e2b3856d054615ac2b185170a16159c213844307b60ee4128825c815b2fe408d85670ada0a8c0368c5b06ce0fb462b81f5185e028c02980970b8a1b342fe8c23015a014c1058eca815b308c0018b7f185e014c2b685630ad22a2457581a9133226f40ef81971d22317203acdeb015d018e00880ad01ce018c2b18deb03fa02bc72e80fd0ada15a403a406380c6051c073415781fa056c03040f980062de46f984af1711018e0568011024a01b4001828500c62e0c60c8c3318d203f40298919181a063c0d8894480c7004405680030ac6018c07c815716ee30741f685830efe39740d6415781f2055c02981ad1cba000c6f98b890b06158c4b78ef91d8106b61b48157024a01b42b68569035a03f403ac1e700ea06d20d8c1c1013a26f20d6c0031be62e2476680970b8e1adc349842281f3055c142812500da000c5c68c7b01fa246407c8e5d175503e6607809d038203e20abc00316f603f40ab815b803200ec5f081b482af000c0308b7a81f3307c6078053031e26f2073c5670ada004415180ad024a000c2b5856301ce2e0c60c8c3318da2fec029828702ae31a407c8c3317f6028c0368563174a043446888cd084e136c21489f682af31b42b1858315de2a4c07988d081cf159c2b68011054602b40d680e702ae056c0018e5d16e5056e001856b0ac6159c0ad80f916ed056e2b585630ace056c07c80a306d2000c2be415b800615ac2b18567171a03e601d842701f2110c01d8581010d055e2088563084e10a40ad8bf318023b545cc809d02ae0f0c5e0415b824a01b414380a303622e74086872102b506c6092806d00a6056c0868bab06d2055c7558b9482b7158c13f40e78ace15b400882a3015a039c72e80030ac62e345b98df317120a1c2c18aee81cf159c2b682a302b6039c6008bfd1e463a3c2ce415b8ac6156414381b102b62d9c5d48161821a231c45888d102c223320d8c56318f62eac1f6810d118d039e0018b8d16e6039c5c441ad98262fdc0d88c4102b630ec2548ba10136055c1e18bc882b7158c1f68f328287000c5c68b7916e612b41318a9a815b07d4031c011024a01b4001806317063064612805302aa098c0568e5d184a30cc2b685630ad2078c5d281bb013a264c0d689970c121b7c2e1809708363b42056cc2504c6000c5c18c330ada15ac2b1856705462fec14380ad0076050c21380f91cc6110a0acc4831c39050e2b18a891526000c5c1856b0ace31a420a8a8b01f210f2056cc25186615b42b48f4880c700442b1822f028637ac119806302b6397413185631bd60494036800316ee05646f98b8900a605541b380ad0dbe170c2fd8641012e080c1568a89045a08245b4420384c604940368563050a09f411680eb014a03fc2f186b70c1a06b4101894082b7098c008812500da15b42b1856903c60ca40ad81bb013a264c3a0899507da0c9c60e809702aa1722194c0030ac637cc30c8b6a80c7098c2b18deb000615b42b4851516f630ec1f680fd03be301c4c981bf174200ec044899f00c60c4c6fd8e43176a30c461c8397155508ce2b18deb024a000c5bc8c21182230a4029836707da39742b18deb185201b45cf809d012e171c35b8693029210a420f4143845e0044092806d000615b42b18567054608cc5bb8c1118262fcc131828701461d545478a89064a0c9c1f68a85012e30742e084270dba10a41b685f10286042c0868bb3173a010c03142338ace15b400882a3045e158c11984270852)))) (q (q (ReplayFast.packedGroup 6 0x4440858cca973716ac2ca490b921616025ccc6db0a892e5e0878cd2972b13040d486e11d7e099a0b6c16b02da147a5c6c2b10d492e2e19b833d08121d7a304c07106ce18225c4c12d1d3d2e1e297858684cb158413286c68ddf1bbc3674b8386f20fca5c0c2071bd12dfe2758b7d8b561b5a5bdc58d0a6e0f6c12a855296f30fb41954b77809203625bac4ad06592dce2f8859c8cdb00dc33645cb85e60e5c02c85cb01a515f62be85b296e3192c1454b6f80a239da07cc20d01f23b6a5b6c4610992132c04646f782a206e40d744fb8bda1bdc34485d709a612c427d858496d7387c3264b698be21bda5b3c58f0af5036e20583a881af036c00b80d696cb134c2c34b63893605325afc3a90a32116a5aec5d709692d661c283a887c30f845444b5785720bb25aac5ef022d2c1e265857a95d714942ca4ac78b2a16ac27742e585660b9254dc5e30b392a2620383850755290e1c18ede896b12f425a4a1d870a0eba4fbc27504d5279626185808dcf130c37349d385ba0eba4ccc2d9132f0e0c1d6498f8b2210e24bbc21504ee08e24b7c5950bae12da4a6c3830755252616e8460928f18e470f8ee4928b0b04231491b8822100225ac4d3096924662ec859c922b1a6c216491385b23862487c4510045243620a83f4921719dc1cd48b18a52151a442c6d3073613f42a3486f89860d1a358c4510d611dfe1c283fe8ebf0e2c200475586760a2a3a0c207038d1cb606781168e43175c2ca46f18aca13e42a346ed8dc2085c75f826c8dd738a42a146e9842e09b2373c07100d60d1a372c6d30d5d1b8e71485468dbf01b403586dd8276045236ac6d30a8d1b361bc83f68d97005c0bd46c98812100a362c047010d1b0e01680a103420bd402d46b9868200cc02a46b78076021a220c0b902010fee266836282070fec081443b888215c421d431780820c5a358c44f00451aae1c58405084a0ffa354c0b302010c6e18d80688d4f0af415dc2bb0a3d17e62fc81848c8f08c4053864709b5075e1c183a88113075c04446a586020bb2315c62b003a035214cc2990af51a86771807e8b4339547404141881e15ea00ac1410b42005234fc3d50706390a2f9c14100fe16f42f946978b9a16fa34ac21704cd1a4e2d88e5503c11a2e7648e6b03111a06702801483b7076c0ec857a852b0a542bd467b9d7e1b82338c2b105c919be3048e808cdb0e5c069435b9d923bfc07d408986b602220f0c12301563b220eec1e10aee077226ace6b09a919ae1808e028ccb3a2c76446638aca180414542b5856e0ad428f46618c5a188232fce510b09195e2ce85f10859194e2ef859c8ca316d402b46478bfe381406f424f81623bea123c2470a22093a02ac06b00a919160298e48828b014c0a245898ab61622321cdff078902b602980ac8c8301bc76e433180e20cc2211c36b084518fe2ad8eae8c6f156c6ee45978ac2165a318c561189d18ae024817a8c37156c718405b809e016a02bc04f00ad0176027805c80b3013c02c405f809e017a25cc55d097112d62ae84b4896f157425b44b38aba12ca258c55d09610fd62af83f487e3157c1f8418380a6060a040c06b010106be03781ae81f701b407d40ff80da03fa03ec06b00f90cb6038832c8313014c0c4418580a606120c3c053030d038e02880e281cb014407240df80a2037a195c07106550cbe038832e80ff01ac03f42298a4a08a2113c525044d08ae292822a873f148c1cf439d8a460e721cdc523073508962928224836701bc0d945458a4215122c2c55b0b09099e2b0826687ef157c1fb43f38abe0fca136c56104d909ae2b0826a84d3158413445498a4215221ccc5230731161e2ad85868b17156c2c546198daa1b2230bc6d50d4d183636a86308c071b5430145998dca1662305c6e50cd9179e37285e68b9b1b342e646098dba3c7a2acc6dd0ab1181e36e86628c03194c32845fd8ca618fa2fbc6530c5517be32985ee8be31a8434f45ed8d421a2a2f1c6a10cf5177e35086708bbb1a8433045d98d4217b22ebc6c30d61175636186a88ba31b0c33745cf8d86197a2bfc6f10afd172637886aa8b8f1bc435245c58c8e1a5a2e1c6950d71170635b86928b471adc34045a18d6e17da2bec6df0af9167e36f86568acb1bb42b2459d8dd615922ccc6e30ac9165637485648b031b9c2b245098d9614222bfc6c50a1100562d080148afb166400a45598b2a005226dc05316d1135605580511cd912be2928e64895714dc72044a980923842200c5630801100e2b1840287ff158c1ff446b8646025a1f7c0031d790ca60018b8c864f000c5c4431380062e0a156c00317010a460018b7a8503000c5bc427f80062dda13ec00316e909ee0018b728467000c5b7422f80062db2104c00316d5080e0018b7083c7000c5c541b18c4e0586361861682b73ba44f24157899a077a0a6c3dd1bf9050e0518287041903e630d860881cf007c17640e18522178a056c12504c62da414085fd0d9a190a04bc1ed000d01d6323866a80c71b742ee403d802a168c30040079cf6001a008c00316f9001e00381f1002207e460440118022001c0f58c2f00062dfc0f88c2318aa15b42b5856901fa018460581df007a00ec02081b917722e8c0318c528023243c008800703e207e40018563171a01d407c406386c6043c1a088868023001c0f880030ada) (q (ReplayFast.packedGroup 6 0x2ec629f8bb09e2f029c63e4c2f985e375278ac13b0fcd3c4e1e58efa9e2308541124f0f898e01ec5aa4c6598ca1592786c44709b212c24bec4c1097e25f21a4c07b0691177e03d859d0bbe0d22785c3cb1e13033c75a4f07808a021a782c13b0cc53c0e1e58eb5977e3ad2756c2771d593c06283839c9dff03b43af4efd8c5217dc2f185650a020e7277dc5250dc52a6e54d839e9df30ae419b4c2f842a30ba77ac44d1ddf14ec28f4e399c721522771c4fd0c493b8609d87a28dab18e429486d49dbf09bc5b34edd816603525e3cc4108c51abe5e386ae9db712442744ed9825e0a2a76bc58d0af53b5677785468d77172435d4ed18a6209dc2c34ecd8aba111c29586c71d513b2e2b08ba38a4a2e8a763cee51c7218d2762c2bf0566116a731c4811852398c37a4ec3891a150a760c2d717c53af6160845a9d7705c42304eb58a8e38463688e370cea3842758c50707353abe61785489d5b16a45e84eab8ab6392a754c6d10a89313e2cc85810da2387c62785449c5338a41cd45c5892a1712751ca9b07393a8635686bd09d130a62978c2895eb135c57a4e9d89ae2cea74cce1f04553a5e06787a69c4b0de43668e2507313a5606787949d03146407480c29cf32f4473bcb6b051939d6146833b0a8939ce2688b3c9cdf1bbc2a344b9888e136425c4e6d8eaa3752734c2e11ccb05e42304d219a32348c2c18d209cc71b4c31a4e618c72394670f82269c9b14842918a10970f135c5c34e4b8b321b4431a4e49819e1e7a4b7c55d12dd391613a85969c87156c2cc86d117f9390625e8ac69c6314a45e24721896a12f43904e2f84162b1a372c6e5096938a65dc822a9c4704ec0894e1d819e04ec67b4e118736381e28382268ddb15843764b558a46033c5aa4dfd8ab614a43714dfb9c521522513c55b0aba289a6fbc3cb0fd9304e09d8b728be7026c2f94b8980a62e22323c1290c8d2fe62698bf88c6f049c60944fb897a13ea198c3690661108e096842287bf148431b423d88160f7a0b3c167047901fe017807e97eb12f45fa4bdd84ee186a3b9c0b901d51dbe036856300e23a523a6c58d17b9075e1ea81d68c2701b403786e8838f184c0e347138ab6157c3c046138c261c4a39fc0c50455184e25d86130aba1494038806b0b2a17441a346138a4a12ec038806f09921dbc2ae8721096a1dca0e3c1c709961cfc1028736838f1d34265873f097601c4035806f038e184c2e484b50ea108f611e818c82bf057c0c64df389de2df42a44de782aa062264ec4c5135d2e5e64e8b971a75377620583aa81cb39ac0724453807637da0c1c14f03050ad628f82b508a6008a6e7c47105d9362e0a48c03028d334e20783ae999b0de41cc4bdb97b61b62665c5851bb6151a2f9c02f0be531760a78c5c994703145214b7396e610ca63ec11d18f93276088810b199931f60518b6e98f70a3421985f10c9d31e622c8d8a98eb0474639c0a71d9131b619d854898d7131c2cc4665840e0a321b0c40906c11786053866480ff044404d807e8b9b17342f045f3822217ca34bc02f01361a5a634c519075d319e1f385dd881e0e0c1d745db96fa13a22e2c44d08b50a7e20f85c50bb50a6614f829885f3177417c4c658bee08aa631c5451c72089a630c1550c89317e377863498bb063c3224c5b8706036a62ccb9917a1315e7a3828098ab11ac1894bd397a63b92629c40f03ad313e27f8226988f113422e4c21984232722eec5dd0db1310624e844d08c130fe1fe84269877103c4a6469782221a5a61cc383081e274a61bc5290b0930ce13a8e3a9863048c63e4c2f8da238dc112469780fe1a5c0694c2d8b3e16ca5f4c53904a62fa2615c20b0519154e2c785528d3314bc21686991bb230a626b8584984f09dc30d8c258512308e30086f89843063c6514c1f9c6e089a60ecd15190a06646804c1b97723b9260cc195032235fa18ac123024a38ba020c0410629305e00d802107120eb2609c3ed01fd304605a801901a9303e09480de86b7048c055810b06b53036171804908c1302e2e4862098130e0c603c53f0a3d300e2c88e06977f13f427f8bbe98030e2c5ab83fe97f312f420a8bf90a0a13f42588e5b0b092fe620a84bd09f62fe25fec5290a852f8e2268be285cb117422d804d05c92fee2ca85d106952fe620a83f097ef194c6e74bf589a2111c25842cd859a0b6c0114bf384ee0a2a046c04701192f362928bcc97df364c6cf84ad1b512fb62c7814c97d714d45f4c58f0aa117e62fc805a97cf10442184be58a420f3c3714be3892e116a5cac27917292f861ee855297bf2dcc2174bdd87b6154a284c5090bc60e625edc5f108652f6671b8ee497af0b541bb4bd5844e2f4e2fb86db0a8d0f7e1ef83a897a308541134a438816290a5e7c52104f218da5aacb550ac92f3670084ae97971b4471b84ae979314b45e2c52117892f1e3698bc2978b38a45e1c48f0a89221629083cb0b3a16042f1888497830de41cd466b87ae0e0c4a68537132e15ac335854e977f0e6c5dec227177317dc33e4bb58b2a16ac2744bb38bae18ea360c6c10b292ec6226851e97571c842594ba98ac216625cac56117292e962968ba4974f388c37a4b998bee2e625d2c2390a8e16b62d686da9747085c70a4ba18716100a330c52d0432089c3308238973f14b410c82731c5d154e29b8552973b) (ReplayFast.packedGroup 6 0x404432550198142016a80bc5b700b12fde2618bf69ecb085c7b250159c563b92809c273201940462fa900ca01f033c5e84f319e620eb2806c21704d1402e10c8236a01303b43184b7f96fa15122bec57d00b50a860ff82a08307132c6348460829f123c10284c516fd00f60a7803d0305400629b90009cd31334734494989922522803c30706e53fce2028ff29feb132c7fa50058ab636125acc40716b13bb62908eec862b046c18a40058bfe16dc02b8005030930c60368c30a00700fc7194e779cee3b9254dc523153540061ed854e9fff033c7724f999c7a38867108ee48eab1d542a24bfd9f3231f2377c6ef17f93ff610781e69ff7113c169845a9ff3146c286824a9fef104421e4a7984ea1fc2527ca4f14f13fd6228817708b90aee29f82ba838b06a40e24ff3884a1d7a6fdc923079e24a2605c4931bf508260d48fe7181612ca049c291012608226edc21718ad36ce212843c9b0b15842ae8aca9afb157c2b08abc99bb0b4c1c383ae99b713fc3124cd7834e1a520e0c5631bb506fe0e08db319ba06fc6c241c199ae06e40e08cda99af335c0dd8d7c98af09d4134427d8522001c62b827c9fe3097c1244fef84e6275a6edcfe1180f0e2c603409383e6024c0dd828082c7146c0b18dda8d97007436542b38566008a54aca9515320f345564a9587962a52721c5211c853fb619a844f0566118262bc1f318ad3dde25681ae949f3ddc1e78a4e8b5316a411243eb8bea1b1c1f582689c9b14947264f178a6225da63ec2750515294e0558c7c94a301c41b48f16949f293c52883cb14a53f8e29e8fe10a3d3f4e7e98fe29fd709d451641cb898e072a650c0a7023a2dba60ccca1192230646ba4fe982ea068a54ac3cf15293f9e0ba84ae8dc7148453e86e29fc308747f34ecd8a423b32650cfe119413f9e10f802297eb14a45fa4ccb8a52332a7f2c25f00213f8e548827914913f860cd818f19313f7e6538db9032a369a7ecc2cd161f14fc1c6821f0a3d2c0e5878fd916053f7629f851d04911bb629286ec94f329e45344fdb879628c2567cacf15a62b941e48af0959f2b3c1e683cb15a12c3e5878b4107922d4a7ecc3cd07962c2a7e8ced11fa2161a7ebc273102d32866ca8c191941036602580d89fab2a1c13c8a409fa709dc7e8c27514753f3e576841515e13f3605a80b70a3d3f0e7e18d95033232827e5c217042a28d27e4cbcb0c693f1e13a8b869f8b130c5634f798a8a18d47bc4fc3832e068464c4fc184161b027dfc7cd079a1f227dec84b079a20ca23ec53b08f93eee26987d69f7310445ee4fb78ab6157459f4fb584ee0a227d9c2550aa13ec661185869e4b16647924faf842a3bec7d6c3c71f4a0eaa4d2c69f13493da62ae8f68859f0b3c1d74fab8a0e0fca737c5291cdd3ea61ea894c9f4f1a0c5c14f8d9f1a18827d2c0c51c293e8e1eb894c893312640a64fa189fa0fca758c5811c2a19dc758455587ba15527cfc5990c9619927cec5250b1213fc70a49b58abe15744da4f9b85163e665b582269f2f111c29984d11f2b05fc2364be184aa2f827c9c4270789376e22d804d02f52fd62a38ddb0b0d1abe29586af17e937f62908dfc97db126c5f64f91840a13aa620c2c118813e3e10386c09f1b1a0c1f94f8b8abe157458b4f89859a116a7c3c20709d53e162ae8598940f134c1038b7e8ab3085470a42c98ab20b2233cc44d08bd0d161cc83450ba219e24d1c55d1df526064c084c7097e26ba4c0cb110982268a4bec97d140e26027c1c4d309d11a7620a85290d3a151a5a5c55d16951bc637885f7044a140c27f86e29f033e0425f84c1134d3e0658e84c713713dfe298858692e3123c240897096072ce41e78b02993b12f464e4f7d840a071253cca790792294a7bdc2150a5a08da738ce711be12b3e5678ade9ef314ac5114acf879e2b3a7bbca63079a29427bac85f106a0f24426482f905e0f2c1e7882c905f20bc1e6884694fb14a4296852b14f93dce29085989ee3111c26884b2942b157c2ae8a148bb7134c2ed4f6f891a123c4914dcd8a4237ea503c4c7140d35966e6842b1ac938562928e149edb157c2ae8a6e8de31b6c3784f6b867a0d8a7b4c6e10d06377a7b3c2b3066d3d962948bd49ec7134c61b4f61864a2fe27afcf5f097e13044d64f5f9382131c5934f47897a3d1a7aec48d0a913d6e27e83f68bb7176c5fe4f59897a13144da4f57892a15524d4c4bd13513d56262898a9ea730942c34f5182ea08927a7c44d05d92dfe5bf86349e6f0e0c79b4ec189923b0274cced104ee309230ace990c293d360678e229697156c2af8b4a9e9705d47884efb8a5a3bea7a4c5990c960a327a3c4c513813d1626287d29e870acc19a49a9898613144d44f3f8a5214b453f4e519ca213e42818bd49e7704ec2174f39878e2a222f4c5250bd217bc70f85650a06089a79bc3d707513cd62ae85809ca314847284f338a421b8a375c5210dd539d609d8e749e6303145e84e519df6160427f8e509e5f3bec29588fe9e5b14a42958b24856b14f415a4f2b82762fca794c407070a013402483ae9e4f13042cc4f0d8a4a166272dcf0d1cb63c82442c0cf11093c762fb8f1c9e4b1bcc7904f238a563bea790c4d90a5e161278fce1f1e3b13fc1124f1b82763ab25decbbd073d171e2e386ce921f118c22e82e1121d3c662ad85291df5))) (q (q (ReplayFast.packedGroup 6 0x405a002c017001a00140328c7e800b02ec65b801f001a0e34176801d1956029405e83b5198a04ac06f8e05212e119400e8cab17260014659847708f202fc6648cad06d630c205ec0bb196e425c00f800d05da119466180bd1c0a16dc0028cb308ea331c17b861c801b02f470285b7001a31fc05d8cb7212e3304071c30705fa331c7498cbc817b007465580a501c502ee00e8cab014a007c0f781eb03da07a46648cb3197632d466080bd060e331c23380ba817b0bb423280bb981e39ac6f3401d814a007c05c8cad00da41fc00e8cc903de07ec0fa81f9196e32ec65a8cb3212e098c02983c3198a2e2c65f863706ce3a1200ec0bd01762e4c00e8cb703d207ac65a8cb301fe17ec0c084651d4a41f463f819908e6331a0c0c01d196e07ac65980b9195a33040f68cbb03d232d413180bb003e0bb47098307198a331c2c18467159103fe05c8cad003a32dc0f68cbb03d232d413181eb1966055483f80a5003e3a9c74481b301fe12b419e401d817a02ec00e8b93030232cc23b80e903190606841909720fe02e4656806d003e0f0c662836b030231fc62e846508ce0c341764c5da12e317465884e5061a06b20c0d07f017232b403680bd0176007c5c9818105de380c66383bb1e830bdc661418183023d0484d8465005a331c5c68cbca0ff02e4656812720fd11ee663830719810cf61f4833d197d11de23b847b0a3d40660ca9018832f063c0cb8cb11d22331a84ec09f00b1061e65b8cc709ca3322072c23101ca061a345c68b1961426e0cc85f8a1330d341b950978142003c63f50959bde32f2849c40b075d42461b583b51989423e18c8f3c8d17116465e418983da0622186c30d198d06262728cb6801f01a4006c3091981002e09480510462002c74f861f1d9e003c0c4400b80160034345464580de055462e8645196206540d68c7e89ab13540c4508d99920dac1b48cc1198a32fc1748e0d084a0dda845c15103220612844c0eb1955421e18e806898c301bc630508589ca331a841c197031e06546638cb118fe3a446604f67869a3d9a7e1c3fd1c1917e623385f91f854206655907f878633122fcc001001a17e2234c469195541f683e8cc7032603f4658507d80d20c74660507b928e40327bac3011b9d20be4178f749fb70f3c4234fd78f361e7c1e587a49e1f29e47eb8828991f1f1c40d87dd0f2a3c3c40e4a7994f2200a522cfd3148a09d464782771fb529167ea83cb148a09e4545507995ce2bcc1e58afca0ef0f2c4f983cb019e232283acae5119e033c4fc50739a02213a838c53f07893f7e3e6878d019e1f127e1c1990301363e3d587b7019e1e2a653c3511df132466488d8f1b4e06446534c919f8606640c98c909f8735d40cf8c989ae73f0c7ef4a7994f21fca680ce970fdd325e0c981991929323e13a82771469320e3dd87b102761e2a60ecc1d190632240ca8d06991b02fc0804c839a02065c6414c219842325c6b98c8d1842325c6b98c8e9fd709dc7f5506f94d62ad41398ae6a0db14dc1eb854e992f30840ce819f0326325a646c19719193c060678f011c29402e13a900aa0d704ec71e4eef87063bba834c2fd08b540d60678e14972f2e5c81a50678a423d225f9cbf317b9419616c81d69a0306640d08d00970313145c0506380f60d2a5fec21717f935ce0cc81a1033e35ca830c56102763d22487c4c9121d053e269814e8443008400f8220a0bf132422d4c69881e0b746348948a0bb157425f85988d93007c1c781010d91399626582e31cc9416e04381e4a0b311440bb8948a0af157425e8f329f6309d47d88c7ca02309d48088c7ca0ab1f64829c7f9019e1e42828c52d17323c422d1c5a300b1413e2de807ea09b0d64362504b825231ca3aac52d0ea941261e5885aa07f14f41284f95842e06a41364e538a62156c13c8e528a6714cc7ca502f968e3fa2805c5611bd138e60628ee5078e38e26ccd03f1299361e2af85809af3132c22e4c93881e0b741d445ad84f214b42448c930b5a18d2649c17f201530866bc8c21192535e66bc81950322361a6bccd7903363662106d02f03360832823c563080e15ea822c263095a204a821c3a90096382a820ca4308160f4c81fc04b075140f62968bc2a077148c29287e29f4313242314db9816602dc2004d7f9afe363c6dc818f1b4d35fe6bf819d032636526bfcd7f032e35d22c2c4151bb21a0c7d085849847103c1d84bf398462fca81cc5230b3140de00d8064a06b330c676810d19ed2dfe5bf84eea0671314563502f805640ba30ec1a100bd01f62658c02800b06540024027804e01f2106c61d041940c67e680d4a05f066c02b502d9cf6080a2d1c5b70b460f42815c02700b140a603d87d4a04f0f1c7995025843209a27cec55b1f3903e60a881b901f1372e265845a9acb35946e54a25889a2892612cb8704163092811c82910c204ec3d342bf857e100c7b3845ea0430dac216423b80a2014c11d4681847640840288680a003163480045558a6e155215fc51908060afc19b5021846e08ec0948ec88a23147428883c4979f107c07d8e890d212d9626b8481179d0a865b2827105410be617c85429d5714847554ea19d4212c2713ce2707e5257625e84c312b92e9e2988ba70c35407e26682109e83013c7a0416982d2063280ec12b18e5406e054811b01f5172e01485caa023) (ReplayFast.packedGroup 6 0xb2a0fac3670856107a0e1c0a90b9506f61b38b78837306a404841b389662ecc133419988b6113c7b541978d522e820c4c9191c79010e0218086830f061c1eb886c830f21ac20781871086101c1928858830f061c0c483d5106d06262038b4b031212f41d283c7081e101c58d85210aea065c2ce86eb0bda13f41fb80f31551065e23f848708b611345924189880e2d2c1e38197031221620cbc4bf0816148460589748313101c5a583c7091a12fc2908189068e065c27e86ea832f12fc5b9810d1ed1062625f85210ca5061e2038b4b1206061c1ea88d8830f0f5c4828521081e238c25f83c7181622020c2cfd3150106062b08f32828b130c75541438a4a37a2094c1291b6236440c88ca88253325c64f819f1af5042616f8cd281ff14a442c40eb803e006c06a40e5861611d45ab40e1a092212206fc83910760f2c42040c18706324a05dc0cf18360e7a056c4c70bbd02560e181b10449024625e8f70811f134424184e880bf132c230405b9c56186a02bce011e95009607080fa801f29e4787827704f22012006c2a916e9002e1ee825e80033304012800d011e32cc0078c7f032a425c027800100b607d465a806f00163a7c63085b508ca1b0c84a400b800207ec04a4001801e31fc006808f1966065484b800108ca37bc65e802d00161944333400b80ae000423282ed054e002c65f8cc900be02540f98cb5095a00945b0832c8003002c65f8cc900ae017c04a81f3196a12b40478cb302aa0094006800f18fe06540008ea50bf63a9c15281b306e60cfc19783e901ea02ea02fc00b197e01c4012800d011e32cc0078c7f032a425c0568c6100be0242056c00d011e32cc84b800b197e01c40078c7f009e00940ca84651bde32f40168c5080bf0094006808f1966003c63f8195212e00040a2822d00bd025665d8129025a420202bccc9015a0032005ccc9004a00340478cb3001e31fc0ca909700ae32ec0058b5705de0c1c66380df0bf20f0c0968cc480171194174808f001a332402b8cbb004a32cc0078c7f032a425c0058cab07760f0c6618cc5025a025466382f70bf1025602b8cbb004a003484b808f1966002c65583bf05722e4c701800101d608fc65c4057804a003c63f800d011e32cc0ca909703e6062465a8cc7060e2d5c23280951d4a191465e8e8d005a16c480c82f319860eec1da8cab02563312012c00d011e32cc0078c7f032a425c01280df197607cc65a8cc1018203946648def06d232f465f802d16ae015c18385b1198e3a342338ea481cb4234060c00d011e32cc84b800f18fe065401280df018100960078c7f001a023c659819500022e4c075822d077e0eec1e18cc3198a0dac1b38cc1199232fc02d82b905ee07d465a84db1d1a16c480c86c3004a32f47f082b51bdd023e660800d011e07e466480ad89ca0c1c663408f83f23324006908503e232d40fc8cc9001a2e4c23a82ed16ae0af465f84ad011e057c15d81671971023e65a81ff001e31fc65881dd033606e448b400d801a330202fc2312111003665b800d198e07ac659808f03d232d40aa830706ee02b402d8cc9200e017c108901f03da06dc65d80e50bf617fc75385c11eee190465f8cad199238347e183e908463312072c211001e31fc5c9908b1bce32c411681d119723b5c12b408f801a331c183805b199207a465a80ad200e0cfc02f815503da023c65d834f06ae32fc65e8369095a0aa419686670cd23b3c30785c31bce06cc13c84dc81c70dcc0568377099a300a04ac3112131023e5c982991971017e232800d198e2e3402f8b571982401c05684c906c5017e23d800d812a003423381ef1991003600681ef1992003c63f81eb196607a465a808f03da01bc7528cbb1d9e3a342d8805f001e31fc17b8cc3076a42445c48cc4801b003c0068c7e81bf32ac094846880b7331c65c805b19860c642a684710939016e66381ef196e037c8438c7f00b632bc84b80e300be16e42d284cf171e2e440fd81f5197632d40a181bd1769037e0fc8cb3032a065c63f405b801e31fc02d819501c9016e8478cc3212e07d402d8cb50b62037c072c1f91965016e0078c7f01c6016c016802b0d15038e17980bd1979037e0008e8d09b608b40758cab046203060fd8cba817b0ac47ba40ad86e610341bb408f98fe425c65b81eb196606640f78cc908ce07a465a8ea50bfe17040f68cbb011e000407583c3045a33142c18423015a0fa405d408f9956425c65b81eb196607b465d819903de3324233808f01c902ee0848cac803b04843044005817e030423b4001817a31fc0008465000a0074655801f1726037c6598231197602ec047812b0246331465680bf018207cc0f68cb5196e05540ca81851d1a16c402f82ef1c060ed47a08cc681770074655800501be32cc1188cbb017a31fc05d800108ca07b40f98cb7196a425c0ca8c6081bf000423c847503d6061a05ec00105d2005c03340bb817a02ec65d40bd8002001400e8cab046232cc23c908c817700040fd908c812b07ac6594091997607cc65a4001803a32ac052801f05da33041848c7f000202540488ec91cce038a006c1eb033232ca000c005003a32ac0008cb703da32ec0f582311965000600f82ed19820c2463f8307198e00746559097000204a465d81fb03123322000c01f05da0bbc00e8cab014a3b245b78e050002)) (q (ReplayFast.packedGroup 6 0x3b480986390bfa387c30686f9044e3c5c768829f86d60a7a217c26f076e016c11a861b042e133c1e3838b07d215e4145864b0c9e38dc2fa85f1044e40340768ff308021044217891b019e23ec19688a692372ce41968a628c37186c3ec45c18b8222c230dc26f076e016c11a83c71236186c3f7491b80b6246c1ed87ec923709bc0a587e70f1e016c267813b04de0edc11a8273050609546ad44cf84de133c3ee461b8a6209e42bc8e6f0a8e1044368875f0bea4022267c26f076e016c11a83c7071615e430d826f099e1fca44ec4951f65133e13783b700b608d448d84cf07b62bf47e9889c899f15e448d875f01da0edc137805b046a0a0c2678ae711a23a5c8118a419c421692267c26f04f214c431885fd0df2161c26780d704aa25dc690491b876e035c137805b046a0a0c2128255123609e468c89779d2a207248dc14b15ce3a5c592489d84de0edc83a8a49042e15e43af80ed1cc2409230dc61b113a3c24520461b8a5a151c5e986d10d9e136c2fa8dd904f218c448d861a846b15e41dc8235100919062a68cf8846b08d432087da8fe322fc55a8f0b1599190640b847b0fe2203c78d8792846b0a0c1e383db04b208d44e28a311476165e23d8eb4846b1f6c06b821508f6338c68c823504ee25dc566447b8f26033c405405b876e130c13785790ae6190402d859708f62aa44ee8a9f1166033c78d8ead163e2a8a23dc5730af211ec560815b897a056a560ca47097a2b2c3f58f1b1175291e25e8ac08b2f12f4547405b8c8209bc2bc83b7098615dc5238afb15ea09e456a89ed1186165c067841100b63b9257ac64104de0edc5238afb04f215e41418573066611ec5c882ed04de0a0c5c884df0ae62d8c12b8dc109a62bd25c9c33305d92e4613785730a763b042fc8257159e36fa57dc4bd15f5291e1db85790c8224f41f4857704e6165c208832d084a12f4565432d84e608641968bdc947f12f4481459787161d7c1ff80ed0882165c1e28df902e20ae46ff8a2f88c20c0422e46418c8224f625e87ea8c8309bc26183b7145e15cc49e8a2b1462226c09d8f0b14762d8c51683c90c8224ba49ec26f09860edc5178a3f14d6292c45780cf027639dc105893c947f09bc51f84bd148d28fe13784c3076e28bc13a8217071615e45c88b930276033c808828b01da192c32484010bea37642088a67147e099a5c9c4bd11552e4613a8217044e2ff4310813b1bb23afc134826701da100420888ab147f128c2c54a2f8af215cc5c88a5f147e29544e588a1145e29640678425087a04bc5fe4b918af215cc23d84bd14ed11ee199842508720db423d4acb8fd62d444818acb14fe2cfc10a813b019e09cc7cd4b8d88820f12554cb1511c6282c5548a5f019e085413982270c4238dc75f864b20260a2c076813b1fe62c82594c4111dfd2c7e0978db2963711dc1264aa784de097a1a9c393071630ec6698a4307720d4c0a58283001e34646ad8d3519be029c34b4843941223845538adb163e2c6c59443b78af22e3416e82d3076e2a2419b8196876f130c5c682dd0ae615e45c582d3071615b41e38b91076e210c28f8c8d066e2e82421c41105ba113441f8843108220f426c8cca97231dfc5c682dd1df12e361c5857916b20ebc5c8850d076e2e325c8c57920ca15cc5c5838b075e2e445c98ba78ada39948184b93889a12725c8c0eb0aee3d3c22d4b8f8c8a21725c6ce651b72035223dc38b08f61d7a5c5d0651e6e41b4169849505d92e2680a8c3296f3042c63e4b7584ea39ba5b4c3c506160bfc22d4b4d93c627cc6198a20964b408c6784b1b82762ff21dcc3b908821d7a564c5790ca736e43294a798d523fca48dc0ed12352666812826703c239ac752497797aa27a24bac101080502fe05f810685f3123417c46c9898a3e1a199c3330d91071626081c4886f0c1421b42cf881e0b3a049ce870125246604c902a91b3042c80d488187aa26623bfc4070efd1bc61c1904087d715841f545098a461422363c26f1ff91b0e29286f08d7f148c77e46a38ac6301a34ac44f1e9d0a7e14f8c728d1714842928a168ccf0124719465381aa035c0258b58804f06ec0134651881a13241b682d706bd191677088248c8704ec63d433d867a1a8a320c20b18f518de5b48f3a8897101c83242c988960b2230ec4d7176918261858dce8317130c274416f831605ba2ffc44d129117ee29a85f9892a153a2efc4e30511172e262858081b711e406d45c381da3fca2e0c33b18f916e624a8be88b5f13147be45a5819e044a2c1cb4d01e6241226ec4d309ae218a26dcae7019e2342259c06f180910de21b837088f7110432144799ce210e2110c2210d4d11d62428f968453085c114424b9cbe092a238c3d71c6911a6291890a88cf14b4211c5211cf9107e2b082190d8d0d6e35f86170a650d5e292855b0b3218fc78c864b08560a2a012c69518ae009437b434f8a52085c25783190b52188421585ae868f085c2ad85791f590cf63008c7c865b2e9c37986f91c6e17d4300832d1dc90cbe2988277042a14942ad85990aca162470a862f0c9617f420a8977065b31f41ad8c5686332f2c4584311879e22c2186c31906dd0b7e73481c085970b5c7d042bd9c761bcc15dc5f50d0a3eac134400d86d2003215ac7a1050f212406787e881f3028c143826301f10a9e0cf805d185a) (ReplayFast.packedGroup 6 0x15e42208c0103820e2c012826f191a097c1854081813602021a9c8971bfa2262185c56d163506161858a3b030a4032185c30b0c62404c57e430b959a2a4479588bc85cb37f477d8a3c83b709cc81241c1871615e41ff8ef9071611041e281db061607020edc26f004a09641c5857907fe0cfc3548441078a0d4c1f341c1860a076a089c67b2019037e13a8273115d0096012853707163fcc21283db171900962b9857901be2e2c002826f004a044c4ec888d13d2277c4f1855b207204ec325828d0416247a089c26f000a037c01285730af22e2c3c981c1156a14942b98579171600142ad85650bde09bc5438aad027611ec08980ed1df22e820e0c5730af22e2c01287930a4a0d845428a931516156c2b2859505ca17dc2d58a83093205340e0847f06cb135c0c543618ae615e401287930a4a0e2c1b0859d0bc63c041b28aa3058a2d8c54c43658a4a1594300813b18561eba1b0c0cf0bd2156c2818ac5044e04ec711862901da17c45f38400804b15cc2bc857700490b7e56b82c515a100965c580250f1e15841b082df06ca40e4325842f141628041728a20885f3c5463e43658ac2284c5068275027631f4331864b0c9213c427b85f51bb218945948c5685bf12641b28a0f14260b7c49343658ac2148c81c864b0de60d9450d8fc714410d9609d906118fa082c496436193da27cc4f782e516c627aa172d0390d36148c16283c9153610cc0888bfa804b2e2c012424d91820f24464402587d2085c2928561004a40d41b040258f36085c2928561179a1b842b28e15085e376475f860101920ad474b852f0f2a09d42c485871da631f409084d90049037e29b800504de15cc2bb824d20da153c80083c7200a037c1728365076e10be5e6817114490ede81c864b0f1e1f9c3f7835f0fb90d963f1852506c32e8c2b286010f3641cc40e884706bf04ec63e42e590161f6c291847b1d61037e2b9824d20da001400b85370a9e15e41e39001180210441728ba10646037a159c52517bd037e80282b306be1fbc06f884e86bf0d7c424885b207224521afcc291cb61bcc81c884a85cb093480085370af215cc2a7826f000a005c6008411200a41b407684cf05ca01cc0ea835f0fba20745aa879486bf0d7c64187af0f8640443d5435f89be052c06b835f0666408c10584dd1a2d0d7e81d900520e60ad47928eea866733e464081a119dd0b961fe857706ee0d82159c7a10f46396c3d3424d892a005c5c941c1951a2b847ff88ca81bf1494067859d1c2a178c283821707362a741e48ac480b7033c5d1401f8a46149449340178ae62d8a005c94f12a63c844a840058ae600145b1800b084a10441db84c304de005c02d80df05ca11fc00f81c1049a2b5454f88db02760aca0e0cad703822a8a126c47f003e3c2c21f405b802e001400584250822016c1db84c3071609bc7fa833304990b8625e8b10849b037c21f82e11e5a151c36c85f1049a206a199c56d0aee2f8c5d8821f059909360e08f3b154507062178b750175005e2bc8005001610941db8577002e0b5c0e08461060e0d7c1b28c3f0106146c1c586b10786035c06141c180b60ccc0bc84550381005e137805b001615e42bb85f3049a2e841a6845b0786146c29f8016849b14fc12645f3800a076e2bc856d0ae615dc16b82cb03b60d9216fc275184909362208c8d002f097c1254005802e016c29f826f0ada15cc16f8441191a040435186a705da0014237824d0a9e097a16fc57917423be42bc8ba100b60ccc16f844d16ad10fe45988c31122238c4708217087d133e2bc85770b363bc423bc31b06c910fe2948b7517aa2a7c06788b2885f27745ba8a0a802f002c21283b7002e0f9a1dccae109b22b8a172c8e105c32c4c50480cf10850ace2e080bb9642238c7858b14803f27b44ee8a0b141209d437740178af2002c21283b709860e2c1378577002e008400f801b089e0ccc4ba82e505661534186846103a21ed440d820b1b69005e1db80d7001615e41dc83c700b614fc261838b04de15b42b98577002e3f840e086b10496030c2a680ed07fa02ec0b881db08ae0d8c25e87eb15b22a947228b26817715dc23182c1097a1fac3d1884b0176204a00bc5790772016c29f838b002e05e44ba842f0a36092c19b854d05c23e82217c26f001610941e3805b09860b7c3da883b0f32206c072c20b0c85002e02d838b0af215b42bb875f07fe110483882b900160f746008bb1087e2892005c00b071615e41ff805b0ebe1104838826f085e039412f8246885f0e2c2bc83ff057215b42bb842f1762311c21fc1791fc110be1c5857907fe1d7c22082b90a7e09bc2bb82ed16d2097c7fc432d8daa376a11ac56d08ee0942005c05b0af21d7c64686a3088214fc13781f7049a0e2c1ff82b920e2113400582ec80b7016c1e383b704de08d4267861b065a09cc13a88af20de033c75a818507b6035c0a5902304aa33c2196c26f09860edc02d82350c36133c141857907720f1c2b9842f025e0cb42148ff30d5610941ed843f01da096406b900d1a6a346431c9073023a17cc3698cdf1162246c1a88a5c8ffb2ce409d88ea865b10bc1379023085e186c267826f076e016c11a838b07d215e43fe813b14924034076840108220cb43c84a49899e1e4448dc5f50c9617f437c85df1da11ff610b83e90ffa0cb420881210ebe))))) (q (q (q (ReplayFast.packedGroup 6 0x37f41dc41818af215b42b985771b1610f202dc0df03020f1c0898ff301da001402d82e5056641cc196847a85cb016c0c083c7000a0b92185c7a70f1e0cb43c942e59ca20ace6fe87ee80b700942bc80df022606041ec8ff3084a09bc002838b00b60acc29f8c0104be1104646830a8567035c14182591fa634640c2c84d0f4a033c3f641818ae615e406f8ff308821094355838b0aee0f1421c8df90a7637c45ab830708b5044e53c8a4281bf09bc0128005071615e406f85270a7e0a0c08981850566156c188818106a60b941a38faf11350d1e1a38dfc85cb156c290828317ca0b948328fea86a714846fe83cf06a60b9413b827513890d4e832888e83030acc1378005004a037c29f8113030a148429381811bfa27644e383c704f216245448411159106062ad838b0af206047d78a2a86230acc1378005004a037c29f8113030a149c18882b304de001401280df0a7e061429d843e862315e42ad838b03023ebc51a42b384de001401280df0a7e044c0c28527056628840c08ac48567037c29f826f0af20e2c00280250226061478783108303158410b82b303010cbe7f789e886231484141831111320b944fd4311865e2a4c1888a4a865f148414182e5117e22bc188c5611f5d0b967828259188906160c2890516a628a457e8acd150204ec292842e830b217c7e9855b0506061417288270ab63c1419742e5912e3c144fc418584b2310a089c0df0a7e14ec293802504de001418881131c9a0d4c0c28357099e0b921abc8cf065f22f419788ac85cb156c17283cb0dc50b961ab88c4830b156c2bc85990dc2192c75f82e5099e1624208875f01da061480686e307962a1a267c55b1fa6291437142e58ab616643258f0506be3f4c52282e486a7156c72684cf06a63c147e98a451bf90d4e44b83530796224a267c9f91bfa0f2c4f7431184de001401280df0a4e14ec29f81130622287c21fca1b13c62d944e7431181be14fc1378025000a149c29d81130ab63f2c18888b9206a2ab2188c0df0a7e3f2c1378025000a149c29d81130ab60c4481a88f911ea229c2d6887c8623037c29f826f004a0014293853b02262cdc5998a630b5a258a089c113144223ec5628b391f96158481a411380b6393408985610fe227a2089c11311a227ec4428ae68227044c44c8f1311d5044e09d86e30cc60f2c83740df84de001408980df06210ede0ce854486230c44839843e862327a45098561076d037e08985790716037c2008411004a09bc0028311099e0f1c81188610a4236145ef44cf951203143f7843f9d96205a217c56104e6198a188c411120a2d4c5148afd159a04ec29282170ac22f7c159c3c71f4a2a22089c0df004a09bc00281130622209c159838b102a0d1c3f642b38ab615e41c58401082200941378005056609d421784f10a4a189450f8637112d10be2ad885f0b321a6c79d87a48623156c2bc838b0802009413780051c9a160470f8311077310bc5484311800a009420883110ab61e94726813b1c590c46726855b0b02387c59b8a1f15863ffc47c41c19c3e10ba089c55b0af20e2c06f84010822001429081c10b3224541378113062207041e5881c8623044c1378805000a0c440628a89078e37f2188c11304de1f7410b855b000a38520e0c26f1042044e08985790716037c2008411000a1f6c13a863e822715e41c580df08021044002863f1d5609d4089848f1285044e1c5857901be100400284110a42156c2cc86d10c7e14a41888f1304ea044c832880a822709d440340df84de001407681c108221aa4089852101be156c2cc869b0de60ee419e843f1e320f1c7558a89152a0ba426783cb09022afa267c481155d10fe5a6888d1e760f1c1e58a8913bd0ee600281130a4209bc06f855b0382104435485990de610fc1dc8b4d1bfa0f1c1e58a8913dd10fe4648dfd078e0f2c54488c48773037c08980050ab614a4813826f000a00940e086a90226037c208843f0a42156c2cc86f3186e14a45448f33159e0f2c17483b8887f156c5458217206a37f479c8ade86c330cc3118dda81bf205c089852103821aa4208802504de00142b080df15e60d841e3902317bd0d8657985210b321a6c54490790859037e00281130a4215842cc869b03821aa420880df1442226479d83c707962a2450940df8ac2044c29081c1082209bc00280df078e408c5ef886081bf15840028113179a05c429086e11d7e03b480682710dda069c10b8c8d0d5211041c58a8906c223ec06f88eb079608d479743618a4216742ec90350ffa0454833807303fe0772089c1c10d521044076802504de0014089890516a628a457e8acd027614942b08bdf0b3a0f1c2ec8a890b4a2d02089c1c10d521044076802504de0014089433d84ea156c37085891d7e13fc62b41138ab610fc54483c70566044c1b089f88227044c50f88971e7604ec19e411384ea156c292811285672b0c54888bd13ce04ec159443f8ab639342cc85810dc216743798e1f1d7e176421f8ac3152222f44f38f4d156510fe217827519b6315a217d0751dca27e20e0c44101da0094137800507160f140e083d5085e016c1b0805b0ab6279c1db8a1080b724145148acd1682158402d442f871611041e281c107aa09bc0a583c7004a00146fe902304be035c8398cf086c314942ad86e11d7e209c6ed88148383) (q (ReplayFast.packedGroup 6 0x409406280f31486086a185c03904de2dea180c4bd20710ade31e85fd0bda1be477183f28567082c769424b89ce317a11ac28b067618d210dcb31019e28620c0c27517fa0a2c32586490bce376471d8151942e38f444b414589ce318a01cc039001600941e3800504de15e42b9814502a20604839826b08221e9c42c884f06161fba0c0c005004a002c01c814502a2086c0c28181082209d471d86f90c023b4c62f84e70c7d060601283c70301086e01c800b04de00140128145078e15e42b9821b082209aa10dc275043609d477286211c6e3764325858b1da6138c7ce41518a7e0f1c1c186f11486031406a80b1078a10440a882350a4a2e2442b824b0f4a03cc19e424b89860304420423584ea086e3f6878f057a1f920a8c6f11486035410f80b10fde14fc1e38c5b148603141c185790ae63b9431086291d7e17643d3885901e638f4806812f04e2110c11a8dee828b00941e3856d028a00142b9857904de00941e3826b082200e40a887ef20e61e9c42c830b109d05462b9857904de00941e3826b0822400401c81510015076624a900082a3125413a815103aa1e2c3d587bd1ffe38ac61441d584ea082c6128ed3056a1fa40e7cbd90c9505464248c250f6d00e640b80390fb5051680083830de2290c62d80eb06023f8470140398a4a00e4800847f0ab6204c09bc4d3097a2ed2078c51b1d0100e6553853f00721bc452180eb01aa3f84058824a807315cc2bc826f004a0f1c1358005020a002c06b879301f233a40a28c871a3e013c036879301f2035c21a8cf1026e04344058815101a00041e680f10672073c0ec81d5209a34746858cfd1a1e346c15481510072066c2be414581ae001408280f919d20acc030803b00020434678400b8ada09bc1888145056e0fe42b98579000a00941e3821b14860314378800b044e18842fb8ebf0db610fc237842f119d11be11385f70db618a42ec86210d0618d44688aef1c7a03cc097843d08220fcc27e8c62887f2a4c31a8a9087f3084c10a8217087d002e15b8145062209bc2b683f90016084c10a843f981228aa005c311148603140a2800b044d10be5768afd01e640347e98b0f01a90fe61888a43018a0514772800b8c42376423f82b70ae615b42bc826f004a0f1c188821b18b6290c37883830aee41947fa845d05a6008c0e884a9035a2c3c12f8eef08f206342088d7300150ade2268311004a0f1c62d82b70af2419417643d9897a38520a2c26f0ada15e401283c70622086c4fc89fb028a123483289ea828b051406089ec8437316c52186f10706086c8004311804a0f1c1888180877303cc1abc0cf14810d4e7fa8f88868f0c1c8344311800a09bc208881f103a1e54402837901e60fcc3438e1f1ffe1f72185c0f306f23e3477242e581e60de47139024857b03cc15e42c3819e2aca118c9c51136033c518414793d222fc0678ab481ef275c45780cf14d502ae57789fb15ce136c06f403588de3bba012c26f004a00d40a38a430de2035462d85790ada15cc21e8443078237bc2268fcc806b0b0c1e18034807b211406787e4806b001408280d701ee009413785790ae600d414181f303da08b40a381fb08862e5c19c80ab01f200f4079810b10aa355c6b884ad1ad902ae67b8ced19ca344c6958d2700da046c05580a306d2187a01ac2c301ee00942bc856d0ae615dc01a8d8b088503e623d87da806b001408280d71bd62e5c19c81cf03b20754826803503f203e46768d251a56349c8228d0c81f300f40858d671ada355c8228d70807b34ec6978d4b1a8e29446a6403581f200d46978d491a8a34fc6a38d43031e191a01ac06d021602a46988d671ada35446ac8d6b1aaa014415480350462063c01e40f999ee33b46928cff1a1a344c682818f01f10b0e0128180856709bc0a340f781ee1e3a135c147087903de012800504de15e42b6857301ed044e68080de81ef1e743c987a70f2a03dc800811307063cdc7d186f1043703ac18080d5016a380a089d00104ea085c292879b01be044c0978c7d0c92376424a8b870f41044e13a843d0822044c3258ed304161e2a089c79b06f2157c2fa86850b32099c1f884a71dd503de3ca87a50b822dd402dc12f1fed0096214800507b60f641e9802500b6044c10d826b0a52151c36886db0f3a1e6c3c986fd0df61e5c18585f50cea180406f8ccd01a2085c13a83190b823b4c07b82c3002b028c00a426b91e2061447480df1179086e2ad8897111a14a4799854704ea1b6c5fa860109c63b4a089c05b004a0f6c1e98005036e044c3f287db0fda09d407982bd083a106c29482750e061704159854717ea04dc36885f518ae09ac10d84a30965044e0898185019e11ec19680f31089044e089884d1eca202a089ceb510ae20545e0821701e619cc75f8c5680b70f4c1ed805b0fde213c0678eb510d9016e44c83db07a6001402d88ea81eb12346e6405b8f3a016c2cb88bc80b7037c02d818481bf306c5e0405b9d2e3ad200ac26904ce03d40a88014804b0f4c1ed800504de00943ca83d313f6016c7848ae680b70f6c57e402584de06dc3ee88270f2a156c7268529103e1c1c40e880501e60de4067839b121619cc33e8dd90d0617bc2fb83f707e60fe471e872d045210741a1803101360152002c26f000a009406f842500b606041e381131052156c72685811c3e) (ReplayFast.packedGroup 6 0xc44194039802a002c00288510f3e03cc1968860804b12f46e64015800a15e400a80c5004a25341ea8055070600e41d740558abe203201cc807091a373426182dd10110096002802513c2157c446800b13c6005413788050a42056c6094025802a001401280cf116e157c43a848f1b9a12f445d4031897e3c8a012c26f100a005445a800b155a04ec49f848f18da30aa00ac0c50af20f1c4a6800b002a11ec4ef4015879622e406789e2801f00543c9857904de0054402822d018a002c07c880f129a04ec1e3800f1cd90056296852100160014137856104320054012907700720bbc799854720ae130c36886cf0cea18b4018823b018e033c06689f10e9227b41bc8ccd1d82107c15582c913e900e6137800b002a009483b8005043214b4290854720ae1b4436786d90bea19d431685f1047600c406380cf019a27cc4f8874913d603cc1bc8ccd1c3609b420f82ab0826105c219815d02723a0a018c26f11990096005800504de00542b0852d018a15e402a8f33098600e41c18031004900e61168adf15ba231401c80aa80ab15e41378521078e253402a86d1207a252a02ac599097a2b8a01ccfd5082a0af2018c52d0a8e1b442fa822d0062003c812403181e6207a012c8c513a6230a00ac2190a5a06dc13980151baa39b45d286d10d9e31d42fa862d0ba6374411b8ea702aa415c0d7401584e608642b0852d018a14840058579036e0f1c4a680151c6e17d42cc8dd1204a00943aa828b173e193432481e10c1a174c11b8ea702aa06bc252857f072a00c40c98f110fc500c6002887b01e62582012c273002a17d4812854102163f5a00ac2730432158429685210c5e192c3688eed046e08e414485450902139c33d899880170014012800b06162d2c00a8055007203145218e4d00b603741e38273046215e42b98599006204bc21e84110496309a018c52d04e600c47d840dd818a290c02d80dd1a0223aa06ecb4b018a290c72680dd04e6086410d80cf0c5e192c3688eed12cd037613983c70af215cc06e88991432284c07982e5204a10442fa843d0c963b6206ec52d04e60f1c21482310bea374481280dd112622541bc859904ca12943f540dd843214b418a80f302163ec45f9829f173d016e0628a43030900e600a800b00aa09cc10c85730af200941e380390616001406e805b044e188471b8dd90c5a3afc32590250c26160c2988bfd1fa22f7478b8ed306d6294a02dca29142e225c07986310c7a17f42ec86f902a2016c5ee40dd802a002c02a80050ae615e401283c716960c2c2bb8521013a06240a380f7023204bc0c08b9f0822037421c8df9068d0466296827304320f1c21e841118661bd437c86d30c1a18047768481023108c62bc85730c961bcc145805b186503de1398899143203cc81285fd0bea159432580f6831314b413987550a8a04bc36886cf087a17d46ec8411204a30cc44c80f31431051e005801500aa02747b7411984321bcc37a85f50c1a08dc4cc8238813b14b413982190cc2089c63186210bee38dc3168ebf0db6192c7bd8eed0902266202ac0150ae615e401283c700720c2c0058055028e14b404e811913d208546319065091a2a7208cca430706316c23c841104ee38ec62f86f31c6e12348328bd113b5027600580150ae615e401283c7061609bc01c8055028e00142bb8e4d0232035c04e4147959a279c7568bd1025e188421e8dd91f7104662968b4b04ee0cbc8378abd042a0de45e88c630c4218a423f857f0bc6111475e839c813b0c2c02a826f00720a0c12b8d1880ab002c012830b002a00145a580c51486051c72682770a62027402a858707be1bcc37c85990c02139c7da405584ee01542088c2709ca317a02ac3c70af215cc21e8055025e198a04ec9e7058622f202ac3c70af215cc21e812f006313843aa4015861600e40058025000a09bc00a8031018a290c1184031800a00e4137802500160c2c00a8a330ae615e41e38a3d0aee2d2c4e28a3b056e062420e841b087a04bc21c8031051a192c3268e370da608ac31a817108fe118c6238dee8063271451d8525147a2d2c01886db0aca139c31a4031947a271451d889b169617bc2fb8119045600c43688635033a24ba018c753006206dc04e8055138a14942d34189831230dc21e812f055e192c368828d09ca18d2157c5251c6e1a142cc82270a0e0aba15bc00b007209bc0028025061600544e28a3b146615e451e8b4b0aee10440c48c3706221b4471b8e07056d0c4651e8529178624ba15bc411138a14943428599055f0fc42508a3883131bcc37a8e370cea1b4c113822b0c6a141c0b8847f08c6311c1608a37073a121c5189065145903de2738288802b2d2c07b8275031210441578015171222b453880f3056e376a00ac275055e10a40628a4300290abe4e6888b057a275200ac015019e0c44534810b06c1005610b8e4d04ea229438e871b115a228c2948c3306f2032406886f30dea1be430c8e370bea1a14300822507e231f476982af0029062613a85730af20f1c5a5843d025e06240628a431c9a1f6418888ad046a14a47d884e10cc50c460678a6101e640420c4c27517fa273444589d501e638f429085290bca06246ec8ebf0b0e27dc25187ea81ef29cc45789d701ee03cc10b8ee50c423afc007826881ef031452180f68437086471b85f5044e))) (q (q (ReplayFast.packedGroup 6 0x21443dc813b092a289483681d101ae06b401e8332807300143ce800b0f3e00e4066800f0f4a15dc3c780550f3614ec2bc80dd1f45015604e80550d3619d466682c10b89015602a809d87921e5a02ac42d082a044c45f4039801e1e942b9826f0a762272018c52d18c5003e04e80310072085c2b0800f0016001477286210d063afc02a80ab01763b1c63184fd01fe03cc70a86e907ee129c5a840bb891a0272055cee50bee1b6c05540558062003c01c809d001602ec02a8ec711f502ee018800f00723b942fb86db013a02ae1e78f5c813b00c401c800f000a15e405580bb013a02fc8328796817f3b9471b864b0c5217641af906b161215e4832409d8062003c01c80bb1dca18a42ec80ab000a027483580be813b003c01880ab01763c0c01c809d1dca17dc36d88d511460334473813510f502fe7818ee51c6e192c472835f166102ee002826f015600c401c800f0af202ec832881881773c0c77286211d7e1a0c10b85611c2a2b7446280f3017d02ae0188039042e003c005800504de15e40db80ab15a22ba4464876920ca03cc56f83791dca0ee431086290d063afc2ec85e30d9a0fcc1348117073a0d9c096809b0d7102ae00580310072003c0028ee50bee1b6c05580bb01e62c1404e8a6d019a2d0c09a8968817700c400780391dca17dc36d800b11ae027445380cd11ea04d443e40ab8062003c01c8ee50c423afc0058ddb017602ac47d40bb8062003c01c8ee50c423afc10b81db0016001458280ff14da318c0668970815700c400780391dca188475f82171bb618a42ec86830ac2002c2bc8e15022e01cc585906501560d0c3668b38815700c400780391dca188475f82171bb61a0c00580050af2419405d85790aee0b5c0cc83fb08fe0c8c7ad8c62807302ac018800b0072001455b855f001e15e48328a99091a291c078c521189d02ae018800b0072001455b855f1172003c2bb8aad1d6a2a540558497157e250c2958a47178902ae52385210b02387c33b822b1e0205c44a24039800a00c4007803901e202ac1e58aab116a157c09d8119146214b410a8e79028a385208cc0f10072003c01880ab079622d408c8aaf0a5624fc244820b1ce9046601c800f0062002c07880ab019a2a52055ceb5116a04ec05540f1807200c4007826f1e062a1a01cc26f0072201206ec44d174d00e63c98031001e04ec01c80ab81560a3476a864b09fe307a055ce5109ce04ec5ed8548807315e41e79065100d00c63c7800b000a09bc00787db0fca1f9c3ee80f31c461764327835f0fdd00562738642801f003c01880050072005401e8894807300c400787e2802b002c01887e7002a15041378df70fba02ac3f7400f8ada15e4137800500161504062800f002a00c41c183af19ba0b8c06e814b139e273412c888b138e04ec07981051a6d00c600780c5000a09bc2bc856d006200e41c183af19ba0b8c3f980dd9fc23024358810501e102fe13680dd017e0fd201cc26f006200e440e40dd894e2b8a05fc41515cd00e613780050062033c4638379001641dc00a82170ac215dc01c8171017e11fc2a486d10cea3334160805f089a233476688ca817f118c623845d0582232c222852b0a1100e61378031019e002c83b801506322342018c0bf019e002c2bc80c500623ea400a800f0a4203745d486d1007204f453140398aee00c400a8561000a15e40628fa901ba2f340b880f7017e14845d486d1019e418401c80f3165614ac1db896081bb02fc067800b0af203140188fa9002a003c06e8171095e17dc71b86db0c96046409e835f20e504f60058963019a2ccc09ac52b0912151208cc0cf14c624d407cc13b185503762bb803101ba03de24b8c4681bb02fc06780c5006215e47d480dd097a25942448b3a81bb15e47d4800b097a259425e80dd0c9a1b4c2a2852b1675037661584bd02762cd2066c4970199031e6c68db7031e368a05fc0c5001615e405f83c7129a031c47d83cb11d5031e0628579078e253400a800504ea031c1e5834f10f6037420a88e481bb09d46198c5f0df218040ce8ed2818f14a400a8275001600c410b800f0a42229c43e80c70c6a11fc24480cd11e9031e2b086d10d9e17d42cc8dd904ce161c25188f6817f005410b85610a42002c00281b7017e031c39588fb04ea14a42e08b7511622fd420d8319065a046c36886db0bea16641f5860104ce054c24f8ed3014612ca063c0050016005405f8031001e02ac45780c70a92151c23f852b11fe03362b685771fea2f8c2268fd8818f0054002800b017e02ac36c85f10866002c1379022817f1c9c39488ed11e617045ba8419065a04d409e80a91d0a03ea055c41516e90156249887c807315848308bcd0aca1bb40ff81710bde069c0ee80730db900c60628541001615e401883c7129a20ba018c0550072005410b8561001e031400285790ada1e743c8879700621e6c05582b5089a1e2c6eb84930da23abc33a8171199a0b0402f40ab86f2121c76687a280630e0c1d78cdd18720b8c3cc8fe117621e8401887a280ab031400780150ac200e4067800500aa04ec137800b0296150429085790ada02ac063844d04be358c1f3838319ba3bbc73280bf1a6e03cc7f187fa818f03141438c39107a2dcc25f886281572f6c71f40558af215b441687f519ba30e41c183af10560b8c7f08bb11062) (ReplayFast.packedGroup 6 0x41640bc80aa874f166c64c439d888e13642994393897a3dca1c8c54109390e3e2ae8f26870f12f4211435f86be20041af82870a5a20942a286cf0db63764300886b1da23ed42718eaa86bf0a1c1af84bd1d56200a1b0ceab14d50d7e143835d8aba12f423343538fc60f2c3f3434f8a420d0e25e8f84867b113477740258aba009219dc55d08cd0ce6268818a86673c543c7432f8a4a4172040c3db0101009e04c8026865b0aac48740e589360392155c44f05550b3e1c382ce863314945d443158aba2eaa153c04f18a100ae01582a6862312f47504127824e2f3a047c4bd011d07d609081f4841b0284106430b8ac22f32025c81d079a206200dc01b0106012c7b54197866e065a172c3cd109d0b868028dcc8543134c35e86f3054213aa16fc48f0f550b462ae8fb707962d42164ca7507962992161c55b0aba29fa15ec0cf17790aee10a9034856f096c0d68010855f0abc4cd84bf13390abe26084c715fd0506266814085570b4482f427383e209ca14fc4c305c1092e169824a852b3be4355428f897a130c5914287891e0a1c174848d0f650a2e22f84630a32385a144c4cb06a50a1e24087bc84e707ac0ef426d851e0a52125c44d05c6092a049c093000d09ae3d0813b10b509a67f08c0884af14fc1c1825682c7146c0b14267835a3bc4231416382c61172132c4050af5065e203819684b30e0c1ea83ac84af147c2b583aa849b158c1c2851e81273154049424b87123f8a11cc00503c908de1e687de846312bc5b58ed28453139c63d422783fe2dfa10dc4d30315078627384e11d31076e20880da83ab0f4c62d40db88160e0c52183d301b505b60b681b483a333846e283411b8502460d484d101221aec36441c1842a0f620d7c797019e1f7a0d2c4cd1dbd06660b085ae83270f2c6e6418f8a56108a0c4c55d0ab62c320c0c2e3181a0eba0aecec3091a2df40c5415b8a5a2dfa0a9c4071439054626887ea8063085401841478d2624620a2c40b20c904f61d380d8826b12f426884e8826314ac29689388233086410b89ce822730d4563410d8d7e089c28185071d45041624d82d907c6153c2b7857116bd0396286850f07c6244a06fcfcd0746199a000c001021e043467a40018002042c66840dd80f60002055c389075d02762b1851f07220e3c0114081880a1634212826a80ab0d74362403582aa06ba019c525019e319200bc49b0aa900561c583c4801f2d1c0d2400b992614644a44005801e00543d2800b001e005442f800f002a205400a800f000a215c02a80ab01e604ec0078035002b02ac02a8015001609bc2bc8573013a00cc00b808101ba202c2b9826f0016005402a80ab0af2027401980170102037409d80f32022213a06ec13b0772033c09d814b01ae33c4067813b0f5e20445b188070792122c3208e1c810302ac2b98579002a02743c5879303aa1e9a00bc0050f3a15cc2bc8015013a0014422803301560014005801500aa09bc067813b0ae615e404e814b01ae33c400b8081079233dc2a68cf910a6122c3dc4081819e04ec54b8bfd161100ce002800b002a02ac02a81b710a215cc2bc809d101e1e7c42380f306f2033c1dc8fff0262188431486831d7e17642f186cd07e6376c396839d06ce0d04019808108421a3c2dd40ab80aa0054007800b000a09bc2bc85730aee02ac5458ae911922bc4079809d15be2d8c7ff80cf06f2188431486830bb2178c366872d073a0c8c03982c106c60b7a055c0ab000a09bc40f40ab8af209bc0078015015603745728af70abe0154292906515a6120c06f8bb509a22be206fc4bd15f103762b9857904de0054055809d103902ae005826f00aa15cc06e80ab100a037c5b1824c81bf03cc1dc8fff08563e9c31040ab8726003c005800504de2a4446780f301562e0c0e0868681bb09bc02a88051d2a037a05fcbb91781015613787dd002a002c02a878e813b0274836405580aa1eaa05dc7df0fce0f243f140558416015204ecfa31e6e03ac35240558fb61f9c3f4813b051a19246ec8fc70fdd00e61eb80c0802b003c0058005002a015450f8a17007210545144039801e005402a89e70072001450b80f304de27e40058a1f0276027415d8b70813b279c4fc827514510156005800f000a005401c826f0aee01545488aed01e6027483a8ae501562e0c3438e1f0cee08a45e0817101ee2b3a055cfcf15f90276137800f002a01545488039000a2bb4079800b15e214ec57e809d09862b6c06e8c38813b09bc54885610a4a1bb42ce86e10bda161448684ad15f1015601c8005001e005442b881501e6002c42f813b006b404443640158a7615cc05d80bf015600e402a826f0af215b42b98015006a03140678fa3103900d606f881d1f463cdc836803501d6012c05a8c110045005602a8039017e02ac005826f002a3b9407986210c523afc2ec8ddb204638f200ac0390156002c2bc80c5019e3e8c42380ab0072015405f80f30a4a157c005800504de04ec00a809c817f02ac01c8055001609bc2bc8573017e201407280c5019e3e8c40540e5901e14942af813b092a41b406b814b19f2005600a8c12819b40844de40bf8a7615cc05d40ab84de1f7400587e7007215cc055853b01770f1c2fc40ab81ca1eaa04ec105029634ec69b854d1a790156002826f103e09bc0058573000a00e40a584990aee)) (q (ReplayFast.packedGroup 6 0x1464289850d02d204cc06381ff0a921b5c2d5818b097a13ba0c5c83f0303130c2774025804a1faa099c00305b2056c14385490da21b5c2d5811302660576499832f127504ce143800305b2056c2a486d70b56044c2a389a30f7d044e49287eb067224aa065c2870302000c16c81390a5a150c368807b026615dc2b789a906be15042c5859d02ba044c065415d96b226d46e640cb84b6127c0658d7e82b7125c33c4139935214842a486d10272056c2ce898b065e261a0adc979071e1faa09cc909071e24ea099c00301ee0b6423085190a2614340b48463050e150429685430da201ec063811383fe14b42a186d70b5626a427740c78196096c06340cb863e096c60c407b9c6e14b44d485210b062f4421180c50abe15742c34003819601ec265818106be0a1c001811307ce09bc2a08521098604e41e78189026504e62618eab14f504ce2ca8ac70ba2056a089c003078e044c0c081330aaa0a1c29685450da238dc2908bd1018a2a2427e400380f6132c1af826f0a822f1c171905b03e20b040c0836f01960a1c2a486d70b9e04e40018a4d031612f452d400382720a1c2a486d70b9e01ec265835f04de15045e382e320b607c4160818106de044c065800302ba062e17d8df3033606546bb4003800612f457f4003850e15243688e371e221b5c2e7854109962f1c160836f05f6000c0cd81911b4236b41d28d9682730a1c2a486d10c1601ec265835f04de04e4065415d83123bea089c0cb06be01ec13781810226272c4e789c91bae0f3c368860b09960a1c09cc5410986056c6f941138302032c1af807b04de0a1c29685450da2182c09c850909960a1c2a084c30225056e0ff80cc827301ec2658541178e0b04296813305f227f2099c07b0a5a032c1af84c30a82132c14385450da2182c1378113844e03360f381df00e6166c0f8834b18823082065c07b019a044c0db818106be0a14143815b079e152406586d70db224cc39d88730e7216ac2f884c3086610b40c584ef026604e41b589bc82b706244aa84c30b09032e143852d0a8a1b5c2d580cb03fe257427740cb850e14b42a286d90be21b5c2d586d11c6e03340c0836f00f6044c265835f04de079c039859b12ba056c43c873d09de13a45e880cb1df610cc0519021170a04cc153415b850e14b42a286d10c1638dc369852117a20cbc6c380c50b0e0b041a5411383020a1c49b895b0a5a1514368832f12e503360c0807b036e0d7c14282871bf624a439a8737124621c448e89250a9214b436c85f1086604cc09c85490db217c42618df3019a057203dc1810b2e044c0ff82870a4201ec1e7818902b63f14526415b879e0624227846680f706041b7841d0b2e044c04581ff050e056c2c4898914b2229c0ba807b19a916261e3852d0a8a1b4471b8f4b1f0216ba0adc58902b6273a2cbc287030226a41b785a50b2d0e961d28298822710740c082870b4e26a408985970b5a16be2d783cf0312119c4c245af931214b462c8467018a157c54489b28b5b06041b7820502ea360a2cbc36f18e23732089c36f050e14842cb8113040a25ec1e7897e8b4f06041b78287135216961e385411b9a096c625459d82ea1b0a2cbc2870b1725f42b04589898628122c3c15312d516166e68467126e0f3c498441d850e060420e4583944e161220ec4990a82096c2c1841d0312119c49845838932160a2c2c90718d624922c1c36f189637322bfc0d51485076e26581e68303102c8328181078e150412d840b06be16440ed826f160e14540088ef10751076e0c0835f0b220f1c14381db0a1f065c54441db93522d2c28781da8afb3aac3e1418188164194205835f0af209bc265841b09b63fb428a85130302017c03386c5062611ac0f3457993520a1c1704561944e37320cbc0eb032d155625e84c315fe0f3c58e4547897a130c41f41db8a8e14842cc84670de6076c52f454788ce296a287cb4b0a8e14842338595176a174426988af0a1e26322a3c52108ce16544c588ab0ba2143a0edc1db1ec5143e0ea82c120c5142650283cf13f913f67c5859889ef14842cc8e430aba2c9a227c4c3098a113c4cd44e18732260472184e089e31b1436344e195ce374c4d842e585ca20da26ec7bf0f521ef40dc87ae855f0abc1e6898089b7164413244cf897a3d52253c4c50986264223bc4bd1e8903860708dcc813b1ac404e40e1831e0382020c0410af215dc72e8476894b215c19288408593373416484228623134419283108947031461c44a18dfa0edc3cc449f83d607dc0a482a2893313142618910892713147c74315897a134418a432186ea0c82244c99f1ed5121e0c78eab10cd11ee72186eb08f314ac43342c98a5614b4164446f9b9a117e1e78860889f0f3c4d3443f90d2134c436442f885e1e9221ec43d09a63a7221ece73167d10e62ad865e886b13144d8442f90be04ec41342658ac60992168c55b05a1106620c8dac884b046c08e82031c8e08ca0e5c07b039510860bf87a0883f0ea42ba8460883b1f041e787ba8837102c601441999360bcc6d54417892a2faa1adc35b031509a635882688827171c2a243f98a521fba1f9c4c314b50fc66ed8b791dc90fae2228eba815b0b0405643e7949a0f3c52c43e39112033c4d743d9858a06221dccfb708450ede261818b086610b42779021024239fa055cc6905ba) (ReplayFast.packedGroup 6 0x60008d3900022e746754249898607a20e9c1d31ed5091e7fa802302f20cb211dc4cb08a205dc23041a58a3239941c440eb81d6305a0cbc563081206920c7c14b031e065a11bc3d30181022e04587d481bb120c1b2408b9082035c0c2808b01ba1e9209ac5430dae16ac09a4227898a2e6c7c8415989ae05620f4c48302d5065e26f8523087a2ffa0c7c5230a4a0ccc4f7418b898a12f448b416d81d60b3a0b5c55b0c39056e285857a806b183c01a413985aa04e20a7c46714d504e613785911bc608f2089c04316b503962ad8580818f08dc3f1409781ca041203dc5631c1a025a02fc4c30cad00ae17a802a8097101c3298a88808f2ea44ee40038a82000c06380e10096011c2268e6500be0b4c7f08d79067a0c5c7f2404781c21134025805f099603dc0028b5b008e19c2025c0e10096044c063800301c2012c2bc83c704220e0c0b5404b81c20ba406382871352012c4d481390a921b4436b86750b5601ec2704133898626b2078c5290845012e7de804b05ca281c7df40e182da053c07082870a4204cc0ad8881089603145a580f10b321b447bc415b878e0a1c0c58407043a2d2c4cb80c51d5611bc0ad4133800614fc070838302da053c1e380c70a820a1c25d89a9051e001429585450d9e37642aa82d9083e146c139825f026609220a7c16d018e0a1c070814f0a82164c2a486d109ee152436b85ab097626a41478005208e063c09a8b26831f12f458e869d162d053e0b680c7050e152436c85f10986063c811814f08f5063e2ad847a82db0384205906502d203820adc0f11401053e2ae843316a104ce138818e81c30a1c2a3813301c213e4281855d0fd63ba46314133852a2d2c21185290a5623fc5118133167904e66e684f90a861b4437584f707b23eda063c14f05d2053c0638183027207fc143815a8273053c0638139200a0a1c0b689a9032e1b4444080c501e23de20b6c4cb04de270a09cc13903fe053c0b682d903d20f1c143815b0996017c28c83ad00861b1a0adc9a9032e1af4277413982da053c16c815b050e04e4368820f8a8a18d423c41e9829e05b42bc818389961b1c02188808273053c0b682d90272065c265826f03ce052402182a30ae2060a0cbd0050a42064a0b6c14f05d2031e09c80c705a20a1c0b640c782720a1414385490dae1b642d585f105c20a7c49e80c71e12392437d84a0832b135c4814193935216620c7c28f097a130c5c38b268273053c0a2813905d2053a09cc2870272132c13784db169605b62a38486827340144d482870272063c433414f829e083c0a78193078e000c2a08195032e07a4287816c843b0b4c176416d8a7e0e0c7c980e9043a11340b682eb083e0b8c011421d893a0bb4169828a836b0b8c1698268832f06540a7840b0b22064c1e3800306e6110c0f58297053a091c7ee90431bb9053e2a0814f032e064c1e380030a820e0c0da816b889a05ac20f41b5831612742ba8ffb05d9065e0ca84cb04de079c2a086c5178d06560c982af050e3aac17240c7853e031c49e416b9de20b8c169853d089a3f841268f4304fa092c0b5816c82df065c0a9416d843a05ba0b5c53d03e607c40da816d02d60efc81f41938a8215e40a7c4cb029d062e0ae894c82d3290c0aec0eb05d9053e2788bc6827318d475586d1130225f425384991c6e3ffc7f3878c826312f42618aa482270b640ad40cb819e031e5df8e110a8501ee2808dcc8007000c143807b0196031c16180cd06be0a1c0988133123a272c3f582870266044c4bc814f13ad044e13784cb09b627341bc832502261abc4e841138996113407b805f02262722099c0cf01e104c616180cd050e1484455888b114221cc09888830b02108c0ba8f1e82630d7c13784cb09b622941bc832502621abc45441318996113407b805f113e044e16083cd0689032e03d80cd00060a1c2a080cb14ce15741648dcd05d2293a066c4bd07e5032e065807b050e03344e78a27032503360678f0b01e2157453b40cb80f60d7c1438541115622844538873097a0f2c2a481391be61b4436b826f099607fc30585ab019a04d407b88a880f7000c14385210a5a1514369807b053e3edc2c0407b850e14b42a286d11c6e032c807811301960a1c29685450da238dc80786d30a4201ec79a887e80f7032c143852d0a8a1b4471b900f06be01ec2c886d3042a14847a88131111209bc26582651b0e23ba098c287067501ee143852d000601ec14f83b880f70a1c29685450da238dc065900f00f6044e25e84c311bd01ee06582870a5a15143688e37201e1b5c2d585d5042a01ec43c88df1ea211d444388dd099603dc4698edb09a6238a03dc0cb050e14b42a286d11c6e403c10a86cf0c5a08ec36c85f10dae16ac369835f050a148479a88f70e5e01ea065c7eb097a0a1c2968a270845031e52a84c306c101ee1e583b68007000c16c815b050e031c1e38b5900f6032c02f84450ff61ffc3fb83111001032e063828700060b6403d815b078e2d647b689a9031e1ffa03dc52d00f6000c16c80c7078e2d6414385450da238dc08980cb0a5a15143688e371e9626a44da8422822714b416c83c716b20a1c3f58a15070d01ee06383c700060b640ad82870262151436886d70b56044c0ae8e3705b20a1c03d80cb80be146479840c780060b640ad82870a82032c265805f08c6)))) (q (q (ReplayFast.packedGroup 6 0xec01b404f804e367c038800d1b3a00241b38121005a0ab201bc00d1b3a00246d180a51a060e5c21580370cfe013c17783d0809f368c0138d9f001200346ce8367055207d434882a516c20caa01bc0271b3e002434781f4803b02a408583ed0cda173446c400d8012003469980a51a06029c00e82ef004e367c1b3812100e22dbc04f8ef1193100360068e57193200dc18a403b87d226fa01bc04f004e367c0048367024201c4215838e805f0bdc18a401d8652009c6cf8009014a340c0278029013e016400e85b0801b02946818111209a3362004c0271b3e02946818da5035e00241b48da11b5200340178c99005242742d88e55078602da017cda5035e36841848e571b3a0f0c009c0a51a06368c1cb80271b3e34cc053859b00ea3362006cda305de06dc64c8e571b3a0bc46d390371b9d00260068d9b023e009c6cf8071014a340c0048d9d006e3364017809b1b4200ec194804f002500ee0528d03006e336404d800d1b36047c6d280271b3e01c401d8c99009e3a7c2f081e480770bbc00481bc806f00241c48d9c802726ac84e4009801a366c08f81af1b46009c6cf8071014a340c1cb802d193200ec02880091a6601d466c812500260cfc35b4013804e367c15480a51a0600dc16386550cb6181c009832b01a60fa40858089937e350203ac3410d2d00ee0138d9f00e206bc6d1800d1b36047c0168c99014a340c01d812519b2026c1a0904f1ded00ee0138d9f00e206bc6d1800d1b36047c0168c99058201d404d80a31b4233646ca803b08a6022418481ad08c501d60138d9f00e2047c0168c99055202946818397006e3a7c32c82c7067e0d0435b8cd8805b013c179809f135600b2006c1af1b46009c6cf81f31b2602cc6ce82a9001a326402782f3013e00b42d885b50c0e07ec6d483790662046c08e83e91a8226fc699400d801a07ec6d4400d816636840f981ed004e367c6c984ad1b3a365406c831d1d2235d437b861100ea2d8400640d99b2a13946d340b39b420ca46d280271b3e01c40528d03013e0f0c6508d32804f009c0d780fb1aa6048406c8cd9014a340c6d0809b004e0c141dd80b11a66174c0e685bd085202cc1b8412585de166a07dc02701f633646d08351086d03ee01380fb0636368207dc06b01f6367401380a51a06326404c82b9076a0eec6d28d330162029c0958e0516de16dc1b58e931b5218246d340d9994e3682013cda1004e329c66c40278646079c0928da51932368c0138fc31a81009e15c8099014a340c08781c3004e03646ce41e79b420c240344125993202646cf8da11b4632640928375014a340c014833f06a20d3466c8d9d05e6016416b85b1021e39546a0901d088234ca0a3c3971059049664c8f670852368c0528d030052367417983970b45009e0528d03005e246416b833f1c1e0e1c1f480271a81048e2df8e8b0163029468183bb016103ee7b38da081b30bbc84c8da080c701ac0528d03014e04ac5b74027814a340c08780a90b6216cc03185bd01f60294681810f024a366c0f981ed004d02de63a8d3281670294681833f06a201fc66c40b1a03a34ca052c0a50556075406b402d805a4272052c0a503ce368406c83a319260bf41b940a5814a0e2466c40a5816234cc0598d41056202941778303028e3262052c0b11a6602cc6a08123016e02d405281e71b4630547648e050b6e3acc64c891905ee380c6d341e783ce0aaa1c4d04d1b410ca672b8c98804f364c0138d94862b0eec6d142d792320264350405d9932017448c8d7319223bcc66c42ab81ae0aac6d042ad86123262155c37505562f5c62942ab860a0dda0fbc0d701aa02dc1d441e787a6035a0f2c3c31a65073608885a118e906f67788d9c836f0bcc17b8d9d017a369a0d7c3b51b4904a6423813b0f3502760bb8179013903be0d7882c815f04a40f78c2080c3132c1558c4705d9014e2238314806b144c73484cb006a116c16b805306b2166c057405380ca03bc04940358ad6158c01a806108b2073402940618ada145c289850b0a2a132c1c4831700c2079c62a80ef869a02ba030c359015d00d62898e690ada132c01a81e516da0d6418b80ae806b15ac2b18459006a014e70683fa806b11642b1833f036e014c0308e9b1d2237ac00382ad205a0a04189832703f607dc15481bd01de09fc33484ad006901862898e6900c1014e2898e69036e014c030427b884a09ea030c061015d014e7798e9b1d22001c8168281052209ec18981fb0236028c19481f7095a0da4029827e821b148c08640ab881e02aa1c7c09f0cdd0e2623085690a3d0e1e1fe83348187146428d80c286f301bc74f412787da049a1b2c5351ead0d862628f908697159478e8422841313041044345890a08140bf902f1e9506ce13c81b2836308040d8433b891e41420e2c2871d5506c60ba81c503623f9a19cc6010bee17f41f8402382f205dc011433384aa14e412f432d8ab641cc5db431f8a5e10e2188c4951af10bd614380f085c3082c11842d5897a13a2168c2870a890b3e3db83cb0f7505961e083bd02c90b26102820b0f8d0abe430885b184a208214fc1ed03bd0a76210879083bb07c40f581dc852f15bc2a58462851f13246f0428b85ba3e82070cc6901c1099614383de849741cc26b82b480a7014c125423b8476069411e424d89be0ca2125c1550965) (q (ReplayFast.packedGroup 6 0x14bc0ac8411082a012c3f240a3892a0d94226854f1c32159c2c782e305a63f8c12a40a18072027204fc20b2015027604f809d018e02ec3f680a10151027600687ab013a1f8426187ef0ab638c43f6409f813a1f8405287df098640ec3f7809f03d21fa204fc0a3013a029404f87ab20761fbc2ad803309961fac3e284d3044d02a605481d90fd102a604e87e1098640ec0b587ee814b003404f40a3813e028605084910f55027e3f682df0fde1fb4294809d0fc2130c2ad86ea813b0274006809e813b027c04e903b0fde02ec800858d08fe12543f487ab00d2135c051824d051d028e3f7855b000a089c3e240a18fbe003624d800c813b1fbc3f584bd013e40ec2ad878f013a1f9c60987dd0fde134c25e855b0fb6394c5da87d908fe2fa204ec7ef0fd6134c264855b081a0f6c800847f092a137c3d58c77044e027476b409f867e1f8c3f7855b0fda14a403987df00ea3b0c36883010fd5027600287c48137025c04cd001092a05a203fc287144e1f843f384c30a4201fc5da40898fc2130c0a287df0fde1234755407f8fc2130c03f87df091a0f3c2b0407f85d205443f44075878e030406340738fc201cc76087e90a5601d409a87ea80eb3b043f4852b00e6151436d8601078e1a7c1a9840d06da1fbc7318411131e10ec3d587dd025e30aa039c48d09021f7c76087e880c7033c086405d894a21a202cc0490c55015e2978f5280a3131c2c0404f908240a43d2404d8a7e3fc200ecb9509e60072022c4bd0bb500fe0bf80088077078411a40378a56104c236402d850e00b2019c5c5144a0134338402f85fe1712016c2650c6a1b6c30085de8057149402b4029840209dc7a9402785e636046f78d82804712f426289b8803f1af41b0401d898206a410c81b2802b30840fc8015003a32a40cd8d90803b06840ce8c94802b36f4652819f1b11004e00281da801b0f740a685710a6e004c00680150ebe1dcc009814d0ae200341c583ff064614dc1ee80150ebe02e417482e7200204142b3858f1c12091411f82430d46111422882cd09be0cdc14b82470cce400c10881fd031e069c016818b12de1efa006c013029a15bc29b858f07ba38240068271003a0f142888df9071a117422d828905b609545d78250803b007c1df814d0ace14dc1ee8e09048a03a411f851f08a20f74704800d029a15bc1748b4b1c1a0b9c8008537020a15c42b3858f0d620b3414b81712006008c5bb8045031e08441b18193135200b4325813f003a320c332400d829a163c1ee8e0904aa009c0a6858f001a0f742b782e900260b9c8008537020a38242b8818f0296035c0148df9048a0abc6b283091bde00b414b821103a60dd2014c01305d20f740a6856f0b1e40041a38d65055d009e0a6858f001a0f742b782e90026400429b81051c120a0c1218241031e035c1e28df9071a116c1448303042200b200fc14d0b1e0f7412a8e08801b05342c78b4b05d2400429b8105004e14dc082801f00260f74704814d0b1e0a0c12183c51bf20e34144800c804f137c641814b01ae35a41258cf2803b21dc49080331295004e009817105d2400429b8105029a163c00e8049007e05e4108818f08ee40142c086e10c06172426e82c9005a00ec0be830b034612143f4401d87ba382429b814d0b1e159c17383bd002600742b881f7029a163c1ee8e09002600a42b785370ace0b9c1de801d08b6146c0b883c308220ba480081050ae23e4c04e80c301da30fc0c78027200a0d8c039802f007600dc3f487eb00561fba01dc81310222014242820b1c8100de257830b0c5200dc25e8b8e806f17c42ec811508621e7a017cc830f561e2c3db83570f5d00b660e82b51dd641cc015c485097a05aa014c14d0ace004c0b2817a804f03f4190401d85b6115c28f8fe104a9004e1de83c308220ba41ee8e09029a15cc2b8856f0a6e04142c7900108c628bc16583030a36109c15f80ed200a09540c7801304e626a464781930dc2192c2e484dd05920a348118b8f04d6134c18f4013a00a094413881ed03e60a7c610800d8f522e043d84009801200346ce82fd1b41003600482ef014a340c0f38c9900523684183800d0b660172006c0a51a0600346d1839703ce32640138d9f0552002401482ef1b420c1c6d3802b1aea167c163833f06823c1c66c400d80120c146d0400983ce32640048d53001a367400982f3003a368a009c0091aa6004c00ecf3d1b41004e0068d9d014a340c6d18997028d00366d08373005a33640138d9f002602f46d48369014a340c1aa800d1a660f0c1df8da507fe0ddc21480890152043c093400d805a33640138d9f002602f46d48369003a00346d2401d83ce326404c80628027079c64c80271b3e369c6d0801d1a6600b466c809900260bdc6d183b51b4a0d9c0314013814a340c0f38c99123216c472a904b0026366a016c35906e500766f78da7014a340c0f38c990052009c6cf8071078600bc6d28367003a366c096802d03de36546b980a1054d00b6226847c803b079c009c02703f607cc0f68bef1ae6255a006c0091bea354a004cda100260c14009800d1b3a00240138d9f014a340c00e8cd90682048c03f401d8026009c6cf800906ce048403883bb016234cc702805104c2027c1d340139b4600346ce80271b3e02946818009003a3504027807106ce04840168c990026) (ReplayFast.packedGroup 6 0x159c2fd82ec8043006400083831dea02c200cc3d7000214fc00283831e6e18cc4cb85750ae215ac2a78c0908aa044a000c51b043e0124732800107ae03544cb40018092146c265846100a6116c732847f02e2009c0ea8021043e084c1c1816f01aa041c4cb83af078e061c04380010a921b4471b801880030dbc00088e111f224047b088f080a7146c732821f01aa2202013c049043e009c06a85dc8093087c28b81b4804f00141c184cd010604240248b5a8043008428d8e64804305240ea82b11fc1006611280728013000c0a5825f085e00246ae8d4f1916357c66781910682257a009c1031b323b741d5400f807204345f6858f1c6a14dc2a7810f018a006400781ad08b2265c15a80ef20aa05fc13f841905da038c72c400f802600142c7800f1cba00640628e3500420ad4039905302fe09fc2658695160e01542304013801e031471a8013056a3f7c039834520a5004e4cb8c3b0119003e062858f0a6e153c23f8e35001e07fc0098021056a3f7c03980751fce189c3028fe9068a009c14e4013818a008481d82b5099608e40d380531dd5003e00980c51c6a003c0d380211fbe01cc0ba81990c4e3d2c8294027819e1fe2007c0c50b1e14dc2a780211fbe03bc039807502ea06fc23f8217040a009c00740219bda265a00cc0c50aa6163c71a81f102ce06340af81eb0032008404280bd0cd641cc15a8fdf1dd601cc03a844709b20822042c085010e00140ab410f82ba01a471a822f0a6e0884176410d8b1e17ea085c20503950416772880e81f705b424440f582522072076c3171d66265a074c4af101d02be1f2858d0936153c199855680170b7461c800b009202ba03ac81300ea205c2ad813700720374248800d0029037640b88150166204a06cc4ff05a1030e1628014816f1b4c16840b3869e14a41438ea8815f07dc1d84015802a20ca051c175061500ae262802a805314940a1830b0aca07fc0b885fd19ae077a00ac039002a1f2405780a30fea02cc40c8029106d02ce059847f002a03643e440b381461fd40578039002a1f241b086bd1c6e3d2c03940a3815e028c0618039002a1f2423f8be9103201cc0d88806814700e400a87c9040a030c0c480a3106212542dc8819042230f424940a3802a1f2401c83610d7a1ab40dc8806802b12f406180150b1e09bc03980a304a62fa42dc847f100e20dc418852f063202ca051c0a3015f134c41b40a3815e028c41b40af8fea01cc01c80c30de61bd471b861708ea20c405780b681471fd40518806802b005423f80391032082c25e80c30312125441884d109d61af47868072802b00e440c820b097a0374418848509a213ac35e8e3700e6132c1338015015f05c42578806802b02bc0f5801481bb206441b8073018602dc0b88039041608c440340d9898200e4061818917d201cc01587f4818720d40c480c3106d031e0058002818712f417a40a384f23dfa04ccfa30ae212aa01cc0390146051406180990f81030e01c81d505a61f0c1e980c10f6a1bc40a280670f66290c001848d08b2115c31a81e30dae037c2d5853b01ba1ef2051c0a30f820a1c063857c81471edc29180c70072400424a87bd08fe036201cc0c30072028c24a847f0f6e148c06387bd01b305ac3e140a38f86028c063c4bd0f7d028e2ad878b01460f1c01c87b70a461eec0638c130f61031e01c87b701862fa43d682bb00e5028e3e187bb018600343d980390f6e0f2429b85230ab6028c24a854f0b1e1ec43c5813b1826190c0a584e71add028e3d987bd0d32104420a87b907162d5c1ff840904921ed201cc0c3012e1ecc06c87c30a6e0f5c1c180390f6a0dbc2618c6f0146031a06cc7c30186025c3d980390f6a0f1c26183830a6e01cc0518525018f07a43de40c38f82030c06383c70182000c14381710f861f040398fc90f5d031e3e080c300e6034c0b880c70f6a130c36140c78f82030c03980d90da238dc06340d9850e1522069c003051617fc00583d50939031e39f82dd18460f5463340c38f820b3c06187b5000605c426187c10d8601ca061c7c30f820b3c06387b31d821ef414380c2818f123402287be818714a409a87be817f02fc5e840298a6200a205ec15f03b902ee16c823a8173131c1a440b7889a0c42059c4bd054102c616c821c815312141ad40a5898e418a050c4c50e81027626280f481373e8c2b8906c812314841a54089850e18d203cc38314860f4c3788e0b0789007e25e8bc8803b007c0448a1f012227cc03c897f0fd6203c2dc89cf02320074510401f80f225fc49487eb1436121440781b90d5a007a048c97f12521fac04d8a1b090a0244407409b9252022450f809b092200344ff409b8fd625fc03c89290112287c24a8285042208142ae8c3d044d01e603c87ea811325fc3f584c1038a288203cc4d3144101de19284bf01e63e6483d8ee5023e189c31086290bae1a0c75f85d91bbe0fd437481170a0a0dfc1c081ab00f201dc258836b1d05003e1028175001e3d4203fcd1f0a9a34a203ac52500e7027402587ed00e6022403f407380961fbc3f6809d067e103c16e84c900e62f1c03a809b01421f9434e81d50fcd02861c2840102a63ca476e409b80961fb43f785290f562f0c3678dd908223d8c3f5404b80961f9c04d809c809714dc04e83d707061fbc05087e10986025c3ef80a30fd2))) (q (q (ReplayFast.packedGroup 6 0xb92038c06d00a101be794826880db387c36980d9044901ae04884f90a063ada00cc0190d01019663c8dc2808f130c292804680bf057c139405d82ea042a02dc205206501565a288ef1e162cb2029c5450da238dc02a822b0946014a02ac5450da238dc25788b700922aaa029c2870a8a1b4471b84af15720cbc550404f890a0d82024c0cf045603fc5cc4043898a04ec7cf40138092210443484bf0aba01cc29285990b2a1af42e885d710da10fc7c184ed08fe004c1918bf710de12d425882c1037611146e587d4802721a42ae800710be012442080730a4a010c0278385080e1dfc201841100be0f1c009404f800e217c024884110d2215c7b0886c809321a425e8043081e157403985251872002c2cc8565018a0f5435e85f7002a08ac04781710bfe2192023c30b06322ed435e819d09d9010e43484bd00e6061476580dc800f001c021808b00861f54003804900ba1e9442088690aba01cc29280ad03a9010e003804900ba011c0218827009e102c26580bb00fa3fb428983131cca0192027c0190092215c00388410f4a21a40398715030a01dc06e4049880a158c02188270b2201241378b068093170c003804f0faa21043d280730a4a21a425f855d0aca17bc57585d116aa045c42680c5070a424c16080a4800f037402d80070faa21a42608ecb00e5001e02d840d0086209c13784cd000e035c26d8043104e1e9442b80f300fa39ec5d64007899a010c413826f00b61e942c881390282411c73d885701e62eb4101800700c9011e0238e1f0091011e0b8804700e501260398869097a1494072886c808f12bc03a404390da03743e0827500e6010c42087a505c23094773817110ca192c71b85ff1ffe2132021c4c300e6149404f40198032010c16880190a521c5a021c6d10086011c36880430fd5011e36885f50c261d82021c5f500861d44309876480870064038806f0dca022200cc0430e12011c00c8700808f1bfc024804700e501260ba8072808f1494103806b00de025428180788033014c036807100d601ec3c0873300321de4366868d0bde023200cc04900aa01ec3c2858d008e006203dc0550e1e014c04086b50bfa010c036806f010601ec3b3408380a601242c6871301021acc2f680830b9201b403883f709ea12f4370408180921634029807100de020425a808380da01c43bd86cd07ea1dd4208800101b5020634685fd008601b40378081010a1daa040c07100de12d200cc40b0031015604087330e5e014c02a87288103020c38b405580e22fe2029c0530eca014c399805300920204043878507c2031402a408780a601b40358779010e18f42ec808d8e5a1d42043c053010d020602980810dbe179475f80868103010c3b6405380e201bc04080830e5e014c046408380da01c403780830dbe17ac2f285d71d7e12d4042c9f70ec1020e021806d00de1d5c3b584bd010502060428080811b010c036806f0e3e27dc391408580e201bc25a86b50bfa02340218084811b01c403784b50d6a17f403689f700e90206021804901021e0a02ac0550ea1021e3098750810b1d5c309874881071bb43a4407b93ee1d7203cc06b00de02842628de4808f39ec3b740438086011c033c3db001d011e3988787008e1ddc3a784bd0aba01b40358b54808f1cc403387450f0e12f40e3806d00e201ac037874f0ec63e5431d81610ba2175c02381c907d612da033c1c700861644036807104de136c3be80670bda01ec1fa87770822102c0ad807880cf1e1c038806f0d66019a03dc73100da01ac2ec872d0e9d019e25a87888087010c033878900861c3c033877d00da01c448684150f0e01c427d4067801e1c3403383d70e15019e0e3800f078e01b4038806f0d9a389434482c10bae019c3f5875109721714388406780e201b4366868d0bfa184c3824055928e184a021c049001e010c3b2855b00aa019c1eb875a80cf1d1c036806b16aa1c7a02ac4c509861d0c0cb875880870154039806d00d601bc309863b0c7a17442ec872d0dce1bb4262804280ab003c038806f00aa184c31d85d707ae1dd425a877880ab003c1eb874a80a72d7431d40498e9e14943c4855b00e201bc3908786808f0b0403880b905ba1dc2021c725032e1c62013c0731dca01d200dc10500e500660028b0680130b6412c8009095205c40628001070607541ea8b5900321a7c07e80430036003c12d832108fe115428f85271696383c1ba81d1108214842a286d11c6e00840488046804308ac49e401b87aa2d640eb85710002075434f8be11c1e09740a5835f00ba10bc6af400983ae15c4000801b17c2075c2ba869f04b2010c11c81f103aa006c1ea8b591c1e010c747800880371a7c0c1401987aa393a003c40f0035000600083830a7e220416c83d5047a112c003824f1f25001e440869f0996001408940018002001c34a8c08800f00841e9856b20ca144c7328019000e00d403380270086024a003c0070ad6419401a85630996006419a849d1d89001e01083d30ad641942898e65006a158c00c846500ce383c008822d000e090c120823304fe009c5f8820303e613540aa8280804f0044003831308d60a44121823300e2158c116822f014e097c149827b1d72187c1b38427064d00862b58513006a158c000838304ae0ea47a1800700f6010c743401987ae006416982d90042) (ReplayFast.packedGroup 6 0x6c14380390a82035c12d8d23056a3bac839839d20a9006e008801d0da238dc1438027006a00b404383cb002a01ec407801b05d2088c7ff839511ea3b3447b4035803a1b440138e370a420d0c5588eeb1dc900b600e86d1004e0a1c29080cb005a401451f8598805b007436880271d6a02cc7754027a00a1484041401f800605c40404011803e08dc01680111e8e007c01c8521004e1b4471b85990a0615744e08f51144d009e143801d041e15142a48ec109f20122008c01f006a0d7c00e86d1050e004400f803506be00743688e37007a00b42908a3f127a00ec067802680770d0c59f401f852a000c0b8802d00722d2c01d801f098601345e489d6809b130c026401f94be007c593404d850e024201dc01d0da200b4290803b06862c9a01dc4c300d900c67af806c805b00b414386350da238dc01c8eab010a24f47f3803b1d8e12f41f1402d805a00d40018171050e18d43688e3701023aaa016c2870a52156c21182870c6a1b6c30086d10bea38dc49e84bd006200b4026803b07e22072026c131046e2ac2016c2870c6a1b6c30084bd006224f426586d11c6e14a40678fff0042318c547817104260014139854106be0134016403d8d3e00f2025c54101a500f6000800a807712bc0b8803d0005008e0118078806321fc48188bb05662332008c5210b323aac6c2400b808a06b402280110d96002c0ea82e30afd002e008800b006200ea008c54104b600441af800b008a024c0258459093a014419e851d075a0f1c01d405182ee12a40d2847280970dbc1438dc8801701142a0840f02da30e400584a90742096c0088ef505d900ee022817100e60a1c2a486d11c6e30bc01d82c3019a108a024c015079a10d40a74045800601142ff83910515011600184c9050e150400a8bc705820114024855d079a152418086d0809300541438541000613245e382c1008a15742908049026e29aa024c015050e150400184c9178e0b041ae804586be000c14387eb1e7e15143688e37008a299c4b28f4b135e00d404382f8808b0a1c79f85450d9e18b436b85cf0da219d41e680cb115621fc10a8399073e0cec1be837b01a20bec0b981910031010e2048006807713fc294852d044a275a018c521002a0f3c22f87d11076156c29480b700a100a613a8028800f012c0188073103e00ec0218007015e0054292803909222d2c7174043808a0074368852100860d0c47740438086007402486d10a420d0c5964049850e027c01d8f0900920f340b8801500063834328404580620d7a021c07300aa014c82c81a5050e324c1e385490dae16ac42c885509a60b5201ec287018e38e4634403b8062207c03988510f3a216409d85250ab6010c01e803b008a022a01dc5250ab6010c55d899300763c2c51980011555011626184bd04ea2ff40228235136e025458c4045850e2d2201ec13b007a12ec25e8ab9042e09d404485a902e22894429403d8a4a156c09d808b0b32192c07c8940807709dc2ad813b00763c12018c045007a004c018801d0da21a2c1a140458142011401e801310b2156c018801d0da23d6403e808e808b011401e801310b2156c018801d0da61a2c01a809d13ca280a04ec03d0026011401a8053800605c442c8529050e014a022c045007a1a2c0188013003a1b441a18b4480fb00f4009805590b214a4143805302e201f40014045814210a401e801310b2156c14380a3002a0f3c022809d00aa00c400087ce814700f40098031003a1b44345806d068613142618031014600044d240a3807a015400940a1807a004c04fc8590a52156c143893d084500f601e807300ea21143ce8b4b042e40d4025c4bd10a900f62388031807a00c450b8a710d16012c4db84c512da3d2c70f80e510b1012e42c803d0062012c58c84c30996285c53882150d16156c07285951c3e185c2d5896d044a05c45a4847510ca311c23f821a809700f401888f1142e02540258858812b031406780ab165d012e2ad803d006229c450b81c1169100c603988590a52156c01e868b006202542478959016e2792018c0310096216401a82870a52156c21184bd00a900c602588590a52156c1438095081e02ac16e9059034a03141d483c70dd612f4039803114dd025600181710846130c501905114ad024e265841b01760ada025c28710b2156c3e784c5007a1a2c725403d90b2003c1eb8bed002a0f1c025879d108a1fec01e8039042a156c80782bd0ab2189c31482c1097617542f185c50736214c282848b09ae14ca047d039165900de2248036811b211c7248072811709d4331403f82fe00fc2a68d0681133f1c19c86f8804b0a1c1e58f0b00490136138804c810f0f347ed4085898a12f44ca4083927a1662040c93d095e04c202ccc3900b201f2011c0230796327203ec4c90bfe103c07082dd01f501ee074807280f324f461784ce80ef131405140719c2a141c2344035881a00d403e406d803a1b4414385210b323aac6be401d80ee00741438549078e08dc063817100ee0004143863500da260c099806a80db0b441fc82d109f2148403685ca803b01dc00082870a920f1c31a80711376031c262817100d60072038c2870a920f3c03c807700020a1c2a483c705a213e431a85210182031c1748b0102e226840388a0080f30a1c107407785a214ac143863510ce0a1c2a4863505d2)) (q (ReplayFast.packedGroup 6 0xad2001c015000201cc006802b019e003c00c8003000e119406b80050022135c00e40058002002401580cf002600140108069045e0a3c01284c30186018a00ac023001b00e400687a7003e3092006c07300721494007847f04160034435808900e9003625e80168007000c3eb8073000600e40ba84c5001a01cc31382250a062baa006c5ab001a21aa001c03909ae00540018057003f09d403a4015801e11fc26b855b00e6149411380148013002400740178aba1344360401189be34aa007c00f0022005c25e886a802f000400b8011207600e41058d8500623d22008c0010ab6005c81d8039000e00447178477002e007c00080731096217401480d7004e3bac0198cf90452001c0094029800a132c2ad802900e9007e000855b2076134c25e8039000e00447e0401780e601d400080171d9612f400f4009805e002200cc01900110036268804e8013002401683770019000e00182c8802f000c4bb4009802e0022019c0030c8900c60019022805f152c004402b80062072013c00302950096001881a8047000c3ca40218006208200fc0031049007600188288037000c41140198a9a002200ac0030f8d003e8008008801b00240068003002a35840078dc700e600b400080d701ea347c0098e48802b000c004874d0295003e0018001001e347c0398c49189625dc00a847f0072007c71740159b92004401c400f8012003c626815d0a6a15442b783b30b8a04f405a8ef4801f0574005c4950011001e00680088007002400180010016094c039852500721fe400388390986006c2c085590c2e00944258475099600544244007801213240058253000600043fc803900e6149400380430abe00ac3e6802102e23c442fb8565097a212a003c009001e002c2a680070031000e802800280370cfc00d80390aba01cc0008eeb0fa600743d1401b8012002c01c800101ae1574007854d099600547758863090a2eea001c0090016094c007854d00e6000400d8003019e00e4011802704de132c00a805f20aa1e6414e87a1090a36bc1b7830f08b63bac22284d10151009e011803900e6009c03b8074804f1f2c03a803900e6011c7dd87d28047006c01c8023004b0024000800b04a601cc82a802b1fbd008e00d802300e600840b8830b00e9008e0008073003f12f4774401b8012002c129801b098a12f400f898b001212ec007800b0a9a001c03983c7017e26a4021801996ce010400c401f8012002c000800f0a9a001c25d8edf078e01cc25e84c3003e02fc06b804304a63fd400a818d1646008c4ae401f801201cc00783c7003e010c5e0867d0bee08ac0b880218012002c007854d0596018200fc0090016094c52d401b8012003c1e3807100e50056004800100660024017800e801700242c785370aa22fb40138009002a0004005802500e6149400783c70b1e000c6c7808d056a41cc5f680110496089c34c87cd003605ac20a826f160e130c0218838802b00245f68039006201cc067802100120004839800f07b6023401282b50b1e14dc2a8847f001601cc29283c70036007c34c878d082a132c76f8043061a1e6400a806480430024000803120e6003c1ed808d004a0ad403980cf0b1e14dc2a8847f00160f1c06187990992006c00f86990f1a105401040318012163c29b8551004f003c00080d7078e009c03f402d8e9a0022013c0090e9a0dda012c4170011005626185990cba1af400a819b0301008e242803e80370ddc62640198012001c5f480010b1e09b414c8b670536009c01c801b20aa004400c9072803701d400480070532000406b8edf0072008c1368027004a0024000800f078e0a140398011040a322469687cd041a138c00d402797da0022012cc1d03e234546428d111a12067c1318cfb19ce1b2c080402383f23072003c00917da144c2b4845b0012001c0078ef1076a0fbc19383ed205900860218ede803f149402d401d82ea185402e40018012007404b815d07ae003c00082550131007629b83d70bf6125422682eb0ade159c04d845b01be1172000c009012e0f5c00e8495000203ac176400180120f5c00e809701da12540738001001e084417182d308b22d5c13e8268803b00241eb853f00020e0c2a7856f0ace15c40b18f37176202c200dc0710a0238a2001cca300050066151826f1fbe08146dd827900e9000e0338002802b0bec00a401387920052008c4910029001e2b180068017035c196400380060612004c0130007000c00880010022002402580110ac6000c3658e5900dd00260058009000600c400480590021002e5a58003003a1b4471b8011050e012c0b880f1003e128c01040098006000400840038022002c004801914fa0044005869f000605c44d4802c80330044174800a802301cc00d801900220094265802302e20a1c25e806a804b132c0118171050e3cfc3f585450da238dc828822b14ce033c455402381ee0112008c01b0032004401282e9008a1fac0b88287004601aa012c55d0032004414384bd01660ba42a08b031b99006600c8011050e1484013820f0da20d0c47e8025169d0066802801b00220a1c01c8027041e1b441c987eb0032203c53b8b6516a10066143820f0d9e18b453e83cb1e063c2c06880c9115623f40ca8c2f02fe08540b98037003100b6143842300d6289a013c287041e1b5c2ea84df087a) (ReplayFast.packedGroup 0 0xf001601cc01c80030036219c10580750002073c76940018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26861 : (runProg 6 (evenMask 217) (s26861,get4 s26861 0) p26861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h40 h46 h56 h64 h76 h78 h84 h87 h90 h93 h99 h107 h114 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s26861 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1193,(R (R Z5362 u90 90) u127 127),Z1193,Z1193⟩,⟨Z2344,Z6348,Z2344,Z2344⟩,Z3505⟩,⟨⟨Z270,(R (R (R Z4920 u78 78) u84 84) u127 127),Z270,Z270⟩,⟨(R Z1579 u23 23),(R Z5508 u127 127),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u56 Z2671 56),Z6733,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3729⟩,⟨⟨(R (R (R (R Z646 u69 69) u78 78) u79 79) u93 93),(R (R Z5052 u78 78) u117 117),(R (R (R (R Z646 u69 69) u78 78) u79 79) u93 93),(R (R (R (R Z646 u69 69) u78 78) u79 79) u93 93)⟩,⟨(R u99 Z1847 99),(R Z5662 u127 127),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u57 Z2943 57),Z7096,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z3983 u12 12) u76 76)⟩,⟨⟨Z932,(R (R Z5204 u90 90) u117 117),Z932,Z932⟩,⟨(R u57 Z2102 57),Z6000,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3230,Z7514,Z3230,Z3230⟩,(R Z4647 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4831 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5402 u90 90) u127 127),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2426 u43 43),Z6452,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3563⟩,⟨⟨(R u7 Z340 7),(R Z4955 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1654,(R Z5534 u93 93),Z1654,Z1654⟩,⟨Z2722,(R Z6829 u28 28),Z2722,Z2722⟩,Z3763⟩,⟨⟨(R u7 Z714 7),(R (R Z5075 u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1870,(R Z5737 u127 127),Z1870,Z1870⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7134 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4069 u78 78)⟩,⟨⟨Z989,(R Z5257 u127 127),Z989,Z989⟩,⟨Z2166,Z6060,Z2166,Z2166⟩,⟨Z3323,(R (R Z7592 u28 28) u40 40),Z3323,Z3323⟩,(R (R (R Z4746 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4857 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1372,Z5433,Z1372,Z1372⟩,⟨Z2505,Z6532,Z2505,Z2505⟩,Z3608⟩,⟨⟨(R u65 Z431 65),(R Z4979 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1712,(R (R Z5568 u93 93) u117 117),Z1712,Z1712⟩,⟨(R u62 Z2781 62),(R Z6896 u40 40),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3829⟩,⟨⟨(R Z780 u12 12),(R (R Z5107 u84 84) u93 93),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1931,(R Z5788 u127 127),Z1931,Z1931⟩,⟨Z3071,(R Z7322 u28 28),Z3071,Z3071⟩,(R Z4197 u93 93)⟩,⟨⟨Z1088,(R (R Z5309 u117 117) u127 127),Z1088,Z1088⟩,⟨(R u107 (R u99 Z2232 99) 107),Z6176,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3382,(R Z7740 u28 28),Z3382,Z3382⟩,(R (R (R Z4766 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R Z4888 u12 12) u76 76) u127 127),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1459,Z5465,Z1459,Z1459⟩,⟨(R (R u114 Z2611 114) u122 122),Z6608,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3658⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5010 u78 78),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u114 Z1757 114),Z5612,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u56 Z2879 56),(R (R Z6996 u28 28) u40 40),(R u56 Z2879 56),(R u56 Z2879 56)⟩,Z3873⟩,⟨⟨(R u65 Z843 65),(R Z5149 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1974,Z5910,Z1974,Z1974⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7448 u28 28) u40 40),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z1125,(R (R Z5332 u90 90) u93 93),Z1125,Z1125⟩,⟨Z2280,(R Z6256 u28 28),Z2280,Z2280⟩,Z3445,(R (R (R Z4788 u12 12) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4815 u12 12) u76 76) u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1199,(R Z5371 u90 90),Z1199,Z1199⟩,⟨(R u126 Z2382 126),(R Z6364 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3519⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4933 u78 78) u117 117),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5513 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2675,Z6746,Z2675,Z2675⟩,Z3738⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R Z5058 u84 84),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R u99 Z1851 99),(R Z5686 u127 127),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u57 Z2948 57),Z7107,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z3999 u12 12) u76 76)⟩,⟨⟨(R Z943 u23 23),Z5215,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u121 Z2119 121),Z6020,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3234 u64 64),Z7521,(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4731 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4837 u12 12) u76 76) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1312 u28 28),(R (R Z5417 u90 90) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2454,Z6484,Z2454,Z2454⟩,Z3569⟩,⟨⟨(R u1 Z392 1),(R Z4961 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1666 1),(R (R Z5541 u93 93) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2731,Z6883,Z2731,Z2731⟩,Z3789⟩,⟨⟨(R u7 Z722 7),(R (R Z5081 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1888,(R Z5752 u127 127),Z1888,Z1888⟩,⟨(R u57 Z3019 57),(R Z7163 u40 40),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4091 u78 78)⟩,⟨⟨Z1032,(R Z5264 u117 117),Z1032,Z1032⟩,⟨(R Z2183 u122 122),Z6092,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3333,(R Z7596 u28 28),Z3333,Z3333⟩,(R (R (R Z4751 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4863 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1389,Z5441,Z1389,Z1389⟩,⟨(R u57 Z2521 57),(R (R Z6549 u28 28) u40 40),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3614⟩,⟨⟨Z450,(R Z4984 u78 78),Z450,Z450⟩,⟨(R Z1735 u50 50),(R (R Z5580 u93 93) u127 127),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6900,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,Z3837⟩,⟨⟨(R (R (R (R Z806 u72 72) u76 76) u78 78) u79 79),(R (R (R Z5114 u84 84) u93 93) u127 127),(R (R (R (R Z806 u72 72) u76 76) u78 78) u79 79),(R (R (R (R Z806 u72 72) u76 76) u78 78) u79 79)⟩,⟨(R Z1949 u46 46),(R Z5833 u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7366,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R Z4263 u90 90)⟩,⟨⟨(R Z1101 u30 30),(R Z5315 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2253,Z6192,Z2253,Z2253⟩,⟨Z3388,(R (R Z7761 u28 28) u40 40),Z3388,Z3388⟩,(R (R Z4772 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R Z4899 u12 12) u76 76) u117 117),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R Z1470 u30 30),Z5471,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2626,Z6664,Z2626,Z2626⟩,Z3668⟩,⟨⟨(R u107 Z535 107),(R Z5019 u78 78),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u107 (R u99 Z1799 99) 107),Z5625,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z7058 u28 28),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,Z3877⟩,⟨⟨(R u65 Z853 65),(R Z5165 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1993 7),Z5950,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3197 126),Z7460,(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4441⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2295,(R Z6276 u40 40),Z2295,Z2295⟩,Z3454,(R (R (R Z4794 u12 12) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4821 u12 12) u76 76) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5380 u90 90),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2401,Z6404,Z2401,Z2401⟩,Z3525⟩,⟨⟨(R u7 Z306 7),(R (R Z4941 u78 78) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1637,(R Z5519 u93 93),Z1637,Z1637⟩,⟨(R u56 Z2685 56),(R Z6796 u28 28),(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3752⟩,⟨⟨Z663,(R Z5062 u84 84),Z663,Z663⟩,⟨Z1856,(R Z5713 u117 117),Z1856,Z1856⟩,⟨(R u121 Z2957 121),Z7119,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨Z973,(R Z5224 u93 93),Z973,Z973⟩,⟨(R u121 Z2128 121),Z6031,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3306 126),Z7566,(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R (R (R Z4736 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4844 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1358,(R Z5421 u93 93),Z1358,Z1358⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6504,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3575⟩,⟨⟨(R u65 Z415 65),(R (R Z4966 u78 78) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5547 u93 93) u117 117),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2740,Z6887,Z2740,Z2740⟩,Z3806⟩,⟨⟨Z761,(R Z5090 u84 84),Z761,Z761⟩,⟨Z1897,(R Z5767 u127 127),Z1897,Z1897⟩,⟨(R u57 Z3031 57),Z7198,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4115 u78 78)⟩,⟨⟨(R Z1047 u23 23),(R Z5276 u127 127),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R Z2188 u122 122),Z6116,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3351,Z7632,Z3351,Z3351⟩,(R (R (R Z4755 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4876 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1393,Z5447,Z1393,Z1393⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z6568 u28 28),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3619⟩,⟨⟨Z460,(R (R Z4990 u78 78) u127 127),Z460,Z460⟩,⟨(R u114 Z1744 114),Z5591,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u56 Z2826 56),(R Z6941 u40 40),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3859⟩,⟨⟨(R u1 Z817 1),(R (R Z5123 u84 84) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1954,(R (R Z5849 u117 117) u127 127),Z1954,Z1954⟩,⟨(R Z3119 u122 122),Z7407,(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R (R Z4311 u90 90) u127 127)⟩,⟨⟨Z1113,(R Z5322 u90 90),Z1113,Z1113⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z6216 u40 40),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,Z3422,(R (R Z4777 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4905 u78 78) u84 84) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1553,Z5486,Z1553,Z1553⟩,⟨(R u99 Z2645 99),(R Z6675 u40 40),(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3677⟩,⟨⟨Z606,(R Z5034 u78 78),Z606,Z606⟩,⟨Z1832,Z5636,Z1832,Z1832⟩,⟨(R u57 Z2933 57),(R Z7072 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z3881⟩,⟨⟨Z864,(R Z5173 u84 84),Z864,Z864⟩,⟨(R (R Z2078 u72 72) u103 103),Z5968,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u126 Z3202 126),Z7485,(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4547⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R Z5344 u90 90),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R Z2316 u46 46),Z6296,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3469,(R (R (R Z4799 u12 12) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4826 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1248 57),(R (R Z5396 u90 90) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2409,Z6428,Z2409,Z2409⟩,Z3545⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4951 u78 78) u90 90) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1643,(R Z5525 u93 93),Z1643,Z1643⟩,⟨Z2700,(R Z6808 u28 28),Z2700,Z2700⟩,Z3758⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5071 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1861,Z5730,Z1861,Z1861⟩,⟨(R u121 Z2961 121),(R Z7128 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4055 u78 78)⟩,⟨⟨Z980,Z5239,Z980,Z980⟩,⟨(R Z2157 u46 46),Z6044,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3319,Z7586,Z3319,Z3319⟩,(R (R (R Z4740 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4849 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1364 u28 28),(R (R Z5427 u93 93) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2501,Z6520,Z2501,Z2501⟩,Z3593⟩,⟨⟨(R u65 Z424 65),(R (R Z4972 u78 78) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5562 u93 93) u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2745,(R Z6891 u28 28),Z2745,Z2745⟩,Z3824⟩,⟨⟨Z773,(R Z5097 u84 84),Z773,Z773⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z5773 u127 127),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z3048 121),(R Z7302 u40 40),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4129 u84 84)⟩,⟨⟨Z1077,(R Z5294 u117 117),Z1077,Z1077⟩,⟨(R u107 Z2222 107),Z6136,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3357,(R Z7695 u28 28),Z3357,Z3357⟩,(R (R (R Z4760 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4882 u12 12) u76 76) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5457,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u114 Z2602 114),Z6588,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3635⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5001 u78 78) u127 127),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u114 Z1752 114),(R Z5604 u117 117),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2836,(R Z6961 u28 28),Z2836,Z2836⟩,Z3863⟩,⟨⟨(R u1 Z827 1),(R Z5140 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1963,Z5886,Z1963,Z1963⟩,⟨Z3124,Z7440,Z3124,Z3124⟩,(R Z4379 u93 93)⟩,⟨⟨Z1119,(R (R Z5327 u90 90) u93 93),Z1119,Z1119⟩,⟨(R u107 Z2273 107),Z6240,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3428,(R (R (R Z4784 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨Z265,(R (R Z4910 u78 78) u84 84),Z265,Z265⟩,⟨Z1566,Z5492,Z1566,Z1566⟩,⟨(R u99 Z2658 99),Z6704,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3712⟩,⟨⟨Z620,(R Z5040 u78 78),Z620,Z620⟩,⟨(R (R Z1839 u35 35) u40 40),(R Z5648 u117 117),(R (R Z1839 u35 35) u40 40),(R (R Z1839 u35 35) u40 40)⟩,⟨(R u57 Z2938 57),Z7080,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3886⟩,⟨⟨(R u114 Z909 114),(R Z5193 u90 90),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u57 Z2089 57),Z5984,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3209 126),Z7499,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4587 u127 127)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),(R Z5350 u90 90),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2321,Z6316,Z2321,Z2321⟩,Z3498,(R (R Z4803 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4812 u12 12) u76 76) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1194,(R Z5365 u90 90),Z1194,Z1194⟩,⟨Z2346,Z6352,Z2346,Z2346⟩,Z3510⟩,⟨⟨Z292,(R Z4922 u78 78),Z292,Z292⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5509 u93 93),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u56 Z2672 56),Z6735,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3733⟩,⟨⟨(R (R (R Z647 u69 69) u78 78) u79 79),(R (R (R Z5053 u78 78) u117 117) u127 127),(R (R (R Z647 u69 69) u78 78) u79 79),(R (R (R Z647 u69 69) u78 78) u79 79)⟩,⟨(R u99 Z1848 99),(R Z5671 u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u57 Z2944 57),(R Z7097 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R (R Z3985 u12 12) u76 76) u90 90)⟩,⟨⟨(R Z938 u23 23),(R (R Z5207 u90 90) u127 127),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6008,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3231,(R Z7517 u40 40),Z3231,Z3231⟩,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4833 u12 12) u76 76),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1296,(R (R Z5411 u90 90) u127 127),Z1296,Z1296⟩,⟨(R Z2427 u43 43),Z6460,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3564⟩,⟨⟨(R u7 Z342 7),(R Z4956 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1656,(R Z5535 u93 93),Z1656,Z1656⟩,⟨Z2723,Z6837,Z2723,Z2723⟩,Z3764⟩,⟨⟨(R u7 Z716 7),(R (R Z5076 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1871,(R Z5743 u117 117),Z1871,Z1871⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7136 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4071 u78 78)⟩,⟨⟨(R Z992 u28 28),Z5258,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2171,Z6068,Z2171,Z2171⟩,⟨Z3325,(R Z7593 u28 28),Z3325,Z3325⟩,(R (R (R (R Z4747 u12 12) u76 76) u78 78) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1373,Z5435,Z1373,Z1373⟩,⟨Z2506,(R Z6533 u28 28),Z2506,Z2506⟩,Z3609⟩,⟨⟨Z436,(R Z4980 u78 78),Z436,Z436⟩,⟨Z1714,(R Z5570 u93 93),Z1714,Z1714⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6897,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3830⟩,⟨⟨Z782,(R (R Z5108 u84 84) u93 93),Z782,Z782⟩,⟨Z1934,Z5818,Z1934,Z1934⟩,⟨(R Z3092 u64 64),Z7328,(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4199 u93 93)⟩,⟨⟨(R Z1097 u30 30),(R Z5312 u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u107 (R u99 Z2233 99) 107),Z6180,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3384,(R (R Z7743 u28 28) u40 40),Z3384,Z3384⟩,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z4894 u12 12) u76 76) u117 117),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1461,Z5466,Z1461,Z1461⟩,⟨(R (R u114 Z2612 114) u122 122),Z6628,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3661⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R (R Z5011 u78 78) u127 127),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u114 Z1758 114),(R Z5613 u117 117),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u56 Z2882 56),(R Z7043 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩,Z3874⟩,⟨⟨(R u65 Z845 65),(R Z5150 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1975,Z5918,Z1975,Z1975⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7449 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4415 u93 93)⟩,⟨⟨Z1126,(R (R Z5333 u90 90) u93 93),Z1126,Z1126⟩,⟨Z2282,Z6260,Z2282,Z2282⟩,Z3446,(R (R (R Z4789 u12 12) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4816 u12 12) u76 76) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u56 Z1200 56),(R (R Z5372 u90 90) u127 127),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u126 Z2386 126),Z6368,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3521⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R (R Z4937 u78 78) u90 90),(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5514 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2676,(R Z6783 u28 28),Z2676,Z2676⟩,Z3739⟩,⟨⟨Z653,(R (R Z5059 u84 84) u93 93),Z653,Z653⟩,⟨(R u99 Z1852 99),(R Z5692 u127 127),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u121 Z2954 121),(R Z7108 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4011 u12 12) u76 76)⟩,⟨⟨Z958,(R Z5218 u117 117),Z958,Z958⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6024,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3235 u64 64),(R (R Z7526 u28 28) u40 40),(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R (R (R (R Z4733 u12 12) u76 76) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4838 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5418 u93 93),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2461,Z6488,Z2461,Z2461⟩,Z3570⟩,⟨⟨(R u1 Z398 1),(R (R Z4962 u78 78) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1669 1),(R Z5543 u93 93),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2732,Z6884,Z2732,Z2732⟩,Z3801⟩,⟨⟨(R u7 Z723 7),(R (R Z5083 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1893,Z5763,Z1893,Z1893⟩,⟨(R u57 Z3020 57),Z7169,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4093 u78 78)⟩,⟨⟨Z1041,Z5266,Z1041,Z1041⟩,⟨(R Z2185 u122 122),Z6100,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3335,(R Z7607 u40 40),Z3335,Z3335⟩,(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1390,(R Z5442 u127 127),Z1390,Z1390⟩,⟨(R u57 Z2522 57),(R (R Z6551 u28 28) u40 40),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3615⟩,⟨⟨Z457,(R Z4986 u78 78),Z457,Z457⟩,⟨(R Z1736 u50 50),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z6927 u40 40),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,Z3840⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u78 78),(R Z5117 u84 84),(R (R (R Z810 u72 72) u76 76) u78 78),(R (R (R Z810 u72 72) u76 76) u78 78)⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R Z5834 u117 117) u127 127),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨Z3115,Z7384,Z3115,Z3115⟩,(R Z4275 u90 90)⟩,⟨⟨(R Z1102 u30 30),(R Z5316 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2254,(R Z6196 u28 28),Z2254,Z2254⟩,⟨Z3413,(R Z7787 u40 40),Z3413,Z3413⟩,(R (R Z4773 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1471 u30 30),(R Z5472 u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2631,Z6668,Z2631,Z2631⟩,Z3670⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R Z5020 u78 78) u127 127),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z5628 u117 117),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7063 u40 40),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,Z3878⟩,⟨⟨(R u65 Z854 65),(R (R Z5168 u84 84) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1997 7),Z5956,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3198 126),Z7464,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4455 u117 117)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R Z5340 u90 90),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2308,Z6284,Z2308,Z2308⟩,Z3455,(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1235,(R (R Z5381 u90 90) u127 127),Z1235,Z1235⟩,⟨Z2403,Z6408,Z2403,Z2403⟩,Z3527⟩,⟨⟨(R u7 Z308 7),(R (R Z4942 u78 78) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1638,(R (R Z5520 u93 93) u127 127),Z1638,Z1638⟩,⟨Z2686,Z6804,Z2686,Z2686⟩,Z3754⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5065 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1857,Z5715,Z1857,Z1857⟩,⟨(R u121 Z2958 121),Z7124,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R (R Z4035 u12 12) u76 76) u117 117)⟩,⟨⟨Z974,(R Z5227 u93 93),Z974,Z974⟩,⟨Z2136,Z6032,Z2136,Z2136⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7568 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,(R (R (R (R Z4737 u12 12) u76 76) u78 78) u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4845 u12 12) u76 76) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1359,(R Z5423 u93 93),Z1359,Z1359⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6512,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3579⟩,⟨⟨(R u65 Z418 65),(R (R Z4968 u78 78) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1692 65),(R Z5549 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2741,Z6888,Z2741,Z2741⟩,Z3808⟩,⟨⟨Z762,(R Z5091 u84 84),Z762,Z762⟩,⟨Z1902,Z5769,Z1902,Z1902⟩,⟨(R u57 Z3033 57),(R Z7217 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4119 u78 78) u127 127)⟩,⟨⟨(R Z1049 u23 23),Z5285,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u107 (R u99 Z2217 99) 107),Z6120,(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,⟨Z3352,Z7639,Z3352,Z3352⟩,(R (R (R Z4756 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4878 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1427,Z5452,Z1427,Z1427⟩,⟨(R u121 Z2548 121),Z6572,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3620⟩,⟨⟨(R Z462 u12 12),(R Z4991 u78 78),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u114 Z1746 114),Z5596,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u56 Z2827 56),Z6942,(R u56 Z2827 56),(R u56 Z2827 56)⟩,Z3860⟩,⟨⟨(R u1 Z821 1),(R (R Z5126 u84 84) u127 127),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1957,(R Z5852 u127 127),Z1957,Z1957⟩,⟨(R Z3120 u122 122),(R Z7413 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩,(R Z4313 u93 93)⟩,⟨⟨Z1114,(R (R Z5323 u90 90) u117 117),Z1114,Z1114⟩,⟨(R u107 Z2269 107),Z6224,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3424,(R (R (R Z4780 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨Z247,(R (R Z4906 u78 78) u84 84),Z247,Z247⟩,⟨Z1554,(R Z5487 u127 127),Z1554,Z1554⟩,⟨(R u99 Z2647 99),(R Z6680 u40 40),(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3707⟩,⟨⟨Z609,(R (R Z5035 u78 78) u127 127),Z609,Z609⟩,⟨Z1833,(R Z5637 u127 127),Z1833,Z1833⟩,⟨(R u57 Z2935 57),Z7073,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3882⟩,⟨⟨Z866,(R (R Z5174 u84 84) u117 117),Z866,Z866⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5972,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u126 Z3203 126),Z7490,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4551 u127 127)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R Z5345 u90 90),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R Z2318 u46 46),Z6300,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3470,(R (R Z4800 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4827 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1253 57),(R Z5398 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2415,(R Z6432 u40 40),Z2415,Z2415⟩,Z3546⟩,⟨⟨(R u7 Z336 7),(R (R Z4952 u78 78) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1644,(R (R Z5528 u93 93) u117 117),Z1644,Z1644⟩,⟨(R u114 Z2706 114),(R Z6813 u40 40),(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3759⟩,⟨⟨(R u7 Z707 7),(R (R Z5072 u84 84) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1862,(R Z5731 u127 127),Z1862,Z1862⟩,⟨(R u121 Z2962 121),(R Z7129 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4061 u78 78)⟩,⟨⟨Z982,Z5247,Z982,Z982⟩,⟨(R Z2159 u46 46),Z6048,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3320,(R Z7588 u28 28),Z3320,Z3320⟩,(R (R (R Z4741 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4852 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1365 u28 28),(R Z5429 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2502,Z6524,Z2502,Z2502⟩,Z3594⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4975 u78 78) u93 93) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5564 u93 93),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2772,Z6892,Z2772,Z2772⟩,Z3826⟩,⟨⟨Z774,(R (R Z5098 u84 84) u117 117),Z774,Z774⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5779 u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7303,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4131 u84 84)⟩,⟨⟨Z1079,(R Z5297 u127 127),Z1079,Z1079⟩,⟨(R u107 (R u99 Z2224 99) 107),Z6163,(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,⟨Z3372,Z7703,Z3372,Z3372⟩,(R (R (R Z4761 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z164,(R (R Z4884 u12 12) u76 76),Z164,Z164⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5460 u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R u114 Z2607 114) u122 122),Z6592,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3637⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z5002 u78 78),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R u114 Z1754 114),Z5606,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2839,Z6978,Z2839,Z2839⟩,Z3864⟩,⟨⟨(R u1 Z828 1),(R Z5141 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1966,Z5890,Z1966,Z1966⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7444 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4383 u93 93)⟩,⟨⟨Z1121,(R (R Z5328 u90 90) u93 93),Z1121,Z1121⟩,⟨(R u107 Z2274 107),Z6244,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3430,(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93)⟩⟩,⟨⟨⟨Z267,(R (R Z4911 u78 78) u84 84),Z267,Z267⟩,⟨Z1569,(R Z5493 u127 127),Z1569,Z1569⟩,⟨(R u99 Z2659 99),Z6708,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3713⟩,⟨⟨Z621,(R (R Z5041 u78 78) u127 127),Z621,Z621⟩,⟨(R Z1844 u40 40),(R (R Z5649 u117 117) u127 127),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u57 Z2939 57),Z7084,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z3973 u12 12) u76 76) u78 78)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5196 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2091 57),Z5988,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R Z3210 u122 122) 126),Z7500,(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩,(R Z4635 u117 117)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),(R (R Z5351 u90 90) u127 127),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2334,Z6328,Z2334,Z2334⟩,Z3500,(R (R Z4805 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4813 u12 12) u76 76) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u56 Z1195 56),(R Z5366 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u126 Z2377 126),Z6356,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3512⟩,⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R (R Z4923 u78 78) u93 93),(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨Z1606,(R Z5510 u93 93),Z1606,Z1606⟩,⟨(R u56 Z2673 56),Z6737,(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3735⟩,⟨⟨(R (R (R (R Z649 u69 69) u78 78) u79 79) u93 93),(R (R Z5056 u78 78) u127 127),(R (R (R (R Z649 u69 69) u78 78) u79 79) u93 93),(R (R (R (R Z649 u69 69) u78 78) u79 79) u93 93)⟩,⟨(R u99 Z1849 99),Z5680,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u57 Z2945 57),Z7103,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z3995 u12 12) u76 76) u93 93)⟩,⟨⟨(R Z940 u23 23),Z5210,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u121 Z2115 121),(R Z6011 u40 40),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3232 u64 64),Z7518,(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4671 u127 127)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4834 u12 12) u76 76) u117 117),Z35,Z35⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5413 u90 90) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2428 107),Z6472,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3566⟩,⟨⟨Z387,(R Z4958 u78 78),Z387,Z387⟩,⟨Z1658,(R (R Z5538 u93 93) u117 117),Z1658,Z1658⟩,⟨Z2726,Z6838,Z2726,Z2726⟩,Z3784⟩,⟨⟨(R u7 Z719 7),(R (R Z5077 u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1879,(R Z5746 u127 127),Z1879,Z1879⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7141,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4079 u78 78)⟩,⟨⟨(R Z996 u28 28),Z5260,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2173,Z6080,Z2173,Z2173⟩,⟨Z3326,(R Z7594 u28 28),Z3326,Z3326⟩,(R (R (R Z4749 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4860 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1375,Z5436,Z1375,Z1375⟩,⟨Z2507,(R Z6535 u28 28),Z2507,Z2507⟩,Z3610⟩,⟨⟨Z440,(R Z4981 u78 78),Z440,Z440⟩,⟨Z1723,(R (R Z5571 u93 93) u127 127),Z1723,Z1723⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6898,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3833⟩,⟨⟨(R Z783 u12 12),(R (R Z5110 u84 84) u93 93),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5819 u117 117),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7339,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4247⟩,⟨⟨(R Z1098 u30 30),(R (R Z5313 u90 90) u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u107 Z2238 107),Z6184,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3385,(R (R Z7754 u28 28) u40 40),Z3385,Z3385⟩,(R (R (R Z4768 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z4896 u12 12) u76 76),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1464,Z5468,Z1464,Z1464⟩,⟨Z2613,(R Z6656 u40 40),Z2613,Z2613⟩,Z3663⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z5013 u78 78),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1760,Z5615,Z1760,Z1760⟩,⟨(R u56 Z2885 56),Z7049,(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z3875⟩,⟨⟨(R u65 Z847 65),(R (R Z5153 u84 84) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1976,Z5930,Z1976,Z1976⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7456 u40 40),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,(R (R Z4419 u93 93) u127 127)⟩,⟨⟨Z1127,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1127,Z1127⟩,⟨Z2285,Z6264,Z2285,Z2285⟩,Z3451,(R (R (R Z4791 u12 12) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4818 u12 12) u76 76) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1203 u23 23),(R Z5375 u90 90),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u126 Z2388 126),Z6380,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3522⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R (R Z4938 u78 78) u90 90) u93 93),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5516 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2683 56),Z6793,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3741⟩,⟨⟨Z654,(R Z5060 u84 84),Z654,Z654⟩,⟨(R u99 Z1854 99),(R (R Z5704 u117 117) u127 127),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u121 Z2955 121),Z7114,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4019 u12 12) u76 76)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5221 u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6028,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3302 126),(R Z7527 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R (R Z4734 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4839 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1341,(R Z5419 u93 93),Z1341,Z1341⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6492,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3572⟩,⟨⟨(R u1 Z404 1),(R Z4964 u78 78),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u1 Z1677 1),(R Z5544 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2735,Z6885,Z2735,Z2735⟩,Z3803⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1894,(R Z5764 u117 117),Z1894,Z1894⟩,⟨(R u57 Z3022 57),Z7172,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4105 u78 78) u117 117)⟩,⟨⟨(R Z1044 u23 23),(R Z5267 u127 127),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z2186 u122 122),Z6108,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3339,(R Z7623 u40 40),Z3339,Z3339⟩,(R (R (R Z4753 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4866 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1391,Z5443,Z1391,Z1391⟩,⟨(R u121 (R u114 Z2535 114) 121),(R (R Z6552 u28 28) u40 40),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3616⟩,⟨⟨Z458,(R (R Z4987 u78 78) u117 117),Z458,Z458⟩,⟨(R u114 Z1741 114),(R (R Z5586 u93 93) u127 127),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u126 Z2818 126),Z6928,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3854⟩,⟨⟨Z811,(R Z5119 u84 84),Z811,Z811⟩,⟨Z1951,(R Z5837 u127 127),Z1951,Z1951⟩,⟨Z3117,Z7394,Z3117,Z3117⟩,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨Z1108,(R Z5319 u90 90),Z1108,Z1108⟩,⟨Z2256,Z6200,Z2256,Z2256⟩,⟨Z3415,(R Z7788 u40 40),Z3415,Z3415⟩,(R (R Z4774 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1472 u30 30),Z5481,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2635,Z6672,Z2635,Z2635⟩,Z3672⟩,⟨⟨Z599,(R Z5029 u78 78),Z599,Z599⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u103 103),Z5630,(R (R u99 (R Z1814 u67 67) 99) u103 103),(R (R u99 (R Z1814 u67 67) 99) u103 103)⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),Z7064,(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,Z3879⟩,⟨⟨(R u65 Z856 65),(R Z5170 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2067,Z5960,Z2067,Z2067⟩,⟨(R u126 Z3199 126),Z7475,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4467 u127 127)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R Z5341 u90 90),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2310,Z6288,Z2310,Z2310⟩,Z3456,(R (R (R Z4797 u12 12) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u57 Z1239 57),(R (R Z5393 u90 90) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2404,(R Z6412 u28 28),Z2404,Z2404⟩,Z3530⟩,⟨⟨(R u7 Z315 7),(R (R Z4944 u78 78) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1639,(R Z5522 u93 93),Z1639,Z1639⟩,⟨(R u114 Z2694 114),Z6805,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3756⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5068 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1859,(R Z5716 u127 127),Z1859,Z1859⟩,⟨(R u121 Z2959 121),Z7126,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4041 u12 12) u76 76)⟩,⟨⟨Z976,(R (R Z5231 u93 93) u117 117),Z976,Z976⟩,⟨Z2140,Z6036,Z2140,Z2140⟩,⟨Z3317,(R Z7578 u28 28),Z3317,Z3317⟩,(R (R (R Z4738 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4847 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1360,(R Z5424 u93 93),Z1360,Z1360⟩,⟨Z2489,(R Z6515 u40 40),Z2489,Z2489⟩,Z3589⟩,⟨⟨(R u65 Z421 65),(R (R Z4969 u78 78) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1694 65),(R (R Z5550 u93 93) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2743,Z6889,Z2743,Z2743⟩,Z3809⟩,⟨⟨Z768,(R Z5092 u84 84),Z768,Z768⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5770 u117 117),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z3046 121),(R Z7248 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4125 u84 84) u90 90)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5288 u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u107 (R u99 Z2220 99) 107),Z6128,(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,⟨Z3353,(R (R Z7692 u28 28) u40 40),Z3353,Z3353⟩,(R (R (R Z4757 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z160,(R (R (R Z4879 u12 12) u76 76) u117 117),Z160,Z160⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5454,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u114 Z2590 114),Z6580,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3632⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4992 u78 78),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1749,Z5598,Z1749,Z1749⟩,⟨(R u56 Z2828 56),(R Z6954 u40 40),(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z3861⟩,⟨⟨(R u1 Z823 1),(R Z5127 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1961,Z5874,Z1961,Z1961⟩,⟨(R Z3121 u122 122),Z7419,(R Z3121 u122 122),(R Z3121 u122 122)⟩,(R Z4369 u93 93)⟩,⟨⟨Z1116,(R Z5325 u90 90),Z1116,Z1116⟩,⟨(R u107 Z2270 107),Z6232,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3425,(R (R Z4782 u12 12) u76 76)⟩⟩,⟨⟨⟨Z259,(R (R (R Z4907 u78 78) u84 84) u93 93),Z259,Z259⟩,⟨Z1557,Z5489,Z1557,Z1557⟩,⟨(R u99 Z2649 99),(R Z6688 u40 40),(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3708⟩,⟨⟨Z615,(R Z5037 u78 78),Z615,Z615⟩,⟨Z1834,(R Z5643 u117 117),Z1834,Z1834⟩,⟨(R u57 Z2936 57),(R Z7077 u40 40),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3883⟩,⟨⟨Z875,(R (R Z5177 u84 84) u127 127),Z875,Z875⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5976,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u126 Z3207 126),(R Z7491 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4575 u117 117)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),(R Z5347 u90 90),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R Z2319 u46 46),Z6304,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3471,(R (R Z4801 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4828 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1276 121),(R (R Z5399 u90 90) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2417,Z6440,Z2417,Z2417⟩,Z3547⟩,⟨⟨(R u7 Z337 7),(R Z4953 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1649,(R (R Z5531 u93 93) u127 127),Z1649,Z1649⟩,⟨(R (R Z2717 u84 84) u120 120),Z6816,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3760⟩,⟨⟨(R u7 Z710 7),(R (R Z5073 u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1863,(R Z5734 u117 117),Z1863,Z1863⟩,⟨(R u121 Z2963 121),(R Z7131 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4063 u78 78)⟩,⟨⟨Z983,(R Z5254 u117 117),Z983,Z983⟩,⟨(R Z2161 u46 46),Z6052,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3321,(R Z7589 u28 28),Z3321,Z3321⟩,(R (R (R Z4743 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4854 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1369,(R (R Z5430 u93 93) u127 127),Z1369,Z1369⟩,⟨Z2503,Z6525,Z2503,Z2503⟩,Z3595⟩,⟨⟨(R u65 Z428 65),(R (R Z4977 u78 78) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5565 u93 93) u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6893,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3827⟩,⟨⟨Z778,(R (R Z5101 u84 84) u127 127),Z778,Z778⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5782 u127 127),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z3059 121),Z7305,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4147 u84 84)⟩,⟨⟨Z1080,Z5305,Z1080,Z1080⟩,⟨(R u107 (R u99 Z2226 99) 107),Z6168,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3373,Z7732,Z3373,Z3373⟩,(R (R (R Z4763 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z4885 u12 12) u76 76) u117 117),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5462,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R u114 Z2608 114) u122 122),Z6596,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3653⟩,⟨⟨Z493,(R Z5007 u78 78),Z493,Z493⟩,⟨(R u114 Z1755 114),Z5609,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R Z2851 u23 23),Z6988,(R Z2851 u23 23),(R Z2851 u23 23)⟩,Z3866⟩,⟨⟨(R u1 Z830 1),(R (R Z5144 u84 84) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1968,Z5898,Z1968,Z1968⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7445 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4391 u93 93)⟩,⟨⟨Z1123,(R (R Z5329 u90 90) u93 93),Z1123,Z1123⟩,⟨(R u107 Z2276 107),Z6248,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3441,(R (R (R Z4786 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨Z268,(R (R Z4914 u78 78) u84 84),Z268,Z268⟩,⟨(R Z1574 u23 23),(R Z5502 u127 127),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2661,Z6712,Z2661,Z2661⟩,Z3715⟩,⟨⟨Z623,(R (R Z5047 u78 78) u117 117),Z623,Z623⟩,⟨(R u99 Z1845 99),(R Z5652 u127 127),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u57 Z2940 57),(R Z7085 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z3975 u12 12) u76 76) u78 78)⟩,⟨⟨Z917,(R Z5197 u90 90),Z917,Z917⟩,⟨(R u57 Z2093 57),(R Z5992 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3228,Z7508,Z3228,Z3228⟩,Z4643⟩,⟨⟨(R u87 Z1177 87),(R Z5352 u90 90),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2336,Z6340,Z2336,Z2336⟩,Z3501,(R (R Z4806 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4814 u12 12) u76 76) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u56 Z1197 56),(R (R Z5369 u90 90) u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u126 Z2380 126),Z6360,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3517⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),(R Z4926 u78 78),(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨Z1614,(R Z5511 u93 93),Z1614,Z1614⟩,⟨Z2674,(R Z6738 u28 28),Z2674,Z2674⟩,Z3737⟩,⟨⟨(R (R (R Z650 u69 69) u78 78) u93 93),(R (R Z5057 u84 84) u90 90),(R (R (R Z650 u69 69) u78 78) u93 93),(R (R (R Z650 u69 69) u78 78) u93 93)⟩,⟨(R u99 Z1850 99),(R Z5683 u117 117),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u57 Z2947 57),Z7105,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z3997 u12 12) u76 76)⟩,⟨⟨(R Z942 u23 23),Z5211,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u121 Z2117 121),(R Z6012 u40 40),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3233 u64 64),Z7520,(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4836 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z6476 u40 40),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3568⟩,⟨⟨(R u1 Z389 1),(R Z4959 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1659,(R Z5540 u93 93),Z1659,Z1659⟩,⟨Z2729,(R Z6846 u28 28),Z2729,Z2729⟩,Z3787⟩,⟨⟨(R u7 Z720 7),(R (R Z5078 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1885,(R (R Z5749 u117 117) u127 127),Z1885,Z1885⟩,⟨Z3018,Z7159,Z3018,Z3018⟩,(R Z4089 u78 78)⟩,⟨⟨Z1023,Z5261,Z1023,Z1023⟩,⟨Z2177,(R Z6084 u40 40),Z2177,Z2177⟩,⟨Z3331,(R Z7595 u28 28),Z3331,Z3331⟩,(R (R (R (R Z4750 u12 12) u76 76) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4861 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1388,(R Z5439 u117 117),Z1388,Z1388⟩,⟨(R u57 Z2518 57),(R Z6536 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3613⟩,⟨⟨Z447,(R Z4983 u78 78),Z447,Z447⟩,⟨Z1734,(R (R Z5577 u93 93) u117 117),Z1734,Z1734⟩,⟨(R u62 Z2792 62),Z6899,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3835⟩,⟨⟨(R (R (R (R Z805 u72 72) u76 76) u78 78) u79 79),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R (R (R Z805 u72 72) u76 76) u78 78) u79 79),(R (R (R (R Z805 u72 72) u76 76) u78 78) u79 79)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5828 u117 117),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7349,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4259 u90 90) u93 93)⟩,⟨⟨(R Z1100 u30 30),(R Z5314 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2242,Z6188,Z2242,Z2242⟩,⟨Z3386,(R (R Z7759 u28 28) u40 40),Z3386,Z3386⟩,(R (R Z4771 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z4897 u12 12) u76 76) u127 127),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R Z1469 u30 30),(R Z5469 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2620,Z6660,Z2620,Z2620⟩,Z3665⟩,⟨⟨(R Z519 u43 43),(R Z5016 u78 78),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u107 (R u99 Z1793 99) 107),(R Z5616 u127 127),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R u56 Z2891 56),Z7057,(R u56 Z2891 56),(R u56 Z2891 56)⟩,Z3876⟩,⟨⟨(R u65 Z851 65),(R (R Z5156 u84 84) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1992 7),Z5942,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3195 126),Z7457,(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4439⟩,⟨⟨Z1128,(R (R Z5338 u90 90) u93 93),Z1128,Z1128⟩,⟨(R Z2294 u76 76),Z6272,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3452,(R (R (R Z4792 u12 12) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4819 u12 12) u76 76) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 Z1210 87),(R Z5377 u90 90),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u126 Z2391 126),Z6400,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3524⟩,⟨⟨(R u7 Z304 7),(R (R Z4940 u78 78) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1633,(R (R Z5517 u93 93) u117 117),Z1633,Z1633⟩,⟨(R u56 Z2684 56),Z6795,(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3750⟩,⟨⟨Z657,(R Z5061 u84 84),Z657,Z657⟩,⟨Z1855,(R Z5707 u127 127),Z1855,Z1855⟩,⟨(R u121 Z2956 121),(R Z7118 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4023 u12 12) u76 76)⟩,⟨⟨Z971,(R Z5222 u93 93),Z971,Z971⟩,⟨(R u121 Z2126 121),Z6029,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3303 126),(R Z7529 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R (R (R (R Z4735 u12 12) u76 76) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4842 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1352,(R Z5420 u93 93),Z1352,Z1352⟩,⟨(R (R Z2477 u46 46) u64 64),Z6500,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3574⟩,⟨⟨(R u1 Z405 1),(R (R Z4965 u78 78) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u1 Z1678 1),(R Z5546 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2738,Z6886,Z2738,Z2738⟩,Z3805⟩,⟨⟨Z758,(R (R Z5088 u84 84) u93 93),Z758,Z758⟩,⟨Z1895,Z5766,Z1895,Z1895⟩,⟨(R u57 Z3029 57),Z7184,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4107 u78 78) u117 117)⟩,⟨⟨(R Z1046 u23 23),(R Z5273 u117 117),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z2187 u122 122),Z6112,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3341,(R Z7625 u40 40),Z3341,Z3341⟩,(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1392,Z5444,Z1392,Z1392⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z6564 u28 28),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3618⟩,⟨⟨Z459,(R Z4989 u78 78),Z459,Z459⟩,⟨Z1743,Z5588,Z1743,Z1743⟩,⟨Z2825,(R Z6936 u28 28),Z2825,Z2825⟩,Z3858⟩,⟨⟨(R u1 Z814 1),(R Z5122 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1953,(R Z5843 u117 117),Z1953,Z1953⟩,⟨(R Z3118 u122 122),(R Z7401 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩,(R Z4307 u90 90)⟩,⟨⟨Z1110,(R Z5320 u90 90),Z1110,Z1110⟩,⟨Z2259,Z6212,Z2259,Z2259⟩,Z3417,(R (R Z4776 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4904 u78 78) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u126 Z1541 126),(R Z5484 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u99 Z2642 99),(R Z6673 u40 40),(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3675⟩,⟨⟨Z605,(R (R Z5032 u78 78) u117 117),Z605,Z605⟩,⟨Z1818,(R Z5631 u127 127),Z1818,Z1818⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),Z7071,(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,Z3880⟩,⟨⟨Z859,(R (R Z5171 u84 84) u127 127),Z859,Z859⟩,⟨(R (R Z2077 u103 103) u120 120),Z5964,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u126 Z3201 126),Z7484,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4539 u117 117)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R Z5342 u90 90),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2313,Z6292,Z2313,Z2313⟩,Z3458,(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1242 57),(R Z5395 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2405,Z6416,Z2405,Z2405⟩,Z3531⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z4950 u78 78) u90 90),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1640,(R Z5524 u93 93),Z1640,Z1640⟩,⟨(R u114 Z2695 114),Z6807,(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3757⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5069 u84 84) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1860,(R Z5728 u117 117),Z1860,Z1860⟩,⟨(R u121 Z2960 121),Z7127,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R (R Z4047 u12 12) u76 76) u127 127)⟩,⟨⟨Z977,(R (R Z5234 u93 93) u127 127),Z977,Z977⟩,⟨Z2151,Z6040,Z2151,Z2151⟩,⟨Z3318,(R Z7583 u40 40),Z3318,Z3318⟩,(R (R (R Z4739 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4848 u12 12) u76 76) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1363 u28 28),(R Z5426 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2498,(R Z6516 u40 40),Z2498,Z2498⟩,Z3591⟩,⟨⟨(R u65 Z422 65),(R (R Z4971 u78 78) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1695 65),(R Z5559 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2744,Z6890,Z2744,Z2744⟩,Z3823⟩,⟨⟨Z772,(R Z5095 u84 84),Z772,Z772⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5772,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7297 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z1076,Z5290,Z1076,Z1076⟩,⟨(R u107 Z2221 107),(R Z6131 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3355,(R Z7693 u28 28),Z3355,Z3355⟩,(R (R (R Z4758 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4881 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5456,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u114 Z2596 114),(R Z6584 u40 40),(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3633⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z4995 u78 78),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u114 Z1750 114),Z5601,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u56 Z2830 56),Z6955,(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3862⟩,⟨⟨(R u1 Z825 1),(R (R Z5134 u84 84) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1962,Z5878,Z1962,Z1962⟩,⟨(R Z3123 u122 122),Z7430,(R Z3123 u122 122),(R Z3123 u122 122)⟩,(R Z4371 u93 93)⟩,⟨⟨Z1118,(R (R Z5326 u90 90) u127 127),Z1118,Z1118⟩,⟨(R u107 Z2271 107),Z6236,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3427,(R (R (R Z4783 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨Z262,(R (R Z4908 u78 78) u84 84),Z262,Z262⟩,⟨Z1560,(R Z5490 u117 117),Z1560,Z1560⟩,⟨(R u99 Z2655 99),Z6700,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3710⟩,⟨⟨Z618,(R (R Z5038 u78 78) u117 117),Z618,Z618⟩,⟨Z1838,Z5645,Z1838,Z1838⟩,⟨(R u57 Z2937 57),Z7078,(R u57 Z2937 57),(R u57 Z2937 57)⟩,Z3885⟩,⟨⟨(R u114 Z897 114),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5980,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u126 Z3208 126),(R Z7496 u40 40),(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4583⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5348 u90 90) u117 117),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R Z2320 u46 46),Z6308,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3472,(R (R Z4802 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4830 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1277 121),(R Z5401 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2423 u43 43),Z6448,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3550⟩,⟨⟨(R u7 Z339 7),(R Z4954 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1650,(R Z5532 u93 93),Z1650,Z1650⟩,⟨Z2720,Z6817,Z2720,Z2720⟩,Z3762⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1864,Z5736,Z1864,Z1864⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z7132 u28 28) u40 40),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R (R Z4067 u78 78) u93 93)⟩,⟨⟨Z986,Z5256,Z986,Z986⟩,⟨(R Z2162 u46 46),Z6056,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3322,(R Z7591 u28 28),Z3322,Z3322⟩,(R (R (R Z4744 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1370,Z5432,Z1370,Z1370⟩,⟨Z2504,Z6528,Z2504,Z2504⟩,Z3596⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4978 u78 78) u93 93) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1704 65),(R Z5567 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2780 62),Z6895,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3828⟩,⟨⟨(R Z779 u12 12),(R (R Z5105 u84 84) u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1924,(R (R Z5785 u117 117) u127 127),Z1924,Z1924⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7316,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4191 u90 90)⟩,⟨⟨Z1082,(R Z5308 u117 117),Z1082,Z1082⟩,⟨(R u107 (R u99 Z2230 99) 107),Z6172,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨Z3375,(R Z7737 u28 28),Z3375,Z3375⟩,(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4887 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5463 u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6600,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3656⟩,⟨⟨(R Z514 u12 12),(R (R Z5008 u78 78) u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1756,Z5610,Z1756,Z1756⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R Z6992 u28 28),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,Z3868⟩,⟨⟨(R u65 Z840 65),(R Z5146 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1971,Z5906,Z1971,Z1971⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7447 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨Z1124,(R (R Z5330 u90 90) u93 93),Z1124,Z1124⟩,⟨Z2279,Z6252,Z2279,Z2279⟩,Z3443,(R (R (R Z4787 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨Z269,(R (R (R Z4917 u78 78) u84 84) u117 117),Z269,Z269⟩,⟨(R Z1577 u23 23),(R (R Z5505 u117 117) u127 127),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨Z2666,Z6713,Z2666,Z2666⟩,Z3725⟩,⟨⟨Z625,(R (R Z5050 u78 78) u127 127),Z625,Z625⟩,⟨(R u99 Z1846 99),(R Z5659 u117 117),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u57 Z2941 57),Z7091,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩,⟨⟨Z926,(R Z5201 u90 90),Z926,Z926⟩,⟨(R u57 Z2100 57),Z5996,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3229,(R Z7512 u28 28),Z3229,Z3229⟩,(R Z4645 u127 127)⟩,⟨⟨Z1182,(R Z5356 u90 90),Z1182,Z1182⟩,⟨Z2342,Z6345,Z2342,Z2342⟩,Z3503,(R (R Z4808 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26861 ok26861)
