import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s36051 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126452897726516) (lf 101166076182564) (lf 155653)) (node (lf 55528088969221) (lf 136347495776296) (lf 55528088969221) (lf 55528088969221)) (node (lf 1663051) (lf 116561923440716) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 138001460691006) (lf 2023635) (lf 2023635))) (node (node (lf 684626317392527492) (lf 13690830859) (lf 127557308907600) (lf 684626317392527492)) (node (lf 8707709976289488486540) (lf 136350985551916) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573325) (lf 1130485978969063432) (lf 123709085573325) (lf 123709085573325)) (node (lf 3211529) (lf 675614716802023432) (lf 3211529) (lf 3211529))) (node (node (lf 10403094675) (lf 1008889885857579032) (lf 10403094675) (lf 10403094675)) (node (lf 1116998273120780440) (lf 9150422830154240180278) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1126021967331868874) (lf 138000521674774) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3277119) (lf 7453250294686092181516) (lf 3277119) (lf 3277119))) (node (node (lf 14698111123) (lf 11543085096) (lf 14698111123) (lf 14698111123)) (node (lf 13624713411) (lf 981886980462428218) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229124) (lf 1130496976098770982) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408249) (lf 127555161210902) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1335431) (lf 1008906378532012043) (lf 96768163889190) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 8264961094718503436332) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 981897982156300426) (lf 13691076684) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16712130791) (lf 16845045830) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887797105876965343236) (lf 1035947770391609434) (lf 1071967774337515594) (lf 9887797105876965343236)) (node (lf 3691421747) (lf 918839882200645684) (lf 3691421747) (lf 3691421747)) (node (lf 14698586323) (lf 1130514566271811592) (lf 14698586323) (lf 14698586323)) (node (lf 3326223) (lf 747672310840082440) (lf 3326223) (lf 3326223))) (node (node (lf 14295408773) (lf 7379562404179991855128) (lf 14295408773) (lf 14295408773)) (node (lf 9224218816401005428890) (lf 918834386655871030) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025195679) (lf 1130494776270176282) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293511) (lf 6051207677487115059220) (lf 3293511) (lf 3293511))) (node (node (lf 2214846487) (lf 981884780365135912) (lf 2214846487) (lf 2214846487)) (node (lf 97926681115941660810297348) (lf 7822338327135587500096) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835916005) (lf 134701986955306) (lf 136904835916005) (lf 136904835916005)) (node (lf 900803497418096664) (lf 792723704705744922) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 4630618117) (lf 1116994971498381370) (lf 91265371258918) (lf 4630618117)) (node (lf 58827831894059) (lf 8043681230626878980140) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724033677) (lf 126458065109076) (lf 114912724033677) (lf 114912724033677)) (node (lf 1121531563521933496) (lf 138004682096728) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 647199) (lf 15301959780) (lf 127556905418822) (lf 647199)) (node (lf 34638307680295) (lf 112157300195380) (lf 34638307680295) (lf 34638307680295)) (node (lf 117112149942421) (lf 138000521592844) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211553) (lf 882806691161735176) (lf 3211553) (lf 3211553))) (node (node (lf 1253401) (lf 9150503878454858579992) (lf 1253401) (lf 1253401)) (node (lf 11732412989545260630046) (lf 8486511180285328752694) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 141302345490641) (lf 137999849668640) (lf 141302345490641) (lf 141302345490641)) (node (lf 3342681) (lf 96766955929620) (lf 3342681) (lf 3342681))) (node (node (lf 35736342749209) (lf 1026926274868150312) (lf 35736342749209) (lf 35736342749209)) (node (lf 8412670172896167502018) (lf 9150593972437638709312) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676909) (lf 134703329181764) (lf 15906676909) (lf 15906676909)) (node (lf 9328558120) (lf 1071947978161569824) (lf 9328558120) (lf 9328558120)))) (node (node (node (lf 188423) (lf 1008916277022687304) (lf 114361558761552) (lf 188423)) (node (lf 97318390292645) (lf 8265123224305089069100) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 8486529217773582450784) (lf 7449731143) (lf 7449731143)) (node (lf 17248821441) (lf 7010429355525432049672) (lf 17248821441) (lf 17248821441))) (node (node (lf 5435957261) (lf 10200875032) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841255) (lf 1035951066443415604) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426865689) (lf 1130496974890811412) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309867) (lf 1044946173351772168) (lf 3309867) (lf 3309867))) (node (node (lf 84122707067016) (lf 123155503644696) (lf 84122707067016) (lf 84122707067016)) (node (lf 106115691389105) (lf 8043681238323460374586) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 138004682096672) (lf 1876069) (lf 1876069)) (node (lf 3457383) (lf 127553281654804) (lf 3457383) (lf 3457383))) (node (node (lf 12013838499) (lf 1008926169741606952) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852103) (lf 8412724213885960978504) (lf 48933703852103) (lf 48933703852103)) (node (lf 3014766) (lf 134703329247300) (lf 3014766) (lf 3014766)) (node (lf 1026915279751708683) (lf 5906153504) (lf 1026915279751708683) (lf 1026915279751708683))))) (node (node (node (node (lf 548875) (lf 136348770959412) (lf 855774093852000292) (lf 548875)) (node (lf 125905692565637) (lf 864785690750517292) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979639883) (lf 981896876067078220) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056371) (lf 134703328313412) (lf 2056371) (lf 2056371))) (node (node (lf 900803498022609030) (lf 1035944471588290644) (lf 130857454403694) (lf 900803498022609030)) (node (lf 4228243499) (lf 981884780365135924) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556881) (lf 1130493675550572552) (lf 123709085556881) (lf 123709085556881)) (node (lf 3326217) (lf 101164196823048) (lf 3326217) (lf 3326217))) (node (node (lf 14161207443) (lf 7527091320773662916632) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 8265006136212335362102) (lf 1531963) (lf 1531963)) (node (lf 794715) (lf 1130511268676403222) (lf 794715) (lf 794715)) (node (lf 3440961) (lf 909823891147931660) (lf 3440961) (lf 3440961))) (node (node (lf 8043618172539877081226) (lf 109955995041832) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235375299) (lf 123157785346106) (lf 15235375299) (lf 15235375299)) (node (lf 9003074085041038983332) (lf 138001058676774) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3506553) (lf 936849887629803542) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1597579) (lf 100064618692662) (lf 127555161341990) (lf 1597579)) (node (lf 127005875298467) (lf 7822257251347178405932) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 8486484175180238897236) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781943) (lf 138004682096710) (lf 16577781943) (lf 16577781943))) (node (node (lf 11611021453) (lf 14630838362) (lf 130854232637528) (lf 11611021453)) (node (lf 12550856883) (lf 1116998268757737524) (lf 12550856883) (lf 12550856883)) (node (lf 1728707) (lf 1130525561388253192) (lf 1728707) (lf 1728707)) (node (lf 3277077) (lf 7453250292487068925960) (lf 3277077) (lf 3277077))) (node (node (lf 10256524826167014998022) (lf 8486367048604578218008) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953559213) (lf 8412670160794827784246) (lf 12953559213) (lf 12953559213)) (node (lf 14967070879) (lf 1130507970409906202) (lf 14967070879) (lf 14967070879)) (node (lf 3244363) (lf 81368558338068) (lf 3244363) (lf 3244363))) (node (node (lf 4228112411) (lf 12214255656) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 112163071557696) (lf 117111747289283) (lf 117111747289283)) (node (lf 1117020816129425608) (lf 1130511270018580522) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 981868290710913048) (lf 101165405241370) (lf 981868290710913048) (lf 981868290710913048)))) (node (node (node (lf 9463472261) (lf 900825487919087680) (lf 1071947978161979430) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 7822338316140471222316) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062963875027697804) (lf 8412724223781565628506) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2105595) (lf 5460866824533992112136) (lf 2105595) (lf 2105595))) (node (node (lf 1187975) (lf 15436177510) (lf 1044949476315889738) (lf 1187975)) (node (lf 11437512784544503578662) (lf 1008922871206674484) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 134154714382484) (lf 1130511268005314572) (lf 134154714382484) (lf 134154714382484)) (node (lf 3162407) (lf 127555697967112) (lf 3162407) (lf 3162407))) (node (node (lf 18143619768329) (lf 8412670144302153367576) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911309471) (lf 8486529194683838267446) (lf 105015911309471) (lf 105015911309471)) (node (lf 140752589668560) (lf 16443179040) (lf 140752589668560) (lf 140752589668560)) (node (lf 3277151) (lf 127555698065428) (lf 3277151) (lf 3277151))) (node (node (lf 10625612834976808763408) (lf 13422362664) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 8412670172895966150788) (lf 125357211287616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449960551) (lf 138002266718282) (lf 7449960551) (lf 7449960551)) (node (lf 116553870016523) (lf 11811733536) (lf 116553870016523) (lf 116553870016523)))) (node (node (node (lf 1237127) (lf 1117002667811340360) (lf 130854233178222) (lf 1237127)) (node (lf 130303739125925) (lf 9150566939844758159404) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040730831) (lf 15033253984) (lf 16040730831) (lf 16040730831)) (node (lf 3195139) (lf 7674512142180183867400) (lf 3195139) (lf 3195139))) (node (node (lf 9731940489) (lf 7527046284777389129752) (lf 9731940489) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 1117018059967332404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426767385) (lf 1130507970007253012) (lf 66526426767385) (lf 66526426767385)) (node (lf 3522861) (lf 127552476348424) (lf 3522861) (lf 3522861))) (node (node (lf 101165338624136) (lf 10201415704) (lf 101165338624136) (lf 101165338624136)) (node (lf 141300197695665) (lf 7822338323837052616762) (lf 141300197695665) (lf 141300197695665)) (node (lf 1603336999258325028) (lf 138000521789476) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211631) (lf 101165136347158) (lf 3211631) (lf 3211631))) (node (node (lf 15235080355) (lf 1117012562409111592) (lf 15235080355) (lf 15235080355)) (node (lf 44535120437257) (lf 9150611991234194735176) (lf 44535120437257) (lf 44535120437257)) (node (lf 974899) (lf 134704134553680) (lf 974899) (lf 974899)) (node (lf 11543830572) (lf 792724804888477732) (lf 11543830572) (lf 11543830572))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1138740) (lf 936838887815823396) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 1008900880973856812) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385788735498) (lf 1008918473831350348) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224480056518695862450) (lf 138001863344196) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 352267) (lf 1117009264881107028) (lf 936856486981271620) (lf 352267)) (node (lf 7449600047) (lf 12214255668) (lf 7449600047) (lf 7449600047)) (node (lf 941365585509941392) (lf 138000521560072) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3260685) (lf 792723703497785352) (lf 3260685) (lf 3260685))) (node (node (lf 46732801155093) (lf 819738702179123224) (lf 46732801155093) (lf 46732801155093)) (node (lf 1414162721943142426) (lf 8265042165009354391606) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 794701) (lf 1130517865746268182) (lf 794701) (lf 794701)) (node (lf 3178821) (lf 127555697999884) (lf 3178821) (lf 3178821))) (node (node (lf 12684796045) (lf 123151745187880) (lf 12684796045) (lf 12684796045)) (node (lf 55531042021443) (lf 12483117114) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108608643239) (lf 137999849930790) (lf 128108608643239) (lf 128108608643239)) (node (lf 3416479) (lf 1044939577221431318) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 12214255627) (lf 101166210400294) (lf 7158066364012550996100)) (node (lf 126456052375686) (lf 102266124582956) (lf 126456052375686) (lf 126456052375686)) (node (lf 44535388872717) (lf 8412724220483030745172) (lf 44535388872717) (lf 44535388872717)) (node (lf 25233924214) (lf 134705745313866) (lf 25233924214) (lf 25233924214))) (node (node (lf 112711552835717) (lf 1117015861950873696) (lf 127556100079678) (lf 112711552835717)) (node (lf 12550824083) (lf 981894675969933364) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 1130485979237498892) (lf 1744981) (lf 1744981)) (node (lf 3277079) (lf 882802293115224072) (lf 3277079) (lf 3277079))) (node (node (lf 100615582834835) (lf 8412616101106624823320) (lf 100615582834835) (lf 100615582834835)) (node (lf 35738356244535) (lf 116560447045686) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690018385) (lf 1130517866014703642) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342673) (lf 7674584206371291693076) (lf 3342673) (lf 3342673))) (node (node (lf 6375858207) (lf 1026922976333217832) (lf 6375858207) (lf 6375858207)) (node (lf 125907840344261) (lf 8486457142587358347328) (lf 125907840344261) (lf 125907840344261)) (node (lf 136355080093896) (lf 138000118513706) (lf 136355080093896) (lf 136355080093896)) (node (lf 1026904284635267083) (lf 96768029392928) (lf 1026904284635267083) (lf 1026904284635267083)))) (node (node (node (lf 10000375941) (lf 1008911878976176192) (lf 855785095679164458) (lf 10000375941)) (node (lf 837764100167843978) (lf 112161729380396) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436465227) (lf 1026940568922259546) (lf 5436465227) (lf 5436465227)) (node (lf 2105581) (lf 630578720528236552) (lf 2105581) (lf 2105581))) (node (node (lf 1695883) (lf 868363) (lf 1695883) (lf 1695883)) (node (lf 101717107957927) (lf 1117009263874179124) (lf 101717107957927) (lf 101717107957927)) (node (lf 16510501014) (lf 134699570364428) (lf 16510501014) (lf 16510501014)) (node (lf 3309863) (lf 7674728314962298044424) (lf 3309863) (lf 3309863))) (node (node (lf 48930482233365) (lf 116558433779736) (lf 48930482233365) (lf 48930482233365)) (node (lf 105565935550622) (lf 126456051843126) (lf 105565935550622) (lf 105565935550622)) (node (lf 7181475939) (lf 16442245152) (lf 7181475939) (lf 7181475939)) (node (lf 3514795) (lf 1044942875622146068) (lf 3514795) (lf 3514795))) (node (node (lf 10625756967207516176400) (lf 1117004865827602472) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 98531217785703672605851654) (lf 9150503904843137646664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927727) (lf 16845766744) (lf 7449927727) (lf 7449927727)) (node (lf 136348770959400) (lf 12348604448) (lf 136348770959400) (lf 136348770959400)))) (node (node (node (lf 40134926016521) (lf 981896878281670732) (lf 107763951255620) (lf 40134926016521)) (node (lf 130304007577765) (lf 9150593961442522431532) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 15301689444) (lf 1712209) (lf 1712209)) (node (lf 3293443) (lf 675614713043927048) (lf 3293443) (lf 3293443))) (node (node (lf 14026940553) (lf 8412490000317058220056) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651826838) (lf 868404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376087579) (lf 1130534358286712852) (lf 6376087579) (lf 6376087579)) (node (lf 3473717) (lf 882782497342226444) (lf 3473717) (lf 3473717))) (node (node (lf 50031738707987) (lf 837764092583575592) (lf 50031738707987) (lf 50031738707987)) (node (lf 1153027620231151792) (lf 112162668904506) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 128108474425541) (lf 1130511269615927332) (lf 128108474425541) (lf 128108474425541)) (node (lf 3441009) (lf 738672808166719510) (lf 3441009) (lf 3441009))) (node (node (lf 1351717) (lf 1117015860944044072) (lf 1351717) (lf 1351717)) (node (lf 128107132035269) (lf 13422641224) (lf 128107132035269) (lf 128107132035269)) (node (lf 1666396739890462770) (lf 138003608961118) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 109960491499572) (lf 855780697230000164) (lf 109960491499572) (lf 109960491499572))))) (node (node (node (node (lf 1335429) (lf 954863185889493046) (lf 828755801064947750) (lf 1335429)) (node (lf 30239321546787) (lf 11543150636) (lf 30239321546787) (lf 30239321546787)) (node (lf 120410416439491) (lf 9150611993433217990732) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023543) (lf 1130534361507938372) (lf 2023543) (lf 2023543))) (node (node (lf 1400971) (lf 14228217940) (lf 12348751942) (lf 1400971)) (node (lf 11879678096) (lf 1008908577555300404) (lf 11879678096) (lf 11879678096)) (node (lf 1728595) (lf 1103489669972656136) (lf 1728595) (lf 1728595)) (node (lf 3211535) (lf 828753600028393480) (lf 3211535) (lf 3211535))) (node (node (lf 14295408787) (lf 8043618169236979400728) (lf 14295408787) (lf 14295408787)) (node (lf 102816351084699) (lf 8043699250522946633782) (lf 102816351084699) (lf 102816351084699)) (node (lf 12913153249393756454942) (lf 138004279771158) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162439) (lf 936825693676290060) (lf 3162439) (lf 3162439))) (node (node (lf 103364428988556) (lf 426024) (lf 103364428988556) (lf 103364428988556)) (node (lf 55531042086981) (lf 8043681241621995257920) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365787996386) (lf 137999850078246) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 774702708119928856) (lf 82469278236694) (lf 774702708119928856) (lf 774702708119928856)))) (node (node (node (lf 2483101701) (lf 1008908577555300359) (lf 999900283486847014) (lf 2483101701)) (node (lf 162730472669192) (lf 864785693569187884) (lf 162730472669192) (lf 162730472669192)) (node (lf 114912724082829) (lf 123159530176596) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303956185273) (lf 138004280246352) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 253969) (lf 125351439925259) (lf 107758045675588) (lf 253969)) (node (lf 1387137825643986964) (lf 981896874993221684) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5973385237) (lf 1130493675819008012) (lf 5973385237) (lf 5973385237)) (node (lf 3195163) (lf 96766150770696) (lf 3195163) (lf 3195163))) (node (node (lf 12282175639) (lf 7822338305145354944536) (lf 12282175639) (lf 12282175639)) (node (lf 35738356211743) (lf 981884781439172662) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510288929) (lf 1130534358689366042) (lf 6510288929) (lf 6510288929)) (node (lf 3539285) (lf 7674593213570546450452) (lf 3539285) (lf 3539285))) (node (node (lf 12819095703) (lf 900825483422728232) (lf 12819095703) (lf 12819095703)) (node (lf 125908377247941) (lf 8265123235300205346880) (lf 125908377247941) (lf 125908377247941)) (node (lf 1630363545429098570) (lf 16443179184) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 1116976279532273688) (lf 96768163627040) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 13221666949) (lf 918844284206678088) (lf 127554757902378) (lf 13221666949)) (node (lf 164929764409380) (lf 8486457131592242069548) (lf 164929764409380) (lf 164929764409380)) (node (lf 5302214727) (lf 126458467762266) (lf 5302214727) (lf 5302214727)) (node (lf 1941693) (lf 6051198663690790535176) (lf 1941693) (lf 1941693))) (node (node (lf 927828394321723526) (lf 83566373699608) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 135802505339063) (lf 119853881704500) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769429) (lf 1130485979774369812) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522857) (lf 936823494653034504) (lf 3522857) (lf 3522857))) (node (node (lf 101715094462613) (lf 119856968712216) (lf 101715094462613) (lf 101715094462613)) (node (lf 175926223028256) (lf 864793390150582330) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789603) (lf 16442392608) (lf 15369789603) (lf 15369789603)) (node (lf 3457381) (lf 127553281507348) (lf 3457381) (lf 3457381))) (node (node (lf 2886000675) (lf 1026937269984591912) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 9150539933640156676168) (lf 1646665) (lf 1646665)) (node (lf 1958094) (lf 134706147754094) (lf 1958094) (lf 1958094)) (node (lf 819749699241558060) (lf 104458302767136) (lf 819749699241558060) (lf 819749699241558060)))) (node (node (node (lf 79791760605864921497911300) (lf 112159515033676) (lf 11811881030) (lf 79791760605864921497911300)) (node (lf 130303739076749) (lf 9150611975841031946284) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223433) (lf 16643981418) (lf 6510223433) (lf 6510223433)) (node (lf 3482023) (lf 828744803935240200) (lf 3482023) (lf 3482023))) (node (node (lf 1812111379) (lf 900803493190074392) (lf 1812111379) (lf 1812111379)) (node (lf 136901614297241) (lf 8043618185729653817398) (lf 136901614297241) (lf 136901614297241)) (node (lf 52232909840411) (lf 1130493676490096662) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391803) (lf 738667309400621068) (lf 3391803) (lf 3391803))) (node (node (lf 85232590957989897410068490) (lf 1008900880973791272) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 954865382698156090) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132933) (lf 134701180977188) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359091) (lf 765694404723032086) (lf 3359091) (lf 3359091))) (node (node (lf 24741763391493) (lf 1117018059967332392) (lf 24741763391493) (lf 24741763391493)) (node (lf 127557309112516) (lf 8412670172889455689804) (lf 127557309112516) (lf 127557309112516)) (node (lf 2007251) (lf 138001460543550) (lf 2007251) (lf 2007251)) (node (lf 123154631229492) (lf 936845490522816548) (lf 123154631229492) (lf 123154631229492)))))) (node (node (node (node (node (lf 286725) (lf 9060565044) (lf 936849888569327652) (lf 286725)) (node (lf 29140078338053) (lf 868392) (lf 29140078338053) (lf 29140078338053)) (node (lf 50033081294923) (lf 8265123241897275113548) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023603) (lf 1130525565012131902) (lf 2023603) (lf 2023603))) (node (node (lf 7379382255801213173892) (lf 1008922873824018516) (lf 122057602613336) (lf 7379382255801213173892)) (node (lf 8707709974640019669132) (lf 864791188308672564) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573321) (lf 1130488177992351752) (lf 123709085573321) (lf 123709085573321)) (node (lf 3227913) (lf 792718205939564552) (lf 3227913) (lf 3227913))) (node (node (lf 12013707411) (lf 1026904284635496472) (lf 12013707411) (lf 12013707411)) (node (lf 136351858475160) (lf 102266795671606) (lf 136351858475160) (lf 136351858475160)) (node (lf 1126021967331868826) (lf 134702523662358) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3350935) (lf 101166882062348) (lf 3350935) (lf 3350935))) (node (node (lf 14698373275) (lf 100059182432296) (lf 14698373275) (lf 14698373275)) (node (lf 14161584323) (lf 119859250413626) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229092) (lf 134701986922534) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3424633) (lf 1071953478404653078) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1597575) (lf 1008906381418037302) (lf 909823892892762150) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 8412535047308448284716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981896882577490058) (lf 136353133035596) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2040055) (lf 138003608223814) (lf 2040055) (lf 2040055))) (node (node (lf 81000834017446539126980612) (lf 119853881704459) (lf 114361558040656) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 954868679756480564) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 1130517864806744072) (lf 14295916739) (lf 14295916739)) (node (lf 3178773) (lf 1044926382142177288) (lf 3178773) (lf 3178773))) (node (node (lf 954846693886673028) (lf 7822284261949826400280) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953559227) (lf 112162400469046) (lf 12953559227) (lf 12953559227)) (node (lf 15101321423) (lf 1130496975293464602) (lf 15101321423) (lf 15101321423)) (node (lf 3342663) (lf 6124994653782087483412) (lf 3342663) (lf 3342663))) (node (node (lf 4228128799) (lf 1008906378532012072) (lf 4228128799) (lf 4228128799)) (node (lf 112713432342723) (lf 8043699256020504772672) (lf 112713432342723) (lf 112713432342723)) (node (lf 128108608659657) (lf 138000521838634) (lf 128108608659657) (lf 128108608659657)) (node (lf 900803497686532120) (lf 7231862351899992031258) (lf 900803497686532120) (lf 900803497686532120)))) (node (node (node (lf 2483200005) (lf 12482723851) (lf 1044946175365038118) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 8265042159511796252716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323533) (lf 1117009263874359380) (lf 130306155323533) (lf 130306155323533)) (node (lf 1153058410180968632) (lf 1130534363252768862) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 647215) (lf 1117019160485757030) (lf 114355115524166) (lf 647215)) (node (lf 34638307581975) (lf 1117004865827602484) (lf 34638307581975) (lf 34638307581975)) (node (lf 134154714497220) (lf 134702523580428) (lf 134154714497220) (lf 134154714497220)) (node (lf 3244321) (lf 101164197134344) (lf 3244321) (lf 3244321))) (node (node (lf 18143619768341) (lf 112160387203096) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691405495) (lf 1008906379203444790) (lf 106115691405495) (lf 106115691405495)) (node (lf 140752589668560) (lf 138000118136864) (lf 140752589668560) (lf 140752589668560)) (node (lf 3162463) (lf 936845489449074708) (lf 3162463) (lf 3162463))) (node (node (lf 35736342700049) (lf 105560230330408) (lf 35736342700049) (lf 35736342700049)) (node (lf 7822338331541218279556) (lf 123158187999296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906480301) (lf 16443113542) (lf 15906480301) (lf 15906480301)) (node (lf 109960491499560) (lf 909820588183601184) (lf 109960491499560) (lf 109960491499560)))) (node (node (node (lf 319495) (lf 1026930675263766600) (lf 12349472856) (lf 319495)) (node (lf 97318390292621) (lf 8412697176895033917484) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 9150612004428334268512) (lf 7449862223) (lf 7449862223)) (node (lf 141303889002688) (lf 7231790284410349322248) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 2214731785) (lf 774702702281457688) (lf 2214731785) (lf 2214731785)) (node (lf 100617327796375) (lf 1117015860944044084) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769417) (lf 134701986775060) (lf 66526963769417) (lf 66526963769417)) (node (lf 3391789) (lf 936823495189987336) (lf 3391789) (lf 3391789))) (node (node (lf 101165338640532) (lf 125354526933016) (lf 101165338640532) (lf 101165338640532)) (node (lf 141300197744825) (lf 8265042167208377647162) (lf 141300197744825) (lf 141300197744825)) (node (lf 55531981545509) (lf 1130494776941264932) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359083) (lf 693636810684973078) (lf 3359083) (lf 3359083))) (node (node (lf 15235063971) (lf 1026940568519524392) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453641) (lf 1008916274808094792) (lf 44535120453641) (lf 44535120453641)) (node (lf 24696963152) (lf 16443179078) (lf 24696963152) (lf 24696963152)) (node (lf 94565113888779) (lf 15569829920) (lf 94565113888779) (lf 94565113888779))))) (node (node (node (node (lf 286739) (lf 425991) (lf 882795691616272420) (lf 286739)) (node (lf 94569074278532) (lf 900814488306352172) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979607107) (lf 9150566957436944203852) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859795) (lf 138001863196740) (lf 1859795) (lf 1859795))) (node (node (lf 1138699) (lf 116557293109332) (lf 104465953390654) (lf 1138699)) (node (lf 7449468971) (lf 1008906378532012084) (lf 7449468971) (lf 7449468971)) (node (lf 123709085524113) (lf 1130494775062216712) (lf 123709085524113) (lf 123709085524113)) (node (lf 3178765) (lf 882780298318970888) (lf 3178765) (lf 3178765))) (node (node (lf 12013756563) (lf 7822239225953552613400) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 8412580088802280210486) (lf 34638576050203) (lf 34638576050203)) (node (lf 745557) (lf 134700241305622) (lf 745557) (lf 745557)) (node (lf 3473729) (lf 127555161128972) (lf 3473729) (lf 3473729))) (node (node (lf 10403094669) (lf 112155286732840) (lf 10403094669) (lf 10403094669)) (node (lf 1017928978064244931) (lf 125356808634426) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1892455) (lf 1103486373450989606) (lf 1892455) (lf 1892455)) (node (lf 3539321) (lf 101165136805910) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1335443) (lf 1116992772206690358) (lf 1071953479478394918) (lf 1335443)) (node (lf 100066766635142) (lf 8264979109117012951084) (lf 100066766635142) (lf 100066766635142)) (node (lf 44535388921869) (lf 981901274113589332) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023607) (lf 1130517869235929162) (lf 2023607) (lf 2023607))) (node (node (lf 13758505101) (lf 14630469643) (lf 130857454469230) (lf 13758505101)) (node (lf 12282388643) (lf 12885426228) (lf 12282388643) (lf 12282388643)) (node (lf 1728659) (lf 134705744773128) (lf 1728659) (lf 1728659)) (node (lf 3162391) (lf 765686709349597192) (lf 3162391) (lf 3162391))) (node (node (lf 10256632912558071889926) (lf 105563317338136) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1581245) (lf 8486457137089800208438) (lf 1581245) (lf 1581245)) (node (lf 1008928926708908190) (lf 1130511268944838682) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260747) (lf 81369766297620) (lf 3260747) (lf 3260747))) (node (node (lf 6375596059) (lf 918836583665713192) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 8043735284817523802176) (lf 125907840311491) (lf 125907840311491)) (node (lf 136355080093924) (lf 138000118366250) (lf 136355080093924) (lf 136355080093924)) (node (lf 1008889888475185176) (lf 936833390257684506) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 10000343173) (lf 918839886428602432) (lf 1071984265803972646) (lf 10000343173)) (node (lf 102815948431523) (lf 8265060173910305767468) (lf 102815948431523) (lf 102815948431523)) (node (lf 1062962225558880396) (lf 1008926170412744794) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056429) (lf 792710509358055432) (lf 2056429) (lf 2056429))) (node (node (lf 1302673) (lf 136348502524010) (lf 1071984268219891786) (lf 1302673)) (node (lf 11437512784544503578646) (lf 1026937269984591924) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16510599378) (lf 137998105100300) (lf 16510599378) (lf 16510599378)) (node (lf 3211559) (lf 855758701897170952) (lf 3211559) (lf 3211559))) (node (node (lf 48930482233367) (lf 8486457120597125791768) (lf 48930482233367) (lf 48930482233367)) (node (lf 864796144299327646) (lf 1026920777712959542) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 17181712592) (lf 16845832224) (lf 17181712592) (lf 17181712592)) (node (lf 3318163) (lf 882786895523250196) (lf 3318163) (lf 3318163))) (node (node (lf 10625756950164884619280) (lf 954875276826345512) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8412670172896167501956) (lf 126456722931776) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7449960527) (lf 134704134488144) (lf 7449960527) (lf 7449960527)) (node (lf 123154362794024) (lf 11811880992) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 1368199) (lf 13422362631) (lf 882809992380973118) (lf 1368199)) (node (lf 130303739125901) (lf 119858310889516) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 136354475212896) (lf 14966972619) (lf 14966972619)) (node (lf 3227907) (lf 666607517547266056) (lf 3227907) (lf 3227907))) (node (node (lf 11879456909) (lf 7822194189957278826520) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 15301640244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900407449987481672) (lf 1103489670777962516) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3375413) (lf 1071984263790706696) (lf 3375413) (lf 3375413))) (node (node (lf 1269787) (lf 136349643374616) (lf 1269787) (lf 1269787)) (node (lf 869299194305118384) (lf 8412634134196832010298) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1603336999258325028) (lf 134702523777060) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3285391) (lf 82468069965846) (lf 3285391) (lf 3285391))) (node (node (lf 12013887651) (lf 14630469672) (lf 12013887651) (lf 12013887651)) (node (lf 48933166948361) (lf 125357748158536) (lf 48933166948361) (lf 48933166948361)) (node (lf 811091) (lf 138002669437008) (lf 811091) (lf 811091)) (node (lf 11543085067) (lf 828753601907441700) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 1106053) (lf 900819990360948790) (lf 90165859631140) (lf 1106053)) (node (lf 1026915284114751620) (lf 1026915279751774252) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113813212455107) (lf 9150593979034708475980) (lf 113813212455107) (lf 113813212455107)) (node (lf 2040053) (lf 1130525565414785092) (lf 2040053) (lf 2040053))) (node (node (lf 614411) (lf 1117009265149542484) (lf 107764488273988) (lf 614411)) (node (lf 106114751766673) (lf 864793387331960884) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322190992) (lf 134702523547656) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293453) (lf 738665111585325064) (lf 3293453) (lf 3293453))) (node (node (lf 10182981044251920580612) (lf 100065759117336) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105016045559963) (lf 900819988146356278) (lf 105016045559963) (lf 105016045559963)) (node (lf 696397) (lf 137998776336406) (lf 696397) (lf 696397)) (node (lf 3195205) (lf 882782497476739084) (lf 3195205) (lf 3195205))) (node (node (lf 10335977612) (lf 125351036878888) (lf 10335977612) (lf 10335977612)) (node (lf 46734412161093) (lf 136351925076026) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777063) (lf 1130514568285077542) (lf 131407277777063) (lf 131407277777063)) (node (lf 3383707) (lf 882787996242837526) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 918836587893719098) (lf 909828290939273254) (lf 1089541)) (node (lf 22542605918217) (lf 7379562415175108132908) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436448781) (lf 8486511196778003169364) (lf 5436448781) (lf 5436448781)) (node (lf 206716307161176) (lf 1130534361910591562) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 13758734477) (lf 15033491552) (lf 1044949475510583358) (lf 13758734477)) (node (lf 837769598262853778) (lf 1008916274136809524) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5704933445) (lf 1130488178260787212) (lf 5704933445) (lf 5704933445)) (node (lf 3293463) (lf 96766150623240) (lf 3293463) (lf 3293463))) (node (node (lf 10268893331) (lf 900803495471939608) (lf 10268893331) (lf 10268893331)) (node (lf 35738356244527) (lf 8265123229802647207990) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690018337) (lf 137999044771866) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277139) (lf 738671708655091732) (lf 3277139) (lf 3277139))) (node (node (lf 10671579287) (lf 1035930175722176552) (lf 10671579287) (lf 10671579287)) (node (lf 125908377215173) (lf 954868681233039424) (lf 125908377215173) (lf 125908377215173)) (node (lf 136355080077512) (lf 1130525563669954602) (lf 136355080077512) (lf 136355080077512)) (node (lf 1035911486239457304) (lf 101166075904032) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 11074117765) (lf 1116998270033264704) (lf 101166478983210) (lf 11074117765)) (node (lf 102266058326154) (lf 8043735273822407524396) (lf 102266058326154) (lf 102266058326154)) (node (lf 5436465223) (lf 9150612001129799385178) (lf 5436465223) (lf 5436465223)) (node (lf 2105533) (lf 5534689829625983565832) (lf 2105533) (lf 2105533))) (node (node (lf 1302663) (lf 16644104312) (lf 1302663) (lf 1302663)) (node (lf 101717107957911) (lf 14227767348) (lf 101717107957911) (lf 101717107957911)) (node (lf 16510599318) (lf 1130525561656688652) (lf 16510599318) (lf 16510599318)) (node (lf 3408169) (lf 882780299661443080) (lf 3408169) (lf 3408169))) (node (node (lf 48929945329673) (lf 8412697165899917639704) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015844192414) (lf 12214681654) (lf 105015844192414) (lf 105015844192414)) (node (lf 7181492323) (lf 16844898336) (lf 7181492323) (lf 7181492323)) (node (lf 3375461) (lf 936830091722801172) (lf 3375461) (lf 3375461))) (node (node (lf 1335331) (lf 13690830888) (lf 1335331) (lf 1335331)) (node (lf 12027736542807803314182) (lf 112163608428616) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13503516619794991923246) (lf 138003608895582) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 327687) (lf 114361557975072) (lf 327687) (lf 327687)))) (node (node (node (lf 40134926082057) (lf 1008918476045942860) (lf 107763951403076) (lf 40134926082057)) (node (lf 103915728511117) (lf 123156845821996) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465225) (lf 136354743648356) (lf 5436465225) (lf 5436465225)) (node (lf 3318163) (lf 6051207670890045292552) (lf 3318163) (lf 3318163))) (node (node (lf 14027202705) (lf 8486276976612030644248) (lf 14027202705) (lf 14027202705)) (node (lf 9076653868811560468630) (lf 16643981364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6107586635) (lf 1130488178931875862) (lf 6107586635) (lf 6107586635)) (node (lf 3522869) (lf 76970511826956) (lf 3522869) (lf 3522869))) (node (node (lf 10404224882845061103626) (lf 864785690750451752) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1153027620231119024) (lf 8265096210403906191418) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 128108474425509) (lf 137999715713060) (lf 128108474425509) (lf 128108474425509)) (node (lf 3457393) (lf 792724803948953622) (lf 3457393) (lf 3457393))) (node (node (lf 29140078338083) (lf 15033172008) (lf 29140078338083) (lf 29140078338083)) (node (lf 114912455598217) (lf 136352864600136) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023669) (lf 16443572408) (lf 2023669) (lf 2023669)) (node (lf 116557292929076) (lf 882802294994272292) (lf 116557292929076) (lf 116557292929076))))) (node (node (node (node (lf 1597573) (lf 981884783385329718) (lf 101166882275366) (lf 1597573)) (node (lf 30239724216359) (lf 7084369473998944649260) (lf 30239724216359) (lf 30239724216359)) (node (lf 981897982156300482) (lf 125358016593996) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8121147495) (lf 138002265882694) (lf 8121147495) (lf 8121147495))) (node (node (lf 1663115) (lf 1008926172627337306) (lf 15570763846) (lf 1663115)) (node (lf 105564995944592) (lf 1026922976333217844) (lf 105564995944592) (lf 105564995944592)) (node (lf 5704933395) (lf 1130511267736879112) (lf 5704933395) (lf 5704933395)) (node (lf 3244303) (lf 7231871349203642138632) (lf 3244303) (lf 3244303))) (node (node (lf 10268876933) (lf 8264979098121896673304) (lf 10268876933) (lf 10268876933)) (node (lf 9224227824150620029098) (lf 8265060179407863906358) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1576312102422429726) (lf 1130534358420930582) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3211591) (lf 127552744636428) (lf 3211591) (lf 3211591))) (node (node (lf 12617678988) (lf 864791188308672552) (lf 12617678988) (lf 12617678988)) (node (lf 55531042021381) (lf 8486403099391829803072) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076870068535266394278) (lf 1130525563401519142) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 83571943833624) (lf 999881586957139990) (lf 83571943833624) (lf 83571943833624)))) (node (node (node (lf 4630585349) (lf 102263641948218) (lf 127555698212902) (lf 4630585349)) (node (lf 1400875) (lf 105564659515436) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 8486529211176512684116) (lf 130305886871749) (lf 130305886871749)) (node (lf 1153058410315284712) (lf 1130534362313244752) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 385041) (lf 1117018060974129252) (lf 127556502732868) (lf 385041)) (node (lf 1387137825643986964) (lf 1008918473160097844) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48933972254741) (lf 1130494775330652172) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244315) (lf 127555161096200) (lf 3244315) (lf 3244315))) (node (node (lf 12282159251) (lf 8265060162915189489688) (lf 12282159251) (lf 12282159251)) (node (lf 34638576148527) (lf 9150566945342316298294) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510223393) (lf 134701180551200) (lf 6510223393) (lf 6510223393)) (node (lf 3178841) (lf 747678907909849108) (lf 3178841) (lf 3178841))) (node (node (lf 14966579351) (lf 918839882200645672) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289221) (lf 9150566950839874437184) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630363545429098538) (lf 16845832368) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 10201653272) (lf 101166210138144) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 13221798021) (lf 954873081225707592) (lf 909820589123387434) (lf 13221798021)) (node (lf 164929764409356) (lf 954857686116761644) (lf 164929764409356) (lf 164929764409356)) (node (lf 6375989323) (lf 1117012562409242714) (lf 6375989323) (lf 6375989323)) (node (lf 1153058959936815292) (lf 6124985639985762959368) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1187857) (lf 837753097467265048) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 1117012562409111604) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332377) (lf 1130488178797658132) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162411) (lf 74772696842248) (lf 3162411) (lf 3162411))) (node (node (lf 101715094462601) (lf 8412724187497681911832) (lf 101715094462601) (lf 101715094462601)) (node (lf 21475368992) (lf 105565599039546) (lf 21475368992) (lf 21475368992)) (node (lf 15504007363) (lf 16845045792) (lf 15504007363) (lf 15504007363)) (node (lf 3539301) (lf 936830092259754004) (lf 3539301) (lf 3539301))) (node (node (lf 3422871587) (lf 116555346772008) (lf 3422871587) (lf 3422871587)) (node (lf 44535120453701) (lf 116561655005256) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040902862) (lf 138004682637422) (lf 16040902862) (lf 16040902862)) (node (lf 1008900883591462956) (lf 107756837699616) (lf 1008900883591462956) (lf 1008900883591462956)))) (node (node (node (lf 79791760605869320014209030) (lf 1117004866834595916) (lf 122057602613318) (lf 79791760605869320014209030)) (node (lf 6936768500368374268044) (lf 125355869110316) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436416017) (lf 1130480481410842632) (lf 5436416017) (lf 5436416017)) (node (lf 3514795) (lf 7231799291609604079624) (lf 3514795) (lf 3514795))) (node (node (lf 5570207763) (lf 918817891967991832) (lf 5570207763) (lf 5570207763)) (node (lf 136902151184537) (lf 8264979114614571089974) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245066907) (lf 1130494776001740822) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440955) (lf 1044925282898968588) (lf 3440955) (lf 3440955))) (node (node (lf 12550660251) (lf 1026915279751708712) (lf 12550660251) (lf 12550660251)) (node (lf 5033730115) (lf 9150539925943575281722) (lf 5033730115) (lf 5033730115)) (node (lf 130307766132901) (lf 1130525563267301412) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391859) (lf 882802294054748182) (lf 3391859) (lf 3391859))) (node (node (lf 55528357437477) (lf 15301640232) (lf 55528357437477) (lf 55528357437477)) (node (lf 114362699776136) (lf 8486457149184428113996) (lf 114362699776136) (lf 114362699776136)) (node (lf 2007219) (lf 1130514569895690302) (lf 2007219) (lf 2007219)) (node (lf 125351036878855) (lf 96768029818916) (lf 125351036878855) (lf 125351036878855)))))) (node (node (node (node (node (lf 548869) (lf 9329000500) (lf 101166076330020) (lf 548869)) (node (lf 55528894341157) (lf 16643981352) (lf 55528894341157) (lf 55528894341157)) (node (lf 50032947060803) (lf 8412697194487219961932) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056419) (lf 138004280098878) (lf 2056419) (lf 2056419))) (node (node (lf 900799099506311300) (lf 1026937272333533268) (lf 15570698328) (lf 900799099506311300)) (node (lf 8707709976289488437388) (lf 918834384642424884) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085556937) (lf 134699301470216) (lf 123709085556937) (lf 123709085556937)) (node (lf 3260681) (lf 738665108095631368) (lf 3260681) (lf 3260681))) (node (node (lf 14161191059) (lf 10200973336) (lf 14161191059) (lf 14161191059)) (node (lf 1116998273120780440) (lf 7379562420672666271798) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1126021967331803290) (lf 138001058545686) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3375425) (lf 855780695619387404) (lf 3375425) (lf 3375425))) (node (node (lf 120409073901723) (lf 102258474123304) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235326147) (lf 8412724206189379584058) (lf 15235326147) (lf 15235326147)) (node (lf 9003056068993060733092) (lf 138000521805862) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3449251) (lf 855785094336987158) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1204363) (lf 1026920779659116598) (lf 936845490657034278) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 819749697295401004) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 981897982089117834) (lf 8265123246295321624660) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712130743) (lf 16443572294) (lf 16712130743) (lf 16712130743))) (node (node (lf 9887797121270329483274) (lf 119856096428122) (lf 127557308973136) (lf 9887797121270329483274)) (node (lf 3557187603) (lf 1008911876090232884) (lf 3557187603) (lf 3557187603)) (node (lf 14295916691) (lf 134699301928968) (lf 14295916691) (lf 14295916691)) (node (lf 3195157) (lf 8781397851398063046664) (lf 3195157) (lf 3195157))) (node (node (lf 1237015) (lf 8265006119719660945432) (lf 1237015) (lf 1237015)) (node (lf 12685107373) (lf 8043735279319965663286) (lf 12685107373) (lf 12685107373)) (node (lf 15101321375) (lf 138000521707546) (lf 15101321375) (lf 15101321375)) (node (lf 3424585) (lf 792716007721582612) (lf 3424585) (lf 3424585))) (node (node (lf 6375612447) (lf 1026920777309929512) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853827) (lf 918839884214009920) (lf 117111478853827) (lf 117111478853827)) (node (lf 136904835915977) (lf 138001058709546) (lf 136904835915977) (lf 136904835915977)) (node (lf 918817895927611416) (lf 828753601236353050) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 4630683653) (lf 12483387450) (lf 936839987864404006) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 9150485875051465343020) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886822541) (lf 14227947604) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056411) (lf 134706148212846) (lf 2056411) (lf 2056411))) (node (node (lf 81605370723245044590002182) (lf 15436144742) (lf 127557308121158) (lf 81605370723245044590002182)) (node (lf 65425170161703) (lf 13690830900) (lf 65425170161703) (lf 65425170161703)) (node (lf 134154714497172) (lf 138001058463756) (lf 134154714497172) (lf 134154714497172)) (node (lf 3277089) (lf 936849886690279432) (lf 3277089) (lf 3277089))) (node (node (lf 13745439023113) (lf 8043735262827291246616) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691405471) (lf 9150593966940080570422) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101313232) (lf 16443113504) (lf 15101313232) (lf 15101313232)) (node (lf 3211615) (lf 96766956077076) (lf 3211615) (lf 3211615))) (node (node (lf 53330676293657) (lf 1116998268757737512) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412634141899923931268) (lf 8486529200181396406336) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307430383788) (lf 16845766726) (lf 130307430383788) (lf 130307430383788)) (node (lf 112159246352424) (lf 12349472800) (lf 112159246352424) (lf 112159246352424)))) (node (node (node (lf 581639) (lf 1035937874518523976) (lf 122058140155998) (lf 581639)) (node (lf 130304007577771) (lf 8486484153190006341676) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448523) (lf 125359358771296) (lf 14027448523) (lf 14027448523)) (node (lf 3162371) (lf 666607516339306504) (lf 3162371) (lf 3162371))) (node (node (lf 5435957257) (lf 6862963498122637312024) (lf 5435957257) (lf 5435957257)) (node (lf 105015642742935) (lf 15033172020) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287234073) (lf 134702523645972) (lf 53332287234073) (lf 53332287234073)) (node (lf 3440941) (lf 1044949471886704648) (lf 3440941) (lf 3440941))) (node (node (lf 828746454143238280) (lf 126454038577176) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 141300197744817) (lf 8486403096093294919738) (lf 141300197744817) (lf 141300197744817)) (node (lf 195719848542276) (lf 1130496975964553252) (lf 195719848542276) (lf 195719848542276)) (node (lf 3391851) (lf 738672804677025814) (lf 3391851) (lf 3391851))) (node (node (lf 11476983971) (lf 1035947767908483112) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964745) (lf 9150593976835685220424) (lf 48933166964745) (lf 48933166964745)) (node (lf 3014736) (lf 16845832262) (lf 3014736) (lf 3014736)) (node (lf 1116987274648551468) (lf 127557308121120) (lf 1116987274648551468) (lf 1116987274648551468))))) (node (node (node (node (lf 548883) (lf 1105972) (lf 7453367401470543560740) (lf 548883)) (node (lf 125355869642914) (lf 954857684640104492) (lf 125355869642914) (lf 125355869642914)) (node (lf 99739700883462732043010058) (lf 119860458373196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859763) (lf 1130517868833275972) (lf 1859763) (lf 1859763))) (node (node (lf 106507) (lf 116555346771979) (lf 127556101013566) (lf 106507)) (node (lf 4228243495) (lf 1026920777309929524) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322191048) (lf 1130496974085505032) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3195149) (lf 74772696530952) (lf 3195149) (lf 3195149))) (node (node (lf 14161240211) (lf 8043600154838469885976) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814629418) (lf 105565330604086) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 745549) (lf 137998776188950) (lf 745549) (lf 745549)) (node (lf 3522881) (lf 101164465569804) (lf 3522881) (lf 3522881))) (node (node (lf 12684845205) (lf 116553870114856) (lf 12684845205) (lf 12684845205)) (node (lf 1613893) (lf 1035930175990972474) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 1130507971215212582) (lf 61029808136231) (lf 61029808136231)) (node (lf 3187075) (lf 127555698081814) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 1116992772475125814) (lf 855785095410728998) (lf 1597587)) (node (lf 126455045701766) (lf 8412553061706957799468) (lf 126455045701766) (lf 126455045701766)) (node (lf 42336231399437) (lf 9150566961834990714964) (lf 42336231399437) (lf 42336231399437)) (node (lf 2039929) (lf 138002265997386) (lf 2039929) (lf 2039929))) (node (node (lf 11610988677) (lf 14630871130) (lf 882809985267433534) (lf 11610988677)) (node (lf 12282388627) (lf 918844280247222324) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 138004279656456) (lf 14698569923) (lf 14698569923)) (node (lf 3211543) (lf 101166882029576) (lf 3211543) (lf 3211543))) (node (node (lf 10256632915856673923078) (lf 7822320290746845429784) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1548461) (lf 954863183674900534) (lf 1548461) (lf 1548461)) (node (lf 1843297) (lf 137999044624410) (lf 1843297) (lf 1843297)) (node (lf 3178833) (lf 127553281196052) (lf 3178833) (lf 3178833))) (node (node (lf 4228112407) (lf 954865381221548072) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 8265096213702441074752) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108541542600) (lf 1130514568553513002) (lf 128108541542600) (lf 128108541542600)) (node (lf 1008889888743620632) (lf 127553684160538) (lf 1008889888743620632) (lf 1008889888743620632)))) (node (node (node (lf 11074084997) (lf 954868683447631936) (lf 101166882308138) (lf 11074084997)) (node (lf 94569476931722) (lf 918828889097732140) (lf 94569476931722) (lf 94569476931722)) (node (lf 1062963875027648652) (lf 9150593986731289870426) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056381) (lf 828739306377019400) (lf 2056381) (lf 2056381))) (node (node (lf 1695889) (lf 136348770959466) (lf 999913472794493008) (lf 1695889)) (node (lf 11437512780695877238806) (lf 1035944469373550644) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14899888278) (lf 1130514566540247052) (lf 14899888278) (lf 14899888278)) (node (lf 3227943) (lf 882780298453483528) (lf 3227943) (lf 3227943))) (node (node (lf 48929945346057) (lf 954846691000483864) (lf 48929945346057) (lf 48929945346057)) (node (lf 105565935583414) (lf 125356540198966) (lf 105565935583414) (lf 105565935583414)) (node (lf 1859683) (lf 138001460477984) (lf 1859683) (lf 1859683)) (node (lf 3342687) (lf 7674728321559367811092) (lf 3342687) (lf 3342687))) (node (node (lf 10625756967207516225560) (lf 981896874993221672) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 56630151028807) (lf 12885770304) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449960495) (lf 138002669371472) (lf 7449960495) (lf 7449960495)) (node (lf 125351036780551) (lf 15570698272) (lf 125351036780551) (lf 125351036780551)))) (node (node (node (lf 1122313) (lf 13422878792) (lf 104465416372286) (lf 1122313)) (node (lf 103915728511141) (lf 8412724198492798189612) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714443) (lf 1035953265735155812) (lf 16040714443) (lf 16040714443)) (node (lf 3252619) (lf 8191020976244990836744) (lf 3252619) (lf 3252619))) (node (node (lf 14026940557) (lf 8043555118842196099096) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925142) (lf 126450951569460) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691792317210304249880) (lf 137998641971220) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3391797) (lf 675616914617319436) (lf 3391797) (lf 3391797))) (node (node (lf 50029859659795) (lf 94561490010152) (lf 50029859659795) (lf 50029859659795)) (node (lf 9445602264933595545776) (lf 918836585679126586) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 195719848296484) (lf 138001058660388) (lf 195719848296484) (lf 195719848296484)) (node (lf 3375473) (lf 82469277925398) (lf 3375473) (lf 3375473))) (node (node (lf 15235113123) (lf 1026943867054456872) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852041) (lf 126457259802696) (lf 48933703852041) (lf 48933703852041)) (node (lf 811059) (lf 16443179096) (lf 811059) (lf 811059)) (node (lf 100064618266676) (lf 7674611236765148987428) (lf 100064618266676) (lf 100064618266676))))) (node (node (node (node (lf 1138821) (lf 918834388870463542) (lf 936838888352776228) (lf 1138821)) (node (lf 125355869642884) (lf 1035922479140732972) (lf 125355869642884) (lf 125355869642884)) (node (lf 120410416455883) (lf 123158993305676) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007269) (lf 134705745264708) (lf 2007269) (lf 2007269))) (node (node (lf 1155211) (lf 14228185172) (lf 127556503666756) (lf 1155211)) (node (lf 105564995944592) (lf 900822184887795764) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229322158224) (lf 138001058430984) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3326221) (lf 1044925282630533128) (lf 3326221) (lf 3326221))) (node (node (lf 10268876947) (lf 7527109335172172431384) (lf 10268876947) (lf 10268876947)) (node (lf 105015911276699) (lf 9150485880549023481910) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 1130525562327777302) (lf 1826911) (lf 1826911)) (node (lf 3227973) (lf 7453367388276404027404) (lf 3227973) (lf 3227973))) (node (node (lf 12617728148) (lf 126450682724392) (lf 12617728148) (lf 12617728148)) (node (lf 55530505183301) (lf 7527172407557188288576) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526567) (lf 1130517866820010022) (lf 131407143526567) (lf 131407143526567)) (node (lf 83571943604235) (lf 1044942875756363798) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 872488965) (lf 981886982408585274) (lf 936849888703545382) (lf 872488965)) (node (lf 162730472685604) (lf 7822284272944942678060) (lf 162730472685604) (lf 162730472685604)) (node (lf 5167947789) (lf 1008922871877861460) (lf 5167947789) (lf 5167947789)) (node (lf 25233924184) (lf 1130525566220091472) (lf 25233924184) (lf 25233924184))) (node (node (lf 7527046280383705464964) (lf 15033171979) (lf 127556100227134) (lf 7527046280383705464964)) (node (lf 169328347856932) (lf 13422362676) (lf 169328347856932) (lf 169328347856932)) (node (lf 46734814781461) (lf 137998104789004) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326231) (lf 909823890879496200) (lf 3326231) (lf 3326231))) (node (node (lf 100615985504407) (lf 9150485864056349065240) (lf 100615985504407) (lf 100615985504407)) (node (lf 35738356244511) (lf 8412697182392592056374) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332689952801) (lf 1130525562596212762) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473749) (lf 792724803814735892) (lf 3473749) (lf 3473749))) (node (node (lf 12819095707) (lf 102261695397928) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853765) (lf 9150539929242110165056) (lf 117111478853765) (lf 117111478853765)) (node (lf 61030076801067) (lf 134705745051690) (lf 61030076801067) (lf 61030076801067)) (node (lf 83571944275992) (lf 90164651393056) (lf 83571944275992) (lf 83571944275992)))) (node (node (node (lf 13221601413) (lf 12886007872) (lf 7453367404769078444074) (lf 13221601413)) (node (lf 1417261) (lf 8265096202707324796972) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 125358956118106) (lf 6376005711) (lf 6376005711)) (node (lf 2007277) (lf 5682263782215928414216) (lf 2007277) (lf 2007277))) (node (node (lf 1695879) (lf 16643981323) (lf 1695879) (lf 1695879)) (node (lf 105015777091751) (lf 1008926169741606964) (lf 105015777091751) (lf 105015777091751)) (node (lf 135254830104726) (lf 134705744805900) (lf 135254830104726) (lf 135254830104726)) (node (lf 3424553) (lf 1044942874816839688) (lf 3424553) (lf 3424553))) (node (node (lf 48930482233353) (lf 981868288764755992) (lf 48930482233353) (lf 48930482233353)) (node (lf 1581121) (lf 136351656640566) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 138002265882656) (lf 15504023779) (lf 15504023779)) (node (lf 3391845) (lf 81369766608916) (lf 3391845) (lf 3391845))) (node (node (lf 2617548835) (lf 981901273039798312) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106405347334) (lf 8265096218100487585864) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1958118) (lf 16443572400) (lf 1958118) (lf 1958118)) (node (lf 1105960) (lf 12348751904) (lf 1105960) (lf 1105960)))) (node (node (node (lf 79790579942186610048679940) (lf 1035940073541779532) (lf 127556503601220) (lf 79790579942186610048679940)) (node (lf 130304007577741) (lf 8486529189186280128556) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436448841) (lf 15435907174) (lf 5436448841) (lf 5436448841)) (node (lf 3350935) (lf 6124994647185017716744) (lf 3350935) (lf 3350935))) (node (node (lf 1204243) (lf 9150359763266782461976) (lf 1204243) (lf 1204243)) (node (lf 106115288719513) (lf 7527109351664846848054) (lf 106115288719513) (lf 106115288719513)) (node (lf 6107586587) (lf 137998775877654) (lf 6107586587) (lf 6107586587)) (node (lf 3359031) (lf 127552744325132) (lf 3359031) (lf 3359031))) (node (node (lf 10404368998033136959498) (lf 954857684640038952) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1153027620096901296) (lf 8412670162993851039802) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 130307497681093) (lf 1130514568150859812) (lf 130307497681093) (lf 130307497681093)) (node (lf 3482023) (lf 828753600967917590) (lf 3482023) (lf 3482023))) (node (node (lf 55528894275619) (lf 1035953265466703912) (lf 55528894275619) (lf 55528894275619)) (node (lf 128106595131529) (lf 8043735291414593568844) (lf 128106595131529) (lf 128106595131529)) (node (lf 2056437) (lf 138004682702958) (lf 2056437) (lf 2056437)) (node (lf 119855827861556) (lf 96768029671460) (lf 119855827861556) (lf 119855827861556))))) (node (node (node (node (lf 1138823) (lf 981884783653765174) (lf 855780697364217894) (lf 1138823)) (node (lf 56628540153895) (lf 7527091331768779194412) (lf 56628540153895) (lf 56628540153895)) (node (lf 8043708269824413548682) (lf 126457528238156) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121147447) (lf 138002668585030) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155085) (lf 1026940570868416602) (lf 130854232637510) (lf 1155085)) (node (lf 12886352016) (lf 1035930175722176564) (lf 12886352016) (lf 12886352016)) (node (lf 12470404363979179180050) (lf 134699301781512) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3260687) (lf 747672309632122888) (lf 3260687) (lf 3260687))) (node (node (lf 14295441557) (lf 8412553050711841521688) (lf 14295441557) (lf 14295441557)) (node (lf 9224227824150620029082) (lf 8412634131997808754742) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101321435) (lf 137999044313114) (lf 15101321435) (lf 15101321435)) (node (lf 3227975) (lf 127552744783884) (lf 3227975) (lf 3227975))) (node (node (lf 1302559) (lf 918834384642424872) (lf 1302559) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 900825485704495168) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108013067185963174) (lf 138004279902246) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 819738704125280280) (lf 936831191771381782) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 1409392645) (lf 102261695397899) (lf 1071957877524906022) (lf 1409392645)) (node (lf 58827026571307) (lf 7527172396562072010796) (lf 58827026571307) (lf 58827026571307)) (node (lf 112713566560397) (lf 9150611997831264501844) (lf 112713566560397) (lf 112713566560397)) (node (lf 9445854497302812360888) (lf 16443572312) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 647185) (lf 15301927012) (lf 936856480538820676) (lf 647185)) (node (lf 169328347742228) (lf 1026932871938015284) (lf 169328347742228) (lf 169328347742228)) (node (lf 5704818709) (lf 1130496974353940492) (lf 5704818709) (lf 5704818709)) (node (lf 3277083) (lf 1071953477465128968) (lf 3277083) (lf 3277083))) (node (node (lf 12282224791) (lf 8412634115505134338072) (lf 12282224791) (lf 12282224791)) (node (lf 96111964126363120197550110) (lf 119858981978166) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332287299617) (lf 137999715434528) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227993) (lf 7453250299084138692628) (lf 3227993) (lf 3227993))) (node (node (lf 14966841503) (lf 954868679756480552) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311429) (lf 119859653066816) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630361895557480490) (lf 134702926528574) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 10200743947) (lf 91264163037216) (lf 10200743947) (lf 10200743947)))) (node (node (node (lf 1105927) (lf 981894678989979720) (lf 107764488994884) (lf 1105927)) (node (lf 1351104630041640972) (lf 9150539918246993887276) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731147) (lf 14630600794) (lf 7449731147) (lf 7449731147)) (node (lf 17249018081) (lf 792714907404632072) (lf 17249018081) (lf 17249018081))) (node (node (lf 1140957193) (lf 954846689523728408) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669479) (lf 14630469684) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426865737) (lf 137998641659924) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195179) (lf 127552476200968) (lf 3195179) (lf 3195179))) (node (node (lf 101715094446217) (lf 8486511163792654336024) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691421881) (lf 7527172404258653405242) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007331) (lf 138003608223776) (lf 15504007331) (lf 15504007331)) (node (lf 3359079) (lf 1044949472692011028) (lf 3359079) (lf 3359079))) (node (node (lf 11208532131) (lf 1117009263874179112) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 8412697192288196706376) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040902862) (lf 134702926594110) (lf 16040902862) (lf 16040902862)) (node (lf 1008900883859898412) (lf 127556502716448) (lf 1008900883859898412) (lf 1008900883859898412)))) (node (node (node (lf 110511187370117) (lf 1117004867103031372) (lf 15570698310) (lf 110511187370117)) (node (lf 8707709976289488486564) (lf 126455380754476) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553310987325458780586000) (lf 1103463281693196296) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3383707) (lf 675614715594063880) (lf 3383707) (lf 3383707))) (node (node (lf 1812127763) (lf 954846689523826712) (lf 1812127763) (lf 1812127763)) (node (lf 105565532897432) (lf 8412553067204515938358) (lf 105565532897432) (lf 105565532897432)) (node (lf 122610245001371) (lf 1130496975025029142) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473723) (lf 828753600296828940) (lf 3473723) (lf 3473723))) (node (node (lf 14698143899) (lf 94565113888808) (lf 14698143899) (lf 14698143899)) (node (lf 5570601027) (lf 116560715481146) (lf 5570601027) (lf 5570601027)) (node (lf 128108474179749) (lf 134705745002532) (lf 128108474179749) (lf 128108474179749)) (node (lf 3252619) (lf 96767090147350) (lf 3252619) (lf 3252619))) (node (node (lf 29139809902597) (lf 126450951569448) (lf 29139809902597) (lf 29139809902597)) (node (lf 127556839309448) (lf 954875278302806092) (lf 127556839309448) (lf 127556839309448)) (node (lf 2056439) (lf 1130517868430622782) (lf 2056439) (lf 2056439)) (node (lf 125353386082356) (lf 127555161325604) (lf 125353386082356) (lf 125353386082356)))))) (node (node (node (node (node (lf 155659) (lf 136348502523956) (lf 127555698196516) (lf 155659)) (node (lf 125905692565667) (lf 819749693805723692) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 8486484170782192386124) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056403) (lf 1130534361105285182) (lf 2056403) (lf 2056403))) (node (node (lf 900803497552822404) (lf 1026937272601968724) (lf 130853695766616) (lf 900803497552822404)) (node (lf 3154468903) (lf 954863182198259764) (lf 3154468903) (lf 3154468903)) (node (lf 114912724066449) (lf 137997836353544) (lf 114912724066449) (lf 114912724066449)) (node (lf 3293449) (lf 96766150311944) (lf 3293449) (lf 3293449))) (node (node (lf 10403111059) (lf 7379517368183718068248) (lf 10403111059) (lf 10403111059)) (node (lf 136352328261784) (lf 7822284278442500816950) (lf 136352328261784) (lf 136352328261784)) (node (lf 1126020317460381850) (lf 1130507970141470742) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3408193) (lf 96766419058700) (lf 3408193) (lf 3408193))) (node (node (lf 120409073868947) (lf 105557411659816) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161633475) (lf 9150593969139103825978) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 134702523793446) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473785) (lf 101165136658454) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1335435) (lf 1035927978913873974) (lf 96768164036646) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 100067101294636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 8412697198885266473044) (lf 1679437) (lf 1679437)) (node (lf 2023655) (lf 16846225478) (lf 2023655) (lf 2023655))) (node (node (lf 9731940485) (lf 1117012563684425818) (lf 15570763864) (lf 9731940485)) (node (lf 3959873587) (lf 1026926274868150324) (lf 3959873587) (lf 3959873587)) (node (lf 1794259) (lf 137997836812296) (lf 1794259) (lf 1794259)) (node (lf 3227925) (lf 792727002032717832) (lf 3227925) (lf 3227925))) (node (node (lf 84022336846697872777953286) (lf 8412580072309605793816) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1548475) (lf 8265096208204882935862) (lf 1548475) (lf 1548475)) (node (lf 14967070927) (lf 138001058578458) (lf 14967070927) (lf 14967070927)) (node (lf 3195211) (lf 675621313871790100) (lf 3195211) (lf 3195211))) (node (node (lf 2080595991) (lf 1116992771199516712) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 9150503900445091135552) (lf 125907571876035) (lf 125907571876035)) (node (lf 136904835899593) (lf 1130507971483648042) (lf 136904835899593) (lf 136904835899593)) (node (lf 954846692946640920) (lf 7453250302382673575962) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 4630814725) (lf 900825487650652224) (lf 1044949473899970598) (lf 4630814725)) (node (lf 90068884532267570048622602) (lf 109962706092076) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1062963875027697860) (lf 136353669906516) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056379) (lf 138004683096174) (lf 2056379) (lf 2056379))) (node (node (lf 1187979) (lf 15435874315) (lf 15569977414) (lf 1187979)) (node (lf 65425170161687) (lf 981901273039798324) (lf 65425170161687) (lf 65425170161687)) (node (lf 1098995421161226388) (lf 1130507969470382092) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326241) (lf 101164197281800) (lf 3326241) (lf 3326241))) (node (node (lf 48929945346069) (lf 8265096191712208519192) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691372703) (lf 123157516910646) (lf 106115691372703) (lf 106115691372703)) (node (lf 17181712606) (lf 16845766688) (lf 17181712606) (lf 17181712606)) (node (lf 3244383) (lf 127555161194516) (lf 3244383) (lf 3244383))) (node (node (lf 53330676293649) (lf 12885426216) (lf 53330676293649) (lf 53330676293649)) (node (lf 8412670170696942895236) (lf 1026926275271098432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1957999) (lf 134703731834954) (lf 1957999) (lf 1957999)) (node (lf 116557292929064) (lf 107763951239200) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 1122439) (lf 109960223342664) (lf 15570763952) (lf 1122439)) (node (lf 95119232770189) (lf 981879283881033772) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 126458870415456) (lf 14966989007) (lf 14966989007)) (node (lf 3187075) (lf 7453151213295266594824) (lf 3187075) (lf 3187075))) (node (node (lf 5436088337) (lf 7379472332187444281368) (lf 5436088337) (lf 5436088337)) (node (lf 135801968320663) (lf 1035953265466703924) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769369) (lf 138001058529300) (lf 66526963769369) (lf 66526963769369)) (node (lf 3457325) (lf 8781587002582412951560) (lf 3457325) (lf 3457325))) (node (node (lf 101165338640520) (lf 1116976278525526040) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115557171377) (lf 109963645616186) (lf 106115557171377) (lf 106115557171377)) (node (lf 195719848542244) (lf 134701986906148) (lf 195719848542244) (lf 195719848542244)) (node (lf 3441003) (lf 96767089836054) (lf 3441003) (lf 3441003))) (node (node (lf 12013854883) (lf 119853881704488) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852101) (lf 123158724870216) (lf 48933703852101) (lf 48933703852101)) (node (lf 974947) (lf 138002266783818) (lf 974947) (lf 974947)) (node (lf 1116987274916986924) (lf 15569977376) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 548899) (lf 425995) (lf 1044942876695887908) (lf 548899)) (node (lf 1026915284114751620) (lf 981879282806980652) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385855918090) (lf 8412724216084984234060) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1728691) (lf 134703328460868) (lf 1728691) (lf 1728691))) (node (node (lf 221195) (lf 116557561544788) (lf 107764488126532) (lf 221195)) (node (lf 7449468967) (lf 100062672109620) (lf 7449468967) (lf 7449468967)) (node (lf 8265082710607389065360) (lf 134701986676744) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3244301) (lf 127552475889672) (lf 3244301) (lf 3244301))) (node (node (lf 1220629) (lf 8264961083723387158552) (lf 1220629) (lf 1220629)) (node (lf 1414164371814629402) (lf 7822320307239519846454) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 794709) (lf 1130514567211335702) (lf 794709) (lf 794709)) (node (lf 3547567) (lf 101164465717260) (lf 3547567) (lf 3547567))) (node (node (lf 12684845197) (lf 119852807651368) (lf 12684845197) (lf 12684845197)) (node (lf 42336097181763) (lf 126456320278586) (lf 42336097181763) (lf 42336097181763)) (node (lf 13208400242012121219110) (lf 1130511269750145062) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3219847) (lf 855766397270605846) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597603) (lf 12214919222) (lf 882806693175001126) (lf 1597603)) (node (lf 1035927981061849222) (lf 837764095804915756) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5167996941) (lf 119860995244116) (lf 5167996941) (lf 5167996941)) (node (lf 206716307161176) (lf 1130525565817438282) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 13758472325) (lf 123152416636939) (lf 936853181466984510) (lf 13758472325)) (node (lf 12550824099) (lf 954873077803057204) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 1130534357481406472) (lf 14698569875) (lf 14698569875)) (node (lf 3227927) (lf 855780695350951944) (lf 3227927) (lf 3227927))) (node (node (lf 10256632915856606773254) (lf 8265042148516679974936) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564735) (lf 9150539923744552026166) (lf 1564735) (lf 1564735)) (node (lf 6510338081) (lf 1130514567479771162) (lf 6510338081) (lf 6510338081)) (node (lf 3244369) (lf 792723704303091732) (lf 3244369) (lf 3244369))) (node (node (lf 6375596055) (lf 1008908577555300392) (lf 6375596055) (lf 6375596055)) (node (lf 117111747322053) (lf 8412670166292385923136) (lf 117111747322053) (lf 117111747322053)) (node (lf 1117020816129425608) (lf 1130517867088445482) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 1026904284635267079) (lf 127553684307994) (lf 1026904284635267079) (lf 1026904284635267079)))) (node (node (node (lf 13221568645) (lf 981890281211904064) (lf 127555161374762) (lf 13221568645)) (node (lf 102266125508746) (lf 9150503889449974857772) (lf 102266125508746) (lf 102266125508746)) (node (lf 1695823) (lf 123159932829786) (lf 1695823) (lf 1695823)) (node (lf 2105589) (lf 7231754255613330292744) (lf 2105589) (lf 2105589))) (node (node (lf 1302667) (lf 1106026) (lf 127557308186704) (lf 1302667)) (node (lf 105015777091763) (lf 116555346772020) (lf 105015777091763) (lf 105015777091763)) (node (lf 135254830104726) (lf 1130517865075179532) (lf 135254830104726) (lf 135254830104726)) (node (lf 3260711) (lf 7453367386077380771848) (lf 3260711) (lf 3260711))) (node (node (lf 18143619751945) (lf 9150539907251877609496) (lf 18143619751945) (lf 18143619751945)) (node (lf 105565935583390) (lf 1035927976967716918) (lf 105565935583390) (lf 105565935583390)) (node (lf 6913040483) (lf 138001863180320) (lf 6913040483) (lf 6913040483)) (node (lf 3490145) (lf 882786896731209748) (lf 3490145) (lf 3490145))) (node (node (lf 87046201075363972919787536) (lf 1008918473160097832) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12027628456416746422278) (lf 136352327729216) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7449927759) (lf 16443113560) (lf 7449927759) (lf 7449927759)) (node (lf 136348502523944) (lf 104465953177632) (lf 136348502523944) (lf 136348502523944)))) (node (node (node (lf 40134925950981) (lf 13422362635) (lf 104465416519742) (lf 40134925950981)) (node (lf 97318390243469) (lf 1008900881645305900) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 126459138850916) (lf 16040845519) (lf 16040845519)) (node (lf 3260675) (lf 1044916486537379848) (lf 3260675) (lf 3260675))) (node (node (lf 11879456905) (lf 8264916047727113371672) (lf 11879456905) (lf 11879456905)) (node (lf 9076626847213796245654) (lf 15435874356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 1130514567077117972) (lf 1794139) (lf 1794139)) (node (lf 3424565) (lf 6272586616372495335436) (lf 3424565) (lf 3424565))) (node (node (lf 50031738740763) (lf 819749693805658152) (lf 50031738740763) (lf 50031738740763)) (node (lf 1153027620231151800) (lf 9150503897146556252218) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 130307766132963) (lf 1130507971080994852) (lf 130307766132963) (lf 130307766132963)) (node (lf 3408241) (lf 792723704437309462) (lf 3408241) (lf 3408241))) (node (node (lf 8338730055520019054755) (lf 123152416636968) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12101460473106039078920) (lf 1117002666804592712) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 679987) (lf 16845832280) (lf 679987) (lf 679987)) (node (lf 109960223064116) (lf 101166882258980) (lf 109960223064116) (lf 109960223064116))))) (node (node (node (node (lf 1204357) (lf 954863185621057590) (lf 1071984265669754916) (lf 1204357)) (node (lf 1368103) (lf 1116987273641361452) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 8486529206778466173004) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007253) (lf 138004280148036) (lf 2007253) (lf 2007253))) (node (node (lf 1269899) (lf 14227767307) (lf 114361557975110) (lf 1269899)) (node (lf 12886352044) (lf 954865381221548084) (lf 12886352044) (lf 12886352044)) (node (lf 1008921229187940496) (lf 1130507969201946632) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3162383) (lf 792724803009429512) (lf 3162383) (lf 3162383))) (node (node (lf 117108257235091) (lf 7822257240352062128152) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911211163) (lf 109963377180726) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913153249393756454942) (lf 134705744887830) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3342661) (lf 1044942875085275148) (lf 3342661) (lf 3342661))) (node (node (lf 12617728140) (lf 136347495333928) (lf 12617728140) (lf 12617728140)) (node (lf 55531042054213) (lf 7822320312737077985344) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941351) (lf 134701315194918) (lf 135805726941351) (lf 135805726941351)) (node (lf 774702707851493400) (lf 936831191234428950) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 1409359877) (lf 981886982677020730) (lf 101166210547750) (lf 1409359877)) (node (lf 162730472685576) (lf 8412580083304722071596) (lf 162730472685576) (lf 162730472685576)) (node (lf 114912724082885) (lf 9150593983432754987092) (lf 114912724082885) (lf 114912724082885)) (node (lf 141303956300009) (lf 134705745363024) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 139275) (lf 1035953267681312868) (lf 936856480001867844) (lf 139275)) (node (lf 169328347856916) (lf 954875276826345524) (lf 169328347856916) (lf 169328347856916)) (node (lf 5973385285) (lf 1103472078054785036) (lf 5973385285) (lf 5973385285)) (node (lf 3162395) (lf 936845488643768328) (lf 3162395) (lf 3162395))) (node (node (lf 10671562903) (lf 109961363914776) (lf 10671562903) (lf 10671562903)) (node (lf 35738356211759) (lf 8486484158687564480566) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510288977) (lf 138004279803930) (lf 6510288977) (lf 6510288977)) (node (lf 3490133) (lf 828753600833699860) (lf 3490133) (lf 3490133))) (node (node (lf 14966579355) (lf 12482723880) (lf 14966579355) (lf 14966579355)) (node (lf 125907571875973) (lf 116561118134336) (lf 125907571875973) (lf 125907571875973)) (node (lf 61030076604459) (lf 1130534359763107882) (lf 61030076604459) (lf 61030076604459)) (node (lf 83572212711448) (lf 90165859352608) (lf 83572212711448) (lf 83572212711448)))) (node (node (node (lf 11074183301) (lf 12885426187) (lf 7674728333653995716650) (lf 11074183301)) (node (lf 24741897609229) (lf 8412670155297269645356) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 1035947768177016922) (lf 7449747535) (lf 7449747535)) (node (lf 2007229) (lf 666607513789169672) (lf 2007229) (lf 2007229))) (node (node (lf 1695903) (lf 774702701744554008) (lf 1695903) (lf 1695903)) (node (lf 105015777091735) (lf 1026940568519524404) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332425) (lf 1130534357749841932) (lf 53332287332425) (lf 53332287332425)) (node (lf 3457321) (lf 8781532959386884407304) (lf 3457321) (lf 3457321))) (node (node (lf 84122774184073) (lf 9150566928849641881624) (lf 84122774184073) (lf 84122774184073)) (node (lf 21475369022) (lf 7379562422871689527354) (lf 21475369022) (lf 21475369022)) (node (lf 15369789635) (lf 138002668584992) (lf 15369789635) (lf 15369789635)) (node (lf 3424613) (lf 999880487445512212) (lf 3424613) (lf 3424613))) (node (node (lf 2885984291) (lf 1008922871206674472) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106338197510) (lf 954873079279550536) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040902862) (lf 16846225584) (lf 16040902862) (lf 16040902862)) (node (lf 327691) (lf 15570763808) (lf 327691) (lf 327691)))) (node (node (node (lf 79791760533807327459983364) (lf 112157300195339) (lf 114361021104198) (lf 79791760533807327459983364)) (node (lf 103915460010125) (lf 1026915280154820652) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223437) (lf 136354877866086) (lf 6510223437) (lf 6510223437)) (node (lf 3449251) (lf 792716006916276232) (lf 3449251) (lf 3449251))) (node (node (lf 1543675923) (lf 94568200896536) (lf 1543675923) (lf 1543675923)) (node (lf 136902151184567) (lf 7822257256844736544822) (lf 136902151184567) (lf 136902151184567)) (node (lf 6107521051) (lf 1103472078725873686) (lf 6107521051) (lf 6107521051)) (node (lf 3359035) (lf 792723703766220812) (lf 3359035) (lf 3359035))) (node (node (lf 10404369013426501148682) (lf 981879282806915112) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1597507) (lf 8486457139288823463994) (lf 1597507) (lf 1597507)) (node (lf 125909316706469) (lf 1103496268921569316) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539313) (lf 747680007421476886) (lf 3539313) (lf 3539313))) (node (node (lf 29140078370853) (lf 125351439925288) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107132035209) (lf 8265096220299510841420) (lf 128107132035209) (lf 128107132035209)) (node (lf 2007267) (lf 1130511271360757822) (lf 2007267) (lf 2007267)) (node (lf 123154362794036) (lf 909823892758544420) (lf 123154362794036) (lf 123154362794036))))) (node (node (node (node (lf 1204359) (lf 1008906378532012039) (lf 882802295128490022) (lf 1204359)) (node (lf 30239724199971) (lf 7822239236948668891180) (lf 30239724199971) (lf 30239724199971)) (node (lf 927853687049044106) (lf 1117004865827848268) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7986798647) (lf 16442392646) (lf 7986798647) (lf 7986798647))) (node (node (lf 9887652990688889487364) (lf 1026940571136852058) (lf 111063023157322) (lf 9887652990688889487364)) (node (lf 1466419) (lf 12482723892) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 137997836664840) (lf 1745107) (lf 1745107)) (node (lf 3293455) (lf 7674593206973476683784) (lf 3293455) (lf 3293455))) (node (node (lf 117108257235077) (lf 102264782405656) (lf 117108257235077) (lf 117108257235077)) (node (lf 9224227824150619963546) (lf 8486421108292781178934) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123710025195727) (lf 1130493676758532122) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260743) (lf 675621310113693716) (lf 3260743) (lf 3260743))) (node (node (lf 2214846491) (lf 954863182198259752) (lf 2214846491) (lf 2214846491)) (node (lf 97926681079912863791333380) (lf 109964048269376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365720846502) (lf 1130534359494672422) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 837753102634795032) (lf 1044949472826228758) (lf 837753102634795032) (lf 837753102634795032)))) (node (node (node (lf 2483134469) (lf 102263910383674) (lf 936839987327451174) (lf 2483134469)) (node (lf 58827831877675) (lf 7822320301741961707564) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323589) (lf 125358553464916) (lf 130306155323589) (lf 130306155323589)) (node (lf 1153058410315284664) (lf 16846225496) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 253963) (lf 15301640203) (lf 127556502880324) (lf 253963)) (node (lf 1499191) (lf 1035940071326974004) (lf 1499191) (lf 1499191)) (node (lf 12544182333624451366932) (lf 134701986709516) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3178785) (lf 855785093397463048) (lf 3178785) (lf 3178785))) (node (node (lf 6715326495144419672198) (lf 8486421091800106762264) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11732417495893935505438) (lf 8412724203990356328502) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 12986944728738332016672) (lf 134701314785312) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3277145) (lf 882802293920530452) (lf 3277145) (lf 3277145))) (node (node (lf 999903581552459926) (lf 1008911876090232872) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125908377182341) (lf 8412724209487914467392) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676941) (lf 138001461411902) (lf 15906676941) (lf 15906676941)) (node (lf 94567328481320) (lf 91265370996768) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 73735) (lf 1008916276754251848) (lf 12349472838) (lf 73735)) (node (lf 164929764360204) (lf 116559775957036) (lf 164929764360204) (lf 164929764360204)) (node (lf 6375989319) (lf 136354072559706) (lf 6375989319) (lf 6375989319)) (node (lf 17249018049) (lf 828743704423596040) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214731789) (lf 1026904284635398168) (lf 2214731789) (lf 2214731789)) (node (lf 135802102669463) (lf 1026943867054456884) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972287513) (lf 1103472078591655956) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244331) (lf 909801897425715208) (lf 3244331) (lf 3244331))) (node (node (lf 828746454143238280) (lf 9150593950447406153752) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115691421873) (lf 7822320309438543102010) (lf 106115691421873) (lf 106115691421873)) (node (lf 1035953273856082082) (lf 16443572256) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424615) (lf 999880487445659668) (lf 3424615) (lf 3424615))) (node (node (lf 11476967587) (lf 14227767336) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 119860189937736) (lf 40136939708425) (lf 40136939708425)) (node (lf 24696963152) (lf 138001461477438) (lf 24696963152) (lf 24696963152)) (node (lf 1026915279751708679) (lf 114354578571296) (lf 1026915279751708679) (lf 1026915279751708679)))) (node (node (node (lf 110511187435657) (lf 13690830855) (lf 114361021169744) (lf 110511187435657)) (node (lf 8707655931444491223180) (lf 11543593004) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858317001) (lf 1130484879457419272) (lf 114912858317001) (lf 114912858317001)) (node (lf 3178761) (lf 7674521149379438624776) (lf 3178761) (lf 3178761))) (node (node (lf 10134659219) (lf 981868287690702872) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 837769593363054646) (lf 136352328261814) (lf 136352328261814)) (node (lf 120410684874907) (lf 134701986791446) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244351) (lf 747674508655378444) (lf 3244351) (lf 3244351))) (node (node (lf 12550627475) (lf 1116987273641295912) (lf 12550627475) (lf 12550627475)) (node (lf 5033746499) (lf 8486484160886587736122) (lf 5033746499) (lf 5033746499)) (node (lf 130307497435301) (lf 1130534359360454692) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375481) (lf 96767090294806) (lf 3375481) (lf 3375481))) (node (node (lf 55528894308389) (lf 15435874344) (lf 55528894308389) (lf 55528894308389)) (node (lf 127557309112456) (lf 9150539935839179931724) (lf 127557309112456) (lf 127557309112456)) (node (lf 2023651) (lf 134702925807678) (lf 2023651) (lf 2023651)) (node (lf 125351036878859) (lf 882806693040783396) (lf 125351036878859) (lf 125351036878859)))))))
set_option maxRecDepth 524288 in
private def p36051 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdfc0085255a4920d4a929c101232d49460ee820aa497191c925524f819a1762926c053032d45ce323917324970d4c17a834ea48701a40dc9242a493035c2ec5247889e1762922cd550342343a921c2d7027d44ee151913aa42b4854679819f19e949060ce8d43033e0684691821519f948fe2db8d548db71e3436d523d8bfa48b491dc60709a148e60748080a46f486c6868035029201d291ac6450842486c2138035014148ce0ec858d044d475e06291d722fd48c667e8ce1191a48be0a28126a45b191c0dc82d706a548ae0ad8080a4531b0c913c77d0d0548960308128a44716dc6c951d380c2474a90fc0f501fa487a89dc2b522760c3a910c7930ded487e8cb8d20a43b035c1a9521b8c8a026c2108ccb0872387290cc2b5242f453c31852158342069c68e46ed8dda0ad2909cd930b1a386a346c78f0d194846690920f8b1a34b28c4c5670be246243a9520d8b923172905c78f0db9475e8eb86cca413018c8fa5207833e031405092058d2e1e3434552038c8e2e3a8e7c64d0092012c0cc4667806a19cc03c82230cfe003c333871907a1461623291848d9311742308e1a8ceb1c8c06286750d4119ce36486d10cce19cc33f8721239d480634d80c48cdb031434b869b0cce19b433f871d239f473c03c51ff818a0f4434d91fd8efa1c728fdc6d10e961c828fcc06300ca36428fbc1d304a547d60ec8222a3e737148f8c58d23dd461604a8645230947be1bf83d6a3db16341e851eb8056094a8f4c0630c8e08848bf81d304a6368a8f3c4611b8947962db837f09f2104210ac0970429478e3578126a3c301d400081268d7b0134886420184021af46dd51df809602028d9c09b08ca036235ec64d0c8e0b548d98352840301ac35e81dd040147768ec80c4a3ab475406251db8efa1aba8ecc6af23af1df434d51d58d3a446409351d3818a1a6c33686af025d47460d381ab1a29473e00283d0a39b023c0488d22a397014c1054a138f1a1aaa35ec6bd00d6080611582d51b7507f60ff8a1883f307e410081fd14254726062917ba2f619fa8e3c06b05aa08aa35ec64d0c9602548e2827d1bea191400c802f2392032c06b819d037a02d421284271b4600ac8cb8091238e34946e98dc901fa118c27c85b7081e1af40ba51c98c9a1924323834f06a60b541ba51c78c8e471c1a982d505ca34128e3c1b91a0135c66b88c8907be35ca8e2c64703ca094a8e1c64706c20b541a651c1809202048dfc15b09a146f61aa82bf0699463e8c786c8a377069c09351b98cce1aac09451b78f1a1b228dac067010146ce0da8196a3631e3c35c51ad813246b28d7c285235b077c1295103884e191421e84391c52386471d806508a60de41ed91a91c8611ac295852d220546ae3c68718a353114c03281ab234f031434d91a58cda1c741e7472b8d721e3c34c46bd8d7a1dac39551a38cce468635f81caa33703f4030919aa2d31934324864722d1467e323834f01b20d5422781c9018a45ec35f51778c1217f4034806b05de45da8cec0c523371a6c8ccc66d0d5e04a28cbc1b522bd46563268194a327049c03a91918d56463e3c6867ea31b1b048c5c78f0d4946263c98778a30f0264127518588721082889c09b2225460e33986d08ecb1e443b2517d8da20314339869e842b191c322917c841b083400c8214a303025c8be517f83b208828bec107031145ee3c68696a2f3117c71451778c8e034c1a94df59bea191c8bac35322e706f40dc91718c0e44028b7c0cb06a545b6035916b83ba08aa043c067010d1dce03581dd045919e633c8772a2d303bc1ba834ea2cf192c30285f5009a013c2c351658036458e017820aa2c3013c87b4df59bea456a8afc6470c8a457604b81889beb0b5c6fa515b8c0e17f426851598c2e0ebc261467d861e1bdc33e877f0c6144ee89d86f6a2af185c31f41e783ce07a430851558656125a8a9c6130b4a18ea33dc67b0f11454609c82ee815702ac2265135a26a1bda8a7c781229b1e4437646778f0619dc3848356a297043c15b51498c4a184c32f82f70c7d451e88a80308e0b19f438251458a1e295a8a1c3590596450638286f58f261bd289fc21d208944f630b849f023a131289dc7930dd544e615082b6a26f015c10751358f261dfa899c647063a0c7c157824ca2631e1437744978156065a0e1c1c306b5123624680cd092d44be00b802d078544b60f081df224544ae89191298132077c126512780ce03bc04046438cba190a892c65d0b650c8632383250641448e3238320a243188c320511f8652196a88ec3e11db9446e38f91198ed61ac288bc0d101aa00c288ac1e103c61842889c46b08494446311863aa21f11bc06c47438f1a1d0a886c06707ee0212885c467092944263238b90a20f019c0778084a20b019c1fa8084a2070f3c23e87190f1a1cb2880c5fd099d134e2698601099943fe324854aa1fb150432d50fb994213e465450f98cc2196a879c09b070243ca87bc06701e20fcc04250f580ce03c41f98082a1e710dc232841ca1e318742738632a1df170c30385f921db0cb432d50eb8c0e17e4874c32b0cb5439e318856721cb1e043aac7910ea9438e2e1865aa1c3041486fc10d03294376241848b01b1436e30586010456167286cc61d0c65435e25184a5006143562e585cd0189434e15383310619434623a84791825) (ReplayFast.packedGroup 6 0x4940df85150292038c02f80770072359496052d786aa191c54782bf069a0524944819d00be34846c6808f01fa0cc495ec1732333466435d5163806a027a6b8d289019635c414e8d249c1b36dc9528d7e951f0d54944864d032e4b5c5478d71811e1934944819700be05240ce8a8f25321aac3c6867f0d621dac3678e0d04661abc3be86bb01fa35c40ba817309f2359495d8dd3047606f49544d65a55e233c6bd8d65037a4af46b74e0d8292038c0ce80d700be464c03a8287051e000c01c92bb044a4abc2c585dd1b6d2a3e0a480e3251206745479193050e34949578d22951f4a241198a8e9ae305240ce805f1ae21dac358812c9ae3052407186851c1a35c2547ca8f1a49383634e864d2512065c071819d01ae033c02f86450c8e00ec8b18421230a10f40598e0b1c1a093c2298da9050e03128b1c03922c535c63269289032e065402f806d00ea01dc1198d7122c735d44678dc89ae3014406b80cf0c8a1084212843d1ae202cc8b152d78c9a4a240cb814901c604940ce80d7019e017c3228d21011e03f494c86ab0d621abc3c6876b0efa19fc34e86bb02e605d496b8d930842461421e8d911b2a363c1f1803b00ed4b5e047819d0c1217f427c8d9b037a0bcc6c6926d0666102406252d5813e32ea969c2891b7d4b461488db6a59f0f7c1e852cd8b1608b28fbc3550539478606b85930bb945fe067864722fe08848fb8d42a327017c8f0874b0da2088400580032325478602f86870d664782965c46322f14b263228b3ca58f017c0a4812ca58b350c9528d3ca5871dac36281c8a58336fc1618d00a57f191c93352bd81fa069c048830b058605cc94c91db0d751b863a586e09bdf05546f752bb8c8e35a48d68da2a54b077c95252b9884a372238ac77d0e294ade0ef8280a56b03fc92152b38e061c8a958c36105394abe04a864704c6093a902d2050189099e0298267255b077c10552ab8d320312395c0c50e5605ca954cda3061636fa953c09923894a96323809904c20942951d22903914a8616a8370a38f07748e3529f861605ca94ec05f01ba027c03b929ba44e1a3a94cc0fd024d4a5e32381b5069d4a5604882428ddb1e44376524ba2be04040cd4d3380ae014c0cd46f78e1a18d4387878a8ddf1bbc3c2870906b51b5e50182c7067601b4699927f0c8e2e4457882150c1217f492582f3042e0a8c37b82b50de21dd436b8234a51f142c62246f794060b1c19d806d1a6649fc3238b9105ea2bc410a82a30c9a192c0f881f714fe4a3c3c986f7062208ec949c27d05064a46075829ca51f1bac15b810f02c1492e0da924aa4ff085430485fd02be494c17646f98f221be28cac05f01c606840e4812719bb476c3614cd9a2be040410a8cdd19b2053c67a4d33867625a403682151a25336e065829c8677349419d8cdb0bfa181c6998067009603bc040815709a134ce641919524de465416386090bfa34cc67982ed05ea34740a489689a67465419d8cdb24fe25a468e81551a650aee8a782baa51b03ac947528b8e061a528cac29d1a6619240798d311a3a152c29e8c68951f347c467c0eb04de0a5233ec7830e110cee0879194858f19341638195140619f488482c706762d4a2e9c6e100221d2c338433b842a025c4678645067623449458a8f01ae06dc68a928d19f608c48e2916b0456162c67e8cf9005e074c57881f7084a091468786dd08b617643c785d31a354a3610a928b151e032c32688cf043a31d40cd929119f24a34119804919014a46324864d24da2d641978371251f09bc14c4a8f842a4a2c324864d24da2d641978371119e457c0cd802b002e03ac1158cfb043a31d4547928d99f22bc411981ff190231c468c85a301094a2e324864d24da2d641978371119e0b0c944915f005608ac3268645033631745788a8f1ac607dc53f80b30a1a3082944c1b7250f08548b8528583924a0e8cc86c2a5031bc43b4c7750dad174e3b485d2a2f717f430384caa20303148bd80769ab701240cd42c7858e08548804d139a26356c67a81551901356e0a6814b190d344e6898d5b0292329a163c67d065e49b45ac928124fe33cc0878d2705f62d4c884867d054e0b1c578921718f14a0633e926d16b20cbc3268649250233cc4b492831906019c025808101de0dc2941c14d1a65477e06580d323bd4a0603480ff027e06ec69a92811a3a31a42998d32a50319242a3527f8c9a19240ac836e8e6f176468d467b8cf61cda880c6070202457c0db91008cfb19f488452798c8e0d841a6467d8cfa2d4a5e6c54b0a552a3e04b86450c8e0624326802b002e0404105826f033519f61538a8f18f2187433e4a8f854e2a3c5e68647061e1bdc3c986eb24f2377c9338d26a4f317d430382fb15e225a415b810f022213146224a8f951e0a9c93c527d8bfa181c28a84cea4f7476c36f4a8f951e0a8c93cc705061d1e0e3c28782a4ef34a410a8d06a42f485c15b5275842a349a939c143056d49c615182b6a4db0d54936910896b3191c9368b58a4df0d84693526d96a60cc45e6470586ae1c1437b526b85460ad2934cdfb08ba381a933c1b506a508560d98214a4cb00d401b8cc7031633a266ec149028a3372931c4690bb11a96352878f0d01498669185b71a5d45a60659168a1f743ec641525f88ee101c715525d88de176292dc46901b14966237852aa4af)) (q (ReplayFast.packedGroup 6 0x43560a492829c334a9c6d18289061619143238b83068213e415f8dc9084a00bc115466d80be19b26c7c67507a935fe27b8b8099f71df48f14b5982924a62364c6c91c52116471947379c0606ec68344638d2e0312037c0d70bb22d640dc806f0433086414782911b1908666cf828d1c0d01be67d8b5903720864944819d019e017c323806f1b3e34e46b08e071c8645e404780c50d2e1e3433f84631b6e094c0ef8d7f257a05547204463a51234e4047819d00be45e406286990f1e1ae406b80cf0c8a0c2c0b98177001a000427c8e330842109471484270702481c70c8cd707be46148d48e3a80df33ec5ac81b904324a240378d9b1c0634d42318db306161cdc2308e228e6f118c6d981d9251234d4047819d01ae033c02f8645018a1a6434d878f0efa1b7438e82490b6e38bc2128e2306ee0e042c692cf1c25118e9448d35011e067406b80cf00be19143238253005e074c0ef84251af638bc119845d16061634711406f99f62d640ce805f08c6363c03790d5011e031434d877d0e3a1cdc6c2917f22fa08cc95d517f83aa4aea8bec463033a017c04780c50d3a1dac3a4869b0efa1b34324864d03720dc411082bf22fa118c0ce8d651bf545f68bf917d151d45fe3228bbd22fb13e46e450d5a5123492037cd8f251201bc6924d8f88c633ec944819d01ae033c02f86451b1e1b5c69090d5239a498406284250d364844696837707021df4695871d259d4356944819d019e017c3238253255e4a940e98cb31a3e0234119920f1605363e2318cfb033a017c04780c50d361df438e806f0e6e1a743b587490d2e1e3434580cf0c8e363c27c8dad049e4abc12a91631999363e0ce851a9acb13e428d4cc98c8a36b427c8c588e6f035c067805f0c8a191c212802f06ee0e041298da91b0243546d5406f88c633ec0ce805f011e031434d877d0d9a1c7434c878f0e4e1ae434b878d0d162d640dc80d7019e191430285fd0e6e1084212859f084e0ddc6b2838108e246148be8cc900de48d2664c08f1b1e32ec01d80a080df023c02f858d23ea0f4403783df240e33228bec05f1a82354c6a790d58b1a4b3a6b2c0cf01ae19145ac81b908c6067402f808f018a1a643c786b90e4e1cdc21283770d361df438e8d651a82355c6a983e323d9359610c8b590c921524067864501ae06e4231819d00be023c06286990f1e1ae439387370842109c34b878d0e5a1a2c3238d6506162e3c5c48535246a16346ca4d659bfa37e429a83e308f91cde0478463033a35946fd84f90b6e1cda6b2c6450c8e0c2c2788b8299f319143238cf91a9933ee5ac81b904324a24322864701c603740728d1d1a9a35746b08d47196a355c95791851a8633e66aa830b0b6e13e45c04b59843245c2581d17d04451cde2088687801a05d210cc219251218242fe8647037a06ec1798d0719e633ec34382331a0233e49528cfd06161cdc10e8b028e6f08640dd8cfb0d0e3404924928919e606f4683823319f24a9467e830b0c8e2e3c30285fd0b3d1a1e10c81bb19f606f46838cf50c1217f417980d716b249b454787371aca4a24679808f051a038c0ce80d700be4354368874b0d3e1a1c062840908ae118491b8d0ea1ab0a343238221066226da5acc219037633ec6b281bd1a0e0a3406b805f16b2088c2c585dd1a3616346864d65819e191c0e981d904a633f25acc05f043206ec0de8d07251233cc67a80e3011e18242fe82f3033a035c32686490da21d2c34f8d6506e22d6486a87369acb06ec10c928919e633ec0de8d07051a0674368874b0d9a1df437f86931aca33f4185833e9acb4a240dd8cf3011e33d407180cf0c8e093c957825522c632c210cc6090bfa049410c8d6523360cbc179819d05860a348dc921f01fa017c8bf521fa51234728dcd2891a3a08cc16186471a8e4b141858b02a33708646a682190196352c9588d46a32b06f46a6477b8f221dec2f8517fa2fe1b443a586b3025d35c60ec830b04aa090a6b2c2191a812a3e322864725920cc45c1421b8c8a2ef210cca8f1aca086410d8d71057e49e46c44d71951e359410c921f0d0705248ca421b9aca2a3c6c28219837a05240719289033a035c067805f0c8a35c48cd91b90d861b143be876b0cd61a0c357869d258201d410d82191a4a374c04780fd018a004422d837725714b060a4819d00be000409451b98292038c0ce81c8a33735c415f81bd0292038c944819d00be49e46938df101fa466c6b691b92579466e9448d27011e0524071819d01ae033c02f92a51b4a07248cd82870d8a03143b5845508b6117c34892351bcd35c694492851a4a349c1b08d70a57b017c119803900e935966b281250c1217f41798a8f2512035c30292850bb234e4908859f16a14a160a480fd232935965478d651b1a4a1465d92891a4205240ce805f25060c2c6c092af1b094a169448d21011e2a3c0a480e3033a033c02f864703924a0c362830b0ed63604348824f04aa458a941c0fd011e4af26b2d2890292038c0ce805f058634a407e9284951f0d545478d6525ad46e68dc867e9acb4a2432382bf069a0b0c69480fd0292038c0ce805f1aca4a0c0e54d658c9a4a240cb8647057e0d341618d2901fa05240ce805f02521aac3c6867f1aca38041ec852d01ae032c29e8dfd07d6123c2208df69acb193494481970c8e0afc1a682c31a52) (q (ReplayFast.packedGroup 6 0x34f414491cb09f206ac6a7808f00be340471580fd01ca11543954d3d89f206ac0478645232a34f404d846d004610928e5d26300d2353c69e828922fa472a8ebc05f07c60f528e5c08f09f238ac07281ab00be1154062869b0efa1c7434c878f0d72386c1f18173233300341e74d3d89f206ac047919521aa34f46d551959c56115467c8e1a9a9f05bc0b891951a9e345403786472332380c1a9834f057e0d543418d5ca2f3008c06c4d4fa2fa353c27c919502e201bc3238d011bf60d4c1a782bf06aa1a0c6aa4d4f89f21914323830b1a9e008400e802301aa094c8bc519582e205bc8ca91991c0646f69168df0a37338d40478451237236cc14391d6a37305ac3268dd323534abc0cb5199811e191c1858db30132471486a82531b3638bc0e981df051a35ec01c919924c638d28ccc05f01ca114406286990f1e19a492b8e22a32b01a46a784f922e245f623685d8a2e337ec9168de69a9f13e41858d4f1b56386c86ac6470132094c017864508da10926a7c30b02de34f6931845f09f2023c03786450c9633e404d846d084210940178381089a191c06c825301d6368a67cc05f0c8e35546d68e2b01c602648e2825307c6364c0ef828d1aea06fe062823300721a6c913807880df035c94481bf01ba03940378cb31a6246142ec921e8ba7334c8c28e34880b335c8c28e3a867b36cc65e8daf09f246146d6406f837e038c0378d47067a470c6a5433d837e038c06e8cb501ca355c8c28d5500de4a9c6a192491ac216dc32286471a9a0cf4185837b1702353c202844116d90cf60df80e301ba32d40728d57230a355403792a71a8649246b085b71a8e02ec94491cd1a9a33e41858d5d037633d407e833d1a7a077413791ca867b017c01c81d70ba609220dfd289067a06fc6964e19861605e26fbc30b170536a68e18da49a134a9c6d246a18d420312680cd1509f2343a0dfc1bf037606f419e928900de4a9c8e6819d00be354c6868d0101fa05248cc4d019a1a36ac6fc80fd253d1cde3be866a8a3347848dc41bf8a3234040379289037e470c19e8de48a3301bc19e8519254e36ac94491cd033a017c0dc8df906160a2406286990f1e1ae436e81730016090c12a928900de4a9c8e6819d00be031434e876b0e0234040659237067d146606b85d92596388a19ed28900de4a9c8e6819d00be49248be833d1a72348c28c828b01890cf619e924900de4a9c32286470e6e34245c08da9037a369c7038df70b6e37ea6d4d1a922e1342639b91a9067a067402f8d09037a465486a8d069a1346a48be9249251201bc95391cd033a017c0df8df51a1203141458da901fa33f239bd1a9067a45f4924928900de4a9c8e6819d00be1cdc70c80c5237a45c270cd1a9067a3404944806f254e47340ce86990f1e1ae40ba80fd1c32341a39bd1a9067a45f4924928900de4a9c8e6819d00be05c439b80c51b5246f60de91b99b4e0a2c7034da980de4a9c944819d01ae033c02f8645037e37d41458d4319fa36cc27c8d651b5a1ac4212876b06ee0e0438f83cf07be36a239bc33d033a1a6c3be86af1a1214540de91951aca1cda684c69b0efa1abc34b878d0d7e46a4680806f2512067402f8647037e470c6a58d09029207248de92989a1346a48be806f01ae034c06786451a2a13e4687842523720e0468451a9867a45f4924928900de4a9c8e6819d00be04940dc87371b4e381c14580c50d321e3c3938df723ca37ea6fbd28900de4a9c8e6917d033a017c19e92491c0e369c14580c501ae034c0678645084a46e41c08df6867b01bc9249289254e47348be819d00be4784062833d0a3345f4924806f2512035c06980cf0c8a487c21291b9070234aa19ec33d251201bc95391cd22fa067402f924923c2031434e876b0e921a6c3be86af0d2e1e3435f92b91b5e350c8d491e31b6614d428c52b9a51201bc95391cd22fa067402f924923c2031434c878f0dba1ae468080cb061605cc005824304aa0a628d4c33d251201bc95391cd22fa067402f924923c2031434d877d0d5e1a5c3c6872d0d7e035c06786451b5e350c1f191e31b6613e429a8dad08fa109c2104129828a04a26b2c05f029204a219ed28900de4a9c8e6917d033a017c92491e1018a1a743b587490d361df435786970f1a1afc8d4921f067a36b46a191e31ac90cf692491a9243e4a2403792a7239a45f40ce805f23c2031434c878f0dba0c2c19e824304aa4ae219ed2492352487c185928900de4a9c8e6917d033a017c8f080c50d3a1dac3808d010196034c0e992a723c208ac15f91f706794ae6680928381960a62936c231052a0afc1aa833ca46f0d5414a521f80de4a9c944920f8dae47b69308d38882316dc20851e3a51201bc9538d23033a017c0dd8cfd02924a649418331039135966b28db2a3c30a2496851a9a30a46a28dcc69b0efa1c741bb802f00be0f7c96683d0a3534a248cdc64d032d45fe15f822aa2fb492403792a72512067402f846108be34e46db8df51c86381c0dd830b1ac2435468d5179884a36b270cd1c31a09375e913872e9a0301bc6808dbf040247846eb4d0181ae34048f385d91bb535fe2db8d7e88170a24185800d001e05e420582489a034a2403792a7239a368c144819d00be031434e876b0e024a24692806f254e368c185819d01ae034c067805f1a8e38646e981bb1a02) (ReplayFast.packedGroup 6 0x37ec1a783611bcd36a60b6846f0bfa18142cf84031c0e01bc32385b7171a16348e54cb9880605b42378e07080a0a2c235844f011e01bc02f864702de031434d877d0e3a1b3492b81d90b1a199411392371bf510160b6846f0806101465c92a70402369a65cc16d08de10142018e0708d6113c30285fd0b3e32e40b792030b1a361265cd2c116cb0a3c6c24405880610149538da91b4d1016201816d08de381c2358467089e023c02f86050bfa167c20292dd19722d949578d81051e47c4920867496cb2d940cf8cb49973192c04e842b0892191c5b844058806113c047806f0c8e05bc65c840516ca4abc6d3834f06c236925b2c40302da11bc703844f197a2d9465d4cb9880605b42378e0708d6113c6d68d9316cb0a3c65c4405806a0dfc21580a10d1e1df438e91928807100c07184051aa52bfe161883b8b6e2bfa204c4671c39101620180e301ba039465a80951a8e440c18580db00de01b432286050bfa191c41d92350bb2486c202859f230a10846ca843d0b1a10241fd8b64a46b01ac06c483b82da11ac41d521b8c0a17f432385d90b3e35546b08d410b6e4b2a881cd43255e32d26d8cccf255e36ba66bcdb7255e335a41dc40301ca05b423384f71c55100e201883b1b62440a8fbc5d91c51440e0b6846b0bb211ac0b5864d1c52115c90d8e11813a065a6d8c83b02da100c6d8828908c2384423585d89c23026c322816d08d601bc210808f02d61934881819699f30fa423e483f8136191421283810046108432591e523ee036241dc403013619140b6846b084a0e04037852b0842109c1bb8db10512023c0d4805f018a1a5c3c6872d0d361df438e883b0d1614b491a8e2107da11f241dc05f079e10261f283df1c21100e96a8cf91c3605b46d892d50c8a01bc227852b0616191c22e8451080610245b6883b107e176471d848901b133e622c845319f21b2296ad2e125a913c60d4808f09e14b8e2378e28a5c336c4144808f0352017c062869b0efa1c7434c878f061613dc71692e1079d38b61f28e2ca5c31ae4047800d02e54b7e0668298a5bb484c90152db80be4b5c1e783d707ca162c2ee8e40a5af119c2378e3aa327017c96b4db1835205b404786450c8e464c04d846b084a00bc6d8825302d619346d584531b5e4b3e8c281969b631914235809b084a00bc32382530c8a11ac04d842506ee017c6d58db10e3a1df434d80c522fa47828c9c16d24ba1b248c982910352023c02f80c50d361df438e92cf254e36b46d592d9a54e0dfc6d8c05f079e0f946d852d787c60f3a967d193052206a49668cb9259e4b5627b8e1aa59f0a440d492c19b92023c02f80c50d361df438e837f25820f3c1f28d98a5830dfc02f80c50d361df438e92c099730264047805f018a191c95292af049e094c12a81d319724b3a968c0f30a954b3e34b878d0d16023c6b98ccb0072027a65cc08f00be031434b878d0d1632e401c92d522c7017c2c68233160532e634b878d0d16023c8b18cb8a59b0a4404781a900be031434d877d0e3a36b46c08dab23e3017c8f8519382da497471986c9232547163418d60a32736dc04c91c5065e08640d4808f00be031434d877d0e3a38a41bf919325930f94720519380be0f3a709c69b0efa1b3434b878d0cfe36dc04c91c51b3e0cbc10c806f00be191c706823303aa4af412982210282008401582bf058604fc68d4d9b8586464a67cd2631c551a7e1468d848ba7498c67c44f181fa06fe16191d282db05b427892c9037e0cf4701833f9a02374a19ec33f011e06a4185833c867f037407285d2867b374c7098e431c461184145805f018a1a6c3be871d067a01ac34e876b0e0201bc8f28e35067e1cac2c58231057e0d0219fc09b0c8a0ddc21280cd067d0cf67218e2308c2017c6cd858d07a906fe0b684f11c864b247118461011e36cc19e869f1c0606a40df433d867a4b220dfc1bf1ba5384e3228e2307be0f8c70990f31c6906fe711809b00de06fc8f283e31c694b2e2c68b8ca59313c427b8e2e9a0301bc3238d01069d1a7e047806f00be191c04c91c51b36094c1a9828f03a6077c15f8d7b04660884368874b0d3e0314962c19f1ab94b062c683d6a57317248eb529fa3ca355a944cdf9069e0d846f2525780de191c8e5cd8d23960d3a91bc2bf06a5479604d864523c9487e1c091f781d611328f2c46501e645e68bc8424a3c70d4c17284d4a3970d846c44e079bea381a19fd2a723c247dc19f433d813601bc32380db01ba039419e8253004203642328dcd255e333a8dec035014546e60718d54a32b033414e51719c6618142fe86470b3e484c5c74d4f9bce0d846e4416da2fa498c0b685d88ccb114402f837f0cc91cae02f866587c60f420b6c72b1c5e38d40688e2306fe0f8c8b88e0302da36cc33291bd23a11996323806f06a60f8c3958e2f06fe114402f86651a9d34061b08df08ccb0afc717845101ca023c02f871d0e3e1df43b5869b0d6203141438d9b05ca35745ac8d0082db01bc3238353057e38d4072808f00be47141298d9b03a6077c6bd8233007201e433f878d0cca00440b691b8a2e31cac71183e306fe034422880e5011e017c0d481bf1b660a24062869b0efa1c746a7c3d11a7b162c2ea41bf80be191c8e282531b36077c14681bf1af51cae2ec872b09f217f4303846d22e21352395d26322fa)))) (q (q (ReplayFast.packedGroup 6 0x11c4324854908363402662c06f0c8e0d3c1b08d4a883705b43228535189d1026123806f0c8e0d3c1b08409033e352a204c409048e37d4323806f069e0d846c4806f048e191c1a7836106aa023c02f828f018a1a5c3c68d4b0d7e37bc0e4440980de091c323834f06c211a46f5824708de106c323806f069e0d842048de4883706ac9624409848e191c037834f06c23624123846d0c8e01bc1a78361011e10241438d3d1bce0dfc332864700de0d3c1b0816d011e1c6c3c78727081a10ac6d292af19891026037864706a60afc02f80c50d361df438e86cd1a7a1cac0078226848f10240b682470bb237e47038e131b19091e12384091bfa36340b686450c0a17f42348df90b3e174c7034409848e102422785d908361aae0b5864d0d924b3c70e441b80de118436491e51c7510268bd8247081206a4047805f00de176410c80c50d361df438e86ab08361a5c3c686bf0c8a14ac2968d531c42363e0aa81ca8d57017c71492c90d5510260b686450c0a17f4233846f25ae10247058d948a3705b428d45d38b1a3162123cbcd048e36342e9816d1b1e17647038df91c27191430285fd1c1716342cf8c589b1f05b4047846f08d637e47038dfb0b1a0dfc3328d7319771c6c65ac78f0e4d091e1238bcd889e114c22b91f6848f174c238806f0c8a19241238bcc8e5b026406c466d81361082207c05f07c61aaa123c1a90ba6023c02f846f08d60864062869b0efa1c742078d91048e364a207c08f0352017c06286990f1e1c9c36e86970f1a1a2c23580d102da191c33683e325c6386c65a840f081a16dc0028cba8cdb023c0d4805f018a1a643c787270dba1ae434b878d0cfe11bc235816d0cda386c65a872d081919b604781a900be031434d877d0e3a1a643c786b902da19b41858d75a33205e2336c08f0352017c062869b0efa1c7470992cd0b1a4a943368665046635d26b8c4551c45174e2e98d711bf135ce208840d1b4e10ac9578cc69ae3174c0b686450c8e36445c1830b1b564a946b9823313d532ee6d592af049e332c12a80a2996b0a3406680d1011e109c214842b1c16332c95780551b5635c405a472d8352023c02f8005081601e46d58233254a35ca2e9c08f00be114c1f185d30bb2086465a8e0303561cb265ac5d30bb208641f18453011e017c0d4872d818a1a6c3be871d0d551c8e6c092af19751aae1e783d506ee0dfc6d492131c65174e1f18453011e017c2e98e031b1a06ac3558e07043216346c746ab88a605b4047805f08da37ec1bf86ab1a7a1992355c71b0e3a1e3c3be87270d361034062842b050e1a1e66392af1b4d174e229808f00be06a42e98219018a1a6c3be871d0d321e3c35c81a907c6114c0b6808f00be1a1c1e745d388da06a406883e308a6023c02f864708060314144828d0ba636041bf92af049e0f3c65d82550e4610ac94591bc8807017c34c869b0f1e1df435c871d079e05c60d4816d011e00341bf81790616174a0b6c06f0c8e05b4201817101b6038c06e80e51a9a351c65a834f012a355c1b084670e5905c60b886ab0bfa181c268922d1bc9468e06c8095032d38462ec8e068d57100c0b88df8880b468c35542498c8a43fc295417182e2100c2028e110bb20922708c40502e2100c047805f1c22381c230841b16ca1c743be869b018a067c6a34e1182e21762202c64502da01bc0b8852b0806023c02f85fd0c8e181c202883f0bb2381c36491a50516486c06291cb1c2237ea90dc16b0c8e067c90a8d4d24070b941a951cb86fe01ac037805f0c921a6c3be871d07ae162c116802725a248d28d2d2a70bfa191c3038da71c230d4c17284d0997303ac91a440582e2100c047806f00be17647038461080a32e420d871d0efa1a6c062819f1c224a7c6aa4e11880605c42ec8e0708c2023c03784051972017c20d871d0efa1a6c062816f033e05ac326840124363844881441b88c2017c20d837706fe36a49098e2d07a936a63228d998136109265cc64705160a3c10c834f1b0236541b0809901e61cb68bb80d88837118402f83cf07ae0f942c68d98880b100c0b885d91c0e1184322816d00de14ac296808f00be0f8c65c841b080a1634396828b018a067c6a0440580be05c40b6864500de14ac29684030bb2381c1f18cb9083611842fe86050b3e023c20292028e5b191432392130b1a026c2128d81005e094a20dc4610c8a1a5c34d878d0efa1cb438e847d079e0f5421383770836484a65cc3e3080605c42ec8e0708c219140b6806f0a5614b4047805f06fe0f3c38c871d0f1a1df4396869b08fa101c884840582de0314147925682e305c46e2806f0c8e100c944817182da119c0b88dcd00de191c201816d08ce05c46fe834f06c237aa124c2011b7d05c60b6846f02e2100c7038405051611ac227808f00be191c6e485b7049203140b78b9084931a6c3be871d048f0f8c02f8da882e3100c0b6846b197205c46fd91c31bcd05c60b88cb9080605b42378e07080a0a2c1f1844f019a0354047805f06fe16dc123822d03a609248d286de848f162c332871b05321e3c12a86dd048d05c665c816d08d6100c037864702e2472c6fd8353069e0afc172835523e335543418d0ea397113c047840302da11bc70384050516017c0b79193818a1a6c3be871d07c636a61bf83ce9973100c0b6840508d601bc3238cb91b52) (ReplayFast.packedGroup 6 0x37346fe8df71b61091e93182468a33038c6a34247825e039406e80db02da01bc32286471b9a37f46678db10616025441a80d9043711bc8bd4171951e086a097c171025e091c207d1e71bb5100e9118d9e849305b419e4177884e12420b8c171025e05b46e68177049237141008d851bb6193432286050bfa192c323858d0b3e315c5bf89e504664aec11d85b7047e37245329185050109260bb832f02e204bc6e685c708d238420bbc12f1b8a04bc6df81a9048e05b420192a702ed091e0b8812f24c637320bbcda302ee0f946e84171979a04bc6e2812f02da191430285fd049205c41008df50b3e174c6c24171825e05b40b892a7048d05c6097824902e2023c02f8219081e03140d48dbe881f1a6c3be871d081d100e2fe86050b3e19146c285d31bb509260b885d882ef023c02f812f25a6031434d877d0e3a1a643c786b9047605b49548d7482e304bc0b68177254e05c410082478c8a191c9548b8282e305dc037864708de05c4204920323a105c6237817700de17f4323860723c611b4097808f00be05c40bb92a7048d05de1f1812f02da191430285fd02ee167c28c8403035206ac7038dbf1b0a374c124858d08d6315c2db8dc88493017c6c292bb049216341198672880704bc0bb8519011e01bc02f8647018a100c34d877d0d9a146c1a98df5057e48cc6c2451b825e05dc28c8403025e05b419e8dbe8a3308645b28df4880704bc0bb808f1b0a4aec6ed81d522c505de097846f02ee06ac6e94177825e100c0bb841b850e36120bbc06f0c8e05dc1a7846d1a9e023c02f9192880711b41f1812f00be36146e492bb06fe00e41198079067f19fc3c68719079d0926037864706a60afc0688d85257608cc8f4417788da04bc6df83e3025e023c02f869f02ed05c696981710189091e0978da282ef100c062412f80de04bc2278177048e1764355424782ee113c22c824723ca17643644247907e38aa0bbc44f08a6114441f8e1a825f091c0378249025e091c953806b011e05ac037805f0c9a191c0bb833f069e0d4c1aa82bf05ca106c2ec8df50a360a2c062869b0efa1abc28c80f32345146e6a1928519f9106e047805f1b56090c14580c50d361df4357841a8a33017c6ab8b591a210cfe0bb8247254e05b46d58df9067b19143238df6848738a42348e1c82ef091c047806f0c8e05dc1978353057e090c2ec8df5067a03f48d2828b23a5090e0bb824700de191c1a982e5025e4a9c0b6808f00be05e46fa927d067e119c2358daf1c560a2c121433d82ee091c037864706a60b9409792a702da023c02f8d1119fa47941458d0f048703142088cb50d3105e62fe8607048505de0978247254e05b4047806f00be05dc2ec8519018a1a6434d878f0efa1c9c38e869d0a360cf40bc883f114238b41bf841125b5146e047805f048e4a9c0bb85d90a32146a0bbc12f048e4a9c047805f02ee1d2428c80c51a0237f42338e029a031a643c78727025e1d2412392a702da023c680817908ce11ac96b84111c551d2623784691c6905de0978247254e05b402f81770a321d2234ecda71bfa381c8f284111bf505de04784691bfa05dc6d7412f848e01bc09782498352486a097c69d048e01bc323835305ca0afc8e1832f025e4a9c1248e10970314d444d469d825e091c34e85d91bf24a9c0b6806f0c8a191c714883f1b560c2c5c087018b6e386a34ec12f048e4a9c0b6808f00de017c1f185d90a32031434c878f0e4e0cf46d38e07082220fc6fd433d8d361df438e86990f1e1ae4123816d011e01bc02f883f079e22840068e1882f305b40478e431b660cf42088e2e825f091c0bc91c3025e379220dcd0d16b2354a124c08f00be369414580c50d361df43578d05253205246a5412f82f2091c037864706a60b9415f832f2436023c02f83e3049237d493e833f08d6106c14580c50d361df438e86af025d10461bf8410825f0f3c006837f025e343a20dc24723863422124c60702f2091c037864706a60b942fe824388de13520bcc1791bf2091c953817902da19143238df71b5505e6124824702da023c02f83e302f206a40d384091c0e341c2358dfb06fe35cc394877d0e3a106a0bcc247254e092428c816d011e017c06287490d321e3c39381791c06381c2358dfb06fe35ca0bcc247254e092428c808f00be031434e876b0e021a6c3be871d0d321e3c36e86b90e920334035816d1a020c2c0bc800d00161cac121858b04aa49b2680d2a71b6611ac450c69b0efa1c7495392d91b59106e20d8dde8e93023c02f851b818a1a743b587490a35106e03582db0462162c1ea4249848e4a9c0b6808f00be11bc20482491bf236ac0bbc30b0512031434c878f0d7205da204c1a90356380a124c46d08de091c953808f00be09240b880c51a9a0a246a1424988e2091c953816d011e017c324854902e2031412485351c060a246d942498c8a313a0b8cd3d0d361df438e86990f1e1ae4332872b02e237ea123c06f048e102422782490bb237d42308e1d23ca1b22124c44f08e2114c1248d708813091c323806f069e0d848bb816d0c8a102420d88a11b2a03cc8f285d901b2364c6fa8099114a16dc6c048a1848e191c037834f06c2379420d8409048e191c037834f06c245dc0b686450c0a17f42ec8df50b3e16346f588a101e6036220dc409048e01bc2388249198a)) (q (ReplayFast.packedGroup 6 0x1bc0c480f500560854094805f069e0d4c1298355057e33642088091018a1a5c34d878d0efa1afc35781c9024e33d20b6c16d025201c403786090bfa191c1a7835306c249d4177442180be1c9a201c6b11a3504a609482c582da0b062fe82152475090e9698da282db01c4692412980e21b5c037805f0c8a191c094816d1a5249dc703809703124994016810119d205141218091051616dc6fd84251bf2113c232846b0e5237f470183e3035e4402121c51b02db04a403786450c9605b416092a70492090c0df847101361084212921f24690b06160816d00de092420142c1825208640b6807100de017c32286470cca026c2108425084e00bc01683770702457c6958d391a42484401d83df08c20f5c38c871b0e421e343c7874b0e2219a4368839f073a094c03886d70aa2017c8e68d2303b247d4919801104660b14160849b2311199609482190bfa181c332821509a11996364807100be34e46908d2f037e16341bf92a507ae347c39081d504661d2c36882228493193432286470e9106fe038920e82db04a403881bf049206c40b692a723c2035409492a704860854322864701a201bc0c4802b01ea113c11582bf0cca47943948d111b5e02448e94665819a01c436b829d06aa104433285b723e119968e28d1a882333f43418d42848701c436b806f1a6234e48f2926082db01c40df824901a21b5c03786450c8e05b41218d2d031200ac1298dab0b6e386c8f28e1c8493034403886d700de1914323846725ae11ac6988e2b031216dc01582531b5d05b62fe81bf00e201bc303824923ca05b2124c071036204a410c80d10dae01bc32286090bfa191c208821503120bcc01580f50202094c12480e30cca48fc6b046658bfa18142cf86670cc9104622780d100e21b5c3238d391a4234bc9308093254a4abc1298d1f1966074c06e9162837f113c06a80d1025201c4037805f0c8a191c07281bf082206c438092a723c2100c10a8189005603d40808dab1a1a33b40488145018a1c9e115869b057e33ea380c071037e10440d8812904321c9a208c0d100e21b5c971846b0e021042393c0e5089e0344037805f0c8a191c2018215031200ac07a810104a636ac6c88d0d19da0244161814523a9092622780710dae017c1248091018a1a6c3be86af106a16dc6c98d0f0e4e33ba41ac05f1a3633c43938d9e8493113c068805f00da09246c08cfd01260b0c06291d92461100e0388d2c837f0354068812900e21b5c03786450c8e06fc10a81890056040412991e1080608b42c5883f08d620d41f180e5089e034402f812f0492343c6778091006e0514880483f82524a1c0df44038c8e0344322806f031200ac129810101ea085403886d70c1217f4179928708d6100c41ac1ad1a36343c358c5b719f9100e8f080e5089e01c436b805f0d62199c04880c50d361df4357840300be163468d8cf10e4f0b0c91746b18bfa18142cf80e5089e04bc6c98675867e343a333cdb70b1a3602332cd8119fa0cfe1618b50837f039422780710dae017c69c8291037e4a9c8e6926108d606c4062869b0efa1c7495c41bf80e234e414883e301ca113c36b8d210b1a0cfc930846b037d0cfe038805f254a4abc68f8cb30466199a0dfc0711a7234842c685fd0c0a167c14880e5089e017c0d888c7018a1a6c3be871d23ad04a6038806f0c9a191432392630e5204a46948dfd012e062400f81010cea01c493b8d290c8a191c04b806f03120404674814524ca017c227846d1bf637e41bf833e8253176493180710bfa181c23781bf025205b60b68d30837f01c423781b1089e035406892630e5201bc02f86450c8e10446968091051208540c480c51a1a03d4080869b19da1df40a286af024e1c9c1618d90825301c4237846d0bfa181c0948d2f02db085426a4129837e4a9c038846f0362113c06a80d124c61ca4037805f0c8a191c0b68215031200ac07a8101045a162c332812f0e3e0a243b58cfd19c21ac4094416d837e4a9c038846f0362113c93187291a460a240b641bf80e211bc0d8846d089e0344931872900de191432388351b260924697828d012206fa41ac07108de06c422780d100de19143238835031200ac129883f051222861468d80907f0dfc04983e324c61ca402f91a6906b01c423781b1089e498c3948d21051a05b23a4c0970312007c08086758cea0362394c0e301ca355a393c07100de017c32286471a5a08540c48d0d005603d40808ced028a45fc09341bf842a062468780f5037d19d6075819a867f0f8c19f80768ce746ac33f451b80e201bc32286471a52369c123c097048d1046038806f0c8a191c69682471b550926038806f0c8a191c6978dad048f47ac0c441b1835a06c468a82151a6905b669e812f80be024c33a866480e304bc0718d4700e204bc0718cc480e304bc0718d470ce601bc0b6812f01ba0394123851b0c8a47941248e071bf616dc4f3808f02da04bc05e8673048e092470380e500de37e406e851b23ca37ec20887290efa1c741bf805f00e20f3a124c673061601bc0b6812f01ba039428d80db0492191c3228837246a119c8bd42498ce605b409780dd01ca091c28d8249198e381c8c28dfb0b6e1aae6c68e070c8a18142fe859f1bf2163462b469d8eee1c3c386835a84930924339c12f01c6351c09780dd01c6440a28dc6450c8e) (q (ReplayFast.packedGroup 6 0xdc40b7919b0092019c30485fd1ba613e40b6817105e606760ad923882df01bc648416d8c9a18242fe864905d60db40b841299b9a114406280e71a8d01c63238129019e06740388d291a5e34840498063051a492411e8d39254a4abc127825308ba347c6598255003200fc0b6816f01be34720b6c06f190610b42158d2b21ee34c2038c12900e201bc64b864d1bbe06540ae91de80e304a403880d70bb219348b8830b235236b2038c1b10252035c2ec85fd0196034c326860900e20bcc0b691a90bfa18142cf833b037e080419e8d9c82db17f4302859f00de32bc1008e4680e317f409480d70bb2033c32686090c92191c0dd8411058a05b4129840305d60dbc0388170836317f409480d70bb218142cf86090362364c719921303a60bcc33a41d39c5619240dd8d550a9238bc29a8c66836304a406b85d9043217f4302859f033a1914304864703620bcc8cd809d255e074c0df833d0e460cfe1858d7e867b0b0c19e830b19f906fe32381bf061620ea19dc06f191a0c2c19d41d38d92023c6cf8d1b1c76358416180fd01ce474a0d8c12901ae176410c86c923f2023c067864d0c1217f4324864703761044162816d254a094c20182eb06de05c427c8d7b1c6a357495781b119a505b60b68db2836310ac070803f240d04a60d881791a72348469486090c0a17f42cf8d2d0b1a04a4179833f19e504a60d8806f1906191c094809904a6100c69341b1825208ec0d88687254a35bc01f8d8d00c605e49348e071bf6023c323809904a6074c6fc837f0b1a102468380fd002219a43c7871b23dd10262fe806f192e04a4323809904a600ac01092af0c9a1824210440381de100a0d8c1a9011e05e410c8647025202641298021255e18242fe86c903620bcc212841b0812364c6878e2b199a038427844098c964abc2248099254a191c127825504a6023c2fe86050b3e1b248fc81d304761024227849b0e4636546b1842b01c200fc9038d408937192c22482c31a2232c4686842b0b1a3072227d2af0476113c28c872309363652227c645089e2cda28cc58d1c3a332c24dc42b1645113e5a78407163d10260478d1b1c76335c7068e2901fa1022212c08f035217f430384d5036317f40bc86c923f2191c094809904a600ac010824f04aa4abc952864d0c1245ec20d81b1084303bc20182eb027e055c0cc441b81e6119c06c44118bfa18142cf806f0c8a322c6578c9f21f6174a204c37f007e10ac07080a300221cdc34741b180de06c465044038042006491541b180de322c6518c8918f60a3401f842b01c205be90280a2825318142fe8647025206c411e81a91bf636346d38e070b6e167c6fc86ab0b1a05bc5c641b1880634a492e81b08807497420441298252456a19ec6470586343468d840325950cee03786471916320457f8cae837f191430285fd1b56167c33384f7166d04a60948179047a06fc0778069031319348e78188858b0c2c32382c50b6e2e42162ce4309f20cf211ed1ed0675086e2db910884030fdc2d69167010906fe03786050bfa191c6458c97194232bc18585b70b3e4b2c64f4179843617620b6c6050bfa36ac2cf8667199104a66d6816d1b6e11746c0806300de32340778069025247343268d4302f2031406f8cbd009206260ca808182ae02020bccdb708ba3604031869b0efa1c746d5837f0cce0f5a0b6d2631b5e01bc64680ef1a4636b403486450c92350c10d925d01b215246d984f9170104a60948289050e3632094c8a11b4d01c627c8df080df191c0378129037e05b41a7835306aa0afc1728071058a4854100846b049101c6094816d00de191c1a982d5069e1934324837502f204a40b6806f0c8e0d4c17282bf069e0d54953824900e208042378df482f304a40b6806f0c8e0d4c17292a702f105b6094806f0c8a191c11e809b02da0624016842508d60d3c1a98355057e080211ec06f0c8a191c0b68097031200ac129816d042a04a411e80711be909063b586a880e306fc03886d7248216dc922423d825201bc323834f06a60d5415f925d04031914323809700de062407a8215037e080434181af1ab9080667a81a51a2906fe09481bf047a106c120917d0401090609481bf047a106c037864706a60b9415f834f06aa4a9c04d86450d2e0624210824901ea11b4208828b1be908f603780e301ca4a7c28c41bf825201c436b806f0c8a191c33292a7069e0d4c1aa82bf05ca06fc39491b90936025c0c480f524c610442db8df4837f04a4332806f0c8e0d4c17282d5069e4a9c3268649089e0dd4322864702f2025c037818901ea04a49298353057e0d3c1aa80710dae01b432686490492336493f841103360a2c120823d1bea2464472926308de02cc2a4891524be246a0bcc1bf02f21762227c1290cca01bc323835305aa0d3c32686490d2e0dd4210c6450c8e025c037818901ea00ac094835305ca0afc1a78355254e01ac02f824919b21044066844f0122467c062842119e91a5e094866500de191c1a982d500e2349a332c1290c1217f420d849b042a146428dd297257e0d84177449b81c601c468e441b825201bc32286090bfa191c24d834f06a60d5415f851b012e08540c482ef005603d41b082530836104228dc647025201bc1a7807124de349224dc49b025201c436b851b0b9637d228dd247093705b43228647012e) (ReplayFast.packedGroup 6 0x842339c67300f11a2e01e806101be027c11e8a130d15335e30a821099a700ec1ef83d1199f19cc03b4ccd999641e41f5907099970f7c1f290729993149c663c4a70a0133162e1844a9983027c59b81ca997b03bc65ac04f220932ce0d98cb182b204fa657c1ad0586049a656c4a70a3a1402654c0e1008210c40514ca781e60a62651c0b3032d328601c8078993f157c3084c9b86c2323264bc74d0785325624f84c28ed709d43b54c91865a0a52110d18f04412bfe57f8224991b03cc14e4c8b86ce196a644d29b0141321e0dd813e990745041ab477d80961df263dc34f06a20c9c63d4c8181e6124263fc3650cb531ee154912298af0d1406c4bcd837a106a5c6c1bd221d2e0624f915896ff14f423e4b6586f20f3a5acc1cb01422cde34686c0960711bc2ed4affa3f60f52547c6a70d1d299612181748d27095c34949e785460c324f2c43101412396078910c9143284c3af483f856a20ee8a6870706ad09e629e81ca84ef09e413b865a907300bc1e248358d0a1ac40e547938ce2109c1cf478d81ce1e323c8c4bb02251e3e896820a8f1b14f43c2c46323411df60ae91b48483090433747798042082a109d11504251dd61bc83d08ed7110c05a476383721d8607f813e8ebf069c07e922484ff00f404f427b84fe196413d475d8afa0f1a184c4d7039505ce07e819f0d1e1a2c34891db04861ac4093817303920afc184835506951d662be820c8eaf03b422080b48ea31a3c3a7d1db24491a4e01f81d7048a1b84349809e8e9b0e141c186108e97014c13c844501691d2603a91910d5d1d0602591b48e7f1a3404f473d82921aba39bc62b05e50bc631582ea85d30ba430182f08e67018c581473181be481a097c459025d1cae0728cf889e30a342784729811a4a72393c613224108f60d0823c8e4b06846b2472388a61caa38ec08d23791c6602b820a8e2f0fb488e407980be01e203ac05f00e901de02f807680f7017c03d4173811e05ca110c0630441028e04680a2848b02441224175811e05d21e9c06507a50f4603283d0813f023404f43cf80ca0f3a1ebc06507ad0f5603283d4844b018c112422780c6089a111c063044504ae030812a825b0184096412780c2049a206c0930819028604680a0814b023405247138c264442040c06901011c3e3c2875e8e1b1e1439246d58f0a1b52381c7850ead1b8e3c886e28cd71df433547018efa1cf2353c77d0d4d118e3c684628dff1c3c38646f38e1e1bca374c70f0dd11b6638786d88dcf1d443a746dd8eea1d8236bc7750eb117c63c985f08da31e4c3b146cd8f261d72364c7030e991b1638187408d7b1c0c39846b98e061c5a24ec76b09391ade3b5873e8d631dac36246698f1e19a2338c78f0e2517c63bc85f0893b1ccc24e40118ce20042337c66f002119ae33580108cd319a4008440981c6017c20446af81fa01848dd46ab81d201248da46a98c42454a34fc62322ad190e3098642883b026c20e40b5812a02d22c1c6150b0508ae035822a883f026c20f44238136108a117c06b045d08b6035822c846301ac11842538132094a126c0990499094604c8250863b191c18e463b8c2618ea262c6170989140e32285028a0b191428245078c8a141a280c6450a0104fe034813e8107019c041408980ce02222c0c6150b01162630a85888b0b18542c245878c2a161a264c6170991130e30b84c2898f185c263408580ce021231ec6130c79190630986408c7f184c31f431f8c8e0c7a18dc64706350626200818884030264100469b82b24ad234cc04d220d1a5e07886bc8d0f01bc657467580de32a2333c06f194d19960378ca28ba701bc650451b80de327a28cc06f1935126e0378c8c88bb01bc645444f80de3222212c06f190d10860378c80882301bc63f440f80de320a205c5bf0cb5102695180748807110424843738cc6196a1b5c6f1067f1dd4373433d8cc20ca4871433b8a56129c28342c18d9a1df437f424f86e6194c1b5418980e218242fe8189042a146a0c4c0710c8e45d4160824f01de01c42fe860905de45dc0c442c5809a449a040c04b01010b060e9824f80e2191c1b08cdb069d090e3c686b6847b03dc0a1812684370bd414e4219812e06dc20d42018c8e094a0e9c06f192901c61608070835303bc14e4179809619346ad40c583fe439a038c071254e031411e85d50b2634da094c5930ba9031609480c51b7d04a60628dc900e2031409481a902f106c60ee821083530c2c10d8dda82f34a9c6d14129a4c601c4062816f03524a9c12191cd0bb20334237919b1b4606c402481290d321a6c3c7877d0d721b7438e840b0baa4a9c0d8806b0b16164c0bc83d9010905e60e983d11c4d03160bc807100de031464b417982f201bc65080c500e105e603881790402031607792a700d619342fe86490c96181c14e829906de03148e0828284034a9c03786450c8e32bc19f8c8c83a711642288e1c837f01bc65641b18c92152432380651b56388c70e8d53061614d441c40c580d6013489382f522d501c606280711a49067602790f4818b03140388dbe82db019c0268084818b01c46e4807102da1a7c6c28d47081e376c06285fd0c0e13440378c910092019c0ce8dba818b018c0d4808f1982037c062869b0efa1c748f94171813219343258647235e093a0b6c0711b924974324864d00e2))))) (q (q (q (ReplayFast.packedGroup 6 0xf7c848521b87b2470a3aec02300261d728e8d1cf23a147162be91c49e5301a47b581451e5134d624f8d34a43309cc14a4d9185860a346c852158b8602cc226440d86fe1032909c0d3003e468c8ae52118dda1e02907c1ff24d543de87b8634a3b308142b64a8f81422a3c0894889864e47623e3c8890f8d481e1f183e9211d481633f91ab079d47ee01180130af20f1a31ec62505ee18f2828d051042147e623c87aa907f0a8441f4cd386f2334a8fbc06b20413a76035806707c20fb474e51f580d213428f9c50f0f8d47c62878816a3df08cc75c485f9c8e0ad23d0c7a123d6217a3d0c7ab0f4247ac26b87a6a3d30354069806923d147b614e907e9f7f3dc474981491f6d3dde31191ea9e4701ac03480671d423ddc0a48fbe9ceb01ac034806723da39d40a98f22a3db01ac033814d028e396a8f5c0691bed217e8f584df09b6217a8f5c88309ca216a444c889043a205a8f4c4d1094e14aa841cc8d2105479e6e280d501a601a42958623094e13428f1d1e300d2019c8f2cec7029639e28f1c0671d11478600f8013024519f6323867ca3bb0d548e94d7b865a35ea8ecc1830329475e8a682b6908f217c3d081c5108d474e064829ca3a301ac80d51cf84663fba8e6c5c10b11472e0359104a003019c76182332001471600980210421470e06a80c909294706342871f07c60f3c0028076a37b182c30781ee8217042c0818194a3770de41ee83cea373130c091422387a2030c11151af809203a404151a9819a176a8d3c43d234b0e0420e44fb89f645728d1c3270cb5468625483890c21467e1438226a33b01641ff83c499931054664519b81d202128ccc1c506b218d28c9c32d032e066c080915c9aff0c8c6bf518980d2019c0b0518580d608b401380d8a2ff1e043aa8564a2f7191c191865aa2ef186c3175175893e447e31586109aa7198488f47398096021a39ac6250b5a18ea2f5c3970e6a12fc2f585ef0ad6391c15b47358e6a1ce436b86f31aa545c61cb916b8aa21592267c62b099d459e25384d48577459c36b85670bce17b415d8630a2cf1bc43c382b922c717a4318515b8baa37d28abc76f0bc9450e32c9141832e065402880b4a20715548814d478b06160402d8d46a24f18ac2654d43a2621c0c6a182b6a24317242a985b8a23b0cb42e180b3050144461d383b70061443674c902f22130f7c81851078e061dc2389c65f0e2544162aa859c8c7b197c31e51038b461602880c1fb0ad943ee04d80970a0943de3c0914d24e143d615b86f30f1618ca829c61520a3170432d4fa9812a0264140827b0b82212a782c5671c8f1b5c3784e43812a025c0cc4e3b8c4e134271ac1f71c670a8490c4e2fa26249aa716c2571e0938ae20385b89c5315442b34e27812a009400a809702460662711c09b012e388625085069c3b0cac7094e1b802a3846013820a90a70a7413d48518cf2177a427c281018e0a72426c5550c21212e00a80270421212634c8374908b1254224482d8136025c25385068e3b00d403b929b0e390c2e4228025019e04fc0928095012e214c41688491c220c2a424c0cf012a025c1a588238656065a185c30b103b0cac1b74819812a025c40ac659032d204e1968e1286170c2c89e809b1026205442684d909ba21444248cad0a961214427850d1095205630e82a70662320c1654813a27a026c40c84d909ba208c4098cad0a96121440e850d10290c2e04c80971f52414c185908a9c3318741538331228520b601280cf027e214c4228e130ca60cb4195834b1059214e04a809702b2064a416c0991c1620b442987e70662414411f88cc9c27025404b81969c23194c0cb4e0d812a025c0c94e0b8c4618fa703c0c70531380e311865f0c7d37f60f2822c9bf7015405a4df9827237de24f84d09be307ac0f686109bdf18440f691229bd70cb46a64de7829a04b26f2c0eb04c602d26edd09307d2428a6e9c04d010537362b68dc9a1ca18c26e2c06909a536fe2a8856a9b771cb406c8097224533c667885ba9b6f17846d8c6790f0d36be1bf845907ca333e66783ce9b57197431182fd0c7d19ce22983e30ce60f526d3c035085602826d2c05702451e4602287909b470fac25d84ec8d4b0fac25d80770d4a044a6cfc10b22b91cfe39f86809b3b01848ce4d9580b600c26c9c55b0c5218426c8c1a123ba04b26c6c31704a136161a7831518f5360607580b49aff0d0c154831a9af702cc0cd4d7586ea2f342a54d738a9e159a6b8c65f0cb535be1d784c89acb19743894d638b4e1c4a6b0c4c30c1616026aec4a122b1356e28f841e9aaf12142a54d558e061d9a6a9c2b9079717b42b543c18782006c1e54d4f8cf217926a6c0ed0169352e02a843d1a8f0e041e14d438bda15926a0c4a1098d34f6046809104b534de25084c49a6b0ee42634d3187661322695c6610a8534a630585830b02016c1c183c29a4f127c2624d258772161a68fc51d0a051bee37d913124e10bb6315813905d934761c684c29a37060c2814d158ab200c2688c7810c65343e30a840a9a1b12842614d098242131a683c5590aae00c2682c1831a03129c281467d864a196a1acc67d06b133ee08e84c499f30ecc2614cf585460c42679c093012233ba678c7830ecd33be2a885bc99db0c5c9334ce9802e082a59bc1c9166e027a670c66d1b320e042264cd980ae) (ReplayFast.packedGroup 6 0x4c010827704152a3e01e80df151d404e30584c69fc30354064844309213d7e6458c8c906b052441a4f578f0e18d2364c5170d921ad27aad1d319170da46454f5386c2474a7a7c23f21a519ee33d86349e9b3b0476183eb211d3b061f283dd1d81073e0e78f4b8a2a371279cd14f056d398e069866106a1387e33085469933326470f83e51cbf0f8c8514e1fa132332e1f6909689e3019c20884f107c23b92648d0bb07d6431a3e2c3df07ca42fa208c3e5082113c60338ee888230f8c86741cf9cbe13c47a681cf0822152c1ec83df07ca32447a6806f01921f14773865b065a0cac14d47c5992203540649093191a3d4c248441189e2073c66584f1039e0f9484284f1039e0f940348f7f082213c40e783e50f8a01ac01090271f9648c407181490342398c7fd4835906a01d2707c205057a3826723856c99233cc470741cf9cbe13c47a6854b1922073c8634287850e48220e7c4f100d232447cc8e5f08223f840a480e31c3e01ac82090991e9a01bc3e280211c12073c95e90130e32336466685c11e72196a0e7c0691f323f840d0814901c6073a704c06919223e6420884f11fc206840a480e300d641043e280212462404c95e81cf8d0a1ac40e78355191a41e2648c41109e20f64034806707d6324490f908f02ce47847a580d501921242648c4f107d6397c7a683d91c12324485d4ee781aa03247734c919c4a01bc06a80c920fa124421f865b06ce32426fcc62b1bf1382627883eb1cbe3d3403783d901aa03242488f4f1c1233346468f5386ce438c14c4f4f81920f6406a8491084e397c20884f11e9a00847989231087e1104037865b065601ac03491d320423df47e48f071fea0534071803519124af27a6c6611e9a3d3c2a08c8d20f53d3e8e9907707da41e27a6c66107c60f9475a854123a641fa75ad083219913c672f806709e23ad42a5866123a63aca75aceb50a96019c33091d31d713ad603383e10a9619848e98eb69933019c7618ec707c23b12278c06900ce13c40b391e30f7513c61ec80d5019213c424847e99dba0f7476a44f19cbe371427887e900ce329464e83dd19311fa62a08e6f0192019c3f48eb50cb6170c14c8eb89d6b019c79c8eb88fd3150473780670fd23ad487e8eb31e730d9c6464eb580ce03242e182991d651fa6064806707ba1fa432d85c305323ac23f4c06701920cb4195829b1d6113c672f8dc5087e0f6479884f10fd2032414e80671d753a0e7bb83068fd3019c73790fd06ce3aea278c3d91e6210fc22084371cbe10446e2806b00d2019c3f48e6f21fa0d741b3818d1d5e3acc74b8e871cee3ad47258e8308b2037c2784e6f80ce39bc0b747e987b23cc421f84371cbe371479c90fd064e10441ec8f31087e397c6e284371e7243f46468021246211043f44f4b877248b47bb85a88fd3019c010832d04a21fa4753ce4b1d22095c7534f3981a6191c1a780709e63008c00986170c2a0f1a773c43f09213a7600f80131d393a7e06482989d3b185c0914e6f81aa01ac03380231b5239b60c485d29cd3060c154831c9ccf008c00983c70b7e0f0a732cfd307c63f42731c8352579392672490149cc317a415b4e5f8f8a22ca72dc781229a44e272ac2c3215d33ae03590411d3a40fa398d0c507da431a208c41100ce39943988f5307da3d523d4cd270f4e147428587a88e63019c2088e651eae0f6490d8f5507d63d2c01180131a4e14741e18ceb0882064a208c73107ca3d8439887c507b210448e183df07c63d3472a91c51e6139560358f391c9308cc3e5441187b21cc41ef83e507c61042675c0d501a6032400f915d064e100c0cd44119ebe349c28e8f5b19d6019c2088023002615047a791fb0786110490981928e63019c72f8e6d1c92479c311865d1cd618ec1f083dd1cb639a43988e629c931f140338e6d2312019c72f8e6107c20f747348e6f1cc6396c39887ab09d222c2398c06718fa10441ec805d0046004c28e8d270a8243cc3ae91fb0786395c7338e59084e1104909809308b239243988e549cc3019c7354e5b80ce01ac72d80c9051a39849588e5c8fe71c7c8fe91192402001c91247c58a5a1f1423c83d901aa032403387f3092a3b623f9c7c507b2035406484950fe5230e2aa85828e6300fc39847f58c1617fc26847f388f2479c06a806b00ce3a7c77184e3245e230c2c685db1dcd1f3e2d985b10aaa161a3e2d2230f8a11e41ec802124560f943e7850f0c6a1e043c4914d0dce14fc28491ed03e248c415e87f51a1a1fca919c54f0ac9366e071806b00d23e7482290150292068401c840906ae0a346cd51ed81aa03240358069092a3e7482290150292068401c823308120d548f647cfa4560f941ef92230f8a11e41ec91e701aa03240358021092a411485e9231202a08cc3e752318afa3362915d1e72456138c469522b88f20f64915522f89c6135c448922d8c4e47aa915c0d5019248b2911c479244648aa916c495218548ae1ec80d501921254862522387ca11e41ec80d50192125486747c588f20f6406a80c90f8a12547ae51f3a29a0af23e2c47907b2035406487c5092a3d4a3e2c47907b20f7c8e18f4d23e61f148f385b28f8b01ac79c83b90afa3cc411985110f8947ce1ec83df23863d340358f390eba3cc411991f299d7008c00986170c2a0f1c675521fa14e0f9484d5091a12e)) (q (ReplayFast.packedGroup 6 0x136c23e434b86f2114c654868f23fa0f3a10fc04f07ea020a0bbc61b0a9e45fc318415f80d2057c0bb834b07ca0f64033842107c63e741ef8f93043e3dfa1a5c06900ce10841ec8e8107c20f7473f8e7b043e39da189c03d16b10c260878d26858719dc31a41cf81be2cda0afc2c3039e057c0a2810f00d2019c0b08f4b0f52387c0bb83e307ca3ad2161c2c302be073c0a2810f00d2019c8f3834a85870f6406a80c9092a073c0af817707c60f7c1f2810f07b201a427890bd09a61454189875d061218d43c4878b0dce1bfc161431380d2134c06a80d306250c2603590450eba3922161c06b208a40541198d9b0a7d057e0e7810f02be0b0c18443139a6e14aa161c15f0586073c0a38313079a0f5e32e854a879b019c0878069069705843dc431382be019c0e78147021e01a426e88908587073c0af82c302ed0c2669391e71106135c26e88b08587051c1ee80f7021e0f64034806702c2134c73783cd0a8214741898e8b0342489435686b523b61a3495986c305860c22189cf3106963b9c9098312879b1eac8f384e30f710c4e087819286130f741ec80d500d6019c74d83090f6616342ed8ed68613035406480670b160f5c248800506fe109c7338ecf0872393a161c0bd079a1ecc91683090f4d057e0e780f702ee043c1ec806900ce100c74681610342057c22983cd08b23b8c3d992251dbe48b435683130f4e1a347698393008a1e9473384391ca1057e2018067039e043c03481611d1a01ac750815f02ee1a0c15f82c31d961d2c03381cf021e01a40b08ee308f21eac731854a8e97019c64d8eb88d071e540d0806700d63a8407b83d90192017411e86ad0d06475407380df1dc6394475c834b1da60de40228e7d1d561d2613182988d0701ac0338ea1051a3ae47a98eca8807019c0e781431d19057e0e7806702be100c0a281471d8d100e0bb806900ce39e41f28f8a82bf3264033815f02ee100c7608ec68807100c21381cf00ce057c1ec834b1c9a00f40348e7901ee3a240d087511ccd100e0e7810f07b2008c009818e86970354064840282bf057c06e817707be0f941ec80d501920d2c2488f0f0882424a1a5c15f01c639920afc17707c601ac0af834b212240d485292bd238a400a1a5c15f02ee0f7c03381d307b20354064806b0696378481792bd1ffe417414c8c8d04e2354c24a434b839e00dc0af807500ce074c1ec921f043e47148e8421f9dce3cc406a80c9191a12546a9829882bf0d2c33f8a130d02073c01b817707ca043c1ec806b00d2019c02e815f0f2a1a0c7ea8f8b206e0c4c11e81a101ee427c22c837f043d1a0e0e780690cfe284c0bb83e31fa63e24204c1a1071f03dc912421f843e19a21aec1af2449087e10f8462869705dc1ef83e521250c4e011801304db10dc8798d370785063e69383c282ef32740e781771fa23f240c78e9f04ea3544033851b1ea9063e0348f6b01ee01ac7de810f1e5200dc1ec805d0046004c779808d01ba063c347809f0142095421387791f6a4af40ea86810cd2462c1c781131fb612c41e1418f9de603740348f6b01ee01ac7de810f1e5200dc1ec92270d4e476c95e8113195e3ed42588fd91fc61d7464d8fdb07d23f7a0bbcc9d00d205dc0c7826d03423e5c1f68f9884db41dc64e81cf029e038c01b83d907d211e40e586c3244e1a9c03a8f0d00d241c483e8f7d0eba03dc2588112831f063c64e80e3039e00dc033851b021e0324035806904da11e41898de320623e1c1ae9207034220d40cd90010e9643e4467431384da11e464e83ed07d2073c0a780e3006e043c1ec80c90046004c1a580f703420c4c1b081cb0d860a543538d7b022612c41e190b886270f640e78c9d04da0fa40bb8ceb07da0d2c07b91dd06250d2e0348f988627053c071803703421a0c0e4840905861b0c11990ad21621a9c804811309621d72136c177193a073c0358069212e40fc7cb80f723a60d541b08e550d05063e0bb86530a9605dc1ae818f039e043c0c9818f0cae194c32c8c9d00ce146c0e7904104da11e43e58f0d1916420a136c14f01c600dc069806b00d240fc7cb8fab2022068411984090e920d5419382bf05860d2c857418f993a063c1898f1908f23c1c0358eff0cae1964033851b0192322c3e58295046609b477c435d82ee32740e7814f021e01a4033909702be47e2189c1cf031e0c4c64e814f006e0d7423c80c9065a0cac14a907686bb068407180c9198220d412a832b052a1de4786431380d23e1c7cb8eed08f219640348021064e0cb412887db1ef2095c7af417781a601a40bb81a1033e068c7c38f631f1e342c1ae8313069d342e0bb81a100d206947cd8d0b039e019c28d810f07b2486c87e8fe1033505de1ec80d5019205dc24a4f5f8cae019c28d87791ebe3fd2841c0c924313c368fb82331fe905de64e81cf210605dc08783d901aa032424880c91af6110414c8ccc82ef073c087819b193a073c07180370d821a341ec80d501923c340bb80a08ef3004c3bc4f5f8192322c14a4f0d8cae1964033851b1e1a3d7c78350838a5a32740e7814f01c6072a64ec067039e3b0c64e8eda9cfb02440ec86689ccf037c0504c9d9cfa12c403384bb1d9a0f647338067193a146c7aa8eb29cfb019c0348e7d028e043c448c1611a4e1e9a441c88309c6224283dc03d022541e635386baa083) (q (ReplayFast.packedGroup 6 0x3ffc225529fa53e298295ec113231a072a958d2b109422cdc0c1850708d6130c1dc92bb8702107a95cc6150c8e0abc2ac86109267139c271913d126522c631588b0a56b04740cd514b893217bc8a552b1992a0ee491a485188ea2142957c1f7056942b62c090ad0b114aa62aa9222a54f06f489952a58a1230ba798c5bf1e61309630a85bf1b352fde612850d17ed34d60878d34a45708ec915514ba296131a58dcb330a1a2c6a951d11504154a7e2868a4aa53b0c9c372929b84be02740cd529983fe25f294bc2051b9a12f415d528b83ee41da944c5c70bc14a1e287850918554a163238031055e1d4293fc65f22f5423e6bf8343211d49f61dc84c2a4ef142462d52758702108a937c49f1e0d49b630e8b52a4d30ee464a5267821e0aea932d0e70f0217b43764dcd840a37348ec8ef38bd2217a625cef30c69304660885110a123022608cc4b0a1a3042930c11d0991497e7238d72a447191c9114c058a2214246025257840a07fc4bc5251840a480a923d2470a1a14246095247989a144460552458c5215743084c5398a614246315241840a07fc4bf4ad59576143456a522f8c161804917523f8a122b9291dc24d224548e656b850915bd48d691a85090a22303291bcb3f0a122cd291acc150a1a313a607cc0f0a1a3122918c4e32436159a4bbc20512ed48be114859e8c6718cc2638781021e475a915c32f063d488e1548d2ea43f130c1c68dc8a437439431752198942130c69b8381242701641e25211821e44e2904c38d021e480a903c1f713d9480e85d8dbe9e5317a47944f059e0a0af28fdc10f1a6d47e66328511183547de25091ed80b6015c2634c29985214345fd51e3985e143460051dd8c26191c15486250c213a6e74d824ca3a30c8c06c824d068a0c6a592cb250a122c9a8e2ca530a1229528e1c1f704b119de33b8630a38330bc2848c389b9337248b54a25840a28924b9c20503fe25ca8d1c50b0a26301274dc5591d35467e285851318193446150877b1a21466e0fd90e6a333142c2878ad49807142c289850f18054646285850f189d45fe0fb89d8a2ef0aa46bf83430c4a0bdc39e82eaa2eb07fc4c0434986921cb28a7c6cd0efd43e62a7861b21cd438e150861f0be1435626c8ae09a2b16242c183bd1a2942fe0ff8974a177391c15e50af864e060c281860b0c1e44ac2c3843d032d42b6306912aa13f129c893484d8c56213284bc2052013402486c5091840a0a849088632a11f1cf445850838c3618c283ec20520ef0a8415a4c9b864e326a838c32305520d0c18e50659c8e0ae2822c4650a9141061c4855ea07f07fc6b9501588ca107a808c6470552364a804c2a12421400e3138610821b0e1c08691171b313d4e0668f52a003026c86b84c3098a0e0408c80309fff3664232844c97c324c45f084e912b524c627184e712613f861dd8d089fbf0ca46b84fdb82be21b2434c15f10d1219e0af88669fb31f3c2c44fd181ae3d4a7e4c10f24e13f160b58cf49f7b00b400d81229f6b45dc5774fab865e0b227cec3b124293e6e24380d89f33044415b4f97a42a11c43d44f938c26197432d4f8f8272134a7c3c17b032d3de61c48d989ed70e3490a4f638c4e132a7afc6270b3d3d5626e8bde83db07b40ef85829ea7094c0178d9897c7136426e8be29e97182c2ff84ca9e630ec48814f29a42218d278cc50915b53c368d08d989e0f188c2654eff8dd60ad277cd0611f8a14d483246f78dee0d6a779d1f30f013bb601882b11dcf12ac3084ea18aa23a848b84edf8aa203126edcddb1d8d3b5e00d82109d9717cc32d4ec183fe0aea75ac02104a53aae14982849ae3184c6b84ea19aaa16f274fc5c918813a6e0ef85869cff0ec42c34e7d8de60ada72dce5b21b139ee79c90d89ccf0ef4732c2090b0d398e1de844c8fdf057c3f74e558de649c242dc15f10b539460f282529c9f167c2d54e4d8c3a2a42724d0d91521366e32391a29b1f139c8cc41a781c6069a189c0df062534e607291c09923038c6c7467381ca19ca097c0e5025d1f163e28c909a5f185c8ba49e581c22792696c12524f91ca601a87288dcf06dc3734d23807a399a690c1b92405342e0778298996706f41a84b59820e32ca3b5c0ed0ed508f6030823c8b23023c0498d2f1a5a024469192a71a42435469c86050bfa2d6227dc1b709f513c62c884f099d719747054cc18092466a657c2fb1c052fb65f68caf016932c6336841f09420e042634caf8032093264ec1830a09326e0c185030c1e448a64cc08f012233d25f6c0cd049a00bc20f4b598b1a167c46348b98fc6170445c4b3783061d72467c5a10c7522c615482ea912307fc2b3488383f635ca41ac7550da51f2e015801704211ee60ee822e8f6718342ce47ab81860f523d4c5e51b6218d23d3d19100ed1e9602692508bbb11b42ee41d983b2467a398cbed0b922fc238bc6290aaa1662208c4111dca1c5c774441188221cc2202c03508091e562b68789a20e178227dc10d09f51de602483f72335083e0ef820e8ebb128428147518c221d343a5c55d00611cfe1a983510646448a39ec1e50499101606e873f00e9069e0d38149080a1cf2373c46b09fa14aa341c1072485150607f82d3196114fe313859889e317fc2fb86050c16100e0f3822c879b0f9c218804101c2114c1bc91bb0e3647f4338872f073a) (ReplayFast.packedGroup 6 0x8341938957063a0cbc5e78b55107e2bca4abc1831f662eec0e289568427016c1094345864e4b5c1a2531783f6277a96dd2a50a1e0c9c0c191230476297c6228ad3040a4c428aac5df18d6143c98b4345830648ec1938183005e0c741a28d05094e149c28392db22aa107a990c183064e183c1548d1b105a14a497d53198dc61c1a98bc5df188d4c4698c82588a7f183429f4f578dae3d5a624cc490c69344630e8d10a53f12dc25c9202a50b18bc624d0e51c5120662858c488bbf177c40c836318c92b5603982388bbf206463485df262e20645fa929f264e2b522efc3270c464c5c2a888190c260d8c8c8913d093e32547bb8b811c263f84262838d07520464988818b250a05ec89684d1027e1cd4328916b0ea61d54368876f0b72177c200847108912986530850b14a91e263c48e28a323464461c52c9864e00ac964531d939e14344f040af815e066a8bcc09b22f14c5e30983270306188c68284a71bde14a415482b1263a32bc996517783060c9c20b931725893e661508f98903345dc1b193210cbe4a947bb8819246945d61029174a2ef4c84657862322ee184c19381831a0a129c2948def05624cb609f93289b37143c569497783fe25da40cc6131b36188c5c0849f192a3f8431d8d27075216b408c881925094cae7238890a653188c2685175a2ea2862993c20524114c960a882bca6434c841b1931d2647142462a5209992a48246935321a63a4c8489e92a4a6434c8498e850926454c463118613064e127c64a8f7702424c446f7532398ba29ac4ac8551038a2b74102835b0e0e1d542b5850f071a32546175321a63a14245de51c58a1e471298cd3191c514c7e2e48aeea63b184c19381830c4620b468284a70a5237bc15492fa9bdf191c6f7923aa6370be431f53198dd21d6a98bc11b015e066298ac50f0a12309a989c1fb11b14c461d492c4a61f41dc7238e28a61b0a84965c20510bf217c714469d8d3a179294ec5e525960d5a883d1070bc92b3e2878ace98a33144533856d0e064a72985c5530c3e17242c7c21d0b1d3e6e1d7926088ff11fc7cd5309871a3252710c1831c414bf60ca819725cb014409152d189ca2f62965c6790e154ac6254838aa26711ac33650ad8952184274dc4650cd9351e23b87a88dbf462c38d436386c61b7c32f8c2525fa351a5fbc05503311b7e1b192b1064e2fdc96881831a0a4a9c8f390ad22664c1c30786030a0e026c74d86dea267060c19383631a0a479c85682a922664b2a971c1f713d542be88885809d37194431d4bf7864e42bc5fb81831a0a3a6c97292a7260e183c283846b083e006c1c0878f2266161a5fbcbf7215f0d8c2d383270c2a16fc61288450c6e4b440c190af25ca4c243c785870756129c9715309815e065a983c35106394b466a392b1254b143c9524e9b864e060c972836325620aa48ee8e9b247612bc17c92d09d370c9c0c192b106c6169c15486251d36194431f53058a1e3112975c3b70b094b4600c92d09a8f0d8c9588d470cbe3094694476d8d9a1db26a3d2b11a8e34a69758c388dbf4b9436f8d28a25b17246334d4786c630946a38c6923ce42b42d08639052e175463385c920d142b62df8327215a0ec41de88452259351e0c191911a8d4c0e2ea9086a60319441ba52ff8a1e4bfa899c327254e191c0cb9143012a03348998c7b17da0cea97fc511156d4be6564851315754bde97c92f6a5fb4ac497a52f98a1e4be297dc35122654be62888bfea5ef30dc2898c12a5df11ac20f4e9b9d36448a1b1c36325624bbc97ac50f1803144460052ef9a8e4bae2898c149a8f4ac461c4d299a8e34a428352e78aaa14fa36fd2cb215a0abc15891108cd7075c33586df25294b862aa85848e6f04e439b48b1868622c274dce9b049a300e00c802f07852fde9588bf598062fdc288850917e94b2e972912b0b05213630a884ca25b0c9c97285bf0b02160c1d5912d2595470697789349df3136426e84e1125d33c667886309667142c2878b3286c70c9c8e092e50b7e0d8c1d885870f1e02bc02b819886c74b9c8e09155064e4b942df92b106c6129c6648507092a398c3c785871a96065a731c5bf015e398a1b1d1910b7e0c9c8e092e525e21e3c2c392e70756065c22085830b62309497892e106ca0d8c1a285bf108a0c9c97292b110b64b14891873d25d63be461c52f3a5b22b4a978c5bf003602bc1de8ffea5b3142c56e4c4d989a4b62977c4db09be2f9233dc67b1872138c5ed52ed9872139c4a851c183064ac48c891c0a5d7189c295846f88de167a8e0c18323814ba65a284d7162946668cc8ad28cf7136426e8be6897f19ec25f52e78cc63092972c60d0ab248ea626c50f0a163132971c6470c2247a496252e1864e0c7418f82af04994b4609192d0a5b34b6461b4bb9964e1374588495f8a1e142c5dc493592be24d426b894ea54f033c95350af8b7e42bc64e4845812a026c06380d11089007604b801d259d17be2f790f4a5bb4b1418d52db8042036296cc50918594b5e04b802724751fe630e861b16a11fde3fc87f725954b5623b8479155916ee2a985c90b752b062888ac0a5a711dc2ef52d1864e065255cc5110a122ae2967c31d063e026496252cd812e026418f52cb864e4b1401892c982fe48ea962c2af056200c2960c55903dd4afe23c85e4963314442848b189fff)))) (q (q (ReplayFast.packedGroup 6 0xe34920920297df0abc19386471f26171432e85df17bb325421f854a96772cdc6ad8506967310042de4acf860e0bba2dcc5510b712b06236917892ef0064091819a92cf142c2898c08926714344e545df8bd6177c4bb893312cd29a62858a66941f142c56c49339266278e2858a6a9267154449992d892ef311452f855112662b4a4b3c50b15b24a5c5334933840a3d5a2f5c931055d0d8e1cc83628bbf177c2f5893292af026c97d4933855e24c447345eb855e0c9c3238f930b8a0abc49887db055e197449883270c8e3e4c14f87990a96110c0cd810f25e624cc96585ea929b2b4c499c85f040a42fa44fc50b18b92216569930d1661177e1578885113e177c498c51d1a09227e15783270c8e17147c94885910a227a473cc470a16317a465c6610a95227e623889d8a1636ec62f488b8a8a152c29186510c9e3c342244885a5920c9c96b82af0c8e3e4c32e8885195e151c2a585230912110c0cd81230032004c8e848859b7622141578647064e0a5c32e8f931116121421f889c8bd7142c5078a4112ee17aa44ec50b20e60e5c5ef488b8a960aba442c2af0cba0c9c96b8885063a05ec3cc854b110f216c1a24885855e1974197854b08e24a745db48038a16316a3fbcd4d0a951f76193817b254d1f6e9478c5c8f6f299c628820515b11ed6310865d22a51e6632e8d568c670c9c96b82af030648ec24b802101b2105428f8c9c8bbf177c285850d17fd177e616851318150d8e1cb8bd0868b122424080d8855f0abc1b18c65055e0d8c3cc83450c1e14442ef84e70c6644f42618931075e24f2319c5110a1e183c98a8887110a2fe44a4818322ee141a2efc509068a0aa414f860f0f320abc1b186330f6a301491c9237113e22747f0861d0bbd1ed6154829f0c1e0c9c0c18d050a0e149c4ab810f15d639ec5a646338a1e0abc1b18c3e8bbf18cc96243458f6e0abc2ef83630f6a0d142848c0514c648e424f913d17023f844a9820d13c616cc0438bdd03ee01cc74a47b7855e0d8c3db932126451ede15783630a121ed46248c548f6b0abc1b18dbb262918ce1d486328f330abc1b185df18e515ae2888c18855f1e6463487990ad60ac4157829f0c1e200c44587b5098a130c087811d02420e343db8dbf0fb61f74477803109d20e9452147b7900615ac30787b5098a048408e84c311161e6415789010fee13a41d28ab28f6b1ed43db888b8bbe1e6463548058752130a401c805100645543cc856b05520a7c445820511962c9c25b84b91b7d232e2a8861d21cd222e3cc8a72900b34748aa48038f6a45543dbc7990ad60aa4539820520122d1a3dacae50f3315ac15882af0c1e177c3cc888b10061314261811d0242201449984e7074a1ed43db92c4900b23344658967006213941d28bee9007222c3cc856b0552200c40288e70a122ce484b8a6691cf0aa414f860f064e060c68d850708d6255c087926d21e920163cc85df24ee1e642ef88cb119a222c2b582b1055e183c19381831a36141c2938957024200c42888417183d200e3cc88e70ad61e64401880511160ac4157860f064e060c68d85070a4e255c0908031082e2b02473c50915b1222e3cc856b0c1e455447384e709b22534447888b250e14440c1850722ee2ff2473c56b055245543cc926d11ce143c596909114b5239e56787998ad60aa415882af0c060a7c3078a691802466c918913d1f66138c27391eb098a130c0878121071a36fc3cc8b3b11cd36fe10290651b7d3ece2848fb2a4633004952519b94d234762b582a914322a4430e8955133130062b582af0c06183c19381831a0a141c2938c0112ae04848f590009803060c2b5860f0a0e34144168a690c06366c68e84e709b247a44a89177180134761548d1d1e33143c52f4d1d840a143c8048b3096770e940184a699e3234742b582a90bbe29a41028509261e2cea78cc5df1e3234768aa856b05620abc14f860f0bbe0c9c59b81830a0e149c4ab810f02422bcc7118d1d0fca00c420b8511149d347610282b90de21b5c68e8dbe996314445614a698a1229a24abc4c7033210f4658456b8ad631a42b58a73233615444ab820521ce3bce7798566a33715ac2ef8c6aa1e3189c308874b8ab61d2a624c617064e12840c18def0c562ae24abcae50ad714242b549558aa2466a2b5c9570ad60d1496d913d093e312487884e71a4e130c4768955021e0e3492850f18ad60d1462e8c490ad60d144ab855112ee3d5e7ab85669f6729ac59e861d1f65312696d856b227a0d144ab8a0f15b223fc273898f03f631227d9c20525093ca628789d48ad70c9c96d849f0ad618ac30b8def0306255c7d986471a5e153489e8a6b12b20814273923517022f7c79492309f670c9c24f862b0c2e37bc0c18adc9b770c9c0c184a71a0a48ec28385290a4e0084017841f092e36ea55cc32703063ecc682456ba5b62ae49968a6b265a127c62e8b3d0aa2081415082b50de21b5c68e856a95734b6c4ab913d265a2a2447f90f115721e1c5c08679257e2ac2996c32726594cbe2f28bbb8a760d6a4abc50922aa185c2ef864712ae127c1a28adb14d2316c102930f167635fc3158df10499255e4ab8d2722a9255e4ab91550c2e177c193849f0c5637bc0c18c5e92af45542ef832712ae2eec996cb3703063ece2949306977725dc56d49578bbe455408e830706c6) (ReplayFast.packedGroup 6 0x2f5c2718c34a4a3094c1414eab81523aaa925c04f010d48e604a809b089548de04b809b0a0d48c63e28ee8a2ab04ec2684c4997aa312200ec327012e02640678c7b00392eae07480b49747155c1d6858090c345545d1851317551eb60a781431ced1e8e3d684e309ce1e8a3d6c7ad09d2218290fc62b09a1165e2cb8610a4070cac0cd4b158c5216724f1cb1513c547a625084a522b9478e2118070a3a31564103858283db07b412951cf8336065c0808da4a00b0ab48ae4bcf905a37340184b5596aa2f3a202ccbd1d8e40142028233206d42b631590aca38304742a3819309f613128cdc511131529a610581dd14d1464611f8258a2f314742a351598a3a34028aac50b0a1a2e824c4c98909c626428a9c11d1a6d4546289898aa23f0eb425184c69fc3127c7f04ee78c4e3b9a872c0970132448a694d2f51a5142fe8ae81969e1b026c78650978a1e277a7b6c6451ed942464d5851313593ed606382948e6f0bac39b83069f670cc45484f6d97aa3d52436c18110d93d56253911e8a0b196c925819686770cec28249e580822792083c1b3020e04fa795c1b522b933a60158ce89e4f39bc0cb819b012e39ec080925300b201c4786c38100612d7e5af8b6309ba2dca5afc4d916bd3c1621185570702161a735ce811e5639ac0a48f269237246c26c89169d033a54740814f1ed93a560a181451d1909162db82449cf700bc015864522ba465c06b8bb99b5201c21c3c38708392c565dc84e3162939268f48dc496ab2e4c1988b549b9b12bc0c08dcd1c134bbc2834dcd8a02140c20f8181222d36fe0be85029b770a9c54f4b15961e2c4426c8b149b5718a45ea861097230cc45c84d5d806e01da6adc1c506b5347e4d489b70662271a68ec1f704692d7e2718b5e99c307dc9354c9da54a4642643c1bd09a5316e065834e98a30b4c2684c498c563b9a51fca4309b228fa5eac2ab17a91d5e02a8756948b291453884d714b930de89e830697ab0ab4018492d986e24b42738bd4986f138426c892e926b470449a92d1186d307e31584ab055a184256cd0d70062046426249578cf6255a534c62b22a1283e0598448880b3b1c2028f0e93c74ba4597495797e6311c26b8c6a929b0cc448f48e7a036473c756488b85661d32443c0590245040e08181050c212216054819690db12bc2814803830212bc68f47b7866220fa31fcf55185d17ae4ac84df17bd177e8cf91e285770ac42ef85eb055e19842a387dd0a96121415d8e1d0c7e1374443463f855e19842a387dd0a963874242886d068917ae15785df12620aec47382af0cc2151c3ee854b0576387419386471f2632bc2218197033605fc09180130689177e2ef85eb0c2e0d2419382a925ae0abc3238d27093e18ac6f791eb111517ae2ef83490bd629a415885df0bd618fc6228349129a283a31fc5df069218ac2f58c4510060aa496482b1055e197431f82f9041a0a5c25b850b0f6e2b64091820500b23fca2f5c5df056217ac4428a5f0692278a442c349110a4b644a6c4b71b9922762858bbc910b1544569820521ce17a442f45eb8bbe0d244ab85eb0562177c15482af113a197425b916b0eaa1dbc319c5e508e2152a2f5c551055e0c9c3238c471f2619742a5844303362b4c0878481840a3c121a4c2a9055e0c9c0c185eb092e448c91d831d090200841a445eb8306253431944138892338420991128bbf0ac415785df0bd6299c4428a4709d244f447b48858562177c2f582af14ce22145f884e9227a25a2605c49f243d22161578a67264e2ad4274913d120917ae44285eb12ad29a65348a5a92af278c52f48858bbe0ac44ab88850fb52fbe2428544910b2fbc44284dd156a4c3458b4957855e0c9c3238183032e255c2218439180232742fc90fc97df0abc2428957110a142c59e930d15b92f7647e84e9155d2cee25b8dc88bbf177c526cc79149a2bca4abc32703062534983860f12ae30024a6c2af064e4a9c2a245df8bbe2cec15745df8bbe0abc4a68a5b126229a24a6c2af1262278c5068a1f054225322efc2af0bbe2cee89e8daa94cf357460545df855e0ac449885df113e0abc49892d9040a4a7a2efc88518890ac615783270c8e177c30b82b10cc2196c53385c4966f382415a4a678bbe0aec1584a4d95024c345aa42bb8c8e0abc30b83270cc22f7432d42b18bbe0aec307860305620aa4262811d10cf134464384ca85772fbc2ef8c1f10ce2cec15d84c90c6a0e343c0875522d647643db850d14990aee59d810f18920aec1028a25949a1434533486797de177c60f886709920e3431a87810eaa45ac2b691d92531219e2ef8bef1892177c1578b371816289419392d70c2e191c433849f0c5637bc445c17b0316222a512c5df17de307c31a8c490f0245341848a24989318d4616c7810eaa4c248b54c1f97de177c60f8af11a4e1544964832725ae185c3238121093e18ac26191eb071a1d442b290e51f69307e57885df183e2cec6044c1f97de18b42ef82af166e302c72487810eaa45ac1c684c9023a0c042d990a698170ebc24291590946152c328844722261512604cac50a1a2b72512c2b7057a0a845124b3984762ce2600c1830a0d222e1a2888a96770abc19384a1030648ec0178b3a966f0abc1938183166e48ec89184970fba147c010872c97df2fbc2ef8c791a4e127c08784c315e6)) (q (ReplayFast.packedGroup 6 0x34562df8d14a51316fc2c050138772404c6924e7da2d637243ad85e91cf93ad61418eb50e59486e90d916aa4af04746bd5207864a481c12592dca40f00c40c392cea3eb105428f85009ccb17041df8e64a37f15641038d249c6f0e648b546ed99561bb471b4e25858a0dd2376c3e31c490f2e1e586eca37703946e5507b81ee04aa0edc1d503b60ad2112c1d504660892719c45307a935de30e8e329a2f264456f81fb142133de92b920714d91a6625c8698929f17b415a494980ee48a40e846999292043c34c8161129e04e430b8b30929f185c569894f0c26185c623494f85422524087869902c2253c67b81250c3a18c43c3877f0cf21bd416682170bee17cc68b8d5f2512167a6afc6150c2616aa68bc5391abd33de30b8c38929f14b430a8613129e16cc34c89490282357c6558e25006e038c1f28cb7a65a01da4a7c949021e1a640b0813926a247d234cc94902821a6425d935d129e37cc70a815b22c2345c71b84090342476c3618278929f252434c84bb0be617e436283f5237e378234cc9490be617e49ad894f0d324d644a4853d26be056c6f98de907ee1b1630a86130b651a664a4814126ba1a646be8d6b02b633dc07b84090d5a1ad48c586c51aee330483d8cb69aef0f641fb84ed0a7a35da34cc9490be617e434c91bf1be51a6634c869723751a6630a804d0422077c10686570caa330434c8280a37725240a083d907ea4d7c0ad8de11bd2378c29e845309da46ec9b0d1ab0e754d7e2f985f909a14d762f985f926b746fc6a4494f8c9e14b42a5894f26b6357c34b8d3aa6b703c44a4814126b605b466080851ad632dc019815b01be4af467b494f8c9e152c29689490c2a184c021894f26b633042d981411be633540ad80df257a345a9adc94902820f641fb84ed1be61cec0ad8a130812345a4a7c6150c26357c1fb85b29293253c4a453598c2a185c61889d703fe2b22642c18320e1253e0a98151021e184c4a783071a91253e90186ab190925264a486130c2e12e44a749498c2e252425c88fc9293185c4a484b9268223724a4c6150c2e12e44a453578d1a348a388d1ab0e214d5621e83c8999f039466753538a4a151a1acc61d06b147d68fa864f0a8e152c29290dc986730cc273894a92bb1364270895ca6a317ec32b9350a3eb17cc2fc91f4a6a34394185487b808a21ea9a7c62905e5187e151823f0621163e30f858e99e3154c2e48cf0a69b4a0468e46cd8d9a1baa9a5c33106ad4d2630b90eca62308fc9885347840a3bca9a1c6110b3e079c9a1534584960c8241cc01910714d0e170822aa68307fc779533f8b82160a883c4750bc931266248030a053441c2b64387894e0e1a576cebb153b40a41198ffc942b285454e823f15d94cf6315813909a14cee322865aa57b03dc0d092bc975701245d5533997720e040385171a2e2137490d53379a4e016426151e58c3a18c2865c5bf0b110e2e20b838aa0870774172822a8d43068c07386a08593187c10e82c88e0b434c19887049b63410c860858d2195265e28e866c92ff27e44cb820512fd2ba60fb81fb15d1288e6d885e4940f281c54681f71445281e0ff81fb140d3e2e01c80769d2747940aa81491f1539ce739815502923dfa739ce931ced2196739815510c93a4e0a58eb89ce73a4c0a58e72a66b445466c533388d613f48d2533188d64692996c6850d6e13b2993c37f08b20f42991c03500ed4aee06580d7092121d623292ba861f0a9c18747ad90ea1eb472e4eef8122023c777488b805e00b444546b9a2c2152a34ac6b90d294c860268211041617042c0427981ce09e20f2c1e50455477e07f91df027d4c6e0258122886710cc12f530fa32a176a278c4f10ee6161a5bfc3e116fd4c361c092ee80c3018403182cca08b147c8228500a5f70c8c281850708d60e0462b92cea4cb04e40b34ef3a4ca179c7795265a4ca18c252ec13309a10e2630585030a0e0e2497748ef88d61072475d2fb11de136447548f594ba29c426d88f4a5f7139c2708a548e8b145c0ba91b10e894bd686b84c2a5d30d1c12752db8956134296cc2f5049d4b5e88984caa5a3016c78652c98cba18ea95fc58d21351efe04c809504f61efa953c45f23753dc622c837f079d3ce607c819f02e9225629981a519211a9601b86a490f70de41ee84bb073921d60a781491e4921960a48f7086670ccc1ab4863876617048814859864e0c723fec0e3039248a403b47ef912a1fbc31188b310d22e04288887a8fdf225431388b302be1fbc4328b810a2221d23f7c6010c4e22543f784c302be1ff445988630a222162431c38d02be0ee40bb88628ffb18ac06a80d31b8a349c295810f1a1a0e341d987fd05423ce484147fd82ee20923f7c0d501a620046e2852b1a1a0e343f783b302ee1ff244ac8b30a1e22526d8cdb10c614a960358069253f18342ff82ee85930a9c19882c8a53b17048098586a53318a42cf52978766343269cc4531a7110260a18408998b02cc6624e678b86399a692c5bf1a494a3e32e854684ff037c13f51d18b82474273dc6471cf54a1e312865d26351d3e0a3874e9b23018c6c851d580c247523f9c0610fe5233e31088cea4ef12ec1d04ccf87d200ec03b4725829234e41f191190e4a00340008cce8ddf1bbc938526d8526036261ad12f110d2f8e02c83c286b30d643184bd797c6) (q (ReplayFast.packedGroup 6 0x1164206464185f219029c7c453271d4fc607982949973025465c532381ba4c8a8efc15723bd491617a92e8803b00a400e4eef811a3bba8c0c49f266d45de0d9918086970f6c1a5474f81ee1d3a8a3c32924a1444e04d91769b9b005c6e64f278c9a3c9a85cc65322f13a560a38e94803b005400e4f558c8a3d5285bc2ab2489043627f810c8d931b241c74edb80ae451a76cc0df0395321e2328c8698ff06d4396435f86be31fa768c4fd222524d676c893507ca0f841ee8ed09db33b6c85b83eb07ce3b6285bd0b707da3b3276dcedb21714fbe09081190e95111e2df84850762111a9f6c3f707ea48522e8c5d10bc14fae23885e4a7d3150434f53e7a7aa0aba930c3b924c14f962b085aaa7c711e485153c186564f029f0c3b5098d4f7e2aa925d0b314f7611481eea7b711c41eb4d758cc20cac6ba881c9b6f36dc31853d9a39e0a129ebc627093e132a9eac5c30cf9430e0b591589db73b6c8614dbf98ee172463c44178b7e105c1d5844a8a5314a46df43878c26188c1c38610a7a7134407f8866a4ff184c93f50bba17635ca9e8c1ff21762242201c40305dd4f3e2bc85ac8a83127c69384c300b20f1401683850702132c26881bb02b2490c09f854100e234ba176c34305520bb28e2c511149129a629691c482cb04e48b2816517aa29a22c7c7710e1e163a34ac041073a1a5405053cd840a1d548a6894f0acd4f2e9388e4722d52e1e5be850f17112dee5bd850f170d1c962298724a79306840e553c782a209e29e2c1510f212cde1518b368603198432e8300a7870ec48654d9988d636628bdc66122f54f0617a836ea77f13b439d870123561b0c1e780c1017a072a9b0c45f0a660f3c9b084eca77b0cc45cf451788b614cc28b522987d622549149394a31b054413c918d0f211a9607c86a4a777065c02881948b7708fc2dd53b98a46134a9dbc1ff0ad20af27dccfb11d0e08cc7dc532b809a021a825cd070b09405e825901704663baa320c6250c814bae2aa85a325d5214619681948c7f21442f485e70c7e315456e89eb03fe4cac15a45699c8e15a29dac1ff13d54ece24292149cc312a4268416580ae01340b2463f95ba186c62c85550c3218fc4ac85990c3631642d18bdf09d2398231fc61d167a186c62c85550c3239842cc85a31bf218fa760d13d185d22a624f8c2e90a32b7430d8c590c3a2cf42e389eb1cc222a46178d27021e21447608c5490a3127c261855524d20ecc9d98c0d17be214437848a9915a186c62c861d167a22a42f486190bce13742708bdf12b204e426887f50bf2181c30784ab276e1b4c9a08c550b4644149da82171a3a29aa9dbc8ad11521d548a68891255e315453593b58b4644142e088c31b2a1602730c9eb0c36316430e8b3d0bd2179c31a87810eaa453444892af18aa29ac2aa93b31cc2043c6bd85dea767349c911810f24e22e0a9d8c44d089236661c08d98a09f0c9c18d4c078a26301a527ca7108ee293a619c465087219b24aec95d18653c2e8278f0aa75f12142265005836e45724a0c2a9200924ee49c893b09b2250240ec66110393b6e49a83e91db5442e2e184909beb49746fa4e9381e6442a744ce931d114eb61b582b4a75717042c34cf98c0233e29d4c3270c8e185c32d4a0f8b86283a724c7ef1c914e9e21e9274a74b0cac1b8504fa09e095c7fe53a38872353400d90148e9303ac3a453a1887a37ea6cac1dd1b294e7e232939e867b124419e8494a73f0fc4643536b83ca45b4141518f8b92280a112c2250072463a3f9c04f2369002622981a102960f843f9800926d51fce0a583e103421fca3bac45307b61dd29cec0f3191a322c2e18298a4b703cc92d400380ee000c113539b82b646d22cbc5950b2d48be155922f24894e6622b829124014e5e2778516a72b038c0aa8076a727162c1ea4245851609123f9c7f3079d4e4635e847ca71f0f6c5b2538d87ee035c0658299191a125419e92baa71737c41294c87886e12420dcc1b9190d4e2635a92b307a94e1e1308298843703bc10d518fa31e01e20c7c04f031d4e1603380ef01b136563a68d94a7070fdc044538188c20f5243ac43710e94dfe193819a9fab09bc3ab4ef9865a02a40cd4935926a3b4c1f190bc926b0f6c1ef8ee2925b24d44968ef909d2138c4a34b8f97962e3c1988b509ed32d345e4833117152536489894d12553a267ea8e89029a3da29beca8114e6136452f4f1f829a054c0aa8f1e91eb23ac47a44cf827a133a9bdc08126df4dbc6f653798c2a06c29bbcd790d32337a996c09126594dd60d0812ca6e7016c1e4471d81ba1c72661c613060e330a9aac0550c2a185c1c09354a6e3184c1838ce4a6df1a64672536d8c260c1c649536b9b3a1fcc00683cea6d3401c81d82331d914d9e5458a21040a2cfa9b2c52b067603629b1cb3116fa0cc45db535d930e25cc4e0535b81de44d60278084a1a703bc0445003893e400a44dc5bf113521e686c913521a520ce419823f10f1226e1dc923890e720b4438c89b10e61424438489b8a1a144444d53598766325219dc64501a2033c04d809706754d4604a80990ca2194c141532d85124752449c5130a1a224a876c5c321d9229e30a85c11aa521162df8845076248e241bc837047e2292190c099012e0aa419047b38c061eca449c8a711254b3e04c8097064a0c7a453ce23114d) (ReplayFast.packedGroup 6 0x1743dd48c58b4e359245ec16b061d21562e485e0902f0c9c734480d88a60f3a3f7c51d22cd064e0ca8deb0325017602e862b0fde345c02e82f911a51fbe40687ef1189176e30d85da8fdf2154841878b0dfe0174035806906ae0cbc3f782f2901b3f6c02e8629101a168c8e5480d917a1f5468b805d102e0be442a880d100e07fc1ab870710371d548a6894f112120363ea93411019205e02e806b00d20cbc9a787ef8c1e365202ec05d1fb5176e2e48db6870f0a84a074351865a02cc2e18284866f0cb42e08f9280bb205c03487f50fde050442a8e6f01aa034c06480130042188c8f3829d09a214b43da865d0c1e23146b183510bb61e6410883870faa01ac034806700ba3ee410e8f7320423a5c80e902b2046068423080e3066e024c3c2481785fe345a3f7c7ef00d2019c0b0811d102e371428e850b10351fbe45987ef23e13656034921e9ac306940e54d1980d2019c0b34d179a2e01a403381670f75345e03480671d1133de7bb91e0989308444734bf780b22fda3dcc5a7076618ec3288d608edb4c2c3b685e08f4b1c5c11747738c2a191c95c8eec8e2f15640ee85828e231364506468b99ee345a2cbd15d032516560ae819a895f057432b819a825b064c157915c80130774026800904560214063937900ce04b410d441d886201041ed83790eea1c441cf412d801207741158139265503d607a812c87432504173d04f22b90b7688d937485130c9418d421b8c5613443fa86070c1e05ca0d8c091011a024c780413186f204c20b9d0ad189104c6032846123fd04ae3fa9320824f12ec02283a0821301141bc9276820b12bc256803080131dcc00481dd020a164c2ca9320820b45b4026877303ba508410840c38b864eba004c3f5009a07741088009018604147c0804d018e46d409c916c820b0e9c082916d03ba08b42ca8127018601349bc8067222204ac821810900e236aa095d111045a165468c8c1e820b0774082412783ba45f4082c22b03ba50941164009a2da00243b9942522da01340ee82c504220e9c0d482f502c604c488b85d881870774061822a81eb11849c440c3801245841ec804d26f2077403382bf01863d7486790c51c72051c83d82110d6a15fc1d892b31ee2432404d8f0d27f2165c38b822c8187077411683d90b1603d406186b5256638ca061c2bf018600247968fe701ee051c09540f59fc6030e00483d9034203d48b682bf018637f42c58105047a1ad48ed92b30d86049c9e390c6824f162c71941059ec23d64229938926e9030e8b681250012030c162821b02c5030e3d283d901ea45b43b994250c52162c15f80e703420494004804d00ce06c41d3857f076204148da814102c6471c7a380f7047a1ad49598127018611b4322841c824f38cc82c90b121821144996410584aa03a403f82810ca60ca431d83071e221a2c7a440f583ba08ac8b083d9218a00247ae84090d6a4acc7b890c91c720494026806701860b1484040c383ba3c3415693790422058c2bb83b105ba1844257927480134584a1487b905ce0024012802d020a03d40618e39020a0ab40ee804d1b2a1dca07ac04d26f20774033814b214e38fc66c87190ee60b742e094068187002407a942905ce06843dc82bf07b2049c8ed86c3018609e486340c381ea068415f81270d6a4acc0ee8453272608b2004c06703ba4b4417387b9057e50a48b083d9009a38148da8141284e025c3b9858b00124314864845905110026061808b012e01348da81410efa0b9c3dc82bf2852039c004909a81871dcc2c580cf012a026404b804d236a050417387b9057e50a48b083d901860a24862817304aa1e92144c3d50e3e44649ba86af1f5d05ce05d90591e3643047d68289085642c40b980a480130684229800923aa03f47d74e05809a077403380c7284d3656426821085cf1ee486d82e71f22471c7c642e7809a4de403382e5010203fc17182e71c0a031c6ca50db8f7201349bc8067065e436c04080ff05c60b9c06380cd2672365286dc7b9009a4de40ee80671a323e3466c877d0ee60b741688555018e040c6ca47b983ba019c3dc91df21b638eaa14d42902ba3f5aa14c2c51f99509e8888210a84b1c5c0d8c04d0361501e4618555280d37d66fa807099e3186c678542380a608422cbc46d045a46942578596a843168c38b510f8132443a24ac0cb01ae1252a0fc3230635290e26e84d9148550764bc850f12e9506e8ba899903fb07ec0fe52bfa1564afc81d5419988e136c6354cbb81e612524d3c9a3134e13644cf440d881a32ec7b85281a50208e2a0bc66106ea0b649d2525f836e11ac8af802d1b51483e0ff925f241d50560f8926aa82707fc59b5411a4fa182c6924e558a9e4f42641ce550eb50b261988c8305914ec632c93b0a81f187490b51d78bd2475aa06cdf104f5502e2d188c2a813148c2a344cf8a4a133a729c14b1ca5501e0818edaa15f4744857538381e24e0a7d9cfb3153d50162878bb6a80714444f9540193be4ffe28789f2861f0cc418753fd8c1a100a9fdc2a303fe217a9fcc60d055a42ba9fbc1330fe94fd6146828920314fce2aa85b08fdf1fbc8f54117822e047c0184ed9833e3b62914c03b245100260738008a6eb052c9ba52c783424b1a801c617200537360158dcc9d570cac7554f278c8e3c9a15dc56105750ac62b082b0881b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f6e1d6879e9f9725041794a538a2614345294a69865a414a530ca6914c13f261d592889e773cec8824fb980622094856485b8232048442d4fb789563d827b2c3ad1ec93ebe1dc92889f5b18547aa85590fa93e4633090e89eff32b4822841e9eef12ac8aa4f6d8c8a414a7b3c8c30ca24f7c2a348b78b8222da7b2c555077e3a1a174c49f099d04d617a8347026a0ba27b0c62b22a93d763ce8d2e9e9318347a44f59a656492c2c44f498bfe0bbc38b822c9e7700241fe4e499a6e39246864f339f922e2a796c3a50f3d3c8e00b80b49e430cac95a4f1ba77602d44114529894e14a2786c16302ce046c0424f018a16144c4e649cf8a1e144c4e74eff819603342954eed8c2e191425086109db739b40b74e9d958a3a362888ae49d134cdc0184e878c2e07444134e858c1e0b8c26a4e838d560eee1968282822f128c0e8811707761322740c51313a539d627084dd11f139ce8c083c5192939be14a854a9cd304ec10d4e598a3a427a724c3a5022d0ebe1d783a51a1938fe17a885c875f185c32284a1075e42dc090879e8833147c28091f51a56106480a4b1584522c521d7c6170c8a128485b84c7076a0ebc1d28dcd00612c461a380d8961f2c442878b0e9c7312a44234e338606429a710c7ad0fd93816087913915e137ae0a192bc9b8b45346d5d2111a4d3656181885c9aeb0cb46514d6397e6346e5f58ab516c74d044e44b5d96c614445ae4d198cc24e9268bc66106e9345628e8e1e90bb387442e8e1e9a0f341c5828d07277a2d5a683cb6706622c5a128cdf104a133de30b90e8888b111464a486590ca326c7db814d1ec9326e4328e8498ff0a8c9654c57a2ba208a624d2191c412fa69f5921497b344e45eac10f1af52f3e8a58d10979b222c1e24b8d9be201aa56ccab30a222ab2035c32d00d5253e07780828327470467d811d0992152c2a38055088213ec0c948d38b6638f2009c013221d086e009821a820b004c0824173802605ca3b9c0130ee522ee0098eda822f004c08b48b7802642ba0b2c01302c922ce00993ee90d3004c63f485d802635d242dc01320951d2e009874a908f004c878482f802646ca415c01324b520a60099206904f004c6d548258026341a403c01326c9200600992f48fdb004c96e47e5802649b23ecc01325f51f560098bce8f8f004c78647bb80263db23d6c01318ad1e7e0098ad8868b004c1a2479d80262f523cdc013222511fe009847e8f2f004c962475180263452396c01320011c6600987508a93004c888441b80261cb21b1c01317190bde0098bcc8433004c10c42b98026106a06cc01301b10a5600990dc8063004c01841d18026435a0e6d3d50575069e95d854882bf07fc2a782a121c63bfa0a2c5c31fbd01ae2e180b3050501a6076849080cf1dbc2f0405d8b62160a011cbd906c62fa2010c0131936346c1258104803f0b540f240138faa39240118dc50a3a057c7bb806b039a069c0a2801300ba008c657801f1eee048c7248ceb05ee008432f806900ce1ed46b187c7100222dc08881ff1cb23c840a68f32839b069c0118e4900ba33ac17b821d105d069e0a2801300ba008c657801f1eee048c0348067052a39d474041458046017465787ba80430174011865f00410356150810f242d008e01187d481a71984195837481930ee490a402380463f6a035c14510b5008600980210e32082a011ce4900ba198429680c900d601a4033801300420ae40e681d105ea008c14c820b01a61e5c3cd81f7274a3dbc7488fb9065e0d0c0d3913b0f3d034e0e6805d03a20bd401180210026082c064829900ba007c195941723d6048c035806701a63ee2011c1cd00ba074417a86611cde01ac03480670e32008c6a985fb0be63a7417983611f721eec069c06900ce1eb2011c05d039a035406980230b86107c3ce826504ea35fc65691928f3b008c2e180d5083e170402e8661039a074438c832905ea034c0358067003e2bb42d593a5068648b497e8cad22b91c6602e83291cde004c0108cd720a107460e6805d0cc239bc03580670026008438c879d0652196c2e081d118911e76064806b00ce004c01082990416239a38cc06b00d217ec2f982ee83a34a9406a806b00ce09c42ec9369253216aa0e6c2b900d2019c0e68d191d121e720e6c2b910560734412882b06061fb48c481ff24cd073602e832b0cc239bc06480130042185432d85c10b7e0a643ec80b51052093490185db0e32209c2d18f0a8173074405c81cc85730ae43c091e511a50ae602e82bf1a2e0c0c8c4832b021e1984737914d108e201c15082b9251607fc3f290531175211e02e829d8cc2152c8f287870cf24faa14ac06b1cea3cea0a2c50b10b901764238021028a004c108829d00ba0a5468b4847a3a6253c3ea806b00d2019c3d0ce731f710a562d38306828b253c3ea805d02be01a40338145108e0a547468e6b1e4633dc1198fb6852b22cc4a7805d0f42139c3118868828b474c0338145129e01a47398e86828b0a544a7805d1a2e39bc0108deb1c0a05146ca8f4519b20cdc1834e0580d23dfa6f5c94f029a05540348f66852b253c064806900ce0a547398e871ece05347e54d95929e1f540358d95029a3fec11990269b2b01ac0348f6f04663dca67bc05d1a2e007c7418da4853b019c064829d129e017468b8069060e3f3467b87ac929f) (ReplayFast.packedGroup 6 0x26fc28789bc893b13d430e862f0f161bfc3c086f9229a24947cc849d055e236c945835b038a295224ed139021e2f649a58bf50f52222424e492589ea18743178781229a249c4928a3512ab4a2c4de49278c3a18bc3c0914d1f3244e45d68511021e35ec5d0491d8b463e1227ac62d060a13d446cc29720c513d631683050c3a18bc3c0914d00221ec46d587870dba4c2c577886309ea2ad23d8c30913311ebe23a8ad889eb01cc4b640c59b8a1e02008c01109ea0314296861d0c5e1e2c37f87870cf223643d787b10f520d6c2f083570346039c2e685cb0f09236627a80110c3a18bc3c586ff0f02453446c8f6906ad23663168305064e2bac150913906b6043c939814f0336065435581071cf1004630e862f0f021d54714876500224d0446c81fd21f6237656985131589004627a861d0c5e1e0437c914d11b200444d682b111b5004630e862f0f021d943aa916b1c521dfc37a86f9229a00448a848d98c3a30b431744f58c3a18bc3c386dd09ea27049858bc52162247227ac61d0c5e1e043aa916b071a38a40f885510eca45345048a4309ea07fc5508513192a2a8a27ac61d0c5e1e043aa916b071a15444c389bb0932344224ecb6908ee2dca062c0c5093a13d22b1d1af0ab71ce40cd44f58c3a18bc3c586ff0f021d9427a856312aa4d042ad88e28ac7256c5dd87a88ab74d0487d89010a2223ea27ac61d0c5e1e048a6875511be23648b589270ac6237224ec0c50c3a18bc3c087551df2459c2ad849d1c5213d4287868a8ab71874317878b0dfe0d6c0e291c10ab630c28e0c62f0f021d949a090fb25f13be6062861d0c5e1e0437c914d22ce44144d682af11b526b630e862f0f021d948a68bd921f6264a4c2c0890e723be2062c62d060a031485885ab214d031630e862f0f021d548a68a090eca031448ec91d175d031687d80c492db349c39c8ec691b7236c4b68f9912ea3d3c4d6496d92da3d3c4c251b3a02634948d1c1210232209246dc8db10f2235a370c2331d8e434c831449d8c3a18bc3c586ff0f021be4157849d0dc2356c5c24b75a42a1f1c5074b6b96ea24c45b55151a2a226327f1c61d0c5e1e043aa8e2922d61d943bf86f50df24534008d07d124e0042062d16b071a154430e8c95137603147f149bb937a144c4dd4a099412270451b928b154d2826714897392e64d740fd8a08899b14a428e87610999462608890f6a1b3143c9b350d78c6a1e043aa8c95071a45ac5a650a988f2292a6c7c2af21ae29ca552c5d5215124962878aa51f322492549c2a71525249e86c877f0c3a0a84259491d8c3a18bc3c0914d124e3e6455346e190f20cc46c78a6c8cdf172496944f58c3a18bc3bf86f50f021d9437c914d0eaa45ac71484f5141a3d3c1588a9689eb41f400844f3975e28d483e8aa2893b23c47a7891c8023011c67985510c3a0a8489c81f51a2201841be80fb002219bc370849d09e613d42dc8cef061e0a2c94a51678c3a18bc8aac781229a1d546938c95021e0e3489c916b15d52ff65fe850d1855452e5438b29268e287a87dd2850aa2486c825c1f120130e3452144998932130a7e4c1d11f2f092c8de4bcf94862a122b1d009071a158c5e74e858c063a12010d0fb004122161948884948b039c522472581c61c923a8cb970ea139262d192e69b9b168c8254c119c463922607c02d1b992e5e2ab8fc896ff1934325820105051f6691b87d88e8b188c9f441ab83561d1228bc1a50a2d1a960a986a4844b08cc1124b39a3d233ea4cbc46b132d29162298b7e9247248c5224829a59e20a23f6d2cd0fd9290e0358b39198928fe7cb8a84945f0cc45174923947e290c2718a549243248c27084dd1241248e49184e9172d301600d80b100b23ffa5f1cc1122d6301460744c18c221d342608be28be313742748950896715446e484b30be1408e322882d204531a69828c68a18730fc2878c649b3330fc53d8b8b18e2142c11f82a718aa430c18844d580e2366426a51459652143c59f4b91a28a29b2254c02d09512cce5c88356964b2ccc592513ba62a30c288dd2030202208a86fc64b0c22040c86f511390ba44f41815111965a2a1c50f861f15ed40064cf85131339156e2878adf2002256a1c5c55b074612b41c5510fa3362642882c9cf13ae14444e5498f988a2df45db8f4f14bd262e4c5850d131d43d60c19306a1e304040914d8184de3602874c35b1379438e253851d1ec543763308d56964f2c9c26c84e71215436e54584d9150d3e168e8822b2095309e7c2814d1d7d2fe60bf80309693187430d8b4896eb468c5fc850d184d2cd659a8b2896d72dd42898b6a964f243c2708b2697633104270896492532ec42708928a1ab310426c8c66959b43545664b419682136459550d79e9e2e22867d13d2161431e528851114e543065c4851116e142c631390af893e4f4c69350ada5fe4be284fcb232103144c598507ba6c6144c5918ba906622dc282ccc1b0a2630fa828cb430a1e2cb25e1d405178504de09b8e3a895312a4433504f968e13645984e21865606e41b8432386463882825c6272209290608784c4947b28f42868a409cb71554313849f230232541d6877286130c2472d50458aaa3eba821c4411e4e3e42815c54b0eae480a811c4a7108d21e611f8878a0031874150811109c243d259ac50b16693f8e55285111541)) (q (ReplayFast.packedGroup 6 0x101685380b3065a09541a88be926d6101224cca0d0a1e28421beccc1197a0a121acc5b123a10a9e30e86310f021d943bf90ad21f60aec16582a710f212cc50642cb952e143c54c4117913646fc08b927c848316fc3e790ca842f299435141f58c3a18bc3c08765229a43ec28784f2818b1284704875c8023004406281f5122213a42708b13165a32548589359071a2d3c0bb8b4a83eb03144b4801109c2031462280c50c3a127c262814781aa2bc2062c011018a07d40a3890b09ba241c593850b0a262434484851d17dd051e06281f50022051c9348909093e349c9ac890709c6143448784cd121907d600884e1018a2cc400880c509d2051c9ac8b16828f0314693810f192a0e345a680c99cfa2a42062c147018a032430e801103ea18c43c0878b229a1bfc10b89510972142c89c8241129a0d5a120c93111fd085e30e86310f021be431688f5055e3d3c48d41f59256051e00884e109d203145ed81f50022032406284e109ce0b2c12082170c3a18c43c0914d00220b2c0a389310bbe16fc1d88485275e1aac1fd42178022032406284e109ce07d41658241042e0d6400884e1059618743188781229a051c15d8c3e828f13840a3435996d64d1c55b8a970a1a24c45634241855e2dca10bc8eb14ae28a415d893114a629220fac01109c20314064861d146a18c43c0914d12aa2a8a062c21703ea187400880c50c621e043c3914d0cf209049348d27021e44e447d910711f1090669883b314ce043c686913911fe143447d421783ea187431887810eaa453424f8d270986043c1c691390db907d630e801109d212643188781229a349c087913926b22ad2064c359120a00440648359042e1874318878b0dfe1e048a69139269607d425c891683eb00440648359042e18743188781229a44e45ec86e1126212e449c850d128903ee02186310f021d942a88cf31b9207d43bd80fb06fa09043c846e18dc223f426c89008dc318743188781229a18b489c8bd9127612e42888946842f1874318878b0dfe1dfc37a8781229a1d54482832d054241dc89c8bd903e2043c72184c5099234dc1c6916b0dc20efc9a58217122a143448c421783a2183c7e4824b042e3eac14446e1927a14344a940c58c3a18c43c08755018a2404271849f11f2130c1d9838d0dbb45ac48140c58c3a031431843598c3a03243188781229a004427086dd0596051c00886dd06b213844988ad30c3a18c43c0914d17b2177a1acc4e709c230e20a3c147152d0b2e30e86310efe1bd415383310596052c1ac414789c244e40a381511c322df236ec01109d2187406486310efe1bd43c0914d09321b749ac8d0706b205440a5913905960a9c54a46dd89d2007427a8d27021e44e455a44f5876634c426181210c16200410393aa893318748aa8630819324ac00884e1176e004427480c926b22e7a064c499093a1874064449d85422a4a24cc01109c2187424e84991546248431887870dba3b7c5d7891d261624a224cc49d002213a430e84990c621e1c36e801d26b24c2c72d8b9a8933187424c449d802213844de801109d218744dc898705424d64064449981920a846058aa681932f2431887810aa237243bd838d0931004600880c916a50c260c18ca2819300440648968846f092c3f641c3846e070c9458a2e846f4d2c4da41f393ee4a2c53b40c980222bc430e862f0f0245340088f9906123112008c0111226032400881f3152226a451386350f161bfc3c3876906b607dc11c814f189507ce0f9899b1506286c0fb863518961e1c08781110ed22c1c6988ad5160907ce0f986350f021e1c3c58755229a1da437f8237140e38a4546835b057a053c11c4237934a25bc9a3898283e7266c54181f31615032611b801101920cb48408b2301661ea42388e631af643c40cb40c9846e004424e87a908e20324591449d846e00443d485db08ea2d444318b16846f08dc00886e10e66435c24e8a8d09ea2ca2399c6350f021d543998a8b151a45ac288838d147d1cce31a878b0dfe07cc6ad8b3e8dc318d43c386790f021d544d2916b071a2fa44ce85130a1a267c68689a089eb462459a893115f9127631a87810eca1d542a881f31eae45ac54381f1071a144c5e7423780222c320f9c55103fe3d5a0e0c55520050046008862d060a07040f9823711b10ce619c8784846f187431787870dba1e048a688e126161ea44b28237126e11d44a18bd9120908de4318927120907ce0e0892a8387187433b41c18c3a18bc3c086f9229a13d424e86e1046e07040e181f2859b21ac5ed86a10a264e420f9ca1915a63d3c54f850b12622b720e1cf992516297a0e0c2370dc213d430e862f0f161bfc3bf86f50f0e19e43c0914d13320a8483b8f9903861f248748975038249cc2f081f310aa0b342e685cb0e6508de37084f50022187431787870cf21b743c0914d124a4c2c2f085c7124e18743178781229a24943c3876915de1554313891d156a01cc11b82170b3d249e30e862f0f0245345ec91390cee177c83d810f111124964ef8f9913311b8655584f50c3a18bc3c0914d1f322eda24ec4f5093a004437082970c5a0c1483146e18c5a187431787870cf21b743b48305124a4c2c3d485e10b8e249c4ad850f156601cc11b86e10471256e5648479155d249e2388f9d1c922b8423b8abe924b2644287898c91b7) (q (ReplayFast.packedGroup 6 0x21c6a0c896a8cdb19143258071267219b2435c5b3037d218e6df90aa8d234b0c348484f8baa213a430c257149d213e39890aa9043189c3a5859e903f110424a90be9033152c2a387f981e61fbe23384908fd3219c01692d6880f101c50047db8c4e4f4a33bc67724611f267738e3900611f167ee8ed502923e5223bcbd108ee2f923cdc1ef0026167a3bfc4750f511dee2c7877a8e671ccc74c43df9e9a0f7a3bdd0991cbe3b1a399d03107c640d237ad02723de3fea36ec059078d19b6226866c84c3098489446778f8a1fa2335c7e504f5163e2c78ec507c23b0a2c7c3e5199513361dc848c89673b2485283e32135101e4e8840713d10f7e1ef9092893b49749318544891336fc55243df9d8e0f7c84c447b8da608e21a9c37506de4a0c1a944738b1e4b4a223c49f1a4e188c9e944058c5604e43f74373904a3d7219ac3bf02423502186c8ed0a1a23a210bc4e912c507ce64a81c3995a147443a8544822f060c1938c0127760412062c4a1018a0e0428340fb9b261d2c41340c98c364352030d38b00d500460308b53002203ec03086770c5a0bfc14b8b31162e13748314011802203ec06481c30b7e018433b862d05fe07cc08b863483e735ec08781410f0e19e43c0914d15222cc458b82bd09ba07c420240fb8192070c2df80fb07624ebc04e8f310ff212142238061028e151437085231ef2161c0f886310f021b8c12f8a268387018433b909e828f12147ce41179662137458b40c980c22d3403080fb022e051c0e1914b0a162cf428e90b90dc215140cd8485021e346c1cb80c88387170c0598d7b021e2cc40648397071a4ebc58b414780c2427c08bcd27192a043c1c680c881f703ec3358061002218b408b913d13c63cc42ed8b40822f03ec3358061002218d43c0914d022e070c1578147042e143c0f94217950e49ac57b414780c219ac07d81170022070c1578b2509de18d43c086f9229a05040a3850f151628840fb89a2828f287c5838a8715ee444410182a324e208fc18680f9028d070e0a086350f161bfc3c3867917d20ec43d485e1161e11cc23d85cd08f22c24410881f06b60d5c0d18784822f018431a8781229a004408b83b9023a0abc8098d4103e2070c28481f3951649ac57d41c3951249ac57c40fb80c2004407d81c3227a451486d914b21b23bca0e1c0fb00c2004489e91452296154486c8f56828f044c19a821681f719ac03080110c5a03ec89e914521b64d044d340fba27a18d43c087650eaa45142a88f57209645aa061cb19163501860e1806115e203ec06182a10c3a485c08786310f02453483b81f120261e2c37f8b3311121f6a061c06115e20a8430e86310f0245340618a39255e270a07dc06115e20a8430e9217021e004407d81471a4e07cc4448b6d0a262de20f9c96717f9070e1b980c300c22bc40e182a10c3a485c08786310f02453444481f3268e0aec51241c38c3a18c43c0914d0f161bfc0e1437380c22f1c03080c314724d1c578433981320c3e04a884e828f1874318878b0dfe4d2a061c0610c3a18c43c0914d01862f6457840c380c230840088061018618743188781229a3814428913d0c3a18c43c086f902d60c3c286851316f2060c61540c380c218740618061002203ee89e8bb30a262e92061c1471af501861b986dd002203ec93480c30c3a018431887810df245340a0833921721b843999159033605ac087830f22722a7a19cc52d0912142c535833915b912262968ad30672297a1b9c6dd01f649a406180610c3a18c43c086f906e6143c6c740fb802244f4061861d00c218c43bf87810df203ec244849d1b3212cc1508dba893b018406186dd0912142c0088141227a03ec29687330576298c19c8ad6891300440a0806101861b7489e80fb0a5a187431887810df2122415d898e8913295c19c8aca81f7187431887810df20abc07d8373855e187431887810df2263a061c6dd0c3a18c43c0914d17b202cc00880c324d218542e1832d06e619142948cc9094e20b43998417093a200c28e8d7b099a1514313848911763ad224ec32d0c8a414c316866286e718743188781229a2f6497940c38dba18743188781229a2f640618aea854f026404a828283eb07c46bb40fb8a1e03ec5c28f4f14d903ee30e8b3b1fc60a9a061c6310f021d943aa879a80c3018430e86310f0245345558a3b2516271a030c6dd00c2030c059832d0336043c934861d176e2274498849d242e2aaa061c62d0dba018493480c306e6257a061c61d15460a845ea921680c31b74008913d00c202cc30e8bb7179245c46e48d1b071a030a030c011227a1b7430e81410c621e043b280610ef62cec87d406195460a8430e86310efe1bd40308781229a2a8c5d78bad242e41dc07d81f48f3715446e4904b1c511dee2878bbe8e67129c600879b15711b86656851d2746151236ec66b0c3a004489e86dd0dc218c43c086f90a26177c4989159117a2dc2370c61d0c621e0437c85df1262456445e8b7c8dbb19ac33b8861195a14742538f630802187431887810eca44845e54677a27a0042335c011227a34a20e7c035039d0dce2e0832d0c2a19141b9462fa2764c5440c45b999e616e4677828b0cd513ce7118870899b176c57743398c3a18c43bf86f5054201843c586ff0f0e19e43c086e31a7a0d6c2f085e501ce17342e583390ced) (ReplayFast.packedGroup 6 0x2134315840287430cac1b08823033604641d044219c0e108425083ad0985108619a879d1f59103e79187b0823f041409486610656185408f86e10b82354c7b68f05040301c41b081d2825318b40828021057e24442e082931fb244d4601912f1a52170412a832b0c2a19847c8893d131219f42278f2704024e9c24d80710ba639b40eb91970252348497e840f0d0e10840a0824524f61aba488cd290dc304142adcca711950f0e1958f1a85db17041948283013215549d586290c2a39941d689290f3a39447768f051cda1b820f7c2f505d9041601086151222155419581050b8209f414293ab1f5202b466081ef075a1e741c1c16f1a5d07be60183c3070640441294105865618b40f7810526023f62082c0211222041417082af0ab613cc42d455b85c20abc195811d1c1a066c5d5855a83df0084488810505c20abc31682f509e6216c7ec864b0ca2461c19586290aaa18541b882cf068e0b540f7485ba496156e2aa816f1eca461c2ba42e1865618a42aa861501a6387468c82cf06860d1c16a91871dda1ec45d5885b0c9607be0f7884d23d24eea082c32b0c5a04147ec865106ea18b40108911020a3f641708651220a0bd4195837105aa1bd45d5855a85c3192c19585550c2a034c68c87af059e0d0c1a3884d21c24bf47aa915c820b244401086290aaa18544c782af13220cac31492e9049e0dd432482e10336041461a42e19bf6015492783c307064d0a082d12f18060cac314819b1046046c260809722ba1f1c08282e10a0249742cf49918c2a0084488912f0656155417a924b110e199c0cd86291bf601549278c9705a2167a4c7d12f0656034c68c87af25fa0b3c44391970336015464b49298c8e092c743485b8cc218540b7865a8aeb0aac9ee42d9865619840698e1d1a320b3c1a182d905aa461c2d889890aea24a4305885b098d15d63258615077e15d40f7498d8b624cfa4c4c6150b06181432d49879e0a01c2488c62d0b6242123f6c34304a51f667a485828f63446c62b47af85ea345a370c35f19160baa30fc92d053b0bd493240c38cc20cac1a94021853a004431680212226030c010862d053a004430f91130dc2035419d873f07661ebc3d88781229a47ec93840d58b820cac30a864701a9187e010829d0fb21b849ac82af00220cac3d787b10f02453437c9271021e06540b587ed0a222c8430f8a1c8fdb2d0c30f8a208fb318b414e911300211ec631a8b4709c62c5a3d7caf50a222bea370ca850a222a2a14ec021213d03569a493510e7e0eb41df879f049609f41af87ec80430a743d88911130e303c008832d1eda4d443d88021122a4eac37083b3053a18743d780d513111ebe3d7851113a500862e08eab065a060c010838927562fdc06283c307061f624c3c7b1053a244437087b1053a18743188781229a261c6a0810f2272443a4c3c61d055e18c43c086f9018a05ac4cc90c119ea280c11f898092b7275c28589e0922f14444d548dd9cca3f6a3d8c01110ba1ec43168303227a177a3d8c7b1053a004442e861d0c5a0c0c31891530f02453446e89df097244e23d8c29d0f621b8614e8e8113bd0a76370829d24691cfe9d591a325391b86370873f0c3a035606a8d368f5f256c3d446e18c2a1b842e087af00223c14755891692bf19847c88e1f11961ae4233849107e206fa48bc9171f222fd248bc60500e24eac99f8cb503a649e40b749158b82156441280ad228d1ebe3708d290c8a170430a8d5300211b863708bf5053b0a7400846e18e7e187471a86e1122e144c3d746e18e7e18743188781229a004489c810f0dc2480a3d7c50f14951dfe52d850f14dd1cfe46e861d0e7e1dfc9ac895f0f5e288a3bfc8dd0e7e2bc43bf8abb0f52245496a8abf10530ecc4c1477f91ba1cfc578877f0766260c6a389868eff14443bf473f802218b48894021981e0cec0c1838927560edc1d38549004220a43cb824b037a1cfa3bfc77f1565261e48a8ae09307168c970496f81de0a123bfc77f1575047e0778089226a021408f84c892db17041424961956a11d4562495f9576138c556495b97ce11d460a495593a614344f5489d89b222724a9cdfd25252536315861109a20b5c0384947929a13844a3494d976233c44b44947976233c462249458b621ce40df84c08be317c45ed84e1126d24a62d88584819f0efc1d68d2f06e615c40678fb5125124f6330933a927709341b0831a8d9319847bf41af835e1b2249ccc8d09fe283a494c099018e03448c291b5125124ae23f844c9253025449441ef83de1842429c099012a031c42949299e162bb43df4927804e00a42af41ef83de0742492c6ab058a0a02490c2651a31247612c931906ad246e1d582409233445464f4917a38a2952029c0531b012446488931c922b47948a7930a8cdf26bc4da89b30cde26aa488c5090a22273247ec19b11fa0652487c345089123d6004890f0105008e47a8022921f316c175490d9852142c603490991f2178247ec05511f9241e0e2891e92030fc42a547ef8fde151a47ec8fd033523fe8538fd702963e3247ec0b50196457247dc8f90a1e44b463448f99d3e311247ac8f5187a0e4c1cb8c1891eb0e541cb8bfe90831f9c11f884088ef434423b48ed984e422a3b1c1070ec60c72475c4d9187d23a60aa8fd6917b36fc8ad489d89c2258243cc5c918dd)))) (q (q (ReplayFast.packedGroup 6 0x30a176c7d901050ac63d182b101aa0e343c0875522d61f0a158cc95014908de09080ae8253040444340d58c6a18c430e87f8814b1e8c06a85c30166208c05286050bee04a4676835f223904a605285ff0bee181430587a301aa35ec05988230202025c2e182b1065618b42b0823700d60184125817b030604a40e7867b023611fc5ba4237904e22ea052c7a301aa02cc41180971af6170c195862d0ac202946769253223a4dac1b2836106be07f42098e4f1be502963d180d51af602cc4118101012e170c158832b0c5a1584052817b030604a40e7811b0cf624ac23f83a3046e2dd2094c0b30b8635ec41181010252073e7de88871ffd02963d180d50166170c6bd88230202025c12a842706560d54316856105da05040e7824f26d607f47af85ab1fae3c4484681a301be1a4405241fda49220ac8be8a0e839f02cc4118d7b0b860cac5ac84d906d243ac20984d0825305046bd80b304aa0d5409485b327da0f6433381cf03fa170c64584d9a23a0d440ef8cd885db473c091801924a107f676387291e1d073e652872919a104a6853814102ba3f9c85a8f1d1dd2068c0e740d585621f0c316812901aa1e04176937c81ab15843aa8e290d16035426c89de825315442b08f5703fa04a23ecc0f101551f0e3e18af0882717f4765411b823602ba158ce1d0f460ac405985c31046387c0db87d9068a104a3ecc0b3104606dc2e18e1d09fa243a158c7a30ac20ac446584851a361374569934714bd0ac63ec86350f0245349e682b1146245d493547d98f4615847268af115a645c43ec47a390661e8c2014833880607c47268829a1ce15445784827805e3b5a37ac6f515c91a0e13b91ce881f1a6c3418194834f06dc0d343c38786103c8ae4805841a100a3fccb47209e138c5c08b168fb3437468d47c3a68e29fa3d1c1f11de516e620085b88e23185c25090b718211bd69a38a728dc339d45ee45758aba15d2251c4a310091abe67c87b88cdf168c79d461f8cc240aa2c7c19b02023caa201c403004219bc8fc861f0b1d19be330866f13a614348bc89ea8cdf100c9a086610042306c286917918a9187e9a094028b1f4d044e944f38a1a2752210cced1029100e5628e8d00422bac562866115e2144c5698c0b0c324d4c42e82950a810e8633093a907070d0c4908d7e86fb2af42888ade861b29442898a5e85e7391c8ec42ed8c624d1c7264129930227ec9a3899881ab1a2c0fd81ff0e21033e57881ff13f90326195933a804318b401080d5019204a406785551cca4eac1d685c110a61e74a05933f03820cb41be8c3703a508061968f6c82530324067882901aa008406480cf040218b418382ed25520a6c14b849f02520264179904d106e143441942f3947a13a418642ed81aa18b4100830711b10a6e30a86451c46128468690b71ec9080689e80cf8042177c72c8d28819303249ac80cf1a51041609d84028193033c91a80cf0042032460784f30942191412484c28193033c06486350f0e23ec33c85e0819304140648db6819f0bb49ac862d00420bb489e80d5019e214c39f83bf093e349c7b08382819f18b401082ed227a03543158c9505d2349c8c08e59075a49d408c82f322ba08041c18099018e034463d8083053612446fb8071019e0b4c171858f11ce1f0a1c1c3ad0c5618543ce882512890806316820085e7191c00e837285db008472c85de840316c418390a6820b23e426e873081ab008406a832b020a15544c185a325d6502c314933f04020abc8c385751c3a0e9c30a879d21be1522170c22905e5080631485a31ecd041606a9359020907b630591a3098d0416170810506c221746944105840200841708343065e170475581ed06561854142827d020a1aac11d8dfd12be251c31a86f50f021e1c37c86790cde279c4cc42e184021704694832b0c2a3e4449e898684030084100834701aa34a414ace1d052a232a100c2010ab634a214ed1771f95080668c8d2883db008406a82010b820bd430a862b02720a740f6811e8403008406a82f5065618543158139053a07b403f811f05324c02082c5c10652041413e41ed8c1618149fe411f8b0e0fd42c14105a756156412940d5820a0084316811f06560b8410085c105263f6489a861f01aa0efc1d681ed012a098c3cf802b05d90806082811f0c5a0b840108615055e461c33d82010f4632543158d27077e0eb408c879d0f3e20942ba894485c3232c3fc8e1e85b3127c7b08249877e0eb41b9411f8042047c19582490b8209f414280d5013202b439f83ad0f3e1e742ac82d9235e0e0a16cd245023a2ce44284249820a0084316820104921e8c64a8d27077e0eb408c8373249605ba124c2e105b1080617a811d1e422eac0b4412990b6130a08fc105004218b409485c106520a1408f8eab015a021430f4129820a0084316811f17ae24b449182af16be0bd411f91872099047e19587af0be104161958105004218b4094811f0b820a4c06a8fd9226a0efc1d682491e0a07b404a82630f3a0bb409d83a1040207021d0c6150b6206fc64587d885db2454018933f0aea16c20f6c5c11fb20a4c89a828305da16c40f642498b823f641d683bf01aa18543228c0f1c46128448a88271319047e08f8129020a0084210824901d637ec05a81210991092694192df055e461c30a83a1104645dc8f489410492) (ReplayFast.packedGroup 6 0xbc447d87bb228a1e2482842f18c26408a163c6450c26170c19682c683d734a432286130b860cb40fe81eb058f01ac1a88ca3232a336c20d8a0d09fe188c03042199a6600c20f5c1fd03d607c45c48bc30f6e0f1a0fec32d061107ae28782bf26c60f1c5e1883b16f9073e0fe82ec82cf28a42878a2a829f083414b8ffc826b4abc15e82a50dfe1b641ab835b026a08e20a3c1f70ede1dc43bb86e3229a1b5437f825f255e0af411c835706b60a9409ac14f03462a3c287831282371e74178410d80e23b6c8e381d281af185419680b3015635ec6518101021a4f54876820112423cac73d80d70cda094c4c7410d9af60cb465181010156046c035911d0412043208dc11b0c9235ec1968ca30202025c0598615026a21c41d58417198a468418c8fd11b3d04d66bd832d1946040404b80ab06a2051c978882527560eac018824b0269051e1a8832d1946046c32480ab0c2a060c49c938a823719246bd832d1946040404b86150c02180c2ff8e6702361d449d586370762211c2d84145941e0864280413599b6457208dc11b1af60cb46518101012e02cc43883ab082e331409a8fd122b904d66bd832d1946040404b8871172e18dc0598417023602ac0bd89fd0cc5046e2ff8e671af60cb46518101015601ac88e810d840e03566468b7481570354510857d198a081c104832d1af6328c080810d2372035470e8d7b065a328c0808871144215f490a8697198a11942e086150156169c7ef811b02dd02ae05980d51c3a35ec1968ca3020221c420b8209040e28842be8cc502d6485434b84650ae618542e081451e62051c05585d50dce073c27887e5036604d40b3939d084a1a1c3338675058e14cc89641cf9af60cb4651911d10d2093c0ac84d2828b33141968ca31af6040490a84650b62046c88e8145067a3d4c18c87c8828b191c7e8915e82370a4c3f28cbb067a06d433093c10a3503565108e1d0c2a02cc19685c100d61cfc6bd8ca30202035408d88250b0e0ec41d58f2700623e440a2824b03d616c4811915d103e3f4422440d59af60cb465181010166170406a81cf128e060c4b94a219c3a2e5c196895f1af604046514a1f84960aea41dcd7b021e20ec9384a1d8c8a343a50dc5ab2155285e8998e1e9293038c4a449238c2a161c32586108d071f2c699868312460842341c683041927e6412928892ff27e44bf4a119a66082a506c74901e611224fcc9f915d2490450b49f993f22ba453c44078806101a28dca11141a006c504802d005e286c28d8e6c9437006c504816e8a371f1c28d851907ba199a508c02f0455283600d8a09005e08ac3228647141a4954924924f158201c2506c6050bfa1a1c2cf87309413191c6608085019a03c48b7866c923718b448d8020940f34646c68822940318547dc49fd84964bc41a28b7493ef07c469a8c4a93d3206468c49e78b4235924f1c21d269a4a2a033d3cd00cd27860ff82590dca44c438192af0bda22421b5c1f723220dac67042e18c1e180417049dda66243cc2a149d7956a49ac5b348718412081c01840c3818621c24eac7bb027d0f6e071807a873f10c41ed868f0e2a47f41bc8775073e162c9f249cd8336065c080931a87470e8c9ae8aa703ee28da4e1c4d109a6129c77f49c187ea492a4dfca5722fe2b2a47ec647216e08a47cb44a59a6e131426484a511f926f6597850f168926ee2df8e7e8ee7127c1d683bf0ee526e61a68070935b198468746cda6161b3489c49a79a2a030a081c1031b491cae22884290e5526967358f1f134a3a540a88e70934b3c7c7298e5693434e0c1eb499d88ea42a24cdc3b92195233609c8e3a908321044664991a36a00248b482ea931f323488e4575849615d24c6c5d50d0d262619693d892fb0cb42e180b30a0925ce2e09250820b185430586050aae04124afd1d1006208243a841058c561e74082803092b70efc7ec49478b821564103858683a3182c73281d0928b19140a2473f87721cfa4a0c4a10c8a185c8fb92a2925b15c40f64929954e071448149239cf64bf2490c5bf0a0924562d58ffc92230a5c2d98ffc921f27c428789dc91c73e6c92348d992b61424794485b95e207fc42d48d78ac21a2c2879317283a07fc24c489d8c1e0aac11b485b95e208144be44d989b2235c0ff88e290a3468421147ed85020a140ef87ec906f194432c8374846f200411b483382422fdc263480182424f823fccc6b0a1e311a1a3c32b068e0dba3ecc4a31fc21e7a3d1cae30a1e2b4236ecbb50a1e2f02348c4752051046e195811a8cf7308c1cc8c4689b3081498944879c762b3223fcf1914e50f1e6cd8ae4874715844b9416d998205b41b2c0f108990a0e04b8099012a2054141435f84c24b6211bcf2d1001064e1e386dd015d04a6052801081ab02cc1968d7b0252065a061c89d25d902ae24380aa814b0cac31685610f46029430b80c324ae02cc2e180d51aa608dc5338f27032503563d180a5018603543c08755065638746bd8237021e04641af838d075245ac018914d15e247cc0ff927103e201ac12589b486bf02943d180c301aa1e0490a8cc508ca10046bd810f0166208c70e876506be05ec3f2911d06a208ec0f88cef23e62bc21afd215198a11945c08cbb05db44748d68350856310fc82141939f220bb443540c38c5a0ac433080a50c2e1e8c0e681930606)) (q (ReplayFast.packedGroup 6 0x40bc3c888a10d4506462968fbb00823cdc0a18181034a037c0e586c3105e476c0d9838f1ee905f6296903700823cdc07c845f028606ac27790f3205e05ae95386df0f21055e0a181bb07563dd2080cccf1bae1caa07ec03b272901060be80411dfa050c080902f01fa40d47dd818b1f4a067c29680e703961b0c8fe82ec81fb040481780411dfa3eec0c58fa5033e05f4296814301fa3a6401d80e303961b0c913910900ed03f60208efd032201440be81811b0e362481880fd090a110c04190fd02ae134a07ec101205e0de481b806500823bf40c58fa5011e0644028817d0302361c6c480b520361dac1378de521fa3fac80c9039008e075c953871b0cd2020407e410180823bf47dd818b1f4a067c0be810102d60b1e8b08e9882d740c4296814301c6072c361922702d63fac7c583e5206d05ae7ea901a8203010477e8fbb03163e940cf817d0a5a050c81a80e703961b0c36392270d7a040474c87331f1602847f580532035040681a903108a63eec0be852d0286039c0c0903707c20c62050c427087a0b1c23e404182fa14b4020902f02023a647dd80a1206a0cc406e814326460c5c34290390d623582050c0a11f4a3eec0808e9902fa40dc04b80dd0a5a050c81883e526461a1435881cb112a068c81c902d05ee406a050cfbb02023a6401a80dd013a05f42968143030205ac76c81970d861b0432992270d1a4c8c05083d9084e1fbc2a5433187da40da080cfbb020240d40be836d030240dc296814320620f842298319861202047ba430983424f2418c86be820305f4020902f06da0604296814307e60cc40ce8f75023a3eec9e486c323b60404184404180820db606f8fba808340dc0c0836d1eea01041e38fa502fa14b40a183eb26461a143588ed91f7501061b68f7503023eec81883dd0082109c218842d206a40cc0408e99245240e427e8e9a808301040a1818106760f1e0408e9886db0f1c38f836d20610f1e0be852d02861ac41d5d3c91f750db61bc83dd07a60f3c7b8858b08c240cc2ee903c86774c8c06e8c88863346ac50983cf001a489218bc0e7028600d499186810d0a1a3435880a11b4e3b642138316843f4a349b4417d82fa02aa080c05902023c34091417d828605f481a9037043e0cec18c811d125d0c660be9035063240da19dc18107ce0fb48178e9900b2021210fd03b07b240dc0be90350962050c0c0849f206233ec64a821f1d3234e435b84ed063314f47dd417d82fa060418c846509250c6618c83d902fa06048189037096240cc19d903908ce124a19dc37f02864d847dd4319891a05f68188c95206e050c22084371dfa40cc18c817d0663055c0ce4319886e40cc7dd9037084e12c40c08f75063240ec08e83e5043e3a6218cc37f02864d847b8840d20721c7c27784670a5644640db83098ebe3e920bece9907ca0dfc22c92052645050e7dd8141030205f474c83091eea050c3a08f36862710c434a430986123cdc0a89036861305f474c8181010103f607e8f7485db4e3c81842cba72a1a143588c90830306041768efc830306047dd42c788a240ca0c0c3091d3200d481b82cb058e060481a853d272a055434086850d1a1ac476c8fa5066240bc18c842708560c4a198c3091d3240dc01a82c7272a1a04346818113ca40d218cc0db01410c5e7d28313a66640ca165c181206a40e41658531206d0b2e81c82ed1dfa3eec1658e99061303bc80d42cb834a060481a8455058e036c06682cb0e5e1d1c23e8427085610c4819902f272e4692165c035058e489c16542f1a3fa4e02176c0eb20350b2e9ca9036858f06040fed03503d740dc1f09030839f0f94818418181e6406a0bec155206d059e18b9018815702ac12a82af015631a4a0083c706d62e1a09ac1f70f021e2c371914d026a097a0a2c3270552060c40b9123065e08ec48e40c3a32238bc37240ab82ce051462680c31a5211fc05582cb0c5d05160f580c3190a34a423f833b030217e432781cf05ea0bb405985c306560a4c65191cf02fa051420a8eb4839f02cc2e1832b068e073c66487e4839f1fb41b64181867607ac0618c850c8a34a423f80b301560cac0e7860b0c1a17fc030911504a644744118145030234cc07d9040839f34a466480c308fe34a42e180b303d619140fe833b190a073c05581670c5614a43f2911d1ca23d7c72788fb215507f617a8c8b131107ae0618d2908fe02ac0b390c3014a1fe20b3c1eb1a52030c32f861306562984322840b17224f9c0b3877f09320a8c46b885e83d734a406189451939030e0618d288333066411d8fc4818707ac0fe80c30a1e11fc3d182f116f60a8c189890f03fe217c62141fd818611fc189850f06322a8c9a088da818707ac23f8313018604a436e89bd03fa0b1a061c1eb0ff211fc061832d06123272165d19926822362061c47f0626030c1659341135d030e0f5847f0626327461c83ab0f024534061833115c9030e64e80c3097212dc9388177094e04e424343ab8c6a420c06190d5094e2332198cbd521ed0c6618c853b0a6e1bda18cc7a90a721a72189c0d721850c4693886eb24420a8c196806b04760c440b58ca285e34bdc0fec1fd18990b1e5bd87a304330cc441d41eb88fe327469481fd193a34a419d80d7065a0b1c41387cb043234a406b833b058e1f2c41381f103d6184c00c81e303c2) (q (ReplayFast.packedGroup 6 0x45dc81d83270ef2066a032c03d20660154817800b00823cdc25d837b02860f649b09030801b40dc032873b00823cdc0058055205e12ec2998143001a13b2032c03d2066002c3a18516809f03e427c93c520f23ce2022c0451eea002c28a803d00823cdc02780f91f4a06cc0708cc722ed013e02a902f0016010479b8143206205ac81b4045807a40cc02a902f00823cdc0058409008a3a641768efd1982010479b80f7007a40cc22d814307b2013c8184045a2321a1405d80411e6e01548178045028601b4886807680ab002c0d280411e6e050c0508f750812476c36180550176019202ac00b01423dd40208f3701ee01541ec803d2066116c0d2809302863674071901b26b63a62050d1611d3202847d280970366037481b40e1812e060406c8469207a0a441458167205903760718181035e0362050ce9901c6010479b803d2066002c0d2814309f23ce412186bf00cb07241aa8c8d2035015681b800b034a010479b8533058e012601b82ca801700f4819800b08b240c2009c0411e6e40dc25d803d2066050c7ba816301ee46bc06e8efc8017002c0fe90370016073c74c801322c240ba009d037001600361ee90308017002c81e8055205a068c81b9039007a40cc04980411e6e06040248e99006e038c9ca80650d021a149fa868d0d62406c009800d02ae06dc77e853d1f4a098c81a86a50eae40ba024c00b207a015481690390302361c6c480a101fa01249fa901b002603849c6903a81c340e4005903d0302015481680a101fa01249fa801303763dd481b8143206a14f41849030809301548169037034600f4819809325561a3423186bf001a3bf40a18279009240d2006c1a300823cdc0a1800d04fe072412a901b06aa4fc2032c05f02f9002e0058efd00823cdc06f8055205a0a440d1803d2066024c818806525561a34070827e8017002c81790390302361c6c4810107b207ac81a84670eae110408f410180aa40b414881a3206e00f4819809300823cdc0808e9900be00dc071817da3924e52080c00b205e01548168291206e40e40c08d871b1240c40328101206a119c3ab844107e6047e196910b21fa123a080c1a3007a40cc04981430f19002e00580fd80ca40c206ec42d151d002e01e9033012640dc02a902d03460a4403a8e9900823cdc00580dd1dfa037c2169357255503761ec8cc0801700f48198093206e015481681a3052201d474c800b0143039c06f90351dfa01263bc903a801700f4819809303460a4403a8e9906f6010479b84bb008a050c90092ab0d4e1c54905839d084e10b477e8049175609543c8901b00163794122901880eb017c1f580e3239203f202ac0412072015480d8e0d05ed015681b9039007a40cc0208f370286060481a800d01ce14f477e809506c640f403a8e99006e04041f69395205e19fc34480550db61af480d80a1016a3794029825520323fac0eb824480eb40dc81a803d2066010479b903100ea40bc214818f01b901d681d83f500e90376214887a80eb00346608efc809f0d7435a92b316c900f603a9039206e40c40208f37009e3e9407c803d1dfa050c0b5811f205d01d606e902f1f76010479b9037009e3e9407c819f231a01d481a40dd807a047c77e404f807a3bf406e90391f7613f423591a7205e013c81a903702fa109c76883e700823cdc25d804506ee0e74818818f8e2a1cbc522417d807a3bf481b804f206a037481c8fbb0a7a13f423591a7205e0f9c0208f370976050c4778377277e40c206ec04f206a40dc0a185311f76069407381cb0d861c0406e902f031e05f206ec0e70a62050c0d281cb0d861c041f3817c809f00f477e804f207210e423290371f76107c29980411e6e050c1bb8381205e40c425d83dd277d013e27e8c32807b40dc0208f37013a00f47dd80df009e003481c80dd1f4a13f4879902f097606447ba8deb0a5a1b9a0c8c4fd062d03767dd804f2072003481b8075835606ec136404f880201d402090370286037c0d28533001a072c02786c3205e47f4953903080eb3a6406e90372066010479b8e99006e050c03a903507da01dc34286b702fb14c40208f37028612e42764075a06e3a640c0846500ea124c0208f37006e050c0be4075a06e010479b8e99006e050c03a817d884e10e421b8efd205e0fac19d40758a5a40dc0208f371d3200dc0a1817d00ea1a1435b81911b4640ba0c8c181273e40ea0bece9903020a649cf906726d2014c8188efd032205f47d242998a5a40dc0208f37006e050c81783eb097632da0d7c0411e6e00dc0a18465206636bc818400da07606bc0068181196906be0708e9902861ccc39440e184aa060414c901a801b40d4817800d07ce40da006d035205e050c0208f37206e279434786a701c212ec3c8800d0625047e0208d27030201041988055087a0e041e48875206a40dc04d8dfb06da40e42988455274e40e42e080411e6e050c6c384ef0a5221b40d78871104a3dd408f816913a90db621e930c8663349c6a5431987c240da0c7c3d90702060418c818f190e40d20c7c47107b201040c7873286330f640c08437226a1cca18bd37f22ed0bb60208f3708121ab4346842f1a4509b60c0882e809f0e0402783f304d906ae0cf80411e6e03e47ba81ab1d32038c3a786a50d7640bc0ba84ef21e506ae02081631eea3cdc07c8143033a) (ReplayFast.packedGroup 6 0x1c243c186310bd2010c25c913d137d010e8a68042807708341838fef0746003c1ad87070e1245343c186310bd200ec756815300870adc575403b87b20fd49c18046801701942d980630082083414b800b060e3fbc00784e102aa26fc75683f51929003e478890303ee237a005c0650b660f642d5858b00c601041068297008601d400582ff00a23a4401d93950cfe1a048d591b70ce2019c7b782db02b20b5c7f48f2f1fe20a34113800f024e3fcc1f88ff90e463fd2033c3d900ce4e5201dc03b006e3fcc79783f102b23fe47fa87251edd01461d1805103f225ec101899280a30f64005858b00a2058416d82d700fe038c9ca82250d021a1479a901d0ce21ac40d180a1204a0fc480f8109204102860a0827880ff050472e8e971d5e07540d1828d044e1b2c36786710d6201fc13c8eb680ff0f641f88eb102123aca028c07f01b6039c06f80e3038e3adc725868b00a2121405a407f87b2002c0ac858b00fe028473b8ebd1d66164c9ba8e970d661ad40ea918325661eac11340a18b164e54112867f142602842c993751f0502869ba8f7280ff0f6400581590282162c03f8e77034203d4759407f87b24e5433f8a1307b2056403f92c71ef901fe8d5858b2701002e2c5820d1fde3ab401c80e3272a089433f800b2356164c834938120bd01d610682bf0c3a0bfc3188fef02d23ab43c3878b0746043c02f803901c64e5433c86ff070e489c1ab87ff034636dc9cc85e4808701942d983d90b56162c106829707ea0fdc02382ff057e010a023cfef20ba418482f8047083a1dd41bc8f030e361e4c5d5404380ca16cc1fa8063041a0a5c0ae815b00863dbc7928f7b097613244df4043852e01942d9815d07ee0fd42d5858b00c6083403f823d0d6a4acc0218ff31ff21dd47fa4043847a1ab48c580f70282018c021807480ff3cfc7a08f4305ba1dd2032c0630082083414b8ffd20ce0c1c17f82bf00ca27ec0508f810176057403f8f468177083483380a11f0206847fe81f9057e050475d816101c604744df84dd0f4e379a050c2db02b62bb203fc1f9028203dc11e86ad231601d625c811280cf19fc50992c680cb0a5c7e64063852e018c183906280c7010403283a3028218d43c586ff06b60b0c0d187870cf21da43c086e30f52178429d8457052201d469e806700c61fec68e87cc80eb039c3ef87e10f0901961068045852e3fea020c297041a25fc4888915008231cc54082971fde0bfc15f830702820f642c58045138a2aa49e680650da61dbc8db82390bca19fc0728ccf1aba383a022c0451409019e073878480cb4f344f086d303b208d2022c52d028201949e689e10da608e4048805f008901967fd8d691ace202489e8ad10a16144c25c84b715b62b0c7978ff30f2a0e2c02c81150b8e48bc0184045a79a019c4f086d30e0e1dbc145823906b60d5c2f280e50346115c3c24041852e08344bf8fef060e244417f8d69122a02ac38888e2801300f400493c30042010404c8095008a17041dd4045812a02647038f0b0fcd0106004804500ca0ecc020815b0fea160c32886b9015501060228065076e002401e86150fe603bc18183070c5601dc02086510cb21ae41b89243138501960048585008a01940ad87f480cb00242c493592786473432c8bab13990116004804500fa01942c193f7104901962e08d0b20cd0116004804500ca16144c185590459019602286ab00124f0c010803d07e60edc3f980ef00961cf403286510a9641847f7904d10c23c0a032c58311861c5c082822e80970cb44b640458d5600249e18021007a373402291b50fe64734025906724060a5a022cc77019a175c95f4009809a01d42bf800901323844196807e801301d42bb83a707660ec403280450012373401e861510e202ec1f9804d01ba028400492bf02ba187c05540a181421eec2ef40dd8156151428e890c817702ec03a83b307e6232c05540bb801201d403283a7008a21c46e6803d01422c0c7c740a1852e0bfc83340758012373405085d500e9028602680991c220cb42e0807f9c3a0c3a03ac065008a00246e6804d007a20944fc88b70b024d641fc86590156459480a804d255a2eac03f8009090601d42ca816480eb01d400882ff257e31da03accad1c3e0c8c29283c280cb011402691b5018e2094032858126b21944078854b01550196022804d236a031c41288b701960b1435580091b9a00f430a83b3074e15240ef888700ca01d463b80a10c3e04b203ad1b52352032c06386ab257e0c0c6bf87bb0b2d019601e8307058a419a022c615007a00246e6804500ca013403b85d505fe4afa032c04d00ee004463b40458c2a013402280770afe0ecc0048dcd007a01948da82c500ea31dc181824f22de45ec4ae90848143269c84240758aee15fc30a807480ef00940158e6880eb01348da91a900120b143558ce9065a24940b88c1f06064afa032c13325b617f46748d53015501565aa8fce808b0114099802b0255013e4ff85db140501163558ce9065a4d648e740418b12160c1db87f3018e209201ec623001b1ee46b280aa80173eec005800d206a40c418c803d20660dfc8fe800d101a40d2005c00d001640d429a80e7034a050c36181ca8027110c8858d4c801b40dc02a902f007a40cc0208f370016013c7d280650126116c0d2804500ea3a64009800d09de))))) (q (q (q (ReplayFast.packedGroup 6 0x12c40578e1f0f320b1c34180510a4a27243b0897d09be02c47df40af896202aa053ce0305f614b48a482ca8083004c4cc402d8cbe188c31d85a70b42029a015c57b0b59005e92582428027004c02080170c26380c19586230cbe18ec2d086a905f6158c1b0840f25b6384c8a484a902de35c401681b510ce134c24f84fb032605c49f383451269005e32f86230c76168402081571c0608348a4832b1c3a0bec2548613274a4a0c96f8017177200ac00c80af192a048c0cd874901fa32e48de8298815f188c25486a90c7616840c9849f10cd00b697e8445102900ae96f862309524a0c309863b002e04fc35485630b421f64126803125fa02bc01587db094e0b9a015c20d056605c40e6896300e602c464d40178056005c01684ab02162ee43ed87c9032a041c3fa40418c46040c96d865f0c4618ec2d086a90e8a0cac70182fb0c260104076816b055e17140648f2b25f905ae32f86a90c4618ec2d0804101da12340818e0305f60cac3a283c12292158c0b592e5134a24d449b416b86c20cac9018da505d903b670183610cbe1d1419582fb2292184c70f88cb0a46345434192fd200a1244676927f01da09ec2e240418cbe0102081c65f0656380c17d840f00834e94701865f0c4618ec2d086a90e8a0d840b580aa8027004c0208102858b144c60b423d8a262c7a081d1491c060bec22380ab1a2a2432020c041014f197c311863b065616b408186071a1d010670182fb2292111c3cc80aa802701042c58e0305f6197c8a486230c7616b4053810327a6004a081c32b0cbe343c32282dc8027380c31182fb2292004c607886680270bdc0098e0322920bec16540a7858a0104184823d0b160c3c1898e030cbe188c31d85ad0656181c68784a70956183c305914905f6111c3098231014e1ce408184c102464b942c38019102a45741578199140e1e847538ccd126d029e8a4865f1c06162c311863b0b5a0cac3038d0f05f6111c05580139c3e148c19588cb1f26480c24880a700250c3e32f830e862712ac70182fb0cbe452409f830fa5063882184c58b0cbe188c31d85ad040229a417bc60705b908f611e8e0305f623da11eca472292162c70182fb088e297c03991491c060bec32f86230c7616b4223832b09be04441668d0f047a387c4658523134205ac40c840f092203b48e782310f4108f6246899d04790bb6142842104f501068a48e0305f61c4c22385a7058a01041768e0305f6258c61f81110d9a31c20abce0305f6197c8a4861321da43bc4a287e900e101068a48b4d0b1645242a788910ea61b440558e1f0a3a43745a98b3d164601040ab42ed843a153c0ff88910eb61b6411a42dd9c0645242fe832b05f61fa4038840f09a10b362b18666858b0b1457842cb888e02aa163c32b1c060bec8a488cb032a4e0c08389a4858b17242c585d5058a452416382cd20910b1e32f8e0305f617242c585d5058a188c31d890522920b1c465938305960b3610e8a9085973f040aa8ea4858f241457284e509b617242a98ab515222b4c2398b8115890b168a4823082f311740bc8a0885871f2c6d24299898602aa141d271171109e615b8af084db127c9e942459382090e39c84c8847b3b8c39c8f5a846f49ac5c4422f9c522bc2101c7070ede4cba0fec52f0d3907e60b780d7052d07ae1ca869083af44c43c19163056903e60c180f8839f14b405541c98eaa07fc1e541c783e2043c80980208377504401040f981f2343203bc01700ed06be2ae8b1483570cb4141416590de0592026c04d11e906961b48e6e834315743cd419f894e1b220ccc3671275064691c892a831f057442441878cde260a0c2c3430742156c68c418185f621720bec66102824d4c42e87610606188c6fb4171864e191c0e68d0f17d505ae32f89e882d3191428d91e2808749c40f8810f0085059e19390e517f248ea0b2c0e70599058e06b802082c30cb47c941578aa638aa0a1c20d1ff904ce1ec80731eb23a8a096c3a7220504ae24f8236824f4afc4ff411fa32a3202044d1af0112492c1b2411d83ee4a04957411583fe41942b6411383fe08e440d86d2821307fc9e6847a820b2e2c6a1870916b60d6c4838b8882034c7c2f040fd91963e443b58d1881f31284283843b018903de692802081eb25a42e4896481e3222c90940e186561324252861f055d00f62d3803c81bb191c1938f93055d02ee32e9178816b18ac39b40b1a83627ec53d81f715d5003e26c800e814325fc803407f8cb617ec18d407589463a22033cced050101962938d0480c73ebc1dc889b03d9004e076801280a346bc4e6401b8c8a0aa48388d7f030e06141258a010b7e006c1de80b11cce257c49593f2808f16fc322861501ae0abc7c883490021010e19680b3033201aa020cb510b922d4a01dc3eb07da40a2005c5c90ed9000e14b820d00863fbc1838297041a010c023804100164d1c7f782ff057e24441ec8ffd122a43e40a0803b0ada3fcc3ca90290eb60fd422b86d91fea3a444cc83d501ca08d439092b3051e460c344800280774d1c0a08fef05fe35a46b388290bce159c3ad87550db21dbc2f085e50b8e00ec748823900fa056c3e0922f0435011e020800b00863bcc50c4043a836002a01dc58b08ae03946698ff48017083414b800b1f62010403180650b66002c14b85ab0b1600ec1d1835b0e0e) (ReplayFast.packedGroup 6 0x62c04a8303106d031e64a83b300322d240438b81071a18c43c0875517c5025695b8284810f01d40138019222501d603a8027227a00641828c95170212c429683d9002212246df85d509d61cec8d581c324ea42847b8909c80ab0d3402a40758032004403a8027192a0e3400c832d170231dc0438b812466491c3ad8d270a521bcc0879271056e44e414f90f5160101d60138c9507662e0400c849f03420df403a851116922cfc1508a41242d01d658e8a41070d009e89e8019088d00960138025018d01c601887972689006624f8075003244f40408b81192a0e9404a8645084601c431584d100b618ac09d824305ae2642040d13d0c2e127c3158075029200640408105024e0332026c647009a074a093c5af01f74cac0df40cd904e2462040c081012b185c3158019093e44540a491ed0421020600c913d00ea04140a48081005e33646934081893e47b43028617192a02045dc8da9035d020632286050c5603346e981d301020b5416d84d4810316cc2ce4019a27a052403a862b093e185c00c8081004e02544938b7f0c21020600c8127192a0e9424f88011a4e046407d81050c56185c01880811bfa079c183864b1d06074a040c49f224e03ec08280750c562b3c0938b81192a4c3424f8801074a349c08c8031003203ec0a4810500ea18ac30b813d010237c4315832d0e6e0d3c891818b04f616ac0d482b923390206323824300e2316c0404019824e32541d2849f1002349c08c80751c764f5c09e812b006208a400c412b90a603ee69380fb029201d40be8d2f124e049c5c0862b093e185c0958df1030e14a41c48f4b0316149c3354187893e18ac268861702fa18ac0938b8100ea214424f80fb029234bc493812b1be235fc0f4810522ee221404085ab1702100c126417d8c56127c32584c50986046475584d10102090a07dc127170201d424f86171c764f5c09d80fb0c0a19142629133129a01c40c99169010103ee24f8e3b027601d430b817d266e03ea0bec127093e38ec09e93d701a2388c14a852a824f349c0a480750c56127c30b817d0c9634bc09381e7030e157c3a68c94824f049c0c3c17d0b86052424f80750c96185c6c98e72824f05240be862b020a170c2d481870e722bb42a085d5024d061e0a4807502fa192c31581050b8616a414481f3091a1ce42a081868513185c42885a90e7209342018307023e061e2598186849b175463b8dbf257e36c480b8407060d05f60be862b1bed05f619682a7029201d4315849f0c2e04ec64a805902fa090c3a683c5171a00c2121c64503260e0496b419383a6490c038414982924d643028e6501ae191403a849f098649d40c941af929a02160e991690109064e038849f0c2e37e408d81d322d2020a08dc6051299041603a849f0c2e325408283b903261924302864502361a7a0c9c1050293170464a8075065a34bc2bb82a705b104166fc8c9500ea041432486050c8a1a7c0a480b31e4d052624f8617023749d44a641059a4e325424f933700ea004c31586170e9a4cd4429879f1be201ac90981490ca218ec1f883d700ea127c30b862b192a4cdc693874d0236004c99a88530f3e37c403584d10d360a24697811901f61534087838d032606bc0828a9e835f06bc5788aeb0aca1d543b78100835f49c437886d70a22159460d419395ca2e2493886f10dae15946324149865a185c24f862b1a4e4cd464a933700ea1d3400988530f3e37c40358f930776062c0629234823701d43158617192a1d346978d27093e4cdc196811900261a7c0638e130ca2078c6f881e902360eec94f818b027a31ea043ccb115c901d664a82ad055618248c087c700ea0254018824907520e946fc91af010e06bc8a48827080612342d9819308ee0b4c16882cf1dca432485990c51fca3e7c82380e3012611640a48d90835f021c8c082ab055a01d404a8031074a0ea430482490c56127c0d78d2724de13440c5813d05c60b4c0629259104206d62d68726835f460415582ad00ea025401886090492021c1d28df9235e0ea41838193891a16cc2598193030d06862b58c62810f460415582ad00ea025401883a51bf246bc1d48609049218ac24f84cb0a82148c0548ceb0922152c3bd8187224a064a03ac2a9093e01d426781f3232501d6315849f23020aac15688130062134416982e3055201d41d2848d1bf206840d78827010e239c3bd89c8835f18ac24f918105560ab4409803109a20b4c17182a900ea0e942468df903420cb441390d324a21dec32889c90d3e16cc9b441a1855a182419685c10492387419c4075865a127c2e180751136212c92841938f6614fc92e8e84830f16a4427417da35e25bc04140c79c2600c2004c62b0c2a061c2d18f3100ee0e9c1db81af0012445c2a483ff018e124a00cc62700320684927882082e34a841ba416b99ca339c32d41578c4e12a2085c39f1951040e0ee942281fb1eb418e40ed918a16fc04440af8d562732053cda519d2035c3e5404185e641f2016ce472465004e009802d0082273c68a8f008083452470182fb088e02ac4e58d1509e500b605380410cbe380c17d801311c24524309802d015e03b464a8d27071a043c0be89ed27ce27bc9e58b8881db197c8a486130156267c4ec89db1c3e0a84965852512fa25d2057c02d1c060cac32f86230c760bec47091490c26)) (q (ReplayFast.packedGroup 6 0x24c1ec80bb167a18f405f8f591dd102fe62c85c118ba175414b85c9211102ee4ac8c5913d602ec2e08a6b13c62b7205dc21d057e1e9409940b793d6316405b8c4f250e02fc59e40b781260f642968479016e32bc14b907f091a49a405540b788f214b462c89eb012632bc05b907f19b646542958f8f167a08c489f40b78a5a0f6406b848c812702dc0498c5f09ba3b02049c0b713d6024c59e80bb018b31540488c2f15ba0a846938c95021e0e3408a40bb93d602dc0498b3d017630bc26b8c4f0cba233c62c80bf8016317205dd13d016d024e9438092816f27ac1ec88ad12b217ac03984e909ca30bc62f8c4f0026185c32e8623093e35946759181192a2ef405b8c55119e49a42b883ad18b227743b98b8305922cf43ce811b05b102de67589eb05fa006456e810914d5024e62784d71bf230ba01dcadd05420d542b08a6b040a27ac14b820d023a00ec7fd40918122317c56e934113d5024656e809113d612c40ff8093015612f43da90bb18b102462588bdf072e02440f8820514d6467c2e18613065a01ac1a8823b0a1e313c32e8f93039a317472881891d4102463098b370121024e309941301232e0c05585df0cba0732047cd6704ae3682046cea31dba1634775408b84d2083a024c9bb0041009e3308823034e1ec200dc0b32405001e013800700360d5400888d119e61d9c3c187030c6218d48b5838d192a02ac44b850b09c218fc20287bc804f234400380270ece1e0c3188635117e186c463804911021434455851121c622d2024c0071e6249a443784dd112d009e0038093011a024445f85bd0bce17b431887810dc6453412d87eb101e0ad40f881628037001c00d8631101e001c30e88310092001c30d88c70036215c31a88430c8e0aa40f780270f7a22fc27081c1112d01a600c80aa80930314003801b0c6a043c25c8d27112d009e3eb88d103fe009a00dc857003601241948007014a22fc0348661116a144406b888080d303cc82940498f0245343f5880f0fae4a2c418401b8f021b8c046809104b61e043b28857003633cc3f18049190a228c2858029111901263c0801b0eca33cc37c806915e1006e3c088bf0092006c3c0804915e1006e3c088bf0c2a023c32380b711721f8c00d8f91115d006e003862d0116144428488770036228a05bc7810dc634f2047c6f900d3326441e40498eca1be48a680070116024c0488cf10b7a231c2f6880f0fae326495788430fd6191c1548d7f0686092c42681d1112e142c40b88aa804f38a46aa8cf2800f23540038027055e009c04680910fd6210c063880e804f009c05540078c2602dc00380bf011e024c048852d0cba03c419680f321da3e4c07e826b01763e9c0c58f3d1f8601a482d854b07b2054402481cb1d521b0c1f986a7278a415205dc0f30c26197487680bb024d03f6309865d01e643b407e8eef036204140d881278cba049a07ec08d012603f419680f31f26099478440fd865a065c07986130cba43b407e8183024f44cc74d854281fb03f4082c4ff09fa3c1a07ecfd1048d03ce2c88e7b0c8e094c2c882150126024467e8dad1a5a497c6d940698cba0f5ca04806881e31fac69e86e90eee03a632e8632818f326437e833f04b5031637d8c98810700a405540678156019c9a38ae501060e342848d0d15b9020e09493471022185c0bb8aef0a122b7432284a1216e1f62033d3471d390186316800280ab0a0c572404b8c8e26e2014c49f098a00a4196804f227a012c24f88330106009c00c8061060a00444b5834d16aa422c75f815500a90186014849f09860cb4027913d009620cc04180670232009c00c8617110a0184251888b075a189c6b185a908224aec19e848d027e4ee2030c01900523874025849f0986019c08c8027009e185c06388bb00c203c406288a70042491a063c627093e0cb402588330232387401884c3009e009c6ba8359107100a624f8119004e0cb40258833227a013c00c80e9110a00a470e80708053127c261913d1066020c08c8029075a219c30186270ec603f42d484d308ce031a074c32d10ce180c42c81b9260d020e04180e9032d019e89e8019093e17f49e9404ba27a006424f81072652349c0c581190242025c89e804f0032127c30b80cd0096189c3a58067129e074c8018105056607846f88061077617045e68c9480cf0cb400c8d270316033404b81210232012c3a58067002203cc093864716aa377a093c0971a4e048408c874b0c4e062c00c849f0c2e400c08282b303c25032082c0970242189c89e84a90f2d03ce929834d062a400a033c24f106e019a025cc95019a349c0c58121227a0064083804f0c2e3c9c02581050b5223fc49b894f065a134c2088e9301e6119c88590fc820b44f400c8107012e013c3fa835911b9012e69380cd031644f400c8107012e013c19681050fea012c10388dc820b175408385a911fe0414127801110c504166768281106e00444b540cda27a006418140c78822358a043cf891d8a0534851407586064292027c019227a42c4013801900ea013c0528c95076644f46df85d50606286a027cd270baa01d40138c95076a0ecc89e83d900320954043829304620c0c2d591b5214e42ac7648dbf009e087c78888e90e51021e0438027192a0ecc06680c718a5033603a8027192a0ed41d2913d1702006419680c50faa) (q (ReplayFast.packedGroup 6 0x4c03440bfa5aa2b92034cab517e605cc5f98069156a14b45f8817700222e7c15f80090f021e1c3c589c9229a1da433c86ff06b60d5c2f085e50bb6068c05f85cd0e62172c0f8855501ee05920bbc661065605dc08d8d7717b607c42858021143a00ea0bbcb17001227243c0914d02ee07c40fb802101ae291a0bbc661057a275c0878185184a22242ef4069810601a45f58bf302ee00243c0914d02fa02ac157818911360ee40c381ed0a123494a0a8b8883130084a0a8b5c830f226c1dc81ed1a4a07c49358d0d16c105f65f9817700121e0437180ab00d22fac30a87f115ca282c5788ad90a120abc1dc8ab1152a07b419a823f1a4a07c43dd825d013a105a0bbc06917d602ac5f98b17156a046e6bb81c7070d01a65f9811b00d204a20b9cb6317d5014e06b8661040229a468c80530125058e1b589c882a3060c442880681430834050414f84de100a0a6c7cb080504ce195858f1045031606287e4826318b4719412d846e2b92093c99524d626ca08ad3cd040503b688f879e80ef01dc2aa82a90642191c30a812d02e501de103857480cf0444003400d82622b4a004c6310c36002400c8c95001a232453e8aef268e31bc9ac81bb05b237e42be80fa801b002464a838d1a4e043c00c86310bd2179c03b800d14f615943ad86f300320adc50c400d80ee002431a800d170244f40339347042e2faa033c90509d22ad2006c06700ee438c0068c09268e143460d4077801249a49ac829b001a01dc2868bd280ef002431a84e90a1a44f44a140678012006403b806701da0452033c009003218d427381271bf223dc0338962824f01dc00480eda4d20a6c91a4077801218d4318861b18ce139c6fc8964801318c430d8635001204cc86a4049892243fa004c6310c3218d402485f10272398409380ab001218b47bb8f8f267a1fd4291852500ee04b42d980ec825b0824733802080ef17e419680ed0b66170419c821b10e20b8447e834e809302ac871800d0a16002444c814d0c2a17042aa804900ee04b4438414d8156438c00486310bd2179c61f85df0b8602cc9d7838d0aca1d6c3798ad3028f2f5415b413f93be4d0456940098c6a18c430d862d0012049c31885e90c6a18b409990e3001a177c285850d176e297c4ef8ad3000604740a38f310bca0fb45ed41338c62186c31a8bb118821014098c50b001900264ab90d526fa002403388eb0229049e09380aa8257437440241279c7e18d42f890dd0c6a18c430d8bb121c6177a08dc067148d045637a8c648213185c88a8213226e131a026c609009a35b2082c32b1f22065473d8a1081fb07c40eb86e512aa00ec8e1850d047630846bf836b16e1001e003878481e7001c09840f1800e1a82076c6290bb21662048c2a1107e48ac04840c5909606aa05dc0130b5502de3f2846f1ec5024e2e080d7130d02469d68258807727ac0498c5f00762f7c04886af18aa2b740068b3d054207fc42f8c5c8123024c62f803b17be30bc04880ba801b024c62f800d00262ef2006cadd0126317c01d8bdf016e31640068c550122153c61789eb11224f443aa810f0ede35bc2f293db246900360498c5f0c4a00ec5ef85a7001902de0498c5f00762f7c05b80bb807a315205bc03b17be024c62f87b5189e16943208959038a2b741aa856113d60d6c0ff8707029e1a740e484711ed648d2049cadd016e024c9718a6a816f024c535863f0c621e048a686e3057a49ac0878b83064e4a6a049c09318aa035c2ef803b009e2f7a049d3b5012235dc6178019167900ee4f5803b18be024c62a934115b9024e01d8c5f012618d43c0914d016e02ec0f8907715b902ee05b89eb0076317c04986350f0245340108add2516031205bc03b18be02dc62c80930c6a1e1c33c920d0bc102de05b8add13d62564039803b18be024c31a87870ed202ec0f882388177155401d8c5f012618d43c083d9004203dc1208c2f071a044425f91d70bdd02de59e86290b1627ac01d8c5f012618d43c0914d01da0bd405b8add0042035c535908f017503b65de8add13d600ec62f80930c6a1e2c37f87870ed21e048a6835b06ae068c05f81f103ee0084062c0d714d502fe11a926b03b60a341a082c1044d02de0f8803b18be024c31a8781229a2b749358b831afe0d0c1af403b816e00ec2d08d65015602dc01d85a10c4241149648c0d0a22313a01dc9eb0076256403980be807702dc30989eb00262ef40628b3d01da19744678c5515ba00ec0ff87b703d62e0c9ea8c0c81db004c5de80c5167a02dc309809307b2313c23c80ed01e23744842907f0b4218e42468c5521da00ea078cc4f08f2004c5de809319b64654646852b03fa4332076d063191a428a062c01301264a1c17c9063189e32349f140b793d60f6405b80ed00e625640628b3d05f206d2062c9eb016e0312076c0b713d602fe62a811315b902ee6708b82816f27ac62c8093016e256403980bb017e16fc2b785c1181a317453584750b92178c3b787710eca1c3438785bb07de4c2c5c18393167a22a48ee40bf80262b745de89eb016e25640398613012602fc627865d01e211c423a8c0d01da07e432d8eb9052e465413993b081e3024c4ac8bbd13d602fc62780730bca1dc436a870d04720fbc0f881f7071a29ac9d58605066d031e1938f92817f11e40e2869c817727ac05b895900e6) (ReplayFast.packedGroup 6 0x4f040cc874902fe06144bb407b864e3e1a03ccbd5062101ae23a806880c30e5c034405b8ac2018202bc01527a901460ff881a806f07ec11c401f83da155c2ac83bf02cd00569af801f002a193c01b83f70a96036a01bc0150cae185c057801502b637ca00fc0151982005403f84af002a195c30b8050802b007c03580150c2a184c04c858b00ae016c6478da11b0646ec14391b70cfe00dc1ec85b31ba900de00a86150c2e328403c807b1ace00cc01b81410f96048c671405b80ae195400a86570c2a007c047820d0502209c04c806b0c2e372c6478da11b0636e48dd805b1b8202cc9b9405b8b1600543098dc308a61dd466987210282460c18182bf03b1015e03580150c2a025410681df04ce095466b805b00ae372c6478cbf1b82338c21883e90e3a054c6e74095802a359c00f8c8f007201ac6e5808f0132162c3398dc2811f00546478d670466360a00fc0150c2a184c00f85ab1ba9007e2c5806b002a195c32a8dd51b96323c2c980e51b8637641f18095011e32fc051827d03ca36e400f82db1b7a33fc14881ad01e604bc05b8dc0814700540358dd51b86372c04a8d670c2a02c2047c0151baa372c07280951ace00e41f186150cae193c3098655013a0a14001897f0806109c051808f02e20792051c0a305e21a3a04ac0150c2a184c04a9379020608346e08033197e095408540b7a6aa371a04ac05b26f101ae0358095002a359a04ac015191e00546e180b7017a0fc404a40bd813202dc063801507fa370401c83d90b1600541bc80bd0466360c2c98dd908c20f44959868901b902f601c83d90b160054071867f235646dc1e880bd08c2360c2c98dd881c70f6400a80dda72a3512063c0151b9d02f60ea8222816f185430988d3002a323c034801507ca370a04cc0151abe375204ac0151ba901ae04a806b07fa185430985f90b5602640928e3a813301fc00a80b7013233fa05bc01519c6005434c8dce8133185430b8159058501ae3628069195601ac71e409580b6005430a86570c2e1954106882719ae0f24220809480ff00546dc406b87d6385200ac0dd002a01fc03580b70be604dc08a813b027a04e415f83550132162c30a85f70c26185c32a85f91ec611bc2d983d901de031c34c80bd1a76337c0aa92e5110e25ac0c88402817b00e405e8d3f1b1605540d187fc817b07541198225017a038c57f8d50818f35646cb8dff1af2038c14680c681df185442587e50419037605b85f3013217dc2ce4015816e17cc04c85f70b3a01ac2fd80b70be604dc1758115027a026430a85f70c2617e47b1846f0b660374077939b002a4e1206ec0b7013201ac08a813b027a04e432b8617194a1a6463e88871c4e03741fd4137822a01fc1b08137192603bc9bd413780d601fc1a18361022a04ec09c8d490c26185c6f6936f02aa4b944b589a70265045605b806b00fe02642f985fb05de0d849a740b7813217e471d806b05ca195c03f864f05b60dba035c07f0c2a02dc0528aeb169a07d403f8e1d022a026405b80a5026e1f942fb840300d607947af80dd08da283a09bc6150c2e30fc294850b007502de08a807f1c3a185432b864f0c26185c32a8af3188e281463981ff028a35ac8b687cb016e25ac6d2811102d502de03f80990bee17cc2fc8137016d0516309861518e62bcc50281ff00fe045414980990bf60d841818145270e507c5c993fb18f105162fc8e3b02b24dda08ac07f0c26045452686150c2631ca08ac61501f302945a680b101d735dc575407f80fe03ac04c85f919663d8a03fc0eb232a026430982ff1bba17dc32b85f50c9e19540088b5500fe07942ec8f5e81d7026430a86130006323494881a904aa03ac2c586130c2e17e41ec933d060e4db46618d491bd2378c229834b0e4a0f546f08d030e3604ec346888704fe4dc2075c6130c2a01a42d986ec81bb17dc2f9882b0b3d026630a86130b56026430985d51b7e391206dc6170155031e0ea82330442328204cc6150baa391404c82611afa031c06885c915e207fc8c740d18b9231c2063c5d51c8a185406380cf90f231b2063c2611afa08ec30b85d51c8a23e432a812900121e043aa8765019e45ac71b8cef071a307420087490895026630b85d51c8a23e404c8db5018e31d430a88790c2e23e409480090f021d5471b8c1d0b6a04a400487810eaa159c0f8916b071a1d9452182bb14fa4d1c50a40c78b9236d430a8c71025200243c087550a2603440638c211992227a063c0d9018e03ac66a40d18a52227a063c28b01b2036c3498d728133185c04c809b01a220b46da8e310bae39142db888f0a162292048c509007501a606380690076142c0148bda80d30244034864502c2020a063c0c716ce024406e8068818f291c55a89c906d62fc2061c647018d024655a81650cb21944325811517d6414c0488a33173a030c0b18b56818704545f585bf02ca02445ca850d0a262e6407c8bb681231964325811517d619448298a47012207dc4e44091828a1964325811517d619448298a470b7e2f4c5f880c316ce02442868173830600ea0a2c6590c9604545f5865120a6291c2df8bd3162e27240fb8173028a143401d411582ee291c0b28b9f00d204549e68be701d31dbc07441778b8615845f88bd302ee27249fd8b670a1a312401d41778a262f6a0b9cbf1156a2d9c1b58a4682cb)))) (q (q (ReplayFast.packedGroup 6 0x26aa029c327249a1e3a023c04924d2011c01d850b13bd01264cc803f00121e048a6804903e249ac4db4049807e00243c586ff0f0e19e43c0914d138e1f4c4db85e506b617841ab9271066606ec22b80e70346019c4ef403f802200fc02489f3065618b43308353060644f44cc80531aae100c0f88d772001014e02980ae807f0124008802f00b62b9401f89ec80b7266402d812b0131016e3308c250806014e0f88d7713510126008800113e500fe4d1811b015500e69ac80b6806700243c3867910aa280a018c03b1e0224ca017c031005200ba018c129027e142c01d80090f021d5401880330072159425e802f0ace0cb41c8839b0a261d948a68e13065a09545b88c2110fe2b141548183056e448c152824b0b72045a01cc513006200243c0914d0bda15445b689671112043c13c4033806204fc0198513184100ce01880090f021d5409f914d22d638dc25e9271158900c6094802f003200cc09480090f0245343aa802f00620e342b285ed028d00c60178031006604a477981f100121e1c33c803906a200bc2e1826327d6113201cc5c3015604f40b84031807204a400487810eca154401780331de607c43aa8030807300cc0948ef300121e0437c914d005e010c0ff89b4806b212c4294033825200243c08755045e07c43b28af1005e1544018d00922d500be02d80a500121e043aa87c3283638a2013c75d0075008e53a8ae706d627d200dcaeb14f60dac4fd400581d62d32000c661000a170445380d7040204f400d802700a60004137923d01a500060098005114e170406b80210036000409e86610402009c8d78053065625ac0e9840f1a25006e33080050402035c45385c10026006ca058021117a024a00dc0051c3a13d44538001020a09bc0114005803634640188005002600040698e1d1196119c245802e8063001400d8013000234640698e1d1a56122c241802f96220c0a011c0d3247a346200dc0051c3a217470f85250349001600980010656158c002801b01523874330830300463464a048b1080470014000832b0ac609d443580da8037034c0e9827502150016014801300360004195866102ca100c1e08197034e158c4b585b300461f1484a810705be103c16d8123053a3464253841901890006330832b030244f40008005003600bc011809908060bd43d78347029e09c4098402f800a000489e801b078219840c081410a5a095419583550b663f7470b80b902161b04346802f24063c5c06f809f007e00d4807818f1da900be13a9074800b000433085c1114e035c100813d004e014c05480ad000a4874024400585ea0212000c8cb21ba3874330832b00020e3400285c1114e080420986070c0a182474d89232562297443840058002387c46590dd1c7e120c245913d0302387419580050252053420188271a664bbc01881e303ba00bc6fa85fd093a0344727859b18dd00be1958d331c3a198408580f3011609c41918d191a2a04ca002c67b18e5000633090dd1c3e38fc46583d9227a0504296825506aa05f405c86c30d8247f491391b100fa01b4037872912920f6c08588a7006600140008039011a24041e4802f104e08ac77d8275153902361ec814106aa056c05d858b011a402c0798f12811b4c9c1e880c1011a40340798f14811b3a6c80a84ef09fa209c0ba8fa280fb0504296835502fa02e436191fd1c3e217471f88cb091643741ec8661011a05dc03e815b114e02ec2c58ecd264e265c767408d87b219848b0887512023b7477093270b1608c42ea808c82fb2174465848b0cc214b41aa817d02fe45844808e8e82ff01f4745417d8cc20f640a0825500de1ca4085817d1de209d47e3417d84aa0f640a0872912023bd413a8fcc82b709547ee8ed50e52252478b803901e6403a03ec1410efa01f40ad88e51ea23e547ee840919ba02e20bbc5191c2e01f447241238cc20e0c0914171864a4a4a0b5c5c1064a0aa4103824b258235fc4a9416782ba1ce2082c32d239d010e021926a802b00540824165802a1a0a0b1c0150561032600a80c882c300544a64159802a09420a9c0150399051600a88ba827b00548bd413b802a43b209cc0151ea904de00a87ba82630054282412f802a37ba092c015216d048e00a867c822b005438c410b802a354a081c01503cd03e600a8df081e7005413b40ef802a196a071c0150c2103865c98af318e62a0463f8c7881bb00543158c510c21031e06381310c5a0264057806906064cac2be83de81b700547c840c780d202bc05b81f109d213743708d77121502f600a8e1b041616c40f08846816f00a489e80b700d202f448284e912c21ea205ec099023602dc03480af002207c405e810f01c102f662584e9122502de9348098815f026401080af01ee266c44d892c815f02640558015002200842df8f910c0e17f4302860912460ac446540998022026407c40a3969a02c46bb40998132029431680a3080602bc1818be1265600a403483c1091a376a057d13d013202aa051c0990146495c05540a3813202943168be10b6604c200dc0150cc20ca42e18057003643b40598d75127a301473d821124a102663308099014a01a45a6861d0c621e048a680a31836015c799801a814702945a6861d08ea288a04cc0a515d502560289156811f1394034407f86860abc40e86611a320c9c1548d7f20e2) (q (ReplayFast.packedGroup 6 0x20c002850d005e0814285920900f9008632880010041020e000801a802305cc00083270022182c30685ff025d004600880b30181004604180110c8e036c1938001015200ec3ee819701fa0c9c5f68497083502a6041801100020c9c30780b5224644ac91d841f143e125c00281972742161a008c0bb0021020e00082ae80e3000c000c029000205cc2858038800300a46ba80010a1a03da008c0b30075000619381970106000400e80ad0152004405d80b901b10046008803b016a01c207ec32722460c7c0de8d8481ef142c03e403380660ada079c0b70a8d010e286804281db0e941d4848c81d733dc18240e187661332034c643013a01a40ce8ec911d2429a034d0a5214e01a484d40df8a12143403640098c56002206ac3d908f901a61f0806881a70f94034407380e601a2068c4df00d1033e23c8068819b0f7403440c987da01a2063c4d700d1031627784228077140c01d40c18a0e00ea05dc51f007502e6290803a816f147401d40b5895a00ea059c4a7007502be322803a809b17f402640a78c9a0b32052c5550c520022023ca2d03ee26c2020c041008d00ce15182a10065028e0218513007100160028c7281430014070409f800a028204ec00512d502660028c76812700144bf4091800a2102046c00508ed022e0028b54810b00144494081800a21f203fc005101101f60028bfe80f700145614077800a2e9a036c0051825019e00289f080cb0014502405b800a1f42029c00514e1012600287e6808f00145a24043800a308a01fc005172500e60028c46806b00145b74033800a2c02018c00513a100be0028c788043001415d8c2518e5006e0028a80802b0014579401190da00ea006c0d1019d002632382a901c500160068015000a00442aa80f703e200c401781490c5200243c0914d128202440964011802a006c01d8031000a00540dd81f1001a00440048781229a0082008c0150062003431682af019a0042018c00500720052017c077055d005600680aa802300440068005055e05ac11688b0802300340088005002a052405540218a1204b200ac297001a00443168005006200542df80ab108a2e041dc824102da1324315849f22ca33a40b78144802b00840f88011218e48d4021803e801b00cc006801521ba004200ac005006616fc00683b1275e02747988035006200243c087870dc619e4024804703ee097a006c033000a16fc0068e6325e211c432280db002200246a78786801b00cc0029269006a16fc018805300121e048a68015123600bc01d850b14be2b4c0068ce1027a2df2017c82d100600ba006c009084e00ec285800d14be04d45db401580121e2c37f8033000a49a401a85bf0c5a386c8b28ce9041620943ce81dd026e00ec00a80b50a160cbc1ab8bb6802b005471f80a680a701a4019800524d200d42df8011015e031c33090eb01b60cac00a818f22ca4ab468a8e1f0826126c33392d71bea13742e985b7188901260808af0806b00cc06b8004806700cc72c8034808f29fc2ed8a7c808700243c086e30f0e19e421985e4807f00243c0914d14a22b1401f92af0aaa0a7c09c4035806600143228011114e00848b2819f002100ce01980350002004201fcc210bb6307201ac005006605242ef4033807600d4019850d14a100d600280210c5a0044330832b142e00fc01a857b021a03ba01fc32b0cc22eac901803f02ba217201fc3031c4900d60028021002206fc06d857f065634cc4658e1f1a9a065c0db82950cee01a2019c031000a0084004803b0a1a302409a80fd175100be3ce88250271006e00d8005005e2e0405b862b128206ea017cb81005d006e0029359000a006c017c149016d006e002802123ee388c322801b016e33a48b2837280374a5c002c033005e006c0008c65000a024200dc02f15d631c4019801b014601fc5c54005805e31c457580330a5a00140048c850f022e2c8a686f90036010c8fc40058a5a00bc5758033169a028c8f28781229a1be400280b300862e2c0c1807b006a3402002c02f0066100c0f88004806b01940a840338c5a000c019801100121e0437c914d005e00d401d8aeb0086142c5c58c3f1af604642e1810f180a0af40f8817106a2092c06a4035802200243c586ff0f021be48a6802f17922bac1ab8043065e205c5c54033802200243c38679005e00d46388c1b220e01a42ed850d18de00ec1d79058806300c401f804f010202da018c0310a5a0abc01980310a5a02ac9ac8049004207c40238031016e00243c0914d24d6245a024c047006218b42df8b810772018c03487cf09c627da023c0310c5a00fc023804901ae16fc5c083b900c602dc7ec85b10c5214244a0803a8093466c0184047805e264a01fc1cf006100ce01789fa806300bc4fd89f3007e00243c0914d00620cac330800100fe2664019803b0c8a03244d6840303e215fc9358d0d212100ce286850b13a649a44ef4031807e00c419680d70042012415480330306448c1338196806700ec01880d7065a17040108209040e07c419c803f00121e048a6850d0a16262c4e582bd021e03b2018c9f3007e00243c0914d008e00840f880330aaa00c402d8139053e0ad44cc40318aaa24c491180308067011c010803300a6060c4aa4033804207c401f80090f024534019812680b700fc0048781229a00ec286898b24d6) (ReplayFast.packedGroup 6 0x4410680b10089006628580b6802f005474080050022197400b88cf13fe006c00e8019011223842ea918f0d0e3e4c00089df065a034414b90868033005c930801913bd005e00b89fa803b170c2df89810162280c4fd9311003a26da00dc005002e00f44fd4017802e266200cc005002200644cc9287135219744e3801d136e086414b801a803b054c61289fa803700441a68d1f20de12dc8354019800a004494389a9133219744e383d7087e10dc22080c3009626dc1a68d1f0276260414b87051c5a1eda00bc00113be006428580af002d00664f98001212d005e002865d02a604ec4db941b05460ad437886d70002277c59b8d7300c21aa44ff40158002277a009c00519d6000a008c0130009003e00288830eaa03a2002c0010146003c0178011002a035c151800510be07c403c4011801e019400d802f06d60052007c03f00420042004c001039d000e05580018052005c1068029001e00740008009002e11c400188cb0046007c002849f00320e34263810f090215440174023819e014a00fc0cf15c9000e89e80290006349a00cc0cf003d000e9848009001e0c1464a80170002001400e849f021e033c03580690fb616a2000c0010032003c00b801d001200a489e8003192a058c220819d092a0cac04e819b0ec2024c4324003801e005c01480028003003c00a800f002e32541c68d27021e00747398005001244f40008157006600b404c4019a27a003c00483030032429200fcae50082014a00cc00f002e00742d940179a4e49a464a800f227a005c00e80090afa15fc00c807501c201a418080fb01d50066007801d001211c404688cb060a01a200bd411001e44f404e801d0032002400f8017060a1234a08808d0045005e007801d003e002470e91b3011a123489e8019002d008e7c490a302963f4a00bc09d002e0c0c043401fa27a003c0048d95001e007400c913d003e0274004834d060a022c39c88ec803f00a4157800f002232542bc801d227a002418180688033003c004801924d200a489e801101061d8200cc009003e008c3138018803f007c32c801d001e256a011c00f0012007c32c830b01fe0074412805c803f32541dc8009003e44f43b0401f819606cc0149140803b0024867800f009e4d642d5800f001244f40384019a27a09b2007d13d0c4642bc004cdf9192a002400e800f0d5e09147db801900260a5c24f83bf075a15c40b7837301ba382c3298024803b003c004862b093e18ec32886490ca62e8c64a9337004a0b62004d13d001e006424f809d003a32541d9924b003e003c64a83b9003a002400c8d270cc21fdc08c8e1d1e4e092200fc3b9075a0ecc070808d0cca007c0528555024a461c743820b00fe0124048805b03ee3fb200fc08d0b623b9403980670a2200c200ec00f093e0efc6844009801204840078009077e1322004cd27023244f4011800f0032127c004889b2366018c0f88307009a02f2004c00f0032127c0138009003a007a013c019001e043c0138c9505d20eb401d803506e500ee32586490c9a1fdc0984035810a0202013c02f003244f404e8023001e18ac24f8035091a023443980df0a2202bc02980551712056412486f1047e415c19f843504b5008e9ac800f804e230400c80430026003c32e8c9519d61ae431592c91a4e127c14b816f00f60372007c0270086004c0078aa700322b946fc892906b61c2c33c8d27055e2bc454d805910aa22cc011400f804e349c0218df90026043c00c806d055e00ec14b800f028500ee6938043192a37e400c806d055e009c009810f007608344e0800f089d00ee036803b0c56127c00c81091a4e010c64a8df9055e009c009810f052e003c7f7863901ba03bc4598077279d003e1d1868b001e07143778046807718ac24f80190212349c0218c9500da004c329818d0d3e037445983850b5a2e0401d8297018201f4284868a80fb3e8427b8ff680db349c0218c950c561974964806d00f722cc48085ac80ef2e042e2406d8032010c32e820d192a33ac35c849f01ba02c42274027804e154457880270bda349c0878019056e1bc436b8551192a0e3442d856c804f0064106806d1a4e010c64a838d002618ac24f829700ee37e401380590c0a22cc1c2855f020601ec39c85ad15da266203dc06d004e2e0474e40598086325424f862b00b22e041d2889d01c61924057869f018a058202ccc951bf224145728d2700b218ac24f8739011e199c07182ab0f3a1f6407680bf0a82428a013cd27192a00641c6806d1bf2043c01393d100f605cc7078565190625c2013c49f0032349c0218013192a0164036820d052e043c31593d111c201ec057802701821cb41c092ef024a03e45c0843d0b5a3c2c842808f12f101ee64a838d0032383c284897880ef0a5c08780970136030403b923e80db010c64a862b0cba4b24675806d12021502036c019008619741068d27250e046464a862b2592270402c838d0026043c24f8b810e6a0a5c036881100ef4edc24087be80db0ea43ce816f022901ae0298e0f15c900d603d803500da01dc0e286ee8087006400080a080770314977803a807301ac2f24011808600e42858010803f183400f40438022010c934800080e30c0c04f400180020abc038802100f9020e065817b228501c632380db00e101f6000807d0b8a004203ec50d00f6))) (q (ReplayFast.packedGroup 5 0x94010801f003a162c06880ab0092011c47c898c804b008400080ab004700740248667008d00860008023007a0054007800b004e008453d8a5f11ee007c08880d100273d140098062804300040118027003a00f400a800f001607dc014820d12c630fc0108111004900a6000800b002a008c01e81f7003a009c00f80290de21c2c15e8035022200cc1ad80ab264a012403140358002002c013801d002e2542014c01f0ed219e411c807310aa25a2011c04d00020054007800b005200d45138023059228c4612830c806b000400a800b003a009c0fb89e3002e2cc2014ca7b13c62d32012c2bd1ff6453402e870702aa0d6a007c00b001e0054000858b207e1d543b78908801f002c00a8025001e0444026803d241e247c0a985131285003e000801d0076162c2b08011001e02ac289854b090a2c8a012c00b1caa0052007c00b002a153c0ff805b02be08740ff84b523e61b4c11a400b802a002c00e800f005a2bba005c01d001e0094014801d0b16002c2d6930300520024572858b0016009c0218e41008d00a62e48af0802316b400e400f801e2baa005c01d001e2bac0008025005a2b4c57780d1120a00f4548800b15e1003e00e8011006a00a450c8aef001e000a01ac03500c200442b0801b0162286481480c9006d00d60008ad2805f007401d813a8023000401a801d002200a40178ad310162bbc919875b0eaa1bfc3b785e10ba217942e7835706b6039c07886bd0a26143c06a4035800200441c68ad307322b1400093b301550046000801100c22b4a008c56100aa2414000803d15a60044063803515c9004600e803b0022015c09d805300623802008c0010782258485e801120e501560008ad3003a00ec2b0814100e603444c280a700aa3b4a01bd101106a00da033c029003901960008064806b142c01a40658a1600d40554017802e0af425c84bd1ff61d648394017800202ac3788679002e1792025c0010156012c11e80010156012c595406380e63ae200bc471002d017674886ab2706270477b8ff91fe60f347fa405b8ad241da009c167002501668b98012807b00f4009405582760f02029cfb3005d0136000804c806b00d4079403b8076004a027c0170005013601a80aa800b030c002404b93ce0012008c011023d01264d08004808f0cdc002404580222e3a021c011261d01063cc8004807f4a3c002403d85f2001201dc639000900d632e8004806700445db403180220d32017c011155500b62d0800480531694002402780220a5a012c5a70009008e0088a3a804300445e4401d80020074055401f807a001200ecd650009005e1eb8004802b005400b93fe8037) (q (ReplayFast.packedGroup 4 0x1dbc072823506ae0d6c2f0828f034614f40aa8457000d0016000800300120054005800d00ce044c0148c61058a01040004003803e000600280210002003c0018047002e008400e802d001a004c53e4017800a000401e8021001a012a009c02100160054002801d005a00349458c1d0de219e401c40058042000401e8003003a00b400685bf0026009c00280450062000c837906d019a034c835803b1d5d004e06b80208003008400e802d001a0004009801701ae24fa00bc00d0042007401680010a2600d2009c00d0016005401a801d004e23cc0fb801680030084005801500e6000c00e802d001a004c0248001004e00cc08e81f705463a4400c802b00090006010801d005a003406b80370002143405740138016005408880d10046009c009402381a2000c011802180ca002c00a8021012a11c4027403b809a1ae201bc04d14d100060008bfa806b00044a5403380022962014c001187500960008c408043000461f401980022dda008c003007e000400c8032801f00f402c8168801b01340108015001e00f4006801f0b160cb41188011043a05e482940118042003c006800101ae00f484f400f804a0036010800f0002162c00e80110baa003482c804d02764fb434340258002008401280ab003a01242c580470baa03d434340258002) (ReplayFast.packedGroup 1 0x2019c0068003000e0094002806f003600bc2898c1c800f000c6378005002a002c0ff801100be014404a86d30e0e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36051 : (runProg 6 (evenMask 217) (s36051,get4 s36051 0) p36051).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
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
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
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
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h24 h28 h30 h46 h52 h56 h63 h64 h78 h80 h84 h87 h90 h99 h107 h108 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s36051 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4294 u90 90),(R (R Z7524 u28 28) u99 99),(R u1 Z5 1)⟩,⟨Z880,(R (R Z5188 u84 84) u117 117),Z880,Z880⟩,⟨Z1871,(R (R Z5716 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u121 Z2956 121),(R Z6588 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4551 u63 63) u127 127),(R (R Z7725 u24 24) u52 52),(R Z188 u84 84)⟩,⟨Z1126,(R (R Z5312 u63 63) u127 127),Z1126,Z1126⟩,⟨Z2058,Z5964,Z2058,Z2058⟩,⟨Z3352,(R Z6760 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z418 65),(R Z4792 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1443 u90 90),Z5429,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R Z2342 u110 110),(R Z6192 u24 24),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3610,Z6976,Z3610,Z3610⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1692 65),(R Z5562 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2607,Z6404,Z2607,Z2607⟩,⟨Z3859,(R (R Z7246 u24 24) u52 52),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4343,(R (R Z7581 u24 24) u99 99),(R u65 Z26 65)⟩,⟨Z938,Z5215,Z938,Z938⟩,⟨(R Z1921 u117 117),(R (R (R Z5749 u63 63) u117 117) u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z3046 121),(R (R Z6640 u99 99) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z269 u14 14),Z4632,(R Z7758 u28 28),(R Z269 u14 14)⟩,⟨(R u57 Z1239 57),(R Z5341 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2115 121),Z6008,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3390,(R Z6814 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u78 Z484 78),Z4826,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1498,(R Z5460 u117 117),Z1498,Z1498⟩,⟨Z2431,Z6244,Z2431,Z2431⟩,⟨Z3649,Z7039,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z710 7),(R Z5094 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1736,Z5598,Z1736,Z1736⟩,⟨Z2694,(R Z6450 u24 24),Z2694,Z2694⟩,⟨Z4002,(R Z7309 u24 24),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4416,(R (R Z7614 u99 99) u108 108),(R u1 Z42 1)⟩,⟨Z1038,Z5250,Z1038,Z1038⟩,⟨Z1963,(R (R Z5782 u63 63) u127 127),Z1963,Z1963⟩,⟨(R Z3121 u108 108),(R Z6700 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4692 u63 63) u127 127),(R (R Z7821 u52 52) u99 99),(R u7 Z315 7)⟩,⟨Z1352,(R (R Z5369 u90 90) u117 117),Z1352,Z1352⟩,⟨Z2171,(R Z6060 u24 24),Z2171,Z2171⟩,⟨Z3470,(R Z6840 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z546,Z4857,Z546,Z546⟩,⟨(R Z1579 u63 63),Z5489,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2488,(R Z6300 u80 80),Z2488,Z2488⟩,⟨Z3732,(R (R Z7121 u24 24) u99 99),Z3732,Z3732⟩⟩,⟨⟨Z764,(R Z5121 u84 84),Z764,Z764⟩,⟨Z1759,Z5636,Z1759,Z1759⟩,⟨(R u126 Z2816 126),(R Z6502 u24 24),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z4128 u84 84) u90 90),(R Z7422 u80 80),(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4488,(R (R Z7692 u24 24) u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,Z5285,Z1103,Z1103⟩,⟨(R u7 Z1996 7),Z5838,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3306 126),Z6739,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4767 u63 63) u84 84) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1378,(R Z5398 u90 90),Z1378,Z1378⟩,⟨Z2258,Z6124,Z2258,Z2258⟩,⟨Z3524,(R Z6872 u52 52),Z3524,Z3524⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R Z4888 u63 63) u127 127),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1637,Z5524,Z1637,Z1637⟩,⟨Z2560,(R Z6348 u80 80),Z2560,Z2560⟩,⟨Z3789,(R (R Z7168 u52 52) u108 108),Z3789,Z3789⟩⟩,⟨⟨(R u65 Z845 65),(R Z5165 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1823,Z5687,Z1823,Z1823⟩,⟨(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R Z6538 u28 28),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64)⟩,⟨Z4231,(R (R (R Z7470 u80 80) u99 99) u108 108),Z4231,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4308 u90 90),(R Z7532 u99 99),(R u1 Z14 1)⟩,⟨Z909,(R Z5195 u90 90),Z909,Z909⟩,⟨Z1885,(R Z5728 u117 117),Z1885,Z1885⟩,⟨(R u121 Z2960 121),(R Z6602 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z192 u84 84),Z4570,(R (R Z7732 u24 24) u52 52),(R Z192 u84 84)⟩,⟨(R u7 Z1143 7),(R Z5319 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2071,Z5976,Z2071,Z2071⟩,⟨Z3359,(R (R Z6783 u28 28) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z428 65),Z4802,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,Z5436,Z1447,Z1447⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6204,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3616,(R Z6986 u24 24),Z3616,Z3616⟩⟩,⟨⟨Z651,(R (R Z5076 u84 84) u90 90),Z651,Z651⟩,⟨(R u65 Z1704 65),(R (R Z5571 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2612,(R Z6412 u28 28),Z2612,Z2612⟩,⟨Z3863,(R Z7252 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4354 u117 117),(R (R Z7586 u24 24) u52 52),(R u65 Z30 65)⟩,⟨Z958,Z5225,Z958,Z958⟩,⟨Z1925,Z5763,Z1925,Z1925⟩,⟨(R u121 Z3059 121),(R Z6652 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4646 u63 63) u127 127),(R (R Z7765 u28 28) u108 108),(R u78 Z287 78)⟩,⟨(R u121 Z1274 121),(R Z5350 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6020,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3417,Z6823,Z3417,Z3417⟩⟩,⟨⟨(R Z515 u43 43),Z4833,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u126 Z1541 126),Z5467,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2440 107),Z6260,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3665,(R (R Z7075 u80 80) u99 99),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,(R (R Z5607 u63 63) u127 127),Z1743,Z1743⟩,⟨(R Z2713 u120 120),Z6464,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z4018,(R (R Z7358 u28 28) u108 108),Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4424,(R Z7629 u108 108),(R u65 Z62 65)⟩,⟨Z1049,Z5258,Z1049,Z1049⟩,⟨(R Z1974 u110 110),Z5817,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z3195 126),Z6713,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4708 u63 63) u127 127),(R Z7835 u52 52),(R u71 Z319 71)⟩,⟨(R Z1363 u28 28),(R Z5375 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6072,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3498,(R (R Z6846 u28 28) u52 52),Z3498,Z3498⟩⟩,⟨⟨Z551,Z4862,Z551,Z551⟩,⟨Z1591,Z5494,Z1591,Z1591⟩,⟨(R (R Z2504 u80 80) u110 110),(R (R Z6310 u28 28) u80 80),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3754,(R (R Z7135 u28 28) u52 52),Z3754,Z3754⟩⟩,⟨⟨(R Z779 u14 14),(R (R (R Z5137 u63 63) u84 84) u127 127),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1763,(R (R Z5642 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u56 Z2826 56),(R Z6512 u24 24),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨(R Z4151 u84 84),(R (R (R Z7437 u24 24) u80 80) u99 99),(R Z4151 u84 84),(R Z4151 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4506,(R (R Z7696 u24 24) u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1109,Z5290,Z1109,Z1109⟩,⟨(R u71 Z2013 71),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3319,Z6743,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z361 71),Z4773,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1388,(R Z5406 u90 90),Z1388,Z1388⟩,⟨Z2262,Z6136,Z2262,Z2262⟩,⟨Z3534,(R (R Z6879 u52 52) u108 108),Z3534,Z3534⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R (R Z4900 u63 63) u117 117) u127 127),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1650,Z5532,Z1650,Z1650⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6360 u24 24),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3820,(R (R Z7192 u28 28) u80 80),Z3820,Z3820⟩⟩,⟨⟨(R u65 Z853 65),(R Z5170 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1831,Z5696,Z1831,Z1831⟩,⟨(R u57 Z2941 57),(R Z6550 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4250 u63 63) u127 127),(R Z7490 u24 24),(R (R Z4250 u63 63) u127 127),(R (R Z4250 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4312 u63 63) u90 90) u127 127),(R Z7547 u99 99),(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5201 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1897,(R Z5734 u117 117),Z1897,Z1897⟩,⟨(R u121 Z2964 121),(R Z6616 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4582,(R Z7743 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2079 u120 120),(R Z5988 u24 24),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3376,(R Z6795 u24 24),Z3376,Z3376⟩⟩,⟨⟨Z456,(R Z4809 u117 117),Z456,Z456⟩,⟨(R (R Z1472 u30 30) u61 61),Z5447,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6216,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3632,(R (R Z6999 u28 28) u52 52),Z3632,Z3632⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z5081 u84 84) u90 90),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1720,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1720,Z1720⟩,⟨Z2643,(R Z6424 u99 99),Z2643,Z2643⟩,⟨Z3875,(R Z7263 u52 52),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4367 u63 63) u127 127),(R (R Z7590 u28 28) u99 99),(R u65 Z34 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5234 u63 63) u127 127),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1937,Z5768,Z1937,Z1937⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6666 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z292,Z4666,(R (R Z7780 u52 52) u99 99),Z292⟩,⟨(R u121 Z1280 121),(R Z5355 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2136,Z6036,Z2136,Z2136⟩,⟨Z3427,(R Z6831 u24 24),Z3427,Z3427⟩⟩,⟨⟨Z522,Z4843,Z522,Z522⟩,⟨Z1554,(R (R Z5472 u63 63) u127 127),Z1554,Z1554⟩,⟨Z2459,Z6276,Z2459,Z2459⟩,⟨Z3696,Z7090,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z725 7),(R Z5109 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1750,Z5612,Z1750,Z1750⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6480 u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z4027,(R (R Z7400 u24 24) u80 80),Z4027,Z4027⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4444,(R Z7643 u28 28),(R u65 Z66 65)⟩,⟨(R Z1074 u117 117),(R (R Z5267 u63 63) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1981 7),(R Z5824 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3201 126),(R Z6727 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1369,(R Z5380 u90 90),Z1369,Z1369⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),(R Z6086 u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,⟨Z3505,Z6858,Z3505,Z3505⟩⟩,⟨⟨Z559,(R (R Z4867 u63 63) u127 127),Z559,Z559⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5502 u63 63) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u57 Z2512 57),(R (R Z6322 u80 80) u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3763,(R Z7150 u52 52),Z3763,Z3763⟩⟩,⟨⟨(R Z784 u14 14),(R Z5146 u84 84),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1788,Z5661,Z1788,Z1788⟩,⟨(R u56 Z2832 56),(R (R Z6520 u24 24) u108 108),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨(R Z4184 u84 84),(R (R (R Z7446 u28 28) u80 80) u99 99),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨Z160,Z4524,(R (R Z7705 u24 24) u99 99),Z160⟩,⟨Z1115,Z5296,Z1115,Z1115⟩,⟨Z2030,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2030,Z2030⟩,⟨Z3325,(R Z6749 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z367 71),Z4778,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1392,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1392,Z1392⟩,⟨(R u46 Z2299 46),Z6168,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3568,(R Z6938 u80 80),Z3568,Z3568⟩⟩,⟨⟨Z618,(R Z5059 u84 84),Z618,Z618⟩,⟨(R Z1656 u80 80),(R (R Z5541 u63 63) u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2589,Z6372,Z2589,Z2589⟩,⟨Z3828,(R Z7211 u108 108),Z3828,Z3828⟩⟩,⟨⟨Z864,(R Z5176 u84 84),Z864,Z864⟩,⟨Z1856,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1856,Z1856⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6560 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4268 u90 90),(R Z7513 u24 24),(R Z4268 u90 90),(R Z4268 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4332,(R Z7568 u28 28),(R u65 Z22 65)⟩,⟨Z919,(R (R (R Z5207 u63 63) u90 90) u127 127),Z919,Z919⟩,⟨Z1908,Z5741,Z1908,Z1908⟩,⟨Z3018,Z6628,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4588 u63 63) u127 127),(R (R (R Z7750 u28 28) u99 99) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5333 u90 90),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2083,Z5998,Z2083,Z2083⟩,⟨Z3384,(R Z6808 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z473 78),Z4818,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1490,Z5456,Z1490,Z1490⟩,⟨(R Z2425 u63 63),(R Z6228 u52 52),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3642,(R Z7017 u99 99),Z3642,Z3642⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1729,Z5590,Z1729,Z1729⟩,⟨(R Z2660 u99 99),(R Z6436 u108 108),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3984,(R (R Z7274 u99 99) u108 108),Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4393,(R Z7594 u28 28),(R u1 Z38 1)⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R Z5243 u117 117),(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨Z1954,(R (R Z5773 u63 63) u127 127),Z1954,Z1954⟩,⟨Z3115,(R Z6684 u52 52),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z304 7),(R Z4679 u117 117),(R (R Z7799 u99 99) u108 108),(R u7 Z304 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5365 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 Z2149 46),Z6048,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3443,(R (R Z6835 u24 24) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u107 Z529 107),Z4849,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1559,(R Z5484 u117 117),Z1559,Z1559⟩,⟨(R u46 Z2467 46),Z6292,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3715,Z7102,Z3715,Z3715⟩⟩,⟨⟨(R u71 Z748 71),(R Z5115 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1755,Z5625,Z1755,Z1755⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6494 u24 24) u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4042,(R (R Z7412 u24 24) u80 80),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4470,(R (R Z7671 u52 52) u99 99),(R u65 Z70 65)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),Z5272,(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R (R Z5831 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3208 126),Z6734,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4752 u84 84) u90 90),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1374,(R (R Z5393 u90 90) u117 117),Z1374,Z1374⟩,⟨Z2254,Z6104,Z2254,Z2254⟩,⟨Z3515,(R Z6864 u99 99),Z3515,Z3515⟩⟩,⟨⟨Z575,(R (R Z4882 u63 63) u127 127),Z575,Z575⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5517 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R (R Z6334 u80 80) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3780,(R (R Z7156 u52 52) u99 99),Z3780,Z3780⟩⟩,⟨⟨(R u1 Z823 1),(R Z5151 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,Z5670,Z1818,Z1818⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z6530 u24 24),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z4194,(R (R Z7454 u80 80) u99 99),Z4194,Z4194⟩⟩⟩,⟨⟨⟨Z164,(R Z4540 u117 117),(R (R (R Z7714 u24 24) u99 99) u108 108),Z164⟩,⟨Z1121,Z5301,Z1121,Z1121⟩,⟨(R u56 Z2047 56),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3335,(R Z6754 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z392 1),(R Z4787 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1430,Z5423,Z1430,Z1430⟩,⟨Z2310,Z6180,Z2310,Z2310⟩,⟨Z3591,(R Z6952 u99 99),Z3591,Z3591⟩⟩,⟨⟨Z625,(R Z5066 u84 84),Z625,Z625⟩,⟨(R u1 Z1663 1),(R Z5547 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2598,(R Z6386 u108 108),Z2598,Z2598⟩,⟨Z3833,(R Z7231 u99 99),Z3833,Z3833⟩⟩,⟨⟨Z876,(R Z5181 u84 84),Z876,Z876⟩,⟨(R (R Z1865 u99 99) u108 108),Z5711,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u121 Z2952 121),(R Z6576 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4288 u90 90),(R Z7517 u24 24),(R Z4288 u90 90),(R Z4288 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4298 u90 90) u117 117),(R Z7526 u28 28),(R u1 Z6 1)⟩,⟨Z881,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z881,Z881⟩,⟨Z1873,Z5725,Z1873,Z1873⟩,⟨(R u121 Z2957 121),Z6592,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z189,Z4562,(R (R Z7727 u24 24) u108 108),Z189⟩,⟨Z1127,(R Z5314 u90 90),Z1127,Z1127⟩,⟨Z2061,Z5968,Z2061,Z2061⟩,⟨Z3353,(R Z6768 u24 24),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z421 65),(R Z4793 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5430 u63 63) u127 127),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2344 u110 110),(R Z6194 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3613,(R (R Z6982 u24 24) u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z5073 u84 84) u90 90),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1694 65),(R (R Z5565 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2608,(R Z6406 u24 24),Z2608,Z2608⟩,⟨Z3860,(R Z7247 u24 24),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4344,(R Z7582 u24 24),(R u65 Z27 65)⟩,⟨Z940,Z5216,Z940,Z940⟩,⟨(R Z1922 u117 117),(R (R Z5752 u63 63) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6644 u99 99),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z270,(R Z4635 u117 117),(R (R Z7759 u28 28) u108 108),Z270⟩,⟨(R u57 Z1242 57),(R Z5342 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),Z6012,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3412,(R Z6816 u52 52),Z3412,Z3412⟩⟩,⟨⟨(R Z490 u90 90),Z4828,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u126 Z1530 126),(R (R Z5463 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 Z2432 107),Z6248,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3651,Z7040,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z713 7),(R Z5095 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1739,Z5600,Z1739,Z1739⟩,⟨Z2695,(R Z6452 u24 24),Z2695,Z2695⟩,⟨Z4004,Z7312,Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4419 u63 63) u127 127),(R Z7621 u52 52),(R u1 Z43 1)⟩,⟨Z1044,Z5251,Z1044,Z1044⟩,⟨Z1966,(R Z5784 u117 117),Z1966,Z1966⟩,⟨(R Z3123 u108 108),Z6708,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u7 Z316 7),Z4702,(R (R Z7823 u99 99) u108 108),(R u7 Z316 7)⟩,⟨Z1358,(R Z5371 u90 90),Z1358,Z1358⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6062 u28 28),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3471,(R (R Z6841 u28 28) u99 99),Z3471,Z3471⟩⟩,⟨⟨Z547,(R (R Z4858 u63 63) u127 127),Z547,Z547⟩,⟨Z1580,(R Z5490 u117 117),Z1580,Z1580⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6304 u80 80),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3750,(R Z7123 u24 24),Z3750,Z3750⟩⟩,⟨⟨Z775,(R (R Z5123 u84 84) u117 117),Z775,Z775⟩,⟨Z1760,(R (R Z5637 u63 63) u127 127),Z1760,Z1760⟩,⟨(R u126 Z2818 126),(R (R Z6506 u24 24) u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4144 u84 84),(R Z7428 u80 80),(R Z4144 u84 84),(R Z4144 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4490,(R (R (R Z7693 u24 24) u28 28) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,Z5286,Z1105,Z1105⟩,⟨(R u7 Z1997 7),Z5841,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6740,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4768 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1381,(R Z5401 u90 90),Z1381,Z1381⟩,⟨Z2259,(R Z6126 u24 24),Z2259,Z2259⟩,⟨Z3528,(R Z6874 u108 108),Z3528,Z3528⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R Z4893 u63 63) u127 127),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1639,Z5525,Z1639,Z1639⟩,⟨Z2570,Z6352,Z2570,Z2570⟩,⟨Z3801,(R Z7181 u99 99),Z3801,Z3801⟩⟩,⟨⟨(R u65 Z847 65),(R Z5166 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1825,(R Z5689 u117 117),Z1825,Z1825⟩,⟨(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R (R Z6542 u28 28) u99 99),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64)⟩,⟨(R Z4239 u117 117),(R (R (R Z7472 u52 52) u80 80) u99 99),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4309 u63 63) u90 90) u127 127),(R Z7539 u99 99),(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5196 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1888,Z5730,Z1888,Z1888⟩,⟨(R u121 Z2961 121),(R Z6604 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z194,(R Z4574 u117 117),(R (R Z7737 u28 28) u108 108),Z194⟩,⟨(R u7 Z1145 7),(R Z5320 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2074,Z5980,Z2074,Z2074⟩,⟨Z3372,(R Z6785 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z430 65),Z4803,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,Z5437,Z1461,Z1461⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6206 u99 99),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3617,(R (R Z6990 u24 24) u52 52),Z3617,Z3617⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z5077 u84 84) u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1706 u99 99),(R (R Z5576 u63 63) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2613,Z6414,Z2613,Z2613⟩,⟨Z3864,(R (R Z7253 u28 28) u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4362,(R Z7587 u24 24),(R u65 Z31 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z5228,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1928,(R Z5764 u117 117),Z1928,Z1928⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6656,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z4647 u63 63) u127 127),(R (R Z7768 u28 28) u52 52),(R u78 Z288 78)⟩,⟨(R u121 Z1276 121),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6022 u52 52),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3422,(R Z6825 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4837 u63 63) u127 127),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5468,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R Z2451 u127 127),Z6264,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3666,(R (R Z7078 u80 80) u108 108),Z3666,Z3666⟩⟩,⟨⟨(R u7 Z720 7),(R Z5104 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,Z5609,Z1744,Z1744⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6468 u99 99),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z4022,(R Z7378 u99 99),Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4428,(R Z7632 u52 52),(R u65 Z63 65)⟩,⟨Z1054,Z5261,Z1054,Z1054⟩,⟨(R Z1975 u110 110),(R Z5819 u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3197 126),(R Z6720 u24 24),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4714 u117 117),(R Z7842 u52 52),(R u71 Z320 71)⟩,⟨(R Z1364 u28 28),(R Z5376 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),(R Z6076 u99 99),(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,⟨Z3500,(R Z6852 u108 108),Z3500,Z3500⟩⟩,⟨⟨Z553,Z4863,Z553,Z553⟩,⟨(R Z1600 u87 87),(R Z5495 u117 117),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R Z6312 u28 28) u80 80),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3756,(R Z7145 u99 99),Z3756,Z3756⟩⟩,⟨⟨(R Z780 u14 14),(R Z5138 u84 84),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1764,(R (R Z5646 u63 63) u127 127),Z1764,Z1764⟩,⟨(R u56 Z2828 56),(R Z6514 u24 24),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨(R Z4162 u84 84),(R (R (R Z7440 u24 24) u80 80) u108 108),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4509 u63 63) u127 127),(R Z7697 u24 24),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1112,(R (R Z5291 u63 63) u127 127),Z1112,Z1112⟩,⟨(R u71 Z2018 71),(R (R Z5852 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3321,(R Z6744 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z363 71),Z4774,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1389,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1389,Z1389⟩,⟨(R Z2263 u43 43),Z6138,(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3563,(R Z6883 u52 52),Z3563,Z3563⟩⟩,⟨⟨Z599,(R (R Z4903 u63 63) u127 127),Z599,Z599⟩,⟨(R Z1653 u80 80),Z5536,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6362 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3823,(R (R Z7195 u80 80) u99 99),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1833,(R (R Z5697 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u57 Z2945 57),(R Z6552 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4251 u63 63) u127 127),(R Z7491 u28 28),(R (R Z4251 u63 63) u127 127),(R (R Z4251 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4324,(R (R Z7548 u99 99) u108 108),(R u65 Z19 65)⟩,⟨(R Z915 u90 90),(R Z5202 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1898,Z5736,Z1898,Z1898⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6620,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4584,(R (R Z7744 u28 28) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1222,(R Z5327 u90 90),Z1222,Z1222⟩,⟨(R Z2080 u120 120),(R Z5990 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3378,(R Z6802 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4812 u63 63) u127 127),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1476,(R Z5450 u117 117),Z1476,Z1476⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6220 u108 108),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3633,(R Z7009 u99 99),Z3633,Z3633⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R (R Z5082 u84 84) u90 90),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1723,(R (R Z5586 u63 63) u127 127),Z1723,Z1723⟩,⟨Z2646,Z6428,Z2646,Z2646⟩,⟨Z3881,(R Z7268 u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z35,Z4380,(R Z7591 u28 28),Z35⟩,⟨Z973,Z5235,Z973,Z973⟩,⟨(R u46 Z1939 46),Z5769,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6672,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4670 u63 63) u127 127),(R Z7789 u52 52),(R u78 Z293 78)⟩,⟨(R Z1282 u90 90),(R Z5356 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u46 Z2141 46),Z6040,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3428,(R (R Z6832 u24 24) u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u107 Z523 107),(R Z4845 u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1555,Z5481,Z1555,Z1555⟩,⟨Z2461,(R Z6280 u108 108),Z2461,Z2461⟩,⟨Z3703,(R Z7091 u108 108),Z3703,Z3703⟩⟩,⟨⟨(R u71 Z742 71),(R Z5110 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1752,(R Z5613 u117 117),Z1752,Z1752⟩,⟨(R (R Z2718 u84 84) u120 120),Z6484,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z4030,(R (R Z7401 u28 28) u80 80),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4464,(R (R Z7648 u28 28) u108 108),(R u65 Z67 65)⟩,⟨(R (R Z1075 u87 87) u117 117),Z5269,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u7 Z1984 7),Z5826,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3203 126),Z6731,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4730 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1370,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1370,Z1370⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),Z6092,(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,⟨Z3509,(R Z6859 u108 108),Z3509,Z3509⟩⟩,⟨⟨Z561,Z4877,Z561,Z561⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R (R Z5505 u63 63) u117 117) u127 127),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u57 Z2518 57),(R (R Z6324 u80 80) u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3775,(R Z7153 u99 99),Z3775,Z3775⟩⟩,⟨⟨Z811,(R (R (R Z5147 u63 63) u84 84) u127 127),Z811,Z811⟩,⟨(R Z1789 u43 43),(R (R Z5662 u63 63) u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2851 u63 63),(R Z6524 u24 24),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨(R (R (R Z4185 u63 63) u84 84) u127 127),(R (R Z7448 u28 28) u80 80),(R (R (R Z4185 u63 63) u84 84) u127 127),(R (R (R Z4185 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨Z161,Z4528,(R (R Z7708 u24 24) u108 108),Z161⟩,⟨Z1116,(R (R Z5297 u63 63) u127 127),Z1116,Z1116⟩,⟨(R u56 Z2036 56),(R (R Z5862 u63 63) u127 127),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3326,Z6750,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z370 71),Z4779,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1393,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1393,Z1393⟩,⟨(R u46 Z2300 46),Z6172,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3570,(R (R Z6939 u80 80) u99 99),Z3570,Z3570⟩⟩,⟨⟨(R Z620 u14 14),(R Z5060 u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1657 u80 80),Z5544,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2590,(R Z6376 u99 99),Z2590,Z2590⟩,⟨Z3829,(R Z7216 u24 24),Z3829,Z3829⟩⟩,⟨⟨Z869,(R (R (R Z5177 u63 63) u84 84) u127 127),Z869,Z869⟩,⟨Z1857,(R (R Z5707 u63 63) u127 127),Z1857,Z1857⟩,⟨(R u121 Z2949 121),(R (R Z6562 u28 28) u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4274 u90 90),(R Z7514 u24 24),(R Z4274 u90 90),(R Z4274 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4338,(R (R Z7578 u24 24) u28 28),(R u65 Z23 65)⟩,⟨Z922,Z5209,Z922,Z922⟩,⟨(R Z1918 u117 117),(R (R Z5742 u63 63) u127 127),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u57 Z3020 57),(R Z6632 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4624,(R (R (R Z7752 u28 28) u52 52) u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5334 u90 90),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u57 Z2093 57),Z6000,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3385,Z6810,Z3385,Z3385⟩⟩,⟨⟨(R u78 Z477 78),Z4819,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1495,Z5457,Z1495,Z1495⟩,⟨(R (R Z2427 u43 43) u63 63),Z6232,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3644,(R (R Z7020 u52 52) u99 99),Z3644,Z3644⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R Z5089 u84 84),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1732,Z5593,Z1732,Z1732⟩,⟨Z2661,Z6440,Z2661,Z2661⟩,⟨(R Z3986 u90 90),(R Z7275 u99 99),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4406 u117 117),(R (R Z7595 u28 28) u52 52),(R u1 Z39 1)⟩,⟨Z1023,(R (R Z5246 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1956,Z5774,Z1956,Z1956⟩,⟨(R Z3118 u108 108),Z6688,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u7 Z305 7),Z4686,(R (R Z7801 u52 52) u99 99),(R u7 Z305 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5366 u90 90),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2151,Z6052,Z2151,Z2151⟩,⟨Z3445,(R (R Z6837 u24 24) u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u107 Z535 107),Z4852,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1564,Z5486,Z1564,Z1564⟩,⟨(R u46 Z2469 46),(R Z6294 u80 80),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3725,(R Z7103 u108 108),Z3725,Z3725⟩⟩,⟨⟨(R u71 Z749 71),(R Z5116 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1756,Z5630,Z1756,Z1756⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6496 u24 24) u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R (R Z4046 u63 63) u127 127),(R (R Z7413 u28 28) u80 80),(R (R Z4046 u63 63) u127 127),(R (R Z4046 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4474,(R Z7674 u108 108),(R u65 Z71 65)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5273 u117 117),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z5833 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6735,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z334,(R Z4754 u84 84),Z334,Z334⟩,⟨Z1375,(R Z5395 u90 90),Z1375,Z1375⟩,⟨Z2255,Z6108,Z2255,Z2255⟩,⟨Z3517,(R (R Z6865 u99 99) u108 108),Z3517,Z3517⟩⟩,⟨⟨Z580,Z4883,Z580,Z580⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z5520 u63 63) u127 127),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R (R Z6336 u80 80) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3783,(R Z7163 u108 108),Z3783,Z3783⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5153 u84 84) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1819,(R (R Z5671 u63 63) u127 127),Z1819,Z1819⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6532 u24 24),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨Z4226,(R (R Z7461 u80 80) u99 99),Z4226,Z4226⟩⟩⟩,⟨⟨⟨Z166,Z4546,(R (R Z7715 u24 24) u99 99),Z166⟩,⟨Z1123,(R (R Z5302 u63 63) u127 127),Z1123,Z1123⟩,⟨(R u56 Z2049 56),Z5956,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3337,Z6756,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z396 1),(R Z4788 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1439,Z5424,Z1439,Z1439⟩,⟨Z2334,Z6184,Z2334,Z2334⟩,⟨Z3593,(R Z6957 u52 52),Z3593,Z3593⟩⟩,⟨⟨(R u78 Z628 78),(R Z5067 u84 84),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u1 Z1666 1),Z5549,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2599,Z6392,Z2599,Z2599⟩,⟨Z3835,(R Z7240 u24 24),Z3835,Z3835⟩⟩,⟨⟨Z877,(R (R (R Z5182 u63 63) u84 84) u127 127),Z877,Z877⟩,⟨(R (R Z1866 u99 99) u108 108),Z5712,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u121 Z2953 121),Z6580,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4289 u90 90),(R (R Z7518 u24 24) u108 108),(R Z4289 u90 90),(R Z4289 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4300 u90 90) u117 117),(R (R Z7527 u28 28) u108 108),(R u1 Z7 1)⟩,⟨Z882,(R (R (R Z5192 u63 63) u84 84) u127 127),Z882,Z882⟩,⟨Z1876,Z5726,Z1876,Z1876⟩,⟨(R u121 Z2958 121),(R Z6596 u52 52),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z190 u84 84),Z4566,(R (R (R Z7728 u24 24) u52 52) u108 108),(R Z190 u84 84)⟩,⟨Z1128,(R Z5316 u90 90),Z1128,Z1128⟩,⟨Z2067,(R Z5970 u80 80),Z2067,Z2067⟩,⟨Z3355,(R Z6779 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4798 u63 63) u90 90) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1445 u84 84),Z5431,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2345 u110 110),(R Z6196 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3614,(R Z6983 u24 24),Z3614,Z3614⟩⟩,⟨⟨Z641,(R (R Z5074 u84 84) u90 90),Z641,Z641⟩,⟨(R u65 Z1695 65),Z5566,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2610,(R Z6408 u24 24),Z2610,Z2610⟩,⟨Z3861,(R Z7248 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4346,(R Z7583 u24 24),(R u65 Z28 65)⟩,⟨Z941,(R Z5218 u117 117),Z941,Z941⟩,⟨(R Z1923 u117 117),Z5761,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z3048 121),(R (R Z6646 u52 52) u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4636 u117 117),(R (R Z7761 u28 28) u52 52),(R Z271 u14 14)⟩,⟨(R u57 Z1245 57),(R Z5345 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2119 121),(R Z6014 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3413,Z6817,Z3413,Z3413⟩⟩,⟨⟨Z493,Z4831,Z493,Z493⟩,⟨(R u126 Z1535 126),Z5465,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2434 107),(R Z6252 u24 24),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3654,(R Z7042 u24 24),Z3654,Z3654⟩⟩,⟨⟨(R u7 Z714 7),(R Z5096 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1740,(R Z5604 u117 117),Z1740,Z1740⟩,⟨Z2700,(R Z6456 u28 28),Z2700,Z2700⟩,⟨Z4006,(R Z7322 u28 28),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4420 u63 63) u127 127),(R Z7623 u108 108),(R u1 Z44 1)⟩,⟨Z1046,Z5256,Z1046,Z1046⟩,⟨Z1969,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1969,Z1969⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6710 u52 52),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4706 u63 63) u127 127),(R (R Z7825 u52 52) u99 99),(R u7 Z317 7)⟩,⟨Z1359,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1359,Z1359⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z6064 u28 28),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3472,(R Z6843 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z548,Z4860,Z548,Z548⟩,⟨Z1582,Z5492,Z1582,Z1582⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R Z6306 u24 24) u80 80),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3752,(R (R Z7124 u24 24) u108 108),Z3752,Z3752⟩⟩,⟨⟨Z777,(R Z5125 u84 84),Z777,Z777⟩,⟨Z1761,Z5638,Z1761,Z1761⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6508 u24 24) u99 99),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨(R Z4146 u84 84),(R (R (R Z7434 u24 24) u28 28) u80 80),(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4494,(R (R Z7694 u24 24) u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1106,Z5287,Z1106,Z1106⟩,⟨(R u71 Z2007 71),(R (R Z5842 u63 63) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3317,(R Z6741 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z341 7),Z4770,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1384,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1384,Z1384⟩,⟨Z2260,(R Z6130 u28 28),Z2260,Z2260⟩,⟨Z3530,(R Z6876 u52 52),Z3530,Z3530⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4897 u63 63) u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1641,Z5527,Z1641,Z1641⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6356,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3803,(R Z7188 u80 80),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z849 65),(R Z5167 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1827,Z5691,Z1827,Z1827⟩,⟨(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R Z6544 u28 28) u99 99),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64)⟩,⟨Z4246,(R (R Z7481 u52 52) u80 80),Z4246,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4310 u63 63) u90 90) u127 127),Z7540,(R u1 Z16 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5198 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1893,(R (R Z5731 u63 63) u127 127),Z1893,Z1893⟩,⟨(R u121 Z2962 121),Z6612,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4575 u117 117),(R (R Z7739 u28 28) u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5321 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2077 u120 120),Z5984,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3373,(R (R Z6789 u80 80) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z431 65),Z4805,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5442 u63 63) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6208 u99 99),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3619,(R (R Z6994 u28 28) u99 99),Z3619,Z3619⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z5078 u84 84) u90 90),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1712,(R Z5577 u117 117),Z1712,Z1712⟩,⟨Z2632,Z6416,Z2632,Z2632⟩,⟨Z3866,(R (R Z7255 u28 28) u52 52),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4364,(R Z7588 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z5229,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1931,Z5766,Z1931,Z1931⟩,⟨Z3071,(R Z6660 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4648 u63 63) u127 127),(R Z7769 u99 99),(R u78 Z290 78)⟩,⟨(R u121 Z1277 121),(R Z5352 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),(R Z6024 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3424,(R (R Z6829 u24 24) u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z518 u43 43),Z4839,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5469 u117 117),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2454,(R Z6268 u99 99),Z2454,Z2454⟩,⟨Z3689,(R (R Z7080 u52 52) u80 80),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z722 7),(R Z5105 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,Z5610,Z1746,Z1746⟩,⟨(R (R Z2715 u84 84) u120 120),Z6472,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z4024,(R (R Z7381 u52 52) u99 99),Z4024,Z4024⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4432,(R (R Z7633 u24 24) u28 28),(R u65 Z64 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5264 u117 117),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z1976 u110 110),Z5821,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 Z3199 126),(R Z6721 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4716 u117 117),(R Z7843 u108 108),(R u71 Z322 71)⟩,⟨(R Z1365 u28 28),(R Z5377 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),Z6080,(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,⟨Z3501,(R Z6856 u99 99),Z3501,Z3501⟩⟩,⟨⟨Z555,(R Z4864 u117 117),Z555,Z555⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R Z5498 u63 63) u127 127),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2507,(R Z6316 u80 80),Z2507,Z2507⟩,⟨Z3757,Z7147,Z3757,Z3757⟩⟩,⟨⟨(R Z781 u14 14),(R Z5140 u84 84),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨Z1771,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1771,Z1771⟩,⟨(R u56 Z2829 56),(R Z6516 u24 24),(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨(R Z4165 u84 84),(R (R (R Z7442 u24 24) u52 52) u80 80),(R Z4165 u84 84),(R Z4165 u84 84)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4510 u63 63) u127 127),(R (R Z7698 u24 24) u99 99),Z141⟩,⟨Z1113,Z5292,Z1113,Z1113⟩,⟨(R u71 Z2019 71),(R Z5853 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3322,Z6745,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z364 71),Z4776,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1390,(R (R Z5408 u90 90) u117 117),Z1390,Z1390⟩,⟨(R Z2264 u43 43),(R Z6144 u99 99),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3564,(R Z6910 u99 99),Z3564,Z3564⟩⟩,⟨⟨Z612,(R (R Z5057 u84 84) u90 90),Z612,Z612⟩,⟨Z1654,(R Z5538 u117 117),Z1654,Z1654⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6364 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3826,(R (R Z7198 u80 80) u108 108),Z3826,Z3826⟩⟩,⟨⟨(R u65 Z856 65),(R Z5172 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1836,(R (R Z5701 u63 63) u127 127),Z1836,Z1836⟩,⟨(R u57 Z2946 57),(R (R Z6554 u28 28) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4254 u90 90),Z7507,(R Z4254 u90 90),(R Z4254 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4328,(R Z7557 u108 108),(R u65 Z20 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5203 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1899,(R (R Z5737 u63 63) u127 127),Z1899,Z1899⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6622 u52 52),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4586 u63 63) u127 127),(R (R Z7746 u28 28) u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5328 u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2081 u120 120),(R Z5992 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3380,(R Z6804 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z467 78),Z4815,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1485,Z5452,Z1485,Z1485⟩,⟨Z2401,Z6224,Z2401,Z2401⟩,⟨Z3635,Z7010,Z3635,Z3635⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R (R Z5083 u84 84) u90 90),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1724,Z5587,Z1724,Z1724⟩,⟨Z2652,Z6432,Z2652,Z2652⟩,⟨Z3895,(R Z7270 u52 52),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4390,(R Z7592 u28 28),(R u1 Z36 1)⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),Z5237,(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨(R u46 Z1942 46),(R Z5770 u117 117),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6680,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z296,(R (R Z4671 u63 63) u127 127),(R (R Z7792 u52 52) u108 108),Z296⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5362 u63 63) u90 90) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2145,(R Z6044 u80 80),Z2145,Z2145⟩,⟨Z3430,(R Z6833 u24 24),Z3430,Z3430⟩⟩,⟨⟨Z525,Z4847,Z525,Z525⟩,⟨Z1556,Z5482,Z1556,Z1556⟩,⟨Z2463,Z6284,Z2463,Z2463⟩,⟨Z3712,(R Z7096 u24 24),Z3712,Z3712⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5111 u84 84) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1753,Z5615,Z1753,Z1753⟩,⟨Z2732,(R Z6486 u52 52),Z2732,Z2732⟩,⟨(R Z4034 u117 117),(R (R Z7404 u80 80) u99 99),(R Z4034 u117 117),(R Z4034 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4466 u63 63) u127 127),Z7661,(R u65 Z68 65)⟩,⟨Z1076,Z5270,Z1076,Z1076⟩,⟨(R u7 Z1986 7),(R (R Z5827 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3204 126),Z6732,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4731 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1372,(R Z5390 u90 90),Z1372,Z1372⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z6094 u52 52),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3510,(R Z6861 u52 52),Z3510,Z3510⟩⟩,⟨⟨Z564,(R Z4879 u117 117),Z564,Z564⟩,⟨Z1606,(R (R Z5508 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u121 Z2535 121),(R Z6328 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3776,(R (R Z7154 u99 99) u108 108),Z3776,Z3776⟩⟩,⟨⟨(R u1 Z814 1),(R Z5149 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1790 u43 43),Z5665,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R Z6526 u24 24) u52 52),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R (R Z7449 u28 28) u80 80) u108 108),(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R (R Z4186 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨Z162,Z4534,(R (R Z7710 u24 24) u52 52),Z162⟩,⟨Z1118,Z5298,Z1118,Z1118⟩,⟨(R u56 Z2042 56),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3328,Z6751,Z3328,Z3328⟩⟩,⟨⟨Z387,Z4782,Z387,Z387⟩,⟨Z1426,Z5420,Z1426,Z1426⟩,⟨(R u46 Z2302 46),(R Z6176 u80 80),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3572,(R (R Z6944 u52 52) u80 80),Z3572,Z3572⟩⟩,⟨⟨(R Z621 u14 14),(R Z5063 u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1658 u80 80),Z5545,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2592,Z6380,Z2592,Z2592⟩,⟨Z3830,(R Z7217 u28 28),Z3830,Z3830⟩⟩,⟨⟨Z873,(R Z5178 u84 84),Z873,Z873⟩,⟨Z1860,Z5709,Z1860,Z1860⟩,⟨(R u121 Z2950 121),(R Z6568 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4282 u90 90),(R (R Z7515 u24 24) u99 99),(R Z4282 u90 90),(R Z4282 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4340,(R Z7579 u24 24),(R u65 Z24 65)⟩,⟨Z926,Z5211,Z926,Z926⟩,⟨Z1919,(R (R Z5746 u63 63) u127 127),Z1919,Z1919⟩,⟨(R u57 Z3022 57),(R Z6636 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z247,Z4626,(R (R Z7753 u28 28) u99 99),Z247⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5335 u90 90),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R Z2105 u43 43),(R Z6002 u99 99),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3386,(R Z6811 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z479 78),Z4820,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1496,Z5458,Z1496,Z1496⟩,⟨(R u107 Z2428 107),(R Z6236 u80 80),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3645,(R (R Z7032 u52 52) u108 108),Z3645,Z3645⟩⟩,⟨⟨Z705,(R Z5091 u84 84),Z705,Z705⟩,⟨Z1734,(R Z5594 u117 117),Z1734,Z1734⟩,⟨(R Z2663 u99 99),(R Z6444 u52 52),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3990,(R Z7283 u108 108),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4407 u117 117),(R Z7596 u28 28),(R u1 Z40 1)⟩,⟨Z1027,Z5247,Z1027,Z1027⟩,⟨Z1957,Z5777,Z1957,Z1957⟩,⟨Z3119,(R (R Z6694 u52 52) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4690 u63 63) u127 127),(R Z7808 u108 108),(R u7 Z306 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5367 u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2154 46),Z6056,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3446,(R Z6838 u24 24),Z3446,Z3446⟩⟩,⟨⟨(R u107 Z538 107),Z4853,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1574,(R (R Z5487 u63 63) u127 127),Z1574,Z1574⟩,⟨Z2472,(R Z6296 u80 80),Z2472,Z2472⟩,⟨Z3727,Z7112,Z3727,Z3727⟩⟩,⟨⟨(R u71 Z751 71),(R Z5117 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1757,(R (R Z5631 u63 63) u127 127),Z1757,Z1757⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6498 u24 24),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R (R Z4047 u63 63) u127 127),(R (R Z7416 u80 80) u99 99),(R (R Z4047 u63 63) u127 127),(R (R Z4047 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z88,Z4482,(R (R Z7689 u24 24) u28 28),Z88⟩,⟨(R (R Z1101 u30 30) u54 54),Z5275,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3302 126),(R Z6737 u24 24),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4758 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1376,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1376,Z1376⟩,⟨Z2256,(R Z6112 u80 80),Z2256,Z2256⟩,⟨Z3519,(R (R Z6867 u52 52) u99 99),Z3519,Z3519⟩⟩,⟨⟨Z586,Z4884,Z586,Z586⟩,⟨Z1633,Z5521,Z1633,Z1633⟩,⟨(R u121 Z2548 121),(R Z6340 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3784,(R Z7165 u52 52),Z3784,Z3784⟩⟩,⟨⟨(R u65 Z840 65),(R Z5155 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,Z5681,Z1820,Z1820⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6534 u28 28),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z4228,(R (R Z7466 u52 52) u80 80),Z4228,Z4228⟩⟩⟩,⟨⟨⟨Z182,Z4548,(R (R (R Z7716 u24 24) u52 52) u99 99),Z182⟩,⟨Z1124,(R (R Z5306 u63 63) u127 127),Z1124,Z1124⟩,⟨Z2052,Z5958,Z2052,Z2052⟩,⟨Z3341,(R Z6757 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z398 1),(R Z4789 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5425,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2336,Z6188,Z2336,Z2336⟩,⟨Z3594,(R Z6961 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z5069 u84 84) u117 117),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u1 Z1668 1),(R (R Z5550 u63 63) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2602,(R Z6394 u52 52),Z2602,Z2602⟩,⟨Z3854,(R (R Z7241 u24 24) u99 99),Z3854,Z3854⟩⟩,⟨⟨Z878,(R (R Z5183 u84 84) u117 117),Z878,Z878⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5713 u117 117),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u121 Z2954 121),Z6584,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4290 u90 90),(R (R Z7520 u24 24) u52 52),(R Z4290 u90 90),(R Z4290 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4306 u90 90),(R (R Z7529 u28 28) u52 52),(R u1 Z12 1)⟩,⟨Z897,(R Z5193 u90 90),Z897,Z897⟩,⟨Z1879,Z5727,Z1879,Z1879⟩,⟨(R u121 Z2959 121),Z6600,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z191 u84 84),Z4568,(R (R Z7729 u24 24) u108 108),(R Z191 u84 84)⟩,⟨(R u7 Z1141 7),(R Z5317 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2069,(R Z5972 u80 80),Z2069,Z2069⟩,⟨Z3357,(R (R Z6782 u24 24) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z424 65),Z4801,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5433,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2346 u110 110),Z6200,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3615,(R (R Z6985 u24 24) u99 99),Z3615,Z3615⟩⟩,⟨⟨Z644,(R (R Z5075 u84 84) u90 90),Z644,Z644⟩,⟨(R u65 Z1703 65),Z5570,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,(R Z6410 u28 28),Z2611,Z2611⟩,⟨Z3862,(R (R Z7250 u28 28) u99 99),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4350,(R (R Z7584 u24 24) u108 108),(R u65 Z29 65)⟩,⟨Z943,(R (R Z5221 u63 63) u127 127),Z943,Z943⟩,⟨Z1924,Z5762,Z1924,Z1924⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z6648 u52 52) u99 99),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u78 Z284 78),Z4644,(R (R (R Z7764 u28 28) u52 52) u108 108),(R u78 Z284 78)⟩,⟨(R u57 Z1248 57),(R Z5346 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6016 u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3415,(R Z6818 u24 24),Z3415,Z3415⟩⟩,⟨⟨Z514,Z4832,Z514,Z514⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5466,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u107 Z2438 107),(R Z6256 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3663,(R Z7049 u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z716 7),(R Z5100 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,Z5606,Z1741,Z1741⟩,⟨Z2706,Z6460,Z2706,Z2706⟩,⟨Z4010,Z7337,Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4422,(R Z7625 u52 52),(R u1 Z45 1)⟩,⟨Z1047,(R (R Z5257 u63 63) u127 127),Z1047,Z1047⟩,⟨(R Z1971 u110 110),(R (R Z5788 u63 63) u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6712 u52 52),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4707 u63 63) u127 127),(R (R (R Z7828 u52 52) u99 99) u108 108),(R u71 Z318 71)⟩,⟨Z1360,(R Z5374 u90 90),Z1360,Z1360⟩,⟨(R Z2187 u110 110),Z6068,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3475,(R (R Z6844 u28 28) u108 108),Z3475,Z3475⟩⟩,⟨⟨Z550,Z4861,Z550,Z550⟩,⟨Z1585,(R (R Z5493 u63 63) u127 127),Z1585,Z1585⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R Z6308 u24 24) u80 80),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3753,(R (R Z7126 u24 24) u52 52),Z3753,Z3753⟩⟩,⟨⟨Z778,(R (R (R Z5126 u63 63) u84 84) u127 127),Z778,Z778⟩,⟨Z1762,(R Z5639 u117 117),Z1762,Z1762⟩,⟨Z2825,(R Z6510 u24 24),Z2825,Z2825⟩,⟨(R Z4150 u84 84),(R (R Z7436 u24 24) u80 80),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4498 u117 117),(R (R (R Z7695 u24 24) u28 28) u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,(R Z5288 u117 117),Z1108,Z1108⟩,⟨(R u71 Z2012 71),(R (R Z5846 u63 63) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3318,Z6742,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z343 7),Z4772,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1387,(R Z5403 u90 90),Z1387,Z1387⟩,⟨Z2261,(R Z6132 u28 28),Z2261,Z2261⟩,⟨Z3531,Z6877,Z3531,Z3531⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4899 u117 117),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1643,(R (R Z5531 u63 63) u127 127),Z1643,Z1643⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6358 u24 24),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3805,(R (R Z7191 u24 24) u80 80),Z3805,Z3805⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5168 u84 84) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1829,(R (R Z5692 u63 63) u127 127),Z1829,Z1829⟩,⟨(R u57 Z2939 57),(R Z6548 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4248,(R (R (R Z7484 u52 52) u80 80) u108 108),Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7544 u52 52),(R u1 Z17 1)⟩,⟨(R Z913 u84 84),(R Z5200 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1895,Z5732,Z1895,Z1895⟩,⟨(R u121 Z2963 121),(R Z6614 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4576 u117 117),(R (R Z7741 u28 28) u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5323 u90 90) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2078,(R Z5986 u24 24),Z2078,Z2078⟩,⟨Z3375,(R (R Z6791 u52 52) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z440,Z4806,Z440,Z440⟩,⟨(R (R Z1470 u30 30) u61 61),Z5444,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6212,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3620,(R (R Z6997 u28 28) u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z5080 u84 84) u90 90),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1713,(R (R Z5580 u63 63) u127 127),Z1713,Z1713⟩,⟨(R Z2635 u52 52),Z6420,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3868,(R Z7258 u99 99),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4366 u63 63) u127 127),(R Z7589 u28 28),(R u65 Z33 65)⟩,⟨(R Z967 u84 84),(R Z5231 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u46 Z1933 46),(R (R Z5767 u63 63) u127 127),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6664,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4659 u117 117),(R Z7777 u99 99),(R u78 Z291 78)⟩,⟨(R u121 Z1279 121),(R Z5353 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),Z6028,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3425,(R Z6830 u24 24),Z3425,Z3425⟩⟩,⟨⟨(R Z519 u43 43),Z4842,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1553,Z5471,Z1553,Z1553⟩,⟨(R u46 Z2458 46),Z6272,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3691,(R Z7084 u24 24),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z723 7),(R Z5108 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1749,Z5611,Z1749,Z1749⟩,⟨(R Z2716 u84 84),Z6476,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z4025,(R (R Z7393 u52 52) u108 108),Z4025,Z4025⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4440,(R (R Z7641 u24 24) u52 52),(R u65 Z65 65)⟩,⟨(R (R Z1073 u87 87) u117 117),Z5266,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z1977,(R (R Z5822 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u126 Z3200 126),Z6723,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4718 u63 63) u117 117) u127 127),(R (R Z7844 u52 52) u108 108),(R u71 Z324 71)⟩,⟨Z1368,(R (R Z5378 u90 90) u117 117),Z1368,Z1368⟩,⟨(R (R u107 Z2238 107) u108 108),Z6084,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3503,Z6857,Z3503,Z3503⟩⟩,⟨⟨Z557,Z4866,Z557,Z557⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5499 u117 117),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u57 Z2509 57),(R Z6320 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3762,(R Z7148 u108 108),Z3762,Z3762⟩⟩,⟨⟨Z783,(R Z5141 u84 84),Z783,Z783⟩,⟨(R Z1787 u43 43),(R (R Z5652 u63 63) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u56 Z2831 56),(R (R Z6518 u24 24) u108 108),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨(R Z4182 u84 84),(R (R Z7444 u28 28) u80 80),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4511 u63 63) u127 127),(R (R Z7701 u24 24) u108 108),Z157⟩,⟨Z1114,(R Z5294 u117 117),Z1114,Z1114⟩,⟨(R u71 Z2023 71),(R (R Z5856 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3323,(R Z6746 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z366 71),Z4777,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1391,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1391,Z1391⟩,⟨Z2295,Z6148,Z2295,Z2295⟩,⟨Z3566,Z6920,Z3566,Z3566⟩⟩,⟨⟨Z615,(R Z5058 u84 84),Z615,Z615⟩,⟨(R Z1655 u80 80),Z5540,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2587,Z6368,Z2587,Z2587⟩,⟨Z3827,(R Z7204 u24 24),Z3827,Z3827⟩⟩,⟨⟨Z859,(R (R Z5174 u84 84) u117 117),Z859,Z859⟩,⟨(R Z1844 u52 52),(R Z5703 u117 117),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u57 Z2947 57),(R (R Z6556 u28 28) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4266 u90 90),(R (R Z7512 u24 24) u28 28),(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4330,(R Z7566 u52 52),(R u65 Z21 65)⟩,⟨Z917,(R Z5206 u90 90),Z917,Z917⟩,⟨Z1902,Z5738,Z1902,Z1902⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6624 u52 52),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4587 u63 63) u127 127),(R (R Z7749 u28 28) u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5330 u90 90),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R Z2082 u120 120),Z5996,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3382,(R Z6807 u24 24),Z3382,Z3382⟩⟩,⟨⟨Z470,Z4816,Z470,Z470⟩,⟨Z1487,(R (R Z5453 u63 63) u127 127),Z1487,Z1487⟩,⟨(R Z2423 u43 43),(R Z6226 u52 52),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3641,(R Z7014 u52 52),Z3641,Z3641⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R (R Z5086 u84 84) u90 90),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1726,Z5588,Z1726,Z1726⟩,⟨Z2657,(R Z6434 u108 108),Z2657,Z2657⟩,⟨Z3982,(R Z7273 u99 99),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4392,(R (R Z7593 u28 28) u108 108),(R u1 Z37 1)⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),Z5241,(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨Z1951,Z5772,Z1951,Z1951⟩,⟨Z3102,(R Z6682 u52 52),Z3102,Z3102⟩⟩,⟨⟨(R u7 Z302 7),Z4674,(R Z7798 u99 99),(R u7 Z302 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5363 u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2147 46),Z6046,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3441,(R Z6834 u24 24),Z3441,Z3441⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4848 u63 63) u127 127),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1558,Z5483,Z1558,Z1558⟩,⟨(R u46 Z2465 46),(R Z6288 u52 52),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3713,(R Z7097 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1754,(R (R Z5616 u63 63) u127 127),Z1754,Z1754⟩,⟨Z2735,Z6492,Z2735,Z2735⟩,⟨(R Z4036 u117 117),(R (R Z7407 u80 80) u108 108),(R Z4036 u117 117),(R Z4036 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4467 u63 63) u127 127),Z7662,(R u65 Z69 65)⟩,⟨Z1082,Z5271,Z1082,Z1082⟩,⟨(R u7 Z1987 7),(R Z5828 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3206 126),(R Z6733 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4751 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1373,(R Z5391 u90 90),Z1373,Z1373⟩,⟨Z2253,Z6100,Z2253,Z2253⟩,⟨Z3512,Z6862,Z3512,Z3512⟩⟩,⟨⟨Z574,Z4881,Z574,Z574⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5509,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R Z6332 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3778,(R Z7155 u99 99),Z3778,Z3778⟩⟩,⟨⟨(R u1 Z817 1),(R Z5150 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1791 u43 43),(R Z5668 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R Z6528 u24 24) u52 52),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R (R Z7451 u28 28) u52 52) u80 80),(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨Z163,(R Z4539 u117 117),(R (R Z7713 u24 24) u99 99),Z163⟩,⟨Z1119,(R Z5299 u117 117),Z1119,Z1119⟩,⟨(R u56 Z2044 56),(R (R Z5868 u63 63) u127 127),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3333,(R Z6753 u24 24),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4783 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1427,Z5421,Z1427,Z1427⟩,⟨(R u46 Z2304 46),Z6178,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3589,(R Z6948 u24 24),Z3589,Z3589⟩⟩,⟨⟨(R Z623 u14 14),(R Z5065 u84 84),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1659,Z5546,Z1659,Z1659⟩,⟨Z2596,Z6382,Z2596,Z2596⟩,⟨Z3832,(R Z7223 u108 108),Z3832,Z3832⟩⟩,⟨⟨Z875,(R (R Z5179 u84 84) u117 117),Z875,Z875⟩,⟨Z1863,Z5710,Z1863,Z1863⟩,⟨(R u121 Z2951 121),Z6572,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4286 u90 90),(R Z7516 u24 24),(R Z4286 u90 90),(R Z4286 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4341,(R Z7580 u24 24),(R u65 Z25 65)⟩,⟨Z928,Z5212,Z928,Z928⟩,⟨(R Z1920 u117 117),(R Z5748 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3033 57),(R (R Z6638 u99 99) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z268 u14 14),Z4628,(R (R Z7755 u28 28) u108 108),(R Z268 u14 14)⟩,⟨Z1235,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1235,Z1235⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6004 u99 99),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3388,Z6813,Z3388,Z3388⟩⟩,⟨⟨Z481,(R (R Z4825 u63 63) u127 127),Z481,Z481⟩,⟨Z1497,Z5459,Z1497,Z1497⟩,⟨Z2429,Z6240,Z2429,Z2429⟩,⟨Z3647,(R Z7038 u80 80),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z707 7),(R Z5092 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1735,(R (R Z5597 u63 63) u127 127),Z1735,Z1735⟩,⟨(R Z2665 u99 99),Z6448,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3994,(R Z7285 u52 52),Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4408 u117 117),(R Z7613 u99 99),(R u1 Z41 1)⟩,⟨Z1032,Z5248,Z1032,Z1032⟩,⟨Z1962,(R (R Z5778 u63 63) u127 127),Z1962,Z1962⟩,⟨(R Z3120 u108 108),(R (R Z6696 u52 52) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4691 u63 63) u127 127),(R (R Z7813 u52 52) u108 108),(R u7 Z308 7)⟩,⟨Z1341,(R Z5368 u90 90),Z1341,Z1341⟩,⟨(R Z2160 u58 58),(R Z6058 u24 24),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3469,(R Z6839 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z540,Z4854,Z540,Z540⟩,⟨(R Z1577 u63 63),Z5488,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2479 u64 64),(R Z6298 u80 80),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3729,(R Z7120 u24 24),Z3729,Z3729⟩⟩,⟨⟨(R Z754 u80 80),(R Z5120 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1758,Z5632,Z1758,Z1758⟩,⟨(R u126 Z2815 126),(R Z6500 u24 24),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4124 u84 84),(R (R Z7419 u80 80) u108 108),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4486,(R (R (R Z7690 u24 24) u28 28) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R Z5276 u63 63) u127 127),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1995 7),(R (R Z5837 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3303 126),(R Z6738 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4762 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1377,(R Z5397 u90 90),Z1377,Z1377⟩,⟨Z2257,Z6114,Z2257,Z2257⟩,⟨Z3521,(R Z6870 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R Z593 u80 80),Z4887,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1634,Z5522,Z1634,Z1634⟩,⟨(R Z2556 u117 117),(R (R Z6342 u52 52) u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3787,(R Z7167 u108 108),Z3787,Z3787⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,(R (R Z5686 u63 63) u127 127),Z1822,Z1822⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z6536 u28 28),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,⟨Z4229,(R (R Z7469 u80 80) u99 99),Z4229,Z4229⟩⟩⟩,⟨⟨⟨Z185,(R (R Z4549 u63 63) u127 127),(R (R Z7723 u24 24) u108 108),Z185⟩,⟨Z1125,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1125,Z1125⟩,⟨Z2057,Z5960,Z2057,Z2057⟩,⟨Z3351,Z6759,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z415 65),(R Z4791 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5427 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2339,(R Z6190 u24 24),Z2339,Z2339⟩,⟨Z3609,(R Z6964 u99 99),Z3609,Z3609⟩⟩,⟨⟨(R u78 Z631 78),(R Z5071 u84 84),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u1 Z1672 1),Z5561,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2605,Z6400,Z2605,Z2605⟩,⟨Z3858,(R (R Z7244 u24 24) u108 108),Z3858,Z3858⟩⟩,⟨⟨Z879,(R (R (R Z5186 u63 63) u84 84) u127 127),Z879,Z879⟩,⟨(R (R Z1869 u99 99) u108 108),Z5715,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u121 Z2955 121),(R Z6586 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4291 u90 90),(R Z7523 u28 28),(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36051 ok36051)
